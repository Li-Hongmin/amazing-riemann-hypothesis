# Chapter 8. Divisibility at inert primes

> **Status tags used in this chapter:** `[Lean, read]` for definitions and `sorry`-free proofs
> verified line by line in `src/Formalism/SharpRestriction/GrowthBounds/WeilJacquetShalikaLaw.lean`, `DataDIVDefs.lean`, `DataParams₂.lean`,
> `DataExtra.lean`, `DefsInst.lean`, `DataG.lean`, `JointServices.lean`, `GServT.lean`, and
> `DIVRecBridgeSel.lean` (`R3`); `[Lean]` for upstream formal-group and row-bound theorems whose
> statement headers were inspected while their deep proof cones remain unread (`R2`); Sections
> 8.4.4–8.4.5 add `[Lean, read]` for the formal-group producers in `MultisetValuation/` and the
> reader in `JointsTw.lean`, with the first Gauss bound and its finite `EntryStar_of` producer detailed in [§§8.4.5.1](#8451-from-the-gauss-point-to-the-unscaled-kernel-jet)–[8.4.5.2](#8452-from-a-finite-jet-expansion-to-entrystar) (local `R3`, same-source preliminary review), the second Gauss bound and the local `adm7` comparison detailed in §§8.4.7–8.4.9, and the deeper inputs marked `[Lean]`/`[Open]`; Section 8.4.14 reads the producers `restSIntA` and `ea_restSExpV_of` of `ea_RestSU` (`AtPiEqRescale.lean`, `EaRestSExpVOf.lean`, `InParamMap.lean`, `IntRPsubst.lean`) and their assembly at the three place bounds (local `R3`, awaiting independent review); Section 8.4.16 reads the biadditive supply `restBeta` (`BiadditiveSecondVariable.lean`, `BiadditiveFirstVariable.lean`, `IntegralExpParamOfEquivZero.lean`, `PositivityConditionHolds.lean`) behind the Frobenius-fixed $c$ and the $Y$-factor of `ea_reduce`, with `lawExists` and the Teichmüller root kept named, and Section 8.4.17 reads the conditional classification assembly `BetaIsG_of` (`NormLiftLeOne.lean`, `PartialCoboundaryLinear.lean`, `ConstantCoeffFirstTwoOfThree.lean`, `TopsChoicePartA.lean`, `ScalingSwapLemmas.lean`) through `StepII_of`, `StepH_of`, `StepIII`, and `StepIV_of`, keeping `DworkMv`, `DivDeriv`, `DeIntegral`, `LawSymm`, `LemmaTwo`, `StepZero`, `StepI`, and `SimeqRules` named (local `R3`, awaiting independent review); [§8.4.31](#8431-control-class-change-and-the-existence-and-uniqueness-of-the-rescaled-logarithm) reads `ClassChange` (`TopsChoicePartB.lean:86–176`), `LogRescaleUnique` and `LogRescale` (`LogarithmEquivalence.lean:172–482`, `BallRing.lean:1–29`, `TopsChoicePartA.lean:109–162`, plus pinned Mathlib `substInvOfIsUnit` and `map_iterateFrobenius_expand`), and their consumption in `ThmSCore_of` (`TheoremSFromKOneOf.lean:682–726`), keeping `TwoSums`, the deeper comparison helpers, `SimeqRules`, and the three Gauss kernels named (local `R3`, awaiting independent review); `[Paper]` for
> citations to Alpöge's `remark.pdf` and Masullo's draft; `[Community]` for public community guides;
> `[Expository]` for classical background and worked examples; `[Open]` for unread deep proof
> obligations. [§§8.4.23–26](#8423-the-witt-vector-norm-and-frobenius-model-supply) read the Witt model, law and derivative suppliers at local R3 and follow the separate formal and polynomial division-point arguments.
> [§8.4.10.2](#84102-integral-hasse-coefficients-and-the-two-degrees-of-a-translation) reads the Hasse integrality and translation-degree production at author-level local R3.

In Chapter 6 we proved Stepanov's hyperelliptic curve bound over $\mathbb F_q$ by forcing an
auxiliary polynomial $\Phi(x)$ to vanish to high order $M$ at every $\mathbb F_q$-rational point,
detecting that vanishing with Hasse–Schmidt divided-power operators $D^{(k)}$, and reading off a
global inequality from $\sum_P \operatorname{ord}_P(\Phi) \le \deg(\Phi)$ `[Stepanov1969]`,
`[Bombieri1973]`, `[HasseSchmidt1937]`. In Chapter 7 we built the archive's candidate replacement
for "differentiating $m$ times": a chain of $m \asymp \sqrt{x}$ iterated Weil–Howe theta lifts
between definite unitary groups over the CM host extension $E/F$, together with the eleven-clause
chain package `SizeData₂` (`src/Formalism/SizeWindowBrackets/SChain.lean:17`) [Lean, read].

Now we must answer the first fundamental question of the arithmetic engine: **where does high-order
prime divisibility actually come from over the integers, and why does it single out the odd prime
powers $p, p^3, p^5, \dots$ of primes $p$ inert in the imaginary quadratic core
$K = \mathbb Q(\sqrt{-d})$?** That phenomenon is governed in the archive by node **P8**, centred on
`WeilJacquetShalikaLaw.Conclusion1`
(`src/Formalism/SharpRestriction/GrowthBounds/WeilJacquetShalikaLaw.lean:97`) [Lean, read].

---

## 8.1 Motivation: why supersingular CM points produce odd-power $p$-adic divisibility

Over a function field $\mathbb F_q(t)$, the Frobenius endomorphism $u \mapsto u^q$ is an honest ring
homomorphism, and Hasse–Schmidt derivations satisfy $D^{(k)}(u^q) = 0$ for every $1 \le k < q$. Over
$\mathbb Z$, there is no global Frobenius endomorphism and no derivation of $\mathbb Z$. Yet as
Alpöge's note records at the very start of its timeline (*"10/9/26: $D^p \equiv 0$ on a CM curve
for $p$ inert in $K$, $D$ the invariant derivation, and $D^a \Omega \cdot \vartheta(0)$ is divisible by
$p^{a/p + a/p^3 + \dots - O(\log a)}$."*, `remark.pdf` p. 3, item 2) [Paper; remark p. 3], classical arithmetic
geometry already possesses an exact **local** substitute whenever a CM elliptic curve or abelian
variety is reduced modulo a prime **inert** in its CM field `[Katz1976]` [Expository]!

Let us see the mechanism in three transparent steps [Expository]:

1. **Ordinary (split) versus supersingular (inert) reduction.** Let $K = \mathbb Q(\sqrt{-d})$ be an
   imaginary quadratic field, and let $\mathcal E$ be an elliptic curve with complex multiplication
   by $\mathcal O_K$ defined over a number field $E \supset K$, equipped with a Néron differential
   $\omega$ and invariant derivation $D = \omega^{-1}\,d$. Take an unramified odd rational prime $p$
   and a prime $\mathfrak p_w$ of $E$ above $p$:
   - If $p$ **splits** in $K$ ($p\mathcal O_K = \mathfrak q \overline{\mathfrak q}$), then
     $\mathcal E \bmod \mathfrak p_w$ is **ordinary**: its formal group $\widehat{\mathcal E}$ over
     $\mathcal O_{E_w}$ has height $1$, becoming isomorphic over $\widehat{\mathbb Z}_p^{\mathrm{ur}}$
     to the multiplicative formal group $\widehat{\mathbb G}_m$ (`[Katz1976]`). On $\widehat{\mathbb G}_m$,
     the invariant derivation is $(1 + T)\frac{d}{dT}$, whose $a$-th iterate on rational functions of
     $T$ has unit $p$-adic coefficients (just as $\bigl((1+T)\frac{d}{dT}\bigr)^a T\big\rvert_{T=0} = 1$
     for all $a \ge 1$!). Thus **split primes contribute zero $p$-adic divisibility gain**.
   - If $p$ is **inert** in $K$ ($p\mathcal O_K$ remains prime, residue field $\mathbb F_{p^2}$),
     then $\mathcal E \bmod \mathfrak p_w$ is **supersingular**: its formal group
     $\widehat{\mathcal E}$ has **height $2$**! More specifically, in a Lubin–Tate formal coordinate
     $T$ for the uniformizer $\pi = p$ of $K_p$ (with residue cardinality $q_K = p^2$), the formal
     group logarithm takes the shape
     $$\log_{\widehat{\mathcal E}}(T) = \sum_{e \ge 0} \frac{c_e}{p^e}\,T^{p^{2e}} \qquad (c_e \in \mathcal O_{E_w}^\times,\ c_0 = 1).$$
2. **Why height $2$ produces exponents $\lfloor a / p \rfloor + \lfloor a / p^3 \rfloor + \lfloor a / p^5 \rfloor + \dots$!**
   Differentiating $\log_{\widehat{\mathcal E}}(T) = z$ gives the invariant differential
   $$\omega(T) = \Bigl(\sum_{e \ge 0} c_e\,p^e\,T^{p^{2e} - 1}\Bigr)\,dT \equiv dT \pmod p!$$
   Pause to appreciate that congruence: modulo $p$, $\omega(T) \equiv dT$ has **no higher terms at
   all**, so $D = \frac{1}{\omega(T)}\frac{d}{dT} \equiv \frac{d}{dT} \pmod p$, whose $p$-th iterate
   satisfies
   $$D^p(T^n) \equiv n(n-1)\cdots(n-p+1)\,T^{n-p} \equiv 0 \pmod p$$
   on **every** integral power series in $\mathcal O_{E_w}\llbracket T \rrbracket$ (`remark.pdf`
   p. 3, item 2) [Paper; remark p. 3]! Even better, compute the $p$-adic Newton polygon of the
   inverse power series $T(z) = \exp_{\widehat{\mathcal E}}(z) = \sum_{a \ge 1} d_a\,z^a = \sum_{a \ge 1} \frac{b_a}{a!}\,z^a$,
   where $b_a = (D^a T)(0)$: because $p$ is unramified in $K_p$ of inertia degree $2$, $p$ itself is
   a uniformizer of $\mathcal O_{K_p}$ with residue cardinality $q_K = p^2$, so the Lubin–Tate
   logarithm $\log_{\widehat{\mathcal E}}(T) = \sum_{e \ge 0} \frac{c_e}{p^e}\,T^{p^{2e}}$ has
   Newton-polygon vertices at $(p^{2e}, -e)$. Inverting $\log_{\widehat{\mathcal E}}(T) = z$ gives
   $v_p(d_a) \ge -\frac{a - 1}{p^2 - 1}$ for every $a \ge 1$. Since $b_a = a!\,d_a$, Legendre's
   formula $v_p(a!) = \sum_{r \ge 1} \lfloor a / p^r \rfloor = \frac{a - s_p(a)}{p - 1} = \frac{a}{p - 1} - O(\log_p a)$
   immediately yields
   $$v_p\bigl((D^a T)(0)\bigr) = v_p(a!) + v_p(d_a)
   \ge \Bigl(\frac{1}{p - 1} - \frac{1}{p^2 - 1}\Bigr) a - O(\log_p a)
   = \frac{p}{p^2 - 1}\,a - O(\log_p a)!$$
   Now expand the rational number $\frac{p}{p^2 - 1}$ into a geometric series in $p^{-2}$:
   $$\frac{p}{p^2 - 1} = \frac{1/p}{1 - 1/p^2} = \frac{1}{p} + \frac{1}{p^3} + \frac{1}{p^5} + \frac{1}{p^7} + \cdots!$$
   Look at that identity (`gam p = p / (p^2 - 1)` at
   `src/Formalism/SharpRestriction/GrowthBounds/FormalGroupSystem.lean:51`) [Lean]:
   **subtracting the height-$2$ formal-group denominator slope $\frac{1}{p^2 - 1}$ from Legendre's
   factorial slope $\frac{1}{p - 1}$ cancels every even prime power $\frac{1}{p^2} + \frac{1}{p^4} + \dots$
   and leaves the exact sum of odd prime powers $\frac{1}{p} + \frac{1}{p^3} + \frac{1}{p^5} + \dots$!**
3. **Why adding level/weight cutoffs turns $\sum_{e \ge 0} a / p^{2e+1}$ into `ASK`!** In the actual
   theta-lift chain, one does not differentiate a single theta function to order $a$; instead, at each
   step $j \in \{1, \dots, m\}$ of the chain, the local Siegel–Weil / Kudla–Rallis theta kernel has a
   prescribed archimedean weight parameter $\alpha_s$ (`aT`) and a level/place threshold `cap` (`wPart`).
   At each odd prime power $p^{2e+1}$, the local kernel contributes valuation gain
   $\max(\alpha_s / p^{2e+1} - \mathrm{cap}, 0)$ (`gA` at `src/Formalism/SharpRestriction/GrowthBounds/FormalGroupSystem.lean:66`, matching
   `vonMangoldtClassSum` at `src/Formalism/LocalRingCardinality/DataParams₂.lean:240`) [Lean, read].
   Multiplying by $\log p$ and summing over primes $p$ inert in $E/\Phi$ reproduces **term for term**
   the Riesz-weighted inert prime sum `ASK` of Chapter 5 (Definition 5.1(3))!

---

## 8.2 Worked examples

Before entering the Lean declarations, let us verify both halves of this phenomenon by hand: first on
Gauss's lemniscate curve over $\mathbb Z[i]$, and then on a finite $3$-adic column-divisibility model
matching `src/Formalism/SharpRestriction/GrowthBounds/WeilJacquetShalikaLaw.lean` [Expository].

### 8.2.1 Hand calculation on the lemniscate sine: split $p = 5$ versus inert $p = 3, 7$

Consider the elliptic curve $\mathcal E : y^2 = 1 - x^4$ (birational to $Y^2 = X^3 - X$), which has
complex multiplication by the Gaussian integers $\mathbb Z[i]$ via $[i](x, y) = (ix, y)$. Its
invariant differential is $\omega = \frac{dx}{y}$, and its local parameter at the origin $(0, 1)$ is
the classical **lemniscate sine** $x = \operatorname{sl}(z)$ satisfying
$$\bigl(\operatorname{sl}'(z)\bigr)^2 = 1 - \operatorname{sl}(z)^4, \qquad \operatorname{sl}(0) = 0, \qquad \operatorname{sl}'(0) = 1,$$
where $D = \frac{d}{dz}$ is the invariant derivation $\omega^{-1}\,d$. Differentiating once gives
$\operatorname{sl}''(z) = -2\,\operatorname{sl}(z)^3$, so $\operatorname{sl}(z) = \sum_{m \ge 0} \frac{b_{4m+1}}{(4m+1)!}\,z^{4m+1}$
with $b_a = (D^a \operatorname{sl})(0) \in \mathbb Z$ determined by the recursion
$$\frac{b_{k+2}}{(k+2)!} = -\frac{2}{(k+1)(k+2)}\sum_{i + j + \ell = k} \frac{b_i}{i!}\,\frac{b_j}{j!}\,\frac{b_\ell}{\ell!}.$$

Compute the first four nonzero derivatives by hand:

- $a = 1$: $b_1 = 1$.
- $a = 5$ ($k = 3$, unique triple $(1, 1, 1)$):
  $\frac{b_5}{5!} = -\frac{2}{4 \cdot 5} \cdot 1 = -\frac{1}{10}$, so
  $$b_5 = -\frac{120}{10} = -12 = -2^2 \cdot \mathbf{3}^1.$$
- $a = 9$ ($k = 7$, three permutations of $(5, 1, 1)$):
  $\frac{b_9}{9!} = -\frac{2}{8 \cdot 9} \cdot 3 \cdot \Bigl(-\frac{1}{10}\Bigr) = \frac{1}{120}$, so
  $$b_9 = \frac{362{,}880}{120} = 3{,}024 = 2^4 \cdot \mathbf{3}^3 \cdot \mathbf{7}^1.$$
- $a = 13$ ($k = 11$, permutations of $(9, 1, 1)$ and $(5, 5, 1)$):
  $\frac{b_{13}}{13!} = -\frac{2}{12 \cdot 13}\Bigl(3 \cdot \frac{1}{120} + 3 \cdot \frac{1}{100}\Bigr) = -\frac{11}{15{,}600}$, so
  $$b_{13} = -4{,}390{,}848 = -2^8 \cdot \mathbf{3}^4 \cdot \mathbf{7}^1 \cdot \mathbf{11}^2.$$

Extending two steps further gives the following table of $p$-adic valuations $v_p(b_a)$:

| Order $a$ | $b_a = (D^a \operatorname{sl})(0)$ | Split $p = 5$ ($5 = (2+i)(2-i)$) | Inert $p = 3$ ($\lfloor a/3 \rfloor + \lfloor a/27 \rfloor$) | Inert $p = 7$ ($\lfloor a/7 \rfloor$) | Inert $p = 11$ ($\lfloor a/11 \rfloor$) |
|---|---|---|---|---|---|
| $1$ | $1$ | $v_5 = 0$ | $v_3 = 0$ ($0$) | $v_7 = 0$ ($0$) | $v_{11} = 0$ ($0$) |
| $5$ | $-12$ | $v_5 = 0$ | $v_3 = 1$ ($1$) | $v_7 = 0$ ($0$) | $v_{11} = 0$ ($0$) |
| $9$ | $3{,}024$ | $v_5 = 0$ | $v_3 = 3$ ($3$) | $v_7 = 1$ ($1$) | $v_{11} = 0$ ($0$) |
| $13$ | $-4{,}390{,}848$ | $v_5 = 0$ | $v_3 = 4$ ($4$) | $v_7 = 1$ ($1$) | $v_{11} = 2$ ($1$) |
| $17$ | $21{,}224{,}560{,}896$ | $v_5 = 0$ | $v_3 = 6$ ($5$) | $v_7 = 2$ ($2$) | $v_{11} = 1$ ($1$) |
| $21$ | $-257{,}991{,}277{,}243{,}392$ | $v_5 = 0$ | $v_3 = 7$ ($7$) | $v_7 = 3$ ($3$) | $v_{11} = 1$ ($1$) |

Every feature of Section 8.1 is visible at a glance:

- At the **split** prime $p = 5 \equiv 1 \pmod 4$, **not a single derivative $b_a$ in the table is
  divisible by $5$** ($v_5(b_a) = 0$ throughout, because $b_a \bmod 5$ is governed by Hurwitz's
  nonvanishing Gauss-sum eigenvalue $a_5 = -2 \not\equiv 0 \pmod 5$).
- At the **inert** primes $p = 3, 7, 11 \equiv 3 \pmod 4$, $v_p(b_a)$ grows linearly with slope
  $\frac{p}{p^2 - 1} = \frac{1}{p} + \frac{1}{p^3} + \dots$, bounded below at every step in the table
  by $\sum_{e \ge 0} \lfloor a / p^{2e+1} \rfloor$!

### 8.2.2 Toy two-step column divisibility and the odd-power ramp

Now let us see how `src/Formalism/SharpRestriction/GrowthBounds/WeilJacquetShalikaLaw.lean` packages local $p$-adic divisibility across a chain
of $m$ steps and pairs the resulting $m$-step column against an automorphic period functional
[Expository]. Take the coefficient number field $L = \mathbb Q(i)$ (`D.what₂.LL`) with ring of
integers $\mathcal O_L = \mathbb Z[i]$ at the unramified inert prime $p = 3$ (ramification index
$e_w = 1$, uniformizer $\varpi_w = 3$, additive valuation $v_w = v_3 : L^\times \to \mathbb Z$), and
let $\Lambda = \mathbb Z[i]^2 \subset L^2$ with $\mathcal O_{(w)}$-localization
$\Lambda_w = \mathbb Z_{(3)}[i]^2$ (`locW`). In `src/Formalism/SharpRestriction/GrowthBounds/WeilJacquetShalikaLaw.lean:19–22`, an element
$y \in L^2$ satisfies `VGe D w Λ y s` (note the parameter order `(y, s)` for $s \in \mathbb R$) if
$y = a \cdot z$ for some field scalar $a \in L$ and localized lattice vector $z \in \Lambda_w$ with
either $a = 0$ or $e_w s \le v_w(a)$. Allowing $a \in L$ (rather than restricting $a$ to $\mathcal O_L$)
lets the same predicate express both **positive divisibility** ($s > 0$, e.g. $3^{\lceil s \rceil} \mid y$
in $\Lambda_w$) and **controlled denominator bounds** ($s < 0$, such as $s = -v_{\mathrm{DG}}$ in
`IntegralKernelValuation` at `:113`).

Suppose a $2$-step chain ($m = 2$) of kernel operators $K_0, K_1 : L^2 \to L^2$ has served-orbit
gains $g_1 = 4$ and $g_2 = 3$ with zero error slack, plus a base denominator scale $v_{\mathrm{DG}} = 1$:

- Upstream formal-group / Kudla–Rallis analysis (packaged as the input implication `Conclusion1` at
  `:97` with sparsity switch $\mathrm{sp} = 1$) combines the two steps into a single bound on the
  **composite $m$-step column** $C_{\mathrm{col}}(x) = (K_1 \circ K_0)(x)$: for admissible inputs $x$,
  its output $y = C_{\mathrm{col}}(x)$ satisfies `VGe D w Λ y (4 + 3 + 1)` (`ColGe` at `:33`, with
  order $\mathrm{totS} = 4 + 3 + 1 = 8$, i.e. $y = 3^8 z$ with $z \in \Lambda_w$).
- Next, pairing $z \in \Lambda_w$ against a test form $F$ via the period map produces a scalar
  $y_0 \in L$ that can lose at most $3^{-v_{\mathrm{DG}}} = 3^{-1}$ (`PairInt`, `:383–393`:
  $-1 \le v_3(y_0)$). Multiplying $a = 3^8$ by $y_0$ via `val_step` (`:401`) and `period_ge`
  (`:419–437`) cancels the $-v_{\mathrm{DG}}$ pairing denominator against the $+v_{\mathrm{DG}}$ in
  $\mathrm{totS}$, yielding period value $a y_0 \in L$ of valuation $v_3(a y_0) \ge 8 - 1 = 7 = g_1 + g_2$!

And what numerical gain does the archive assign to an inert prime $p = 3$ at top scale $a_T = 100$
and place weight $w_{\mathrm{Part}} = 2$ (`vonMangoldtClassSum`, `src/Formalism/LocalRingCardinality/DataParams₂.lean:240`)? Sum
$\max(a_T / 3^{2e+1} - w_{\mathrm{Part}}, 0)$ over $e = 0, 1, 2, \dots$:

- $e = 0$ ($3^1 = 3$): $\max\bigl(\frac{100}{3} - 2,\ 0\bigr) = \frac{94}{3}$;
- $e = 1$ ($3^3 = 27$): $\max\bigl(\frac{100}{27} - 2,\ 0\bigr) = \frac{46}{27}$;
- $e \ge 2$ ($3^5 = 243$): $\frac{100}{243} - 2 < 0$, so every term with $e \ge 2$ is **identically $0$**!

Thus the finite odd-power sum terminates automatically at $3^{2e+1} \le a_T / w_{\mathrm{Part}} = 50$,
producing total logarithmic gain $\log 3 \cdot \bigl(\frac{94}{3} + \frac{46}{27}\bigr) = \frac{892}{27}\log 3$.
Compare that formula with Chapter 5's `askP` (`src/Formalism/SizeWindowBrackets/FirstPrimeNeSecondPrime.lean:75`): **they are the
exact same function**!

---

## 8.3 Definitions

We now present the exact Lean definitions of node **P8** and its surrounding local-to-global
interfaces.

### 8.3.1 Ramification scaling, fractional ideals `Iu`, and column divisibility (`VGe`, `ColGe`)

Let $L = D.\mathrm{what}_2.\mathrm{LL}$ be the coefficient number field attached to the chain datum
$D$ (over the CM host $D.\mathrm{host}.E$), with ring of integers $\mathcal O_L$. At each finite place
$w \in D.\mathrm{what}_2.\mathrm{places}.\mathrm{Pl}$ (identified via `D.plEq w` with a height-one
prime $\mathfrak p_w \in \mathrm{HeightOneSpectrum}(\mathcal O_L)$ of residue characteristic
$p = \mathrm{resChar}(w)$), let $e_w = \mathrm{ramIdx}(w) \ge 1$ denote the ramification index of $w$
over $p$, and let $v_w : L^\times \to \mathbb Z$ denote the normalized additive $\mathfrak p_w$-adic
valuation (`vAdd (D.plEq w) a`).

**Definition 8.1 (Unramified-scaled valuation thresholds and fractional ideals, `src/Formalism/LocalRingCardinality/DataDIVDefs.lean:15,17,22,31,48` and `src/Formalism/SharpRestriction/GrowthBounds/WeilJacquetShalikaLaw.lean:19,24,28,33,37`).**

1. **Ramification scaling, fractional ideal `Iu`, and lattice span `NprimeDef` (`ur`, `Iu`, `NprimeDef`, `src/Formalism/LocalRingCardinality/DataDIVDefs.lean:15, 17, 22`).**
   For a place $w$ and $s \in \mathbb R$, set [Lean, read]
   $$\mathrm{ur}(D, w, s) := e_w \cdot s.$$
   Given a finitely supported place-gain function $g : w \mapsto \mathrm{sg}(u, w) \ge 0$ supported
   on a finite set $\mathrm{supp}$, define the fractional ideal (`Iu`, `:17`)
   $$I_u := \prod_{w \in \mathrm{supp}} \mathfrak p_w^{-\lfloor e_w\,\mathrm{sg}(u, w) \rfloor}$$
   as a fractional ideal of $L$ (`FractionalIdeal (𝓞 L)⁰ L`), and let `NprimeDef` (`:22`) denote the
   module-span identity `(D.div.Nu u).L = Submodule.span (𝓞 L) ↑(Iu u supp sg • NuLat u)` identifying
   the rescaled source lattice `(D.div.Nu u).L` with the fractional-ideal twist $I_u \cdot \mathrm{NuLat}(u)$.
   Saying that a period pairing maps $\mathrm{NuLat}(u)$ into elements of valuation $\ge \lfloor e_w\,\mathrm{sg}(u,w) \rfloor$
   means precisely that multiplying by $I_u$ preserves $\mathcal O_L$-integrality at every $w \in \mathrm{supp}$!
2. **Scalar-lattice divisibility (`VGe`, `src/Formalism/SharpRestriction/GrowthBounds/WeilJacquetShalikaLaw.lean:19`).** Given an $\mathcal O_L$-submodule
   $\Lambda \subseteq V$ of an $L$-vector space $V$, a place $w$ with localization
   $\mathrm{locW}_w(\Lambda) \subseteq V$, an element $y \in V$, and $s \in \mathbb R$, the predicate
   `VGe D w Λ y s` holds if there exist a field scalar $a \in L$ and $z \in \mathrm{locW}_w(\Lambda)$
   such that [Lean, read]
   $$y = a \cdot z \qquad\text{and}\qquad \bigl(a = 0 \ \lor\ e_w \cdot s \le v_w(a)\bigr).$$
   Because $a$ ranges over the field $L$ (not merely $\mathcal O_L$), `VGe D w Λ y s` uniformly
   handles both positive divisibility ($s \ge 0$) and bounded $\mathfrak p_w$-adic denominators ($s < 0$).
3. **Untwisted and tuple-twisted $m$-step composite column divisibility (`ColGe0`, `ColGeTw`, `ColGe`, `src/Formalism/SharpRestriction/GrowthBounds/WeilJacquetShalikaLaw.lean:24, 28, 33`).**
   Notice that `ColGe T u μ w x s` carries **no step index $j$**: it constrains the **entire $m$-step
   composite column** from step $0$ (`lat 0`) to step $m = D.R.m$ (`lat D.R.m`) at word $u$ and
   twisting tuple $\mu \in D.\mathrm{what}_2.\mathrm{Tup}$! Specifically, for $x \in ((D.\mathrm{fm}\,u).\mathrm{lat}\,0).V$:
   - when $\mu = \mu_0$ is the untwisted reference tuple, `ColGe0 D u w x s` (`:24`) asserts that the
     composite column `(D.mem u).C.col` sends the embedded vector $x$ to an element $y$ on `lat D.R.m`
     satisfying `VGe D w ((D.fm u).lat D.R.m).L y s`;
   - when $\mu \neq \mu_0$, `ColGeTw T u μ w x s` (`:28`) asserts the same `VGe` bound at order $s$
     for the twisted $m$-step composite column `(D.chTw u μ).col` in `((T.fm u μ).lat D.R.m).L`;
   - `ColGe T u μ w x s` (`:33`) conjoins `(μ = μ₀ → ColGe0 D u w x s)` and
     `(μ ≠ μ₀ → ColGeTw T u μ w x s)` [Lean, read].
4. **Exceptional primes (`Exc`, `src/Formalism/SharpRestriction/GrowthBounds/WeilJacquetShalikaLaw.lean:37`).** A rational prime $p$ is
   **exceptional** (`Exc D p`) if $p$ divides $\mathrm{condN} \cdot g_0 \cdot g_1$, where
   $\mathrm{condN}$ is the host field conductor and $g_0, g_1$ are the auxiliary finite-field
   Green primes of Chapter 7 (`LabelDatum`) [Lean, read].

### 8.3.2 Stepwise gains, `InNP`, `Ties9`, and `WeilJacquetShalikaLaw.Conclusion1`

Next we read lines 49–102 of `src/Formalism/SharpRestriction/GrowthBounds/WeilJacquetShalikaLaw.lean` verbatim (`R3`). Pay close attention to the
logical type and role of `Conclusion1`: **it is a `def ... : Prop` stating the $m$-step composite
column implication, and inside `src/Formalism/SharpRestriction/GrowthBounds/WeilJacquetShalikaLaw.lean` it enters `off_level_bound` as an explicit
hypothesis supplied from upstream** [Lean, read]!

**Definition 8.2 (Accumulated gain `totS`, input predicate `InNP`, compatibility `Ties9`, and `Conclusion1`, `src/Formalism/SharpRestriction/GrowthBounds/WeilJacquetShalikaLaw.lean:49,57,60,67,73,76,79,92,97`).**
Let `D` be a chain datum of length $m = D.R.m$ (`lifts = Icc 1 m`) with `L : SizeData₂ D`:

1. **Stepwise gain, total $m$-step order, and initial-vector predicate (`gainS`, `totS`, `InNP`, `:49, 60, 76`).**
   At residue characteristic $p = \mathrm{resChar}(w)$ and lift step $j \in \{1, \dots, m\}$,
   `gainS X K p j` (`:49`) denotes the real local valuation gain assigned to $(p, j)$ (vanishing under
   `GainZero D L p`, `:57`), accompanied by the adjustment `L.F j w`, the error slack `ES L Xe K ce u j w`,
   and the base-denominator valuation `vDG D u w = v_p(DGam)` (`:67`) weighted by $\mathrm{sp} \in \mathbb R$.
   Their $m$-step total at $(u, w)$ is [Lean, read]
   $$\mathrm{totS}(X, K, X_e, c_e, \mathrm{sp}, u, w) := \sum_{j = 1}^m \bigl(\mathrm{gainS}(X, K, \mathrm{resChar}(w), j) + L.F(j, w) - \mathrm{ES}(u, j, w)\bigr)
   + \mathrm{sp} \cdot v_{\mathrm{DG}}(D, u, w).$$
   Meanwhile, `InNP X Y K c u w x` (`:60–63`) is a **vector predicate on initial step-$0$ inputs
   $x \in ((D.\mathrm{fm}\,u).\mathrm{lat}\,0).V$**: it holds if either there is a good orbit index
   `hg : GIdx ...` such that `c.cmp u w hg x ∈ NP X Y K u w hg`, or no orbit is active at $w$
   (`VV ... = ∅`) and $x$ lies in the ramified/integral span `LT.Sram D u w` [Lean, read].
2. **Compatibility bundle (`Ties9`, `:92–95`).** `Ties9 D L X Y c : Prop` is a three-field structure
   conjoining `tied : ∃ hT : GatTies D, LatTied hT X Y` (tying the formal-group/polynomial data $X$ to
   the lattice filtration data $Y$), `vram : c.VramDef Y`, and `fdef : L.FDef` [Lean, read].
3. **The composite column divisibility proposition (`WeilJacquetShalikaLaw.Conclusion1`, `:97–101`).**
   `Conclusion1 D L X Y K c Dx T lev Xe ce sp : Prop` is the conditional implication [Lean, read]:
   $$\mathrm{Ties9}(D, L, X, Y, c) \longrightarrow \mathrm{ErrDefs}(D, L, X_e, \mathrm{lev}, K, c_e) \longrightarrow$$
   $$\forall u,\ w \ (\mathrm{resChar}(w) \neq T_u,\ g_0,\ g_1),\ \forall \mu \in \mathrm{Used}(D) \ (\mathrm{resChar}(w) \notin Q_p(\mu)),$$
   $$\forall x,\ \mathrm{InNP}(X, Y, K, c, u, w, x) \longrightarrow \mathrm{ColGe}\bigl(T, u, \mu, w, x, \mathrm{totS}(X, K, X_e, c_e, \mathrm{sp}, u, w)\bigr).$$
   Notice that `Conclusion1` has **no per-step $j$ quantifier in its antecedent**: it directly asserts
   that under `Ties9` and `ErrDefs`, every initial vector $x$ satisfying `InNP` at $(u, w)$ is mapped
   by the $m$-step composite column to order `totS` (`ColGe`).

### 8.3.3 Single-step non-loss (`IntegralKernelValuation`), served growth (`Serv`, `ServF`), and `vonMangoldtClassSum`

How do single-step theta kernels feed `Conclusion1` upstream of `src/Formalism/SharpRestriction/GrowthBounds/WeilJacquetShalikaLaw.lean`, and how
does `gainS` connect to `ASK`?

**Definition 8.3 (Kernel valuation, Kudla family service, Weyl divided powers, and the odd-power ramp, `src/Formalism/SharpRestriction/GrowthBounds/WeilJacquetShalikaLaw.lean:113,137,146,234,241,245,252`, `src/Formalism/SharpRestriction/GrowthBounds/DataG.lean:11,163`, `src/Formalism/SharpRestriction/GrowthBounds/FormalGroupSystem.lean:51,66`, and `src/Formalism/LocalRingCardinality/DataParams₂.lean:208,240`).**

1. **Single-step denominator control versus served-orbit growth (`IntegralKernelValuation`, `LatticeGrowthAtPlace`, `Stmt`, `Serv`, `ServF`, `src/Formalism/SharpRestriction/GrowthBounds/WeilJacquetShalikaLaw.lean:113, 137, 146, 234, 241, 245, 252`).**
   In `src/Formalism/SharpRestriction/GrowthBounds/WeilJacquetShalikaLaw.lean`, single-step denominator control and positive inert-prime growth
   are cleanly separated [Lean, read]:
   - `IntegralKernelValuation D Dx T sp` (`:113–121`) states only the **single-step non-loss bound**
     away from $\{d, g_0, g_1, T_u\}$: for each step $i < m$ and each integral vector $x \in (\mathrm{lat}\,i).L$,
     the $i$-th kernel operator $K_i$ produces $y$ on $\mathrm{lat}(i + 1)$ satisfying
     `VGe D w (lat (i + 1)).L y (-((if i = 0 then 1 - sp else 1) * vDG D u w))` (and similarly for
     twisted `chTw u μ` away from $Q_p(\mu)$).
   - Positive inert-prime valuation gains enter through `TupleLatticeValuation` (`:137`) and
     `LatticeGrowthAtPlace` (`:146`, verified under `IntegralKernelValuation` on served orbits by
     `kernel_valuation_served` at `:348`). Above them, `Stmt` (`:234`), `Serv` (`:241`),
     `KudlaFamilyStatement` (`:245`), and `ServF` (`:252`) bundle `Conclusion1` (at $\mathrm{sp} = 1$)
     together with `ColumnValuationAwayFromTypePrimes` (`:108`, used when no served orbit occurs in
     `stable_lattice_of_no_served_orbit`, `:486`) across the family!
2. **Weyl / divided-power polynomial data and formal-group gain (`DataG` and `FormalGroupSystem.gA`, `src/Formalism/SharpRestriction/GrowthBounds/DataG.lean:11,33,106,163` and `src/Formalism/SharpRestriction/GrowthBounds/FormalGroupSystem.lean:51,57,66`).**
   `DataG.lean` sets up the polynomial differential/divided-power modules (`deltaL` at `:11`, `Places`
   at `:33`, `Level` at `:106`, `GAtP` at `:163`) [Lean, read], while `FormalGroupSystem.lean` defines
   the supersingular slope $\mathrm{gam}(p) := \frac{p}{p^2 - 1}$ (`:51`) and the odd-power sum (`gA`,
   `:66`) [Lean]
   $$\mathrm{gA}(p, \alpha_s, \mathrm{cap}) := \sum_{e = 0}^{E_{\max}} \max\Bigl(\frac{\alpha_s}{p^{2e+1}} - \mathrm{cap},\ 0\Bigr).$$
3. **Connecting `gainD` to `vonMangoldtClassSum` (`src/Formalism/LocalRingCardinality/DataParams₂.lean:205,208,212,240`).**
   On the chain side (`SizeData₂`), `gainD` (`:208`) records the per-lift gain summed into
   `sg(u, w)` (`:212`), and `vonMangoldtClassSum` (`:240`) evaluates the odd-$i$ prime-power ramp
   [Lean, read]:
   $$\mathrm{vonMangoldtClassSum}(p, N, a_T, t, w_{\mathrm{Part}})
   := \sum_{\substack{1 \le i \le N \\ i\text{ odd}}} \max\Bigl(\frac{a_T(t)}{p^i} - w_{\mathrm{Part}}(i),\ 0\Bigr).$$
   Lemma `gainD_le_gainS` (`src/Formalism/SharpRestriction/GrowthBounds/WeilJacquetShalikaLaw.lean:552`) proves that the arithmetic chain gain
   `gainD` is bounded above by the analytic formal-group gain `gainS` [Lean, read]!

---

## 8.4 Lemmas and proofs

The local comparison of the two controls is proved in [§8.4.32](#8432-why-the-two-controls-differ-by-a-multiple-of-p). The true-column estimates at the level prime and their division-bridge consumer appear in [§8.4.33](#8433-sharp-row-bounds-for-true-columns). [§8.4.34](#8434-unit-period-moments-and-the-two-kernel-lattice-bounds) follows the unit-period moment proof into the true-column kernels and locates the separate inert-site interpolation input. [§8.4.35](#8435-finite-coset-sums-and-all-order-point-moments) proves the finite coset sum and its all-order point closure.

We now give complete, hand-checkable proofs of the `R3`-verified deduction chain inside
`src/Formalism/SharpRestriction/GrowthBounds/WeilJacquetShalikaLaw.lean` — showing how `val_step` (`:401`) and `period_ge` (`:419–437`) pair a
composite column bound `ColGe` against period functionals (`PairInt`), and how `off_level_bound`
(`:504`) and `off_level_bound_family` (`:614`) deduce period valuation lower bounds at order
`L.sg u w` **assuming `(h : Conclusion1 ... 1)` as an explicit input hypothesis** — followed by the
upstream bridge supplying `Conclusion1` and `LinkDIVt` in `DIVRecBridgeSel.lean`.

### 8.4.1 Monotonicity, denominator cancellation `val_step`, and period pairing `period_ge`

**Lemma 8.1 (Monotonicity, scalar denominator cancellation, and period pairing).** *Let $w$ be a
place of $L = D.\mathrm{what}_2.\mathrm{LL}$ with ramification index $e_w \ge 1$ and additive
valuation $v_w : L^\times \to \mathbb Z$.*

1. **Monotonicity (`VGe_mono` and `ColGe_mono`, `src/Formalism/SharpRestriction/GrowthBounds/WeilJacquetShalikaLaw.lean:325, 332`).** *If
   $s_1 \le s_2$ and `VGe D w Λ y s₂` holds, then `VGe D w Λ y s₁` holds; the same monotonicity holds
   for `ColGe T u μ w x s`.* [Lean, read]
2. **Field-product valuation with denominator offset (`vAdd_mul'` and `val_step`, `src/Formalism/SharpRestriction/GrowthBounds/WeilJacquetShalikaLaw.lean:395, 401`).**
   *Let $a, y_0 \in L$ and $s, v \in \mathbb R$. If $(a = 0 \lor \mathrm{ur}(D, w, s) \le v_w(a))$ and
   $(y_0 = 0 \lor -\mathrm{ur}(D, w, v) \le v_w(y_0))$, then*
   $$a y_0 = 0 \ \lor\ \mathrm{ur}(D, w, s - v) \le v_w(a y_0).$$
   [Lean, read]
3. **Pairing a composite column against a period functional (`period_ge`, `src/Formalism/SharpRestriction/GrowthBounds/WeilJacquetShalikaLaw.lean:419–437`).**
   *Assume period-pairing integrality `PairInt D Dx T` (`:383–393`) and `DGamDef D`, so pairing any
   localized step-$m$ lattice vector $z \in \mathrm{locW}_w((\mathrm{lat}\,m).L)$ with an admissible
   form $F \in \widetilde M(\mu) \cap V_0(\mu)$ yields a scalar $y_0 \in L$ with
   $y_0 = 0 \lor -\mathrm{ur}(D, w, v_{\mathrm{DG}}(D, u, w)) \le v_w(y_0)$. If $\varphi \in (D.\mathrm{div}.\mathrm{Nu}\,u).V$
   satisfies the composite column bound `ColGe T u μ w (D.nuIn u φ) s` (away from $T_u$ and
   $Q_p(\mu)$), then `D.what₂.perCol u μ (D.jN u φ) F` equals the image of some $y \in L$ satisfying*
   $$y = 0 \ \lor\ \mathrm{ur}\bigl(D, w, s - v_{\mathrm{DG}}(D, u, w)\bigr) \le v_w(y).$$
   [Lean, read]

*Proof.*

1. Suppose $y = a \cdot z$ with $a \in L$, $z \in \mathrm{locW}_w(\Lambda)$, and either $a = 0$ or
   $e_w s_2 \le v_w(a)$. Since $e_w \ge 0$ and $s_1 \le s_2$, we have $e_w s_1 \le e_w s_2$; hence
   either $a = 0$ or $e_w s_1 \le e_w s_2 \le v_w(a)$, giving `VGe D w Λ y s₁` (`:325–331`), and
   unfolding `ColGe` gives `ColGe_mono` (`:332–336`).
2. If $a = 0$ or $y_0 = 0$, then $a y_0 = 0$ (`zero_mul` / `mul_zero`, `:404–411`). Otherwise
   $a \neq 0$ and $y_0 \neq 0$; by additivity of $v_w$ on $L^\times$ (`vAdd_mul'`, `:395–399`),
   $$v_w(a y_0) = v_w(a) + v_w(y_0) \ge e_w s + (-e_w v) = e_w(s - v) = \mathrm{ur}(D, w, s - v),$$
   proving `val_step` (`:401–417`).
3. Notice that `period_ge` (`:419–437`) performs **no induction on $m$** — the $m$-step composition is
   already inside `ColGe`! Splitting by cases on $\mu = \mu_0$ versus $\mu \neq \mu_0$ (`:426`),
   unpacking `ColGe T u μ w (D.nuIn u φ) s` produces $y_{\mathrm{col}} = a \cdot z$ on `lat D.R.m`
   with $a \in L$, $z \in \mathrm{locW}_w((\mathrm{lat}\,m).L)$, and
   $(a = 0 \lor \mathrm{ur}(D, w, s) \le v_w(a))$. Applying `PairInt` (`:429, 434`) to $z$ and $F$
   produces $y_0 \in L$ representing the period pairing of $z$ with $F$ and satisfying
   $(y_0 = 0 \lor -\mathrm{ur}(D, w, v_{\mathrm{DG}}) \le v_w(y_0))$. By $L$-linearity of the period
   pairing (`perCol_base_eq_PtilCol` / `perCol_tie`, `:431, 436`), the period value of $\varphi$ is
   represented by the field product $y := a y_0 \in L$, and part (2) (`val_step`) immediately gives
   $y = 0 \lor \mathrm{ur}(D, w, s - v_{\mathrm{DG}}) \le v_w(y)$. $\square$

### 8.4.2 Deducing period bounds from `Conclusion1` (`off_level_bound` and `off_level_bound_family`)

Now look closely at lines 504–630 of `src/Formalism/SharpRestriction/GrowthBounds/WeilJacquetShalikaLaw.lean` (`R3`). **`src/Formalism/SharpRestriction/GrowthBounds/WeilJacquetShalikaLaw.lean`
does not prove `Conclusion1` itself!** Instead, both `off_level_bound` (`:504`) and
`off_level_bound_family` (`:614`) take `(h : Conclusion1 ... 1)` (at sparsity weight $\mathrm{sp} = 1$)
**as an explicit input hypothesis**, verify the antecedent `InNP` on $\varphi \in \mathrm{NuLat}(u)$
across empty and non-empty orbit sets `VV`, cancel the $+1 \cdot v_{\mathrm{DG}}$ in `totS` against
the $-v_{\mathrm{DG}}$ from `period_ge`, and replace `gainS` by `gainD` to obtain the period valuation
bound at order `L.sg u w` [Lean, read]!

**Theorem 8.2 (From input `Conclusion1` to period valuation bounds at `sg`: `off_level_bound`, `gainD_le_gainS`, and `off_level_bound_family`).**

1. **Single-datum period valuation bound (`off_level_bound`, `src/Formalism/SharpRestriction/GrowthBounds/WeilJacquetShalikaLaw.lean:504`).**
   *Assume `PairInt D Dx T`, `ErrDefs`, `Ties9 D L X Y c`, `NuServedDef`, local integrality
   `LocLe (D.plEq w) 0 (L.NuLat u) (MramL D u)` away from $T_u$, orbit indexing `hGI` when
   `VV ≠ ∅`, stepwise dominance `L.gainD j w ≤ gainS X K (resChar w) j`, and the input hypothesis
   `(h : Conclusion1 D L X Y K c Dx T lev Xe ce 1)`. Then for every $u$, every place $w$ with
   $\mathrm{resChar}(w) \notin \{T_u, g_0, g_1\}$, every $\varphi \in L.\mathrm{NuLat}(u)$, and every
   admissible test form $F$ at $\mu_w = D.\mathrm{what}_2.\mathrm{muAt}(w)$, there exists $y \in L$
   representing `perCol u μ_w (D.jN u φ) F` such that*
   $$y = 0 \ \lor\ \mathrm{ur}\bigl(D, w, L.\mathrm{sg}(u, w)\bigr) \le v_w(y).$$
   [Lean, read]
2. **Gain comparison and family lift (`gainD_le_gainS`, `isCs_drop`, and `off_level_bound_family`, `src/Formalism/SharpRestriction/GrowthBounds/WeilJacquetShalikaLaw.lean:552, 606, 614`).**
   *Whenever `(hF : ∀ w, ParametersFill X K w)` holds and `IsCs` primes lie in `L.drop` (`isCs_drop`,
   `:606`), the chain gain satisfies $L.\mathrm{gainD}(j, w) \le \mathrm{gainS}(X, K, \mathrm{resChar}(w), j)$
   (`gainD_le_gainS`, `:552–575`). Consequently, along a family `Fm : FamP eps`, `PairInt` and the
   explicit hypothesis `(h : Conclusion1 (Fm.D x i) ... 1)` imply the period valuation bound
   $\mathrm{ur}(w, \mathrm{sg}(u, w)) \le v_w(y)$ across every family member (`off_level_bound_family`,
   `:614–630`).* [Lean, read]

*Proof.*

1. Fix $u$, $w$ ($\mathrm{resChar}(w) \notin \{T_u, g_0, g_1\}$), and $\varphi \in L.\mathrm{NuLat}(u)$
   (`:518`). First check `hIn : InNP X Y K c u w (D.nuIn u φ)` by splitting on whether the active
   orbit set `VV` at $\mathrm{resChar}(w)$ is empty (`:520–524`):
   - **If `VV = ∅`:** `nuIn_mem_Sram_of_locLe` (`:463`) uses `LocLe (D.plEq w) 0 (L.NuLat u) (MramL D u)`
     to show `D.nuIn u φ ∈ LT.Sram D u w`, establishing the right disjunct of `InNP`!
   - **If `VV ≠ ∅`:** `hGI` supplies a good index `hg : GIdx ...`, and `NuServedDef` (`hS`) places
     `c.cmp u w hg (D.nuIn u φ)` inside `NP X Y K u w hg`, establishing the left disjunct of `InNP`!
   Now evaluate the input hypothesis `h : Conclusion1 ... 1` at $\mu_w = D.\mathrm{what}_2.\mathrm{muAt}(w)$
   (`used_muAt`, `:39`) and $x = D.\mathrm{nuIn}\,u\,\varphi$ (`:525`): this yields
   `ColGe T u μ_w w (D.nuIn u φ) (totS ... 1 u w)`. Feeding that `ColGe` bound into Lemma 8.1(3)
   (`period_ge`, `:526`) produces $y \in L$ representing `perCol` with valuation bounded below by
   $\mathrm{ur}\bigl(D, w, \mathrm{totS}(1, u, w) - v_{\mathrm{DG}}(D, u, w)\bigr)$. Look at the
   $\mathrm{sp} = 1$ term inside `totS` (`:531–536`):
   $$\mathrm{totS}(1, u, w) - v_{\mathrm{DG}}(D, u, w)
   = \sum_{j=1}^m \bigl(\mathrm{gainS}(p, j) + L.F(j, w) - L.E(u, j, w)\bigr)
   \ge \sum_{j=1}^m \bigl(L.\mathrm{gainD}(j, w) + L.F(j, w) - L.E(u, j, w)\bigr)
   = L.\mathrm{sg}(u, w)!$$
   Multiplying by $e_w \ge 0$ (`ur`) completes `off_level_bound`!
2. For `gainD_le_gainS` (`:552–575`), if $w \in L.\mathrm{drop}$, $w \notin L.\mathrm{supp}$, or
   $\mathrm{resChar}(w)$ is not inert/signal, `L.gainD j w = 0 ≤ gainS` by nonnegativity
   `served_gain_nonneg` (`:545`); on active inert places, `(hF w)` (`ParametersFill`) gives the exact
   equality `L.gain j w = gainP X K (aL L) (bL L) p j` (`:564`), exceptional primes have `L.gain j w = 0`
   (`:567`), and `IsCs` primes are excluded via `isCs_drop` (`:575, 606`). (Meanwhile, in `src/Formalism/SharpRestriction/GrowthBounds/DefsInst.lean:11`,
   `GAtP.SandwichE` records the upstream module-inclusion sandwich $p^e M_{\mathrm{na}} \le M \le M_{\mathrm{na}}$
   used when instantiating the divided-power package `DataG`.) Substituting `local_compatibility_family`
   (`:588`), `gIdx_of_served` (`:577`), and `gainD_le_gainS` into part (1) yields
   `off_level_bound_family` (`:614–630`). $\square$

### 8.4.3 Supplying `Conclusion1` and bridging `ServF` to `LinkDIVt`

Finally, three short bridge files supply `Conclusion1` (via `Serv` / `ServF`) and connect
`off_level_bound_family` to the global chain assembly of Chapter 7 (`TieGlobal.lean`) and Chapter 9
(`GlobalTheoremInputs.lean`):

**Proposition 8.3 (From local kernel rows and joint services to `ServF` and `LinkDIVt`).**

1. **Joint local lattice services (`NPc`, `JointAt`, and `SecondLevelHypothesisFamily`, `src/Formalism/LocalToGlobal/GroupLattices/JointServices.lean:13,72,95,125,163`).**
   *At each finite place $w$ away from $\{T_u, g_0, g_1\}$ (`OffTG`, `:76`), `NPc` (`:72–74`) defines
   the $\mathcal O_L$-submodule of `lat 0` spanned by `{x | InNP X Y K c u w x}`, and `JointAt` (`:95`)
   plus `SecondLevelHypothesisFamily` (`:163`) merge these `InNP`-spanned submodules with the branched
   column bounds `ColBr` (`:13`) across all places of $\mathcal O_L$.* [Lean, read]
2. **Discharging `ServF` (including `Conclusion1`) and `LinkDIVt` (`closed_servF_of_servT_of_dGamSize`, `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/GServT.lean:31`, and `closed_linkDIVt_of_closed_bridge_kernel`, `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/DIVRecBridgeSel.lean:197`).**
   *Given `DivisionKernelData` (`src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/DIVRecBridgeSel.lean:32`) and uniform constant bounds
   `DivisionKernelConstantBounds` (`:166`) produced from the theta-lift rows `pkg_of_rowsK_alt` (`:113`),
   `closed_servF_of_servT_of_dGamSize` discharges `ServF` (whose `Serv` payload carries `Conclusion1 ... 1`),
   and `linkDIVt_of_bridge_kernel` (`:193`) / `closed_linkDIVt_of_closed_bridge_kernel` (`:197`) feeds
   that `Conclusion1` witness into `off_level_bound_family` alongside `SecondLevelHypothesisFamily` to
   inhabit the global divisibility link `LinkDIVt` (`src/Formalism/SharpRestriction/GlobalTheoremInputs.lean:94`).* [Lean, read]

### 8.4.4 Finite jets of the local formal-group kernel

**Motivation [Expository].** A theta kernel is represented by a power series, while a
polynomial test reads finitely many of its coefficients. Two different estimates are needed.
The total degree tells us how many powers of a series can enter a test. A valuation estimate
then tells us which denominators those powers can bring into the answer.

**Example [Expository].** Take $p=5$, choose $\pi^{24}=5$, and put $c=\pi^6$.
In the two-position case of `hhS`, one can take $u_0=1$, $u_1=0$ and one pair of indices
$(a,b)$. The two `sSer` factors start with $x,y$ respectively and their next terms have
degree $25$. Thus the resulting $h=\mathrm{hhS}(u)$ agrees with $x^5y$ through degree $12$.
With integral multiplier $1$, the kernel factor $\exp(-ch/5)$ through degree $12$ is
$1-\frac{\pi^6}{5}x^5y+\frac{\pi^{12}}{2\cdot 5^2}x^{10}y^2$.
The $x^5y$ coefficient has normalized valuation $-3/4$, even though the first
nonconstant term has degree $6$. The monomial test $P=X_0^5 X_1$ in `applyD`
reads this coefficient with multiplier $5!\,1!$, giving $-24\pi^6$ of valuation $1/4$.
This example uses the exponential factor alone. [Lean] for the underlying definitions.
`src/Formalism/SharpRestriction/GrowthBounds/FormalGroupSystem.lean:197,200,205,256`.

**Definition [Lean, read].** For a multi-index $n$, write $[Z^n]F$ for its coefficient
and $|n|$ for its total degree. For a subring $R'$ of a field $K'$, a series is
coefficientwise integral if each coefficient belongs to $R'$ (`IntR`).
The predicate `InClass` for $F,h$ requires
one sequence of integral series $g_i$ such that for every $n$,
$[Z^n]F=\sum_{i=0}^{|n|}p^{-i}[Z^n](h^i g_i)$.
In `SConcl`, $F$ is the kernel after scalar extension and the linear substitution
`ThZ`, which uses the Frobenius basis and scales the coordinates by $\pi$.
`SConcl B K1 R1 Th` quantifies over every extension. Let $K'$ be any field over
$K_0$ and $K_1$ forming a scalar tower, let $R'\subseteq K'$ be any subring, and let
$\pi\in K'$ be any element with $\pi^{p^2-1}=p$. Assume $\mathrm{Rp}(K',\pi)\subseteq R'$
and that $R_1$ maps into $R'$. Then there must be $u$ with entries in $R'$ such that
`InClass` holds, relative to $R'$, for every zero-constant-term $h=\mathrm{hhS}(u)+pG$
with $G$ integral in $R'$. So $u$ may depend on $(K',R',\pi)$ but not on $h$. This is
the single-kernel property quantified in `FormalGroupSystem.Conclusion1`.
`src/Formalism/SharpRestriction/GrowthBounds/FormalGroupSystem.lean:123,181,190,194,210,216,633`.

**Lemma (Integral coefficients after extracting explicit denominators) [Lean, read].**
Let $p$ be prime and let $K'$ extend the fraction field of the Witt vectors of $\overline{\mathbb F}_p$,
let $\pi^{p^2-1}=p$, and let $R'$ contain the image of the Witt vectors and $\pi$.
Set $c=\pi^{p+1}$. Suppose $H,h$ have zero constant term,
$h=H+pG$, and $G,V$ are coefficientwise integral in $R'$.
Then $\exp(-cH/p)V$ has the `InClass` expansion relative to $h$.
The exponential is formal and the lemma has no analytic convergence hypothesis.
`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NatCastInvMemRp.lean:52`,
`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/InClassOfExp.lean:143`,
`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/KernelExpansionOfRestrictions.lean:94,116`.

**Proof [Lean, read].**

1. Write $i!=p^v m$ with $v=v_p(i!)$ and $p\nmid m$. Legendre's factorial formula gives
   $(p-1)v\le i$. The image of $m$ is a unit in the Witt ring because its residue
   is nonzero. Since $c^{p-1}=p$, we have $c^i/i!=c^{i-(p-1)v}/m$ in
   the subring generated by the Witt vectors and $\pi$. The same holds with $-c$.
   `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NatCastInvMemRp.lean:28,40,52`.
2. The relation $h=H+pG$ forces $G(0)=0$. Through degree $N$, the formal exponential
   of any zero-constant-term argument is the sum of its powers through $N$ with
   factorial denominators. In multiplying two such sums only pairs of powers
   with indices $k+l\le N$ can contribute. The binomial formula identifies the
   resulting triangular sum with the exponential of the sum of the arguments.
   Applying this at every $N$ yields
   $\exp(-cH/p)=\exp(-ch/p)\exp(cG)$.
   `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/InClassOfExp.lean:59,67`,
   `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/KernelExpansionOfRestrictions.lean:94`.
3. By step 1, each finite coefficient sum for $\exp(cG)$ belongs to $R'$.
   Set $V'=\exp(cG)V$ and $g_i=((-c)^i/i!)V'$. Products remain integral by
   the finite coefficient convolution. In degree $|n|$, replace the first exponential
   by its powers through $|n|$. Multiplication by $V'$ preserves the discarded
   terms' vanishing through that degree. Pull out $p^{-i}$ and obtain the
   required coefficient identity with the same $g_i$ for every $n$.
   `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/InClassOfExp.lean:16,104,129,143`.

**Conditional passage to the kernel [Lean, read].** For $p\ge5$, with even Frobenius
index count $n'\ge2$, `SConcl_of` starts from `ExtensionLocalCondition`, which writes the
kernel as an exponential of a phase times a residual factor $U$. It takes three
arguments: the Dwork lemma `DworkLemma p` and the restriction statements `RestSExp p`
and `RestSInt p`. `RestSExp` puts the exponential after `ThZ` in the form
$\exp(-cH/p)V$ with $H=\mathrm{hhS}(u)$ and $V$ integral. `RestSInt` makes the
transformed $U$ integral. Multiplicativity of the substitution lets us absorb that
factor into $V$, and the lemma supplies `SConcl`.
`kernel_expansion_of_restrictions` applies this at each place and step. It takes the
Dwork lemma (`adm1`) and the local conditions (`adm2`) from `admitted`. The two
restriction statements are not hypotheses. They are theorems of the archive:
`restSExp_of` derives `RestSExp` from the statements `RestBeta` and `RestGc`, which the
archive proves as `restBeta` and `restGc`, and `restSInt` proves `RestSInt`.
`theta_kernel_expansion` passes these proofs through `baseChange_preserves_unitary_of`
to `kernel_expansion_of_restrictions` [Lean]. [Open] for our reading of the proof of
`restGc` and of the geometric construction behind `admitted`; `restSInt` and its
place-wise form `restSIntA` are read in Section 8.4.14, and `restBeta` with its `BetaIsG_of` assembly in Sections 8.4.16–8.4.17.
`src/Formalism/SharpRestriction/GrowthBounds/FormalGroupSystem.lean:162,546,548,771`,
`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/KernelExpansionOfRestrictions.lean:12,22,70,116,136`,
`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/DworkExponentialRestrictions.lean:95,137`,
`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/InParamMap.lean:124`,
`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/CommonEigenvectorThird.lean:21,32`.

**Where this estimate stops.** If $h$ vanishes below degree $d\ge1$, then only
$i\le\lfloor |n|/d\rfloor$ can enter the coefficient sum. This follows by adding total
degrees in the coefficient convolution. For a valuation ring with $v_p(p)=1$, that
alone allows a loss up to $\lfloor |n|/d\rfloor$ from the explicit $p^{-i}$.
The zero-constant-term hypothesis matters. Since `expK` truncates its $k$-sum at
$k\le|n|$, the arguments $1$ and $x$ do not show this: $\mathrm{expK}(1+x)$ and
$\mathrm{expK}(1)\mathrm{expK}(x)$ are the same series $\sum_d x^d/d!$. The arguments
$1$ and $x^2$ do. The $x^2$ coefficient of $\mathrm{expK}(1+x^2)$ is $1+2/2!=2$, from
$k=1,2$. But $\mathrm{expK}(1)=1$, and the $x^2$ coefficient of $\mathrm{expK}(x^2)$ is
$1$. So `expK_add` fails without the hypothesis; we checked this in exact rational
arithmetic. A denominator bound for one jet leaves the passage from `applyD` to the
full lattice inequalities to be justified. Section 8.4.5 follows that passage. [Expository]
`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/InClassOfExp.lean:52,67`,
`src/Formalism/SharpRestriction/GrowthBounds/FormalGroupSystem.lean:256,613`.

**Dependency diagram.** Dotted arrows mark where the textbook reading stops.
`Conclusion₂` packs eleven estimates. The packet has three read sites in the pinned
archive: `SumOverPrimesHypotheses.lean:202` through `JointsTw.lean:269–270`, `:219`
through `WeilJacquetShalikaLaw.lean:374`, and `PlaneCountTheoremWithConstants.lean:1649–1650`.
They project only `VolumeRatio₂` and `LowTermBound`. Both fields are produced from
`inClass_of_exp` through `ea_restSU_of` (Section 8.4.5). The single-kernel result
`FormalGroupSystem.Conclusion1` is packed as the field `R.S1` but is never read.
The twisted part of the true-column row theorem has $\mathrm{resChar}(w)=T_u$. The
column bound in `WeilJacquetShalikaLaw.Conclusion1` has $\mathrm{resChar}(w)\ne T_u$.
The true-column theorem also returns an own-chain `Conclusion5Sharp`.
[Lean, read] for the packing and the three projections, [Lean] for the downstream
theorems, and [Open] for the proofs listed in the remarks of Section 8.4.5 and for both
routes' remaining geometric inputs.
`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/PrvAndKernelCommutationUpToUnitsOfRests.lean:80,94,97,107`,
`src/Formalism/SharpRestriction/GrowthBounds/JointsTw.lean:243,264,269`,
`src/Formalism/SharpRestriction/GrowthBounds/WeilJacquetShalikaLaw.lean:371,374`,
`src/Formalism/SharpRestriction/GrowthBounds/PlaneCountTheoremWithConstants.lean:1641,1649`,
`src/Formalism/SharpRestriction/SmoothDesignExistence/SumOverPrimesHypotheses.lean:187,202,219`,
`src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TrueColumnsRowSharpBounds.lean:17,36`,
`src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TrueColumnsRowSharpBoundsStatement.lean:8`,
`src/Formalism/SharpRestriction/GrowthBounds/WeilJacquetShalikaLaw.lean:97`.

```text
piFact + finite exponential truncation
  -> inClass_of_exp
       -> SConcl_of -> FormalGroupSystem.Conclusion1 (one kernel)
            -> packed as R.S1 in Conclusion₂; never read
       -> ea_restSU_of (one place, exponential factor)
            -> ea_lowN + Gauss bounds ⋯>
                 -> first_theorem_place_bound -> VolumeRatio₂ ............ read
                 -> second_lemma_place_bound, hecke_place_bound
                      -> EntCondition -> LowTermBound ...................... read
                           (with FormB from adm7 ⋯>, Conclusion4 ⋯>)
  read sites -> unit and length bounds -> ServF (off-level column bound)

realized point-kernel laws ⋯> true-column sharp bound
  -> own-chain sharp bound and twisted column bound at the level prime
```

### 8.4.5 From the single-kernel expansion to the low-term lattice bound `LowTermBound`

**Motivation [Expository].** Section 8.4.4 ends with a coefficient formula for one
exponential factor. The places that read the formal-group packet need lattice
statements instead. At a place $w$ of the coefficient field, the chain of Chapter 7
gives $O$-lattices $\mathrm{Int}_0,\dots,\mathrm{Int}_m$ joined by kernel maps $K_j$.
The bridge in `JointsTw.lean` must know which power of a uniformizer $\varpi$ divides
the $m$-step image of a product of the operators $y_v$. Two passages are needed.
First, a coefficient bound for one exponential factor must become a bound on the
finitely many numbers that a column test reads. This bound must hold for every
integral residual factor, and the archive calls it `LowAt`. Second, these numbers must
be multiplied over places and composed over the $m$ steps. That composition is
`LowTermBound`. The low term is the gain allowed at every place. A served place may
instead receive the larger gain $G_n-\mathrm{PR}_n$.

**Definitions [Lean, read].** Fix a prime $p$, a system $X$ with pending data $Y$
(`Sys`, `Pend`), a place $v$ of $X$ and a step $j<m$.

1. *Rescaling and column tests.* `atPi ϖ f` multiplies the coefficient of $Z^n$ by
   $\varpi^{|n|}$. For a polynomial $P$ with polynomial coefficients, `applyD P f` sums
   $\bigl(\prod_x n_x!\bigr)[Z^n]f$ times the $n$-th coefficient of $P$ over the support
   of $P$. The factorials are the Hasse–Schmidt normalisation of Chapter 6. The column
   tests $\mathrm{PIv}(j,I,v)$ are products of column determinants, and the tests
   $\mathrm{PIvS}$ carry extra factors $p^{\mathrm{colExp}}$.
   `src/Formalism/SharpRestriction/GrowthBounds/FormalGroupSystem.lean:253,256,405,417,421`,
   `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/AuxUOfFirstTheoremPlaceBound.lean:14`.
2. *Integer encoding of a real bound.* Let $O_c$ be the valuation subring of the
   coefficient field $K_c$. `geC x g` means that $x^bp^{-a}\in O_c$ for all $a\in\mathbb Z$
   and all $b\in\mathbb N$ with $b>0$ and $a\le gb$. In a rank-one valuation ring with
   $v(p)=1$, this says $v(x)\ge g$. Real levels are thus tested by integer pairs.
   `src/Formalism/SharpRestriction/GrowthBounds/FormalGroupSystem.lean:522`.
3. *Low bound of one exponential factor.* Let $\mathrm{PhAt}_{j,v}$ be the phase of place
   $v$ at step $j$. `LowAt j v g` says that `geC` holds at level $g$ for every coefficient
   of $\mathrm{applyD}(\mathrm{PIv}(j,I,v))$ applied to
   $\mathrm{ThZA}\bigl(\exp(-\mathrm{PhAt}_{j,v})\,U\bigr)$. This must hold for every column
   choice $I$ and every $U$ with integral $\mathrm{inParamK}(U)$. `VolumeRatio₂` is
   `LowAt j v (g0v v (j+1))` for all $v$ and $j<m$, where $\mathrm{g0v}$ is the odd-power
   gain $\mathrm{gA}$ of Definition 8.3(2). The packet hypothesis `adm11` is the same
   statement at level $0$.
   `src/Formalism/SharpRestriction/GrowthBounds/FormalGroupSystem.lean:325,506,529,627,658`.
4. *Lattice valuation.* The system carries a uniformizer $\varpi$ of $O$ with $p$
   associated to $\varpi^{e_O}$. It also carries integers $d_G(j)$ that bound the $p$-adic
   valuation of the stabiliser orders at step $j$. Put
   $\mathrm{vsc}(g)=\varpi^{\lceil ge_O\rceil}$, and let `vGe j F g` mean
   $F\in\mathrm{vsc}(g)\,\mathrm{Int}_j$. `Iprod S VV` is the $O$-span of the vectors
   $\prod_{v\in BB}y_v^{m}F_0$ with $BB\subseteq VV$ and
   $F_0\in\varpi^{\sum_{v\in VV\setminus BB}\lceil S_ve_O\rceil}\mathrm{Int}_0$.
   `src/Formalism/SharpRestriction/GrowthBounds/FormalGroupSystem.lean:270,272,274,309,311,361`.
5. *The low-term lattice bound.* `LowTermBound D X Y` quantifies over all functions
   $G_n,G_{0n},\mathrm{PR}_n$, all slacks $S$ and all finite sets $VV$ of places. It has
   four hypotheses. First, $G_n(v,j)\le\mathrm{gv}(v,j)$ on $VV$, where $\mathrm{gv}$ is the
   served gain $\mathrm{gB}$. Second, `LowAt j v (G0n v (j+1))` holds for all $v$ and
   $j<m$. Third, $\Pr(v,j)\le\mathrm{PR}_n(v,j)$ on $VV$; here $\Pr$ is the real number
   `X.Conclusion₂ v j`, not the packet of the same name. Fourth,
   $\sum_{j=1}^m\max(G_n-\mathrm{PR}_n-G_{0n},0)\le S_v$ on $VV$. The conclusion is
   `vGe m (chainK m F) T` for every $F$ in `Iprod S VV`, where
   $T=\sum_{j=1}^{m}\bigl(\sum_{v\in VV}\max(G_n(v,j)-\mathrm{PR}_n(v,j),G_{0n}(v,j))+\sum_{v\notin VV}G_{0n}(v,j)\bigr)-\sum_{j=0}^{m-1}d_G(j)$.
   `src/Formalism/SharpRestriction/GrowthBounds/FormalGroupSystem.lean:323,327,708`.
6. *Whole-kernel bounds.* `EntB j i0 g` is `geC` at level $g$ for every coefficient of
   $\mathrm{applyD}(\mathrm{PI}(j,I,i_0))$ applied to the whole kernel
   $\mathrm{ThZA}(\mathrm{ThA})$. `PlaceB j v i g` holds in three cases: $i=0$ and
   `LowAt j v g`; $i=0$ and $g\le\mathrm{gv}-\mathrm{alEven}$; or $1\le i\le r$ and
   $g\le\mathrm{gv}$. `EntCondition` says that, for rational $g_P$, `PlaceB` at every
   place implies `EntB` at level $\sum_vg_P(v)$. `FormB` makes `EntB` a one-step
   lattice bound. Let $i_0\le r$ vanish off a duplicate-free list of places. If
   `EntB j i0 g` holds and $G\in\mathrm{Int}_j$, then the operators $T_{v,i_0(v)}$
   applied to $K_jG$ give a vector of valuation at least $g-d_G(j)$.
   `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/PlaceB.lean:14,22,27`,
   `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/RamifiedLatticeOfChainEstimates.lean:15`.

**Example [Expository].** We continue the $p=5$ jet of Section 8.4.4, where $h=x^5y$
agrees with $\mathrm{hhS}(1,0)=x^5y-x^5y^{25}-5x^{29}y+\cdots$ through degree $12$.

- *Which series is tested.* `LowAt` tests the unscaled factor $F=\exp(-h/5)$. Through
  degree $12$ it equals $1-\frac15x^5y+\frac1{50}x^{10}y^2$. The class expansion is a
  statement about $\mathrm{atPi}(\pi,F)$ with $\pi^{24}=5$. That series multiplies the
  degree-$6$ coefficient by $\pi^6$ and the degree-$12$ coefficient by $\pi^{12}$. It is
  the series $\exp(-\pi^6h/5)$ of Section 8.4.4. So $c=\pi^{p+1}$ comes from rescaling the
  leading monomial $x^py$, which has degree $p+1$.
- *Valuations.* The two coefficients of $F$ have $v_5=-1$ and $-2$. After rescaling
  they have $-3/4$ and $-3/2$. In the class identity only $i=|n|/6$ contributes, because
  $h$ vanishes below degree $6$.
- *Column tests.* The tests $X_0^5X_1$ and $X_0^{10}X_1^2$ have multipliers
  $5!\,1!=120$ and $10!\,2!=7257600$, of valuations $1$ and $2$. On $F$ they read $-24$
  and $145152$, both of valuation $0$. On the rescaled series they read $-24\pi^6$ and
  $145152\pi^{12}$, of valuations $1/4$ and $1/2$. The difference is $|n|/(p^2-1)$.
- *Integer encoding.* `geC` at level $1/4$ holds for $x=-24\pi^6$, because $b/4-a\ge0$
  whenever $a\le b/4$. At level $25/96$ it fails at $(a,b)=(7,27)$, because $27/4-7<0$.
- *Lattice exponent.* With $e_O=24$ we get $\mathrm{vsc}(1/4)=\varpi^6$. Take two steps
  at one place with $G_{0n}=1/4$ at each step and $VV=\emptyset$. For $d_G=(0,0)$ the
  bound is $T=1/2$, that is, $\varpi^{12}$. For $d_G=(0,1)$ it is $T=-1/2$, that is,
  $\varpi^{-12}$, so the stabiliser term turns the gain into an allowed denominator.
  For $e_O=1$ the level $T=1/2$ gives $\varpi^1$, since only the total is rounded.

We checked these numbers in exact rational arithmetic. In this toy the unscaled tests
have valuation $0$, which is the level-$0$ statement `adm11` for these two tests.
The positive levels $\mathrm{g0v}$ come from the column determinants $\mathrm{PIv}$.
They are estimated by the Gauss bounds used in Theorem 8.6.

**Lemma 8.4 (one place: from the Dwork form to the class expansion, `ea_restSU_of`)
[Lean, read].** *Assume `ea_RestSExpV X`, the Dwork lemma and `BeProp` for $Y.\mathrm{be}$.
Fix $v$, $j$ and a series $U$ with integral $\mathrm{inParamK}(U)$. Let $K'$ be a field
over $K_c$, let $R'\subseteq K'$ be a subring, and let $\pi\in K'$ satisfy
$\pi^{p^2-1}=p$. Assume $\mathrm{Rp}(K',\pi)\subseteq R'$ and that $O_c$ maps into $R'$.
Then there is $u$ with entries in $R'$ such that
$\mathrm{atPi}\bigl(\pi,\mathrm{ThZA}(\exp(-\mathrm{PhAt}_{j,v})U)\bigr)$ has the class
expansion relative to $\mathrm{hhA}(u)$. In the production proof, `ea_restSU` supplies
the first hypothesis through `ea_restSExpV_of`.*
`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaRestSExpV.lean:15,28`,
`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EntryAOneParity.lean:101,106`,
`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/FirstTheoremPlaceBound.lean:17`,
`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/AllPlacesOfRestrictions.lean:23,33`.

*Proof.*

1. The hypothesis at $K_1=K_c$ gives $u$ with entries in $\mathrm{Rp}$ and an integral
   $V$ with $\mathrm{atPi}(\mathrm{ThZA}(\exp(-\mathrm{PhAt}_{j,v})))=
   \mathrm{expK}\bigl(-(\pi^{p+1}/p)\,\mathrm{hhA}(u)\bigr)V$. This works because
   `PhAt` is by definition the sum of the `sub2` terms in the hypothesis
   (`EaRestSExpV.lean:30–33`; `FormalGroupSystem.lean:506–508`).
2. Substitution and rescaling are multiplicative, so the series is
   $\mathrm{expK}(\cdots)\,V\,W$ with $W=\mathrm{atPi}(\mathrm{ThZA}(U))$ (`EaRestSExpV.lean:35`;
   `AllPlacesOfRestrictions.lean:33`; `KernelExpansionOfRestrictions.lean:82`).
3. `restSIntA` makes $W$ integral in $R'$, and `IntR_mul` makes $VW$ integral. Moreover
   $p\ne0$ in $K'$ (`EaRestSExpV.lean:36–41`; `AtPiEqRescale.lean:64`).
4. Apply `inClass_of_exp` with $c=\pi^{p+1}$, $pp=p$ and $h=\mathrm{hhA}(u)$. `piFact`
   gives $c^k/k!\in R'$, and `hhA_const` gives $h(0)=0$ (`EaRestSExpV.lean:42`;
   `AllPlacesOfRestrictions.lean:23`). $\square$

**Lemma 8.5 (from the class expansion to `LowAt`, `ea_lowN`) [Lean, read].** *Assume
`admitted`, `ea_RestSU X Y` and `ea_RestNorm Y`. The last condition provides an
ultrametric field $K'$ over $K_c$ with $\pi^{p^2-1}=p$ and $\lVert p\rVert=p^{-1}$,
whose unit ball pulls back to $O_c$. Let $P_I$ be test polynomials and let
$g\in\mathbb R$. Suppose the following bound (hK) holds for every such field, every
$u$ in its unit ball and every $F$ such that $\mathrm{atPi}(\pi,F)$ has the class
expansion relative to $\mathrm{hhA}(u)$: $\lVert[n]\,\mathrm{applyD}(P_I)F\rVert\le p^{-g}$
for all $I$ and $n$. Then every coefficient of $\mathrm{applyD}(P_I)$ applied to
$\mathrm{ThZA}(\exp(-\mathrm{PhAt}_{j,v})U)$ satisfies `geC` at level $g$, for every
integral $U$.*
`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaGeCOfNorm.lean:37,51,91`.

*Proof.*

1. Take the normed extension. Its unit ball contains $\mathrm{Rp}(K',\pi)$, because the
   Witt vectors map into $O_c$ and $\lVert\pi\rVert^{p^2-1}=p^{-1}\le1$ (`:71–89`). Apply
   Lemma 8.4 with $R'$ the ball. The Dwork lemma and `BeProp` come from `admitted`
   (`:103–105`).
2. (hK) quantifies over all $F$ in the class, so it applies to our kernel factor
   (`:106`). The kernel enters only through Lemma 8.4.
3. `applyD` commutes with field maps, since factorials and integer coefficients map to
   themselves (`ea_applyD_map`, `EntryAOneParity.lean:88–99`; `EaGeCOfNorm.lean:107`).
4. If $a\le gb$, then $\lVert x^bp^{-a}\rVert\le p^{-gb}p^{a}\le1$, so $x^bp^{-a}$ lies
   in the ball and hence in $O_c$. Here $p^{-a}$ is an integer power, $p^{-gb}$ is a real
   power, and the comparison is made in $\mathbb R$ (`ea_geC_of_norm`,
   `EaGeCOfNorm.lean:53–69,108`). $\square$

**Theorem 8.6 (the three place bounds) [Lean, read].** *Assume `admitted`. For every
place $v$ and step $j<m$:*

1. *`first_theorem_place_bound` gives `LowAt j v (g0v v (j+1))`, which is
   `VolumeRatio₂` by `auxU_of_firstTheoremPlaceBound`;*
2. *`second_lemma_place_bound` gives `LowAt j v (gv v (j+1) - alEven v)`;*
3. *`hecke_place_bound` gives, for $1\le i\le r$, the same statement at level
   $\mathrm{gv}(v,j+1)$ for the tests $\mathrm{PIvS}$ with index $i$ (`LowAtI`).*

*The three calls use the Gauss kernels and the class, jet, numerical and norm supplies. See [§8.4.5.1](#8451-from-the-gauss-point-to-the-unscaled-kernel-jet) (with its finite entry supplier in [§8.4.5.2](#8452-from-a-finite-jet-expansion-to-entrystar)) and [§8.4.9](#849-the-second-gauss-bound-and-the-even-position-loss) for the first two kernels and [§§8.4.10–13](#8410-the-positive-hecke-index-and-the-weighted-gauss-bound) for the positive-index kernel, scaling, counting, jet and norm proofs. The same-$Y$, same-$v$ wiring table is in [§8.4.13](#wiring-the-same-pending-datum-and-place). The class input `ea_BrClass` and the deeper hypotheses remain as stated in those readings. Sections 8.4.14 and 8.4.16–17 give separate local readings of some exponential-class suppliers.*
`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/FirstTheoremPlaceBound.lean:17,20,24,28`,
`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/AuxUOfFirstTheoremPlaceBound.lean:32,50,53,56,64`,
`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaGeCOfNorm.lean:156,163,169,177,198,211,224`,
`src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/EGaussK.lean:213,216,219`.

*Proof.* Each part applies Lemma 8.5 to one family of tests
(`EaGeCOfNorm.lean:200–201,213–214,226–227`). The bound (hK) is proved in three moves.

1. *Jet.* `ea_BrJet` says that a coefficient of $\mathrm{applyD}(\mathrm{PIv})F$ is $0$ or
   equals a coefficient of the frame jet of the restriction of $F$ to the variables of
   place $v$. The first case is trivial (`:204–206`).
2. *Numbers.* `ea_BrNum` identifies $\mathrm{g0v}(v,j+1)$, $\mathrm{gv}(v,j+1)$ and
   $\mathrm{alEven}(v)$ with the excess gain, the gain and the even-position sum on the
   frame side (`:177–192`). The proof rewrites the target level by these identities
   (`:207,220`).
3. *Gauss bound.* `ea_BrClass` moves the class expansion of $\mathrm{atPi}(\pi,F)$ to the
   frame side, relative to $\mathrm{hhS}$ (`:169–175`). `kernel_a_one_generic` then gives
   part 1, and `kernel_a_two_generic` gives part 2 (`:208,221`). For part 3, `ea_BrScale`
   first factors out the power of $p$ carried by $\mathrm{PIvS}$, and
   `kernel_b_generic` with $1\le i$ finishes (`:230–239`). $\square$

**Corollary (`EntCondition`, `restEnt_of`) [Lean, read].** *Assume `admitted`. If
`PlaceB j v (i0 v) (gP v)` holds at every place, with $g_P$ rational, then `EntB j i0`
holds at level $\sum_vg_P(v)$.*
`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/RestEntOf.lean:20,62`,
`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/AuxUOfFirstTheoremPlaceBound.lean:58,66`,
`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/KernelProductForm.lean:111,118`.

*Proof.*

1. `kernel_product_form` writes the whole kernel as
   $\mathrm{ThA}=\bigl(\prod_v\exp(-\mathrm{PhAt}_{j,v})\bigr)U_1$ with $U_1$ integral. It
   uses `adm2b` and `expK_add`. `expK_add` needs the zero constant terms of the phases,
   given by `en_PhAt_const`. The counterexample of Section 8.4.4 shows that this
   hypothesis cannot be dropped (`RestEntOf.lean:15–58`).
2. `restPlaces_of` adds the per-place bounds over this product
   (`KernelProductForm.lean:118–124`). Its summation lemma `en_places_add` is [Lean].
3. `restEnt_of_rest` checks each place (`AuxUOfFirstTheoremPlaceBound.lean:66–73`). If
   $i_0(v)=0$ and `LowAt` holds, it uses `lowAtI_zero`. If $i_0(v)=0$ and
   $g_P(v)\le\mathrm{gv}-\mathrm{alEven}$, it uses Theorem 8.6(2) with monotonicity. If
   $1\le i_0(v)\le r$, it uses Theorem 8.6(3) with monotonicity. $\square$

**Theorem 8.7 (`LowTermBound`) [Lean, read].** *Every `admitted` system satisfies
`LowTermBound`. The proof has three inputs. `FormB` comes from `formB`, whose proof
takes `adm7`, `ArchimedeanSignatureMatching` and `adm3b` out of `admitted`.
`EntCondition` comes from the Corollary. The Hecke relations of `Conclusion4` come from
`theorem_of_alternate_form` [Lean].*
`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/PrvAndKernelCommutationUpToUnitsOfRests.lean:89`,
`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/LiftBoundOfIntegrality.lean:103`,
`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/YEPEComm.lean:131`,
`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/AofUpdate.lean:172`,
`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/KernelSumOfClassData.lean:206,211,255`,
`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/SmulUpdate.lean:99`.

*Proof.* The production proof `p5D` splits on $e_O$
(`PrvAndKernelCommutationUpToUnitsOfRests.lean:89–93`).

1. *Case $e_O=0$.* A place forces $e_O>0$ (`eO_pos`,
   `TheoremOfAlternateForm.lean:618`), so there are no places. Then
   $\mathrm{vsc}(g)=1$ for every $g$, and each `vGe` statement is plain integrality.
   `Iprod` reduces to $\mathrm{Int}_0$, and induction on the step with `Conclusion0`
   keeps the chain image integral (`PrvAndKernelCommutationUpToUnitsOfRests.lean:45–68`).
2. *Generators.* For $e_O>0$, `lift_bound_of_integrality` proceeds by induction on the
   span `Iprod S VV`. A generator is $\prod_{v\in BB}y_v^mF_0$, taken along a
   duplicate-free list $L$ of the places of $BB$. Here $F_0=\varpi^{\sigma}F_1$ with
   $\sigma=\sum_{v\in VV\setminus BB}\lceil S_ve_O\rceil$ and $F_1\in\mathrm{Int}_0$
   (`LiftBoundOfIntegrality.lean:112–114`). The Boolean $Q_j(v)$ records whether
   $G_{0n}(v,j+1)\le G_n(v,j+1)-\mathrm{PR}_n(v,j+1)$ (`:115`).
3. *Chain induction.* `main_ind` shows, for $m'\le m$, that
   $\mathrm{chainK}_{m'}\bigl((\prod_{v\in L}y_v)^{m'}F_1\bigr)$ has valuation at least
   $\sum_{j<m'}b_j$. Here $B_j=\{v\in L:Q_j(v)\}$, the value $\gamma_j(v)$ is
   $G_n(v,j+1)$ on $B_j$ and $G_{0n}(v,j+1)$ elsewhere, and
   $b_j=\sum_v\gamma_j(v)-d_G(j)-\mathrm{PrS}(j+1,B_j)$ (`YEPEComm.lean:127–143`).
   - At step $m'$ the list splits into $B=B_{m'}$ and its complement $C$. The $y_v$
     commute, and the $C$-part stays integral by `adm8` (`:153–164`).
   - On $B$, the relation of `Conclusion4` trades $y_v$ for the operator $Z_v$ at the
     cost $p^{\mathrm{PrZ}}$. This is `ZL_chain` (`:110–123,166–170`).
   - The previous step gives $\mathrm{vsc}(\sum_{j<m'}b_j)\,G'$ with
     $G'\in\mathrm{Int}_{m'}$ (`:171–174`).
   - `ZL_bound` bounds one step. `Zop_gen` expands $Z_v$ into the operators $T_{v,i}$,
     whose coefficients $\mathrm{cl}$ have valuation at least $0$, and at least
     $\mathrm{alEven}$ for $i=0$. For each generator the shifted levels $g_Q$ satisfy
     `PlaceB`, and `form_of_place` gives the step bound $\sum_vg_P(v)-d_G(j)$
     (`AofUpdate.lean:91–217`).
   - The valuations of the scalars $p^{-\mathrm{PrS}}$ and $\mathrm{vsc}$ add
     (`YEPEComm.lean:176–185`).
4. *Real arithmetic.* `basic₂` is a pure inequality in $\mathbb R$. It gives
   $T\le\sum_{v\in VV\setminus BB}S_v+\sum_{j<m}b_j$
   (`LiftBoundOfIntegrality.lean:24–87,122–135`). The index shift
   $\sum_{j=1}^mf(j)=\sum_{j<m}f(j+1)$ is `sum_Icc_shift` (`:12–15`). The integer
   $\mathrm{PrZ}$ equals the real $\Pr$ after casting. This holds because the number
   $n'$ of Frobenius positions is even, so $n'/2$ is exact in $\mathbb N$ (`PrZ_cast`,
   `:91–101`).
5. *Ceilings and witness.* With $g=\sum_{j<m}b_j$ the proof gets
   $\lceil Te_O\rceil\le\lceil ge_O\rceil+\sum_v\lceil S_ve_O\rceil$ (`:143–152`). It
   takes $n\in\mathbb N$ to be the difference. The witness $\varpi^nI$ then places the
   generator in $\mathrm{vsc}(T)\,\mathrm{Int}_m$ (`:153–162`). The span induction
   handles zero, sums and $O$-multiples (`:163–174`). $\square$

*Rational levels.* `EntCondition` is stated for rational $g_P$, while `form_of_place`
uses real levels. `ent_strict` picks rationals $q_v$ with
$g_P(v)-\varepsilon<q_v<g_P(v)$, where $\varepsilon=(\sum g_P-g')/(\#\mathrm{Pl}+1)$.
This gives `EntB` at every $g'<\sum g_P$. `formB_lim` removes the strict inequality.
The lattice is read only through $\lceil(g-d_G)e_O\rceil$, and a small $\delta$ with the
same ceiling exists.
`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/RamifiedLatticeOfChainEstimates.lean:46,65,90`.

**Proposition 8.8 (the reader, `unit_bound_of_local_system`) [Lean, read].**
*`unit_bound_of_sum_over_primes` turns `Stmt D` and the local data into
`unitBoundAtTwistedPlaces`. From the packet of an admitted system it takes the sixth
field `VolumeRatio₂` and the eleventh field `LowTermBound`. From `admitted` it takes the
thirteenth field `adm11`. It passes all three to `unit_bound_of_local_system`, which
applies `UAt_of` at each place. `UAt_of` instantiates `LowTermBound` and compares
exponents.*
`src/Formalism/SharpRestriction/GrowthBounds/JointsTw.lean:9,23,216,243`,
`src/Formalism/SharpRestriction/GrowthBounds/FormalGroupSystem.lean:718`,
`src/Formalism/SharpRestriction/GrowthBounds/WeilJacquetShalikaLaw.lean:161,172`.

*Proof.*

1. The proof sets $h_P$ to `hS.1 _ _ Y5 hA` and projects `hP.2.2.2.2.2.1` and
   `hP.2.2.2.2.2.2.2.2.2.2`, the sixth and eleventh conjuncts of `Conclusion₂`. It also
   projects `hA.2.2.2.2.2.2.2.2.2.2.2.2`, the thirteenth conjunct of `admitted`
   (`JointsTw.lean:265–270`). It never projects the second field,
   `FormalGroupSystem.Conclusion1`.
2. `UAt_of` unpacks `SysUAt` (`:34`). It sets $BB$ to the image of the chosen
   representatives and builds $G_n$, $\mathrm{PR}_n$, $G_{0n}$ and $S$ from the place
   data (`:39–48`).
   - The conditions `c1` and `c3` compare $G_n$ with $\mathrm{gB}$ and $\Pr$ with
     $\mathrm{PR}_n$. They use the small-residue comparison `hNum` when
     $1\le\log_p(2a)$ and the definitions otherwise (`:82–89,106–113`).
   - The condition `c2` is `LowAt` at level $G_{0n}$. At representatives it uses
     `lowAt_max`, which combines `VolumeRatio₂` with `adm11`. Elsewhere it uses the
     hypothesis `hFn` (`:90–105`).
   - `yProd` lies in `Iprod S BB` through the duplicate-free list of images, with
     $F_0=F$ at exponent $0$ (`:114–126`).
3. `LowTermBound` is applied at `:127`. Its bound is read as membership in
   $\varpi^{\lceil(\cdot)e_O\rceil}\mathrm{Int}_m$ (`:128–133`). The comparison `hTB` sums
   the place inequalities `hj` and adds `low` (`:135–209`). Finally `eO_eq_vUnit`
   identifies $e_O$ with the unit valuation `vUnit`, and `scale_pow_mono` lowers the
   integer exponent (`:210–214`; `Joints.lean:1608–1627`). $\square$

**Remarks [Open].**

1. *Hypothesis inputs.* `adm7` is the passage in `FormB` from column tests to lattice
   membership. Given `geC` bounds for every coefficient of
   $\mathrm{applyD}(\mathrm{PI}(j,I,i_0))f$, it supplies a frame $\varphi$ that puts the
   kernel image in `inLatC` (`FormalGroupSystem.lean:613–622`). It enters `entry_mem`
   when `admitted` is destructured (`KernelSumOfClassData.lean:211,231`), together with
   `ArchimedeanSignatureMatching`, the expansion of $K_j$ as a kernel sum. Both are
   fields of `admitted`. At the read site `SumOverPrimesHypotheses.lean:202`, the system
   and its `admitted` arrive in `hSys` from the field `twU` of the structure
   `SumOverPrimesHypotheses` (`:116–136,201`). So the jet-to-lattice step that Section
   8.4.4 left open is an assumption at this level. Where `SumOverPrimesHypotheses` is
   proved lies outside this chapter.
2. *Proof inputs.* The Gauss bounds enter §8.4.5 by their statements: [§8.4.5.1](#8451-from-the-gauss-point-to-the-unscaled-kernel-jet) and [§8.4.5.2](#8452-from-a-finite-jet-expansion-to-entrystar) read the first bound and its finite `EntryStar_of` producer, [§8.4.9](#849-the-second-gauss-bound-and-the-even-position-loss) reads the second bound and identifies its use, and [§8.4.10](#8410-the-positive-hecke-index-and-the-weighted-gauss-bound) reads the positive-index bound. The named inputs here also include
   `theorem_of_alternate_form`, `restGc`, `eb_brJet`, `ea_brClass`, `ea_brNum`
   and `ea_brScale` (with `eb_brJet`, `ea_brNum`, `ea_brScale`, and `ea_brClass` developed in [§§8.4.10–12](#8410-the-positive-hecke-index-and-the-weighted-gauss-bound) and [§8.4.12.1](08-single-place-class-restriction.md#84121-why-restriction-to-one-place-preserves-the-same-inclass-witness)); Section 8.4.14 reads `ea_restSExpV_of` and `restSIntA`, and Sections 8.4.16–8.4.17 read `restBeta` and `BetaIsG_of`. LUMI's guide reports a full reading of `ea_A1U` and `ea_BrNum`
   and outlines `kernel_a_one_generic` and `main_ind`
   ([docs/04](https://github.com/aapolipponen/rh-lean-check-lumi/blob/c6d0e2bc06ae4562d6656c6ef118739670d19eeb/docs/04-chain-and-one-half.md#L149-L158))
   [Community].
3. *An unused interface.* `EntryAOneParity.lean` also derives the place bounds from
   the hypotheses `SeriesGaussValuationFirst`, `SeriesGaussValuationSecond` and
   `ea_RestKerB`, through `ea_low` and `ea_three` (`EntryAOneParity.lean:122–160`;
   `EaRestSExpV.lean:44–47`). A search of the pinned archive finds no caller of
   `ea_three`. The production proof uses `ea_lowN` with the Gauss bounds instead, so
   these hypotheses are not inputs of the main path.
4. *Two uniformizers.* The kernel side uses $\pi\in K'$ with $\pi^{p^2-1}=p$, supplied
   by the normed extension of `nm_restNorm_of_place`. The lattice side uses the
   uniformizer $\varpi$ of $O$, with $p$ associated to $\varpi^{e_O}$. Levels are
   measured in units of $v_p$ on both sides. They become exponents of $\varpi$ only
   through $\lceil ge_O\rceil$.
   `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NmRestNormOfPlace.lean:21`,
   `src/Formalism/SharpRestriction/GrowthBounds/FormalGroupSystem.lean:270,309`.

#### 8.4.5.1 From the Gauss point to the unscaled kernel jet

**Motivation [Expository].** The first place bound in Theorem 8.6 needs a bound on every coefficient of a polynomial in the frame variables. A Gauss point makes their maximum norm the norm of one entry. The entry estimate applies after scaling the kernel variables by $\pi$. Homogeneity gives the exact cost of removing that scaling.

**Example [Expository].** Over $\mathbb Q_5$, normalize $|5|=1/5$, $v_5(x)=-\log_5|x|$ for $x\ne0$, and $v_5(0)=+\infty$. For $P(X)=25+5X+X^2$ the coefficient valuations are $2,1,0$. Its radius-one Gauss norm is $1$, and its additive Gauss valuation is $0$. At the integral point $X=5$ its value is $75$, of valuation $2$. In $\mathbb Q_5(\pi)$ with $\pi^{24}=5$ and the extended absolute value, $v_5(\pi)=1/24$. The coefficients of $P(\pi X)$ have valuations $2,25/24,1/12$, so its Gauss valuation is $1/12$. The degree-two term gains exactly $2/24$. All sums in this calculation are finite.

**Definitions.** Over a characteristic-zero ultrametric normed field $K$ with $|p|=p^{-1}$, put $\|P\|_{\mathrm G}=\max_a |[Y^a]P|$ and $\|0\|_{\mathrm G}=0$. This radius-one multiplicative seminorm is a norm since every coefficient of a polynomial of norm zero vanishes. The associated additive valuation is the minimum of the coefficient valuations, using base $p$ and $v_p(0)=+\infty$. The strong triangle inequality holds coefficientwise. In a product, convolution gives $\|PQ\|_{\mathrm G}\le\|P\|_{\mathrm G}\|Q\|_{\mathrm G}$. For nonzero $P,Q$, choose the lexicographically first maximizing exponents $i,j$. In the coefficient at $i+j$, every other contributing pair has one exponent strictly earlier than the corresponding chosen exponent, hence strictly smaller coefficient norm. The unique largest term determines the norm of that coefficient by the strong triangle inequality. This proves multiplicativity. The extension to $K(Y)$ given by $\|P/Q\|=\|P\|_{\mathrm G}/\|Q\|_{\mathrm G}$ is ultrametric by taking a common denominator. Constants embed isometrically, each generic variable has norm one, and polynomial evaluation at these variables is the inclusion into the fraction field. For comparison, over a complete field, coefficients tending to zero with total degree give uniform convergence on the closed unit polydisc by the strong triangle inequality; Kedlaya states the Gauss norm and its multiplicativity for Tate algebras over complete fields, whereas the lexicographic proof of Lemma 1(c) and the Gauss extension used here require only an ultrametric normed field, its rational function field, and finite polynomial evaluation. [Kedlaya, *Tate algebras*, pp. 1–2, Gauss norm definition and Lemma 1(c)](https://kskedlaya.org/18.727/tate-algebras.pdf)

Let $S=\mathbb Z/(2\nu)$ with $\nu>0$. The kernel variables $Z_{sab}$ have $s\in S$, $a\in\mathrm{Fin}(r_0)$ and $b\in\mathrm{Fin}(r_1)$. At $s$ choose `colN` columns with heights $q_{sc}\le r_0$ and column maps $I$ as in Theorem 8.6. The determinantal operator $Q$ takes its row entries from the linear forms $\sum_a Y_{sia}Z_{sab}$, where the $Y_{sia}$ are independent frame variables. Its paired jet on $H$ is the frame polynomial $\mathrm{frameJet}(H)=\sum_\kappa [Z^\kappa]Q\,\kappa!\,[Z^\kappa]H$, summed over the finite support of $Q$ in $Z$. Here $\kappa!$ is the product of the coordinate factorials. Each determinant of size $q_{sc}$ contributes degree $q_{sc}$, so the operator is homogeneous of degree $d=\sum_{s,c}q_{sc}$.

The class `InClass` with parameters $(p,hhS)$ requires integral series $U_i$ whose coefficients all have norm at most one. In degree $m$ the class identity sums the coefficients of $p^{-i}hhS^iU_i$ for $0\le i\le m$. The reference series `hhS` is a finite sum of products of positive-degree formal series with coefficients $u_s$. Both the class identity and the substitution $Z\mapsto\pi Z$ use only finitely many terms in each coefficient. The theta series is used formally.

**Conditional proposition [Lean, read].** Let $p>2$ be prime, and use the field and frame above. Fix $TT\subseteq S$, parameters $|u_s|\le1$, and $\pi\in K$ with $\pi^{p^2-1}=p$. Assume $F=\mathrm{Th}(\pi Z)$ belongs to `InClass` with parameters $(p,hhS(p,u))$. Take the named entry inputs `EntryStar` and `HitsCapPos` described in the proof. Then every frame coefficient satisfies $|[Y^n]\mathrm{frameJet}(\mathrm{Th})|\le p^{-G}$. With the three frame bridges `ea_BrJet`, `ea_BrClass`, `ea_BrNum` and the hypotheses of `ea_lowN`, this supplies the first low-term estimate at level $X.\mathrm{g0v}(v,j+1)$ for $j<X.\mathrm{mm}$.

Here $G$ is `excessGain` for the frame. Set $A_s=\mathrm{alG}(s)$, the number of height-one factors at $s\in TT$, and zero outside $TT$. Let $B_s=\mathrm{capG}(s)$ count the remaining factors and $L_s=\mathrm{lsG}(s)$ sum their heights. Let $D_s$ consist of the least nonnegative residues of $s'-s$ for opposite-parity $s'\in TT$. Put $\rho=1/(p^2-1)$, $\gamma=p\rho$, and $\delta=2t+1$ for $t\ge0$. For $G$, sum $\max(A_s/p^\delta-B_{s+\delta},0)$ over $s\in TT$ and $t\ge0$ with $\delta\notin D_s$, then subtract $\Delta=\mathrm{deLoss}(p,r_0,r_1,TT,A,L)$. This loss is $\sum_s(r_1\ell(A_s)+r_0r_1\ell(L_s))+\sum_{s\in TT}\ell(A_s)^2$, with $\ell(0)=0$ and $\ell(m)=1+\lfloor\log_p m\rfloor$ for $m>0$. The nonnegative real summands before the loss are dominated sitewise by the geometric series $\sum_{t\ge0}A_s/p^{2t+1}=\gamma A_s$.

**Proof.**

1. **The entry estimate.** An `entryOp` consists of powers of top linear forms with exponents $e(s,b)$ and a product of residual minors. For this entry, write $A_s=\sum_b e(s,b)$, with $B_s$ and $L_s$ the residual count and total height. The premises `EntryHyp` require $p$ prime, $p>2$, $|p|=p^{-1}$, $|u_s|\le1$, class membership, norm at most one for each top and residual row entry, and $e(s,b)=0$ outside $TT$. The field is ultrametric. The input `EntryStar` either gives a zero pairing or supplies finitely many multiplicities $\alpha_\phi,\beta_k$. Their total top usage is bounded by $e(s,b)$ in each coordinate, and the indicated residual Hasse derivative is nonzero. A directional Hasse derivative is the coefficient of the corresponding powers of auxiliary parameters after simultaneous translation by the chosen directions. The entry norm is bounded by $p^{-(V+\rho\sum_s(A_s+L_s))}$, where $V=\gamma\sum_{s\in TT}A_s-\sum_\phi\alpha_\phi-\sum_k\beta_k-\Delta$.

   For each paired term with $\alpha_\phi>0$, both sites are in $TT$. Orient the pair from the site with larger shift $a$ to the one with smaller shift $a'$. The shifts have opposite parity and meet at a common cyclic site. The least positive jump from the chosen source $s$ to the other site is at most $a-a'\le a$. The jump is odd because the modulus is even and the shifts have opposite parity. Thus its length is $\delta=2t+1\in D_s$. The top monomial at the source uses at least $p^\delta$ in its indicated column. Group the paired multiplicities by this $(s,t)$ as $C_{s,t}$. Group the $\beta_k$ by source and level as $J_{s,t}$. Each of the latter uses $p^\delta$ top degree and one Hasse hit at $s+\delta$. The coordinate usage inequalities summed over $b$ give $p^\delta(C_{s,t}+J_{s,t})\le A_s$.

   Within a group $(s,t)$, the Hasse directions have common row vector $(\xi(s,a)^{p^\delta})_a$ and target site $s+\delta$, with their indicated columns. The input `HitsCapPos` gives zero if the number of hits exceeds the number of residual factors there. Nonvanishing therefore forces $J_{s,t}\le B_{s+\delta}$. The source of each nonzero $\beta_k$ belongs to $TT$. The groups have finite level support and summing their counts over $TT$ recovers each multiplicity exactly once. If $\delta\in D_s$, then $A_s/p^\delta-C_{s,t}-J_{s,t}\ge0$. Otherwise $C_{s,t}=0$ and $J_{s,t}\le\min(A_s/p^\delta,B_{s+\delta})$, so the same difference is at least $\max(A_s/p^\delta-B_{s+\delta},0)$. Summing by the geometric identity and subtracting $\Delta$ gives $G\le V$. Since $p>1$, the entry norm is at most $p^{-(G+\rho\sum_s(A_s+L_s))}$, also in the zero case. This is the producer `entryExcessBound_of`.

2. **The Gauss coefficient bound.** Extend $K$ isometrically to the Gauss field in the frame variables. Map $F$ and $u$ into it coefficientwise. The integral witnesses retain their bounds, and the class identity and the reference series commute with the embedding. At the generic frame each height-one determinant at a site in $TT$ is a top linear form. Group equal site and column labels to obtain the top powers. Keep the other determinants in the residual product with their original heights and sites. The row entries are generic variables of norm one. This gives `EntryHyp` and identifies the three entry statistics with `alG`, `capG` and `lsG`. Evaluation commutes with the finite factorial pairing, so the entry norm equals the Gauss norm of $\mathrm{frameJet}(F)$ and bounds every coefficient. Step 1 gives $|[Y^n]\mathrm{frameJet}(F)|\le p^{-(G+\rho d)}$, because $\sum_s(A_s+L_s)=d$.

3. **Cancel the kernel scaling.** Each term of the pairing uses $|\kappa|=d$. Under $Z\mapsto\pi Z$ its series coefficient is multiplied by $\pi^d$. Consequently $[Y^n]\mathrm{frameJet}(F)=\pi^d[Y^n]\mathrm{frameJet}(\mathrm{Th})$. Multiplicativity and $\pi^{p^2-1}=p$ give $|\pi^d|=p^{-\rho d}>0$. Canceling this factor gives the claimed norm bound, including zero coefficients. For a nonzero coefficient this subtracts exactly $\rho d$ from the scaled valuation bound.

4. **The low-term estimate.** Take the witnesses and hypotheses of Lemma 8.5, including `ea_RestNorm`, `ea_RestSU` and `admitted`. Fix a place $v$ and $j<X.\mathrm{mm}$. In `ea_A1U` the callback coefficient of `applyD` is either zero by `ea_BrJet` or equals a frame coefficient of $\operatorname{resV}(H)$ for the callback series $H$. The callback field $K'$ has characteristic zero by `charZero_K'` and $p>2$ follows from `ea_two_lt`. The bridge `ea_BrClass` turns the callback's `atPi` class premise into the class premise for $\mathrm{Th}=\operatorname{resV}(H)$, reindexing the integral parameters. The first equality of `ea_BrNum` identifies $G$ with $g=X.\mathrm{g0v}(v,j+1)$. This supplies the uniform norm callback to `ea_lowN`.

   For an input $U$ satisfying the `IntR` test of `ea_lowN`, let $x\in Y.\mathrm{Kc}$ be the coefficient of `applyD` on the `ThZA` image of $\exp_S(-Y.\mathrm{PhAt}(j,v))\,U$, with the exponential coefficients mapped into the coefficient field of $Y$. The norm-extension witness and `ea_RestSU`, using the relevant projections of `admitted`, supply the class and unit-ball conditions. Coefficient mapping identifies the callback output with $|\iota(x)|\le p^{-g}$ for the extension map $\iota:Y.\mathrm{Kc}\to K'$. For every integer $a$ and positive integer $b$ with $a\le gb$, it gives $|\iota(x^b p^{-a})|\le p^{-gb+a}\le1$. The unit-ball equivalence gives $x^b p^{-a}\in Y.\mathrm{Oc}$. This is $Y.\mathrm{geC}(x,g)$, the low-term coefficient estimate. $\square$

**Remark (boundary of `geC`, `HitsCapPos`, class membership, and `adm7`).** The output $Y.\mathrm{geC}(x,g)$ (`FormalGroupSystem.lean:522–523`) is the rational-pair test requiring $x^b p^{-a}\in Y.\mathrm{Oc}$ whenever $b\in\mathbb N_{>0}$ and $a\le gb$: it is neither direct integrality $x\in Y.\mathrm{Oc}$ (when $g<0$, as happens whenever the logarithmic loss $\Delta$ exceeds the odd-power excess sum, negative $a$ permits $p$-power denominators in $x$) nor full lattice inclusion `Y.inLatC` or `X.vGe`. Passing from column-test `geC` bounds to lattice membership still consumes the local interpolation input `adm7` (`FormalGroupSystem.lean:613–622`), together with `FormB`, `EntCondition`, and the chain hypotheses of §8.4.5. Section 8.4.5.2 below supplies the finite-jet proof of `EntryStar` (`Top.entryStar` via `EntryStar_of`). `HitsCapPos` enters this argument through its stated interface. See §8.4.9 for the capacity wrapper and [§8.4.10.1](#84101-from-directional-hasse-coefficients-to-minor-capacity) for its Hasse-vanishing suppliers. The deeper analytic theta-class membership (`theorem_s_uniform`, `restGc`, `first_kernel_law_global_small`) and `adm7` likewise retain their separate `[Lean]`/`[Open]` boundaries, while the frame bridges retain their recorded scopes. Both §8.4.5.1 and §8.4.5.2 carry author-level local R3 source readings and same-source preliminary reviews, not independent final review or Lean kernel certification.

**Source map and reading boundary.** The finite example illustrates valuation and normalization. The kernel proof uses the formal class and entry premises. The following locations refer to A2, Lean v4.33.1, SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`.

| Step | Archive location |
|---|---|
| Formal class and frame pairing | `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/OddLogRelation.lean:76–79`, `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/CyclicPowerClassOfExpEquiv.lean:81–87`, `src/Formalism/GaussJetBounds/StatementP.lean:19–31`, `src/Formalism/GaussJetBounds/GaussJetProofs/FJEval.lean:13–37` |
| Entry producer, capacity and charges | `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/StatementE.lean:15–21,93–120,144–199`, `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/EntryAOneParity.lean:14–312`, `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/KOneConsequence.lean:29–43` |
| Least jump, excess sum and loss | `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/ABArith.lean:185–238`, `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/StatementAB.lean:95–101,116–129`, `src/Formalism/GrowthSums/StatementA.lean:63–65,108–112` |
| Gauss point and reduction | `src/Formalism/GaussJetBounds/GaussJetProofs/GField.lean:14–193`, `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/EGauss.lean:33–49,111–205`, `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/StatementG.lean:19–29`, `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/EGaussK.lean:16–32,38–101,150–156,186` |
| Kernel norm | `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/StatementGK.lean:22–32,63–73`, `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/EKernel.lean:18–84`, `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/EJoint.lean:17–26`, `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/EGaussK.lean:103–144,192–197,213–214` |
| Consumer | `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaGeCOfNorm.lean:53–69,91–108,156–161,169–209`, `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NatCastInvMemRp.lean:74–77` |

LUMI previously outlined the jet estimate and reports reading the gain identification [Community]. [LUMI, docs/04, lines 149–158](https://github.com/aapolipponen/rh-lean-check-lumi/blob/c6d0e2bc06ae4562d6656c6ef118739670d19eeb/docs/04-chain-and-one-half.md#L149-L158) · [Publication source map](../sources/SOURCES.md#ch08-first-gauss-entrystar-sources)

#### 8.4.5.2 From a finite jet expansion to `EntryStar`

The factorial in the low-factor pairing is a multiplier. The [positive-characteristic supplement](08-hasse-iteration-p-typical-generators-and-kernels.md#boundaries-and-the-chapter-8-consumers) explains which vanishing statements it preserves and how translation coefficients retain information when ordinary iteration vanishes.


**Motivation [Expository].** The first Gauss bound uses a norm estimate for a single entry. A reference series supplies powers of $p^{-1}$, while pairing with a differential operator supplies factorials. The two effects must be counted together. In a finite expansion the ultrametric inequality lets us choose a term with enough information to bound the entire entry. Its multiplicities also record how the term uses the top variables and how many Hasse shifts act on the residual minors.

**Examples [Expository].** Work over $\mathbb Q_3$ with $|3|=1/3$. Take two cyclic sites ($\nu=1$), one row and one column, and write $x,y$ for the site-$0$ and site-$1$ variables. Use $u_0=1,u_1=0$, an empty top set, and four height-one minors with row coefficient $1$, three at site $0$ and one at site $1$. The operator is $Q=x^3y$, of degree $4$. The reference series $h$ has degree-$4$ truncation $x^3y$. Its $i$th power starts in degree $4i$. The degree-$4$ jet therefore only sees $i=0,1$ in the class expansion, and the factorial weight is $3!1!=6$.

- With $U_0=-x^3y, U_1=3$ and $U_i=0$ for $i\ge2$, the class representative is $F=h-x^3y$. The contributions to the entry are $-6$ and $6$, each of valuation $1$. Their sum is zero, of valuation $+\infty$.
- With $U_0=0, U_1=3$ and all other witnesses zero, the representative is $F=h$. Its sole nonzero contribution is $6$, so the maximum-term norm $1/3$ is attained.

The witnesses are coefficientwise integral in both cases, and the only nontrivial class denominator is $3$. The bound on the individual expansion term used below can be coarser than the exact norm. For the $i=1$ term it allows $3|6|=1$, since it uses only $|U_1|\le1$.

**Definitions.** Let $K$ be an ultrametric normed field, $p>2$ prime and $|p|=p^{-1}$. Integrality means that every coefficient has norm at most one. Write $m!=\prod_x m_x!$ for a multi-index and $|m|=\sum_x m_x$ for its degree. The pairing of a polynomial $P$ with a formal series $G$ is $\langle P,G\rangle=\sum_{m\in\operatorname{supp}P} [X^m]P\,m!\,[X^m]G$. For a reference series $h$ with zero constant term, class membership means that a single sequence of integral series $U_i$ gives $[X^m]G=\sum_{i=0}^{|m|}p^{-i}[X^m](h^iU_i)$ for every $m$. Here $p$ in a field coefficient denotes its image in $K$. This image is nonzero by normalization. For any positive integer $m$, write $m=p^a u$ with $p\nmid u$. The norm of an integer cast is at most one by repeated addition. Bézout's identity for $p,u$ forces $|u|=1$ because the multiple of $p$ has norm at most $p^{-1}<1$. Thus $|m|=p^{-a}>0$. In particular the field has characteristic zero and all factorial casts are nonzero. All argument indices and multiplicities below are nonnegative integers.

Use sites $S=\mathbb Z/(2\nu)$ with $\nu\ge1$, and finite row and column sets of sizes $r_0,r_1\ge0$. Write $W_{s,a,b}$ for the original variables, $z_{s,a,b}$ for the low variables, and $t_{s,b}$ for the top variables. With all $|u_s|\le1$, use the reference $h=\sum_{s,a,b}u_s H_s(W;a,b)^p H_{s+1}(W;a,b)$, where $H_s(W;a,b)=\sum_{j\ge0}(-1)^j W_{s-2j,a,b}^{p^{2j}}$. Every coefficient is a finite sum. Put $H=TT\subseteq S$. Choose $|\xi_{s,a}|\le1$, exponents $e_{s,b}$ vanishing off $H$, and $C\ge0$ minors. The $c$th minor has site $s_c$, height $l_c\ge0$, column map $I_c:\operatorname{Fin}(l_c)\to\operatorname{Fin}(r_1)$, and matrix entries $\sum_a T_{c,i,a}W_{s_c,a,I_c(j)}$ in row $i$, column $j$, with $|T_{c,i,a}|\le1$. Let $Q$ be their determinant product, $L_s=\sum_{c:s_c=s}l_c$, $A_s=\sum_b e_{s,b}$, and $D=\sum_s(A_s+L_s)$. The entry polynomial is $P_{\mathrm{ent}}=\prod_{s,b}(\sum_a\xi_{s,a}W_{s,a,b})^{e_{s,b}}\,Q(W)$. Allow empty products and zero polynomials.

Let $E=D+1$. An $A$-index $\phi=(s,j,k,a,b)$ has $0\le j,k<E$, and sites $s_1=s-2j,\ s_2=s+1-2k$ in $S$. Its exponent vector $d_\phi$ places $p^{2j+1}$ at $(s_1,b)$ and $p^{2k}$ at $(s_2,b)$, by addition of the two single-coordinate vectors. A $B$-index $\kappa=(s,j,b)$ has $0\le j<E$. Its exponent vector $d_\kappa$ places $p^{2j+1}$ at $(s,b)$. Its low direction $b_\kappa$ is supported in the column at $(s+2j+1,b)$, with row value $\xi_{s,a}^{p^{2j+1}}$. Write $Q_\beta(z)=[v^\beta]Q(z+\sum_\kappa b_\kappa v_\kappa)$ for the directional Hasse coefficient. For the arithmetic loss put $\ell(0)=0$ and $\ell(m)=1+\lfloor\log_p m\rfloor$ for $m>0$, and set $\Delta=\sum_s(r_1\ell(A_s)+r_0r_1\ell(L_s))+\sum_{s\in H}\ell(A_s)^2$. Finally $\rho=1/(p^2-1)$ and $\gamma=p\rho$.

**Lemma (conditional finite entry bound) [Lean, read].** If $F$ belongs to the class of $h$, then $J=\langle P_{\mathrm{ent}},F\rangle$ is zero or there are multiplicities $\alpha_\phi,\beta_\kappa$ such that positive $\alpha_\phi$ requires both sites in $H$, positive $\beta_{s,j,b}$ requires $s\in H$, and $\sum_\phi\alpha_\phi d_\phi+\sum_\kappa\beta_\kappa d_\kappa\le e$ coordinatewise. Moreover $Q_\beta\ne0$ and $|J|\le p^{-(\gamma\sum_{s\in H}A_s-\sum_\phi\alpha_\phi-\sum_\kappa\beta_\kappa-\Delta+\rho D)}$. This is the estimate in `EntryStar_of`, with the specific cutoff chosen by its proof.

**Proof.**

1. **Substitution and truncation.** Replace $W_{s,a,b}$ by $z_{s,a,b}+\mathbf 1_{s\in H}\xi_{s,a}t_{s,b}$. The images have zero constant term and integral coefficients. For any fixed degree only finitely many monomials of a substituted series can contribute, since substitution preserves degree. Each resulting coefficient of an integral series is thus a finite sum of integral products. Applying substitution to the class identity carries the integral witnesses along and preserves the degree cutoff, as in `class_substitution`. Write $g$ for substituted $F$ and $h'$ for substituted $h$. From here on $U_i$ denotes the substituted witness.

   The transposed substitution on polynomials sends $z_{s,a,b}$ to $W_{s,a,b}$ and $t_{s,b}$ to $\mathbf 1_{s\in H}\sum_a\xi_{s,a}W_{s,a,b}$. Indeed for a linear substitution matrix $M$, let $B_{n,m}$ be the coefficient at output exponent $n$ of the substituted monomial of exponent $m$. With $|m|=|n|$, the expansion sums over arrays $k_{ij}$ with row sums $n$ and column sums $m$. A term in $n! B_{n,m}$ is $n!m!\prod_{ij}M_{ij}^{k_{ij}}/k_{ij}!$, the same term as in the transposed coefficient multiplied by $m!$. The factorial quotients can also be read as integer multinomial coefficients. Multiplying by the two original coefficients and exchanging finite sums proves the pairing identity used by `jet_pair_linearity`. Since $e$ vanishes off $H$, transposition sends $t^eQ(z)$ to $P_{\mathrm{ent}}$. The determinant expansion also shows that $Q$ is integral: each coefficient is a finite sum of signed products of the $T_{c,i,a}$. Each such product of matrix entries has precisely $L_s$ variable factors at site $s$, so nonzero monomials of $Q$ have that block degree and total degree $\sum_s L_s$. In particular $t^eQ$ is supported in degree $D$.

2. **The actual four pieces.** Cut the $j$-sums of $H_s$ at $E$. The omitted powers have degree at least $p^{2E}>D$, including after substitution. Over the ring of integral series modulo $p$ times that ring, $p$th powering distributes over sums by binomial divisibility. Its iterates distribute $p^m$th powers. Because $p$ is odd they preserve the alternating signs. The cutoff exists since $D<p^{D+1}\le p^{2(D+1)}$ for $p\ge3$. Put $Z_1,T_1$ for the two resulting pure low and pure top sums of powers $p^{2j+1}$ in the first factor, and $Z_2,T_2$ for the corresponding powers $p^{2j}$ in the second factor at $s+1$. The signs are $(-1)^j$ in each. Thus through degree $D$ the substituted series agrees with $\sum_\phi a_\phi t^{d_\phi}+\sum_\kappa a_\kappa t^{d_\kappa}(\sum_x b_\kappa(x)z_x)+Z+pY$. Here the first sum is the top–top piece $T_1T_2$, with coefficient $u_s(-1)^{j+k}\xi_{s_1,a}^{p^{2j+1}}\xi_{s_2,a}^{p^{2k}}$ when both sites are in $H$, and zero otherwise. The second sum comes from $T_1$ times the $j=0$ low term of $Z_2$: reindex its first shifted site as $s$, so $a_{(s,j,b)}=u_{s+2j}(-1)^j$ on $H$ and is zero off $H$. Summing the remaining row index gives the low linear form in that piece. The remainder $Z$ is the sum with weights $u_s$ of $Z_1(Z_2+T_2)+T_1(Z_2-Z_{2,0})$ over sites, rows and columns. Every monomial of $Z$ has low degree at least $p$, since the first low power has degree at least $p$ and the second low powers with $j\ge1$ have degree at least $p^2$. The series $Y$ is the difference between the substituted truncated reference and its pure-power representative, divided by the nonzero field element $p$. It is integral by the congruence. This is the construction in `decomposition_of_hh`. The coefficients $a_\phi,a_\kappa,b_\kappa(x)$ have norm at most one by construction.

3. **Expand the finite class sum.** At degree $D$, agreement of series through degree $D$ is preserved under multiplication, since coefficient convolution only uses component exponents at most the output exponent. Apply the class identity to $t^eQ$ and expand the $i$th power of the four pieces by the multinomial theorem. The indices are $0\le i\le D$ and all vectors of counts $(\alpha,\beta,i_2,i_3)$ with $i=I_0+B+i_2+i_3$, where $I_0=\sum_\phi\alpha_\phi$ and $B=\sum_\kappa\beta_\kappa$. Write $M$ for the integer multinomial coefficient, $d=\sum\alpha_\phi d_\phi+\sum\beta_\kappa d_\kappa$, and $V=Z^{i_2}Y^{i_3}U_i$. The low linear forms move across the pairing by the Hasse identity with factor $\prod_\kappa\beta_\kappa!$. To see it coefficientwise, expand $(z_x+\sum_\kappa b_\kappa(x)v_\kappa)^{m_x}$. If $k_{x,\kappa}$ factors are shifted in direction $\kappa$, the residual exponent is $n_x=m_x-\sum_\kappa k_{x,\kappa}$. On the polynomial side the coefficient includes $\prod_x m_x!/(n_x!\prod_\kappa k_{x,\kappa}!)$. Multiplying by $n!\prod_\kappa\beta_\kappa!$, where $\sum_x k_{x,\kappa}=\beta_\kappa$, gives the factor from expanding the corresponding product of linear forms on the series side and pairing with weight $m!$. The top exponents are untouched. The same shift expansion proves integrality of $Q_\beta$, because all coefficients and directions are integral and all multinomial coefficients are integers.

   The resulting entry is $J=\sum_{i=0}^{D}\sum_{I_0+B+i_2+i_3=i}\sum_{n\in\operatorname{supp}Q_\beta} S_{i,\alpha,\beta,i_2,i_3,n}$, where the middle sum runs over all count vectors. The final sum for these counts runs over $n\in\operatorname{supp} Q_\beta$. It vanishes termwise if $d\nleq e$. Otherwise its individual summand $S_{i,\alpha,\beta,i_2,i_3,n}$ is $p^{i_3-i} M(\prod_\kappa\beta_\kappa!)\, e!n!\,[z^n]Q_\beta\,(\prod_\phi a_\phi^{\alpha_\phi})(\prod_\kappa a_\kappa^{\beta_\kappa})[t^{e-d}z^n]V$. A nonzero term satisfies the indicated site restrictions and $d\le e$. Also $p i_2\le |n|$, since every monomial of $Z^{i_2}$ has that much low degree. The real norm of the field power is $p^{I_0+B+i_2}$, using $p\ne0$ in $K$ and the exact count identity. To retain the factorial saving, observe that $M\prod_\kappa\beta_\kappa!$ is divisible by $B!$: its quotient is the multinomial coefficient obtained by merging all the $B$ indices into one. This follows directly from the integer factorial formula with positive factorial denominators. Divisibility reverses the corresponding norm comparison because integer casts have norm at most one. All remaining coefficient factors have norm at most one, including the coefficient of $V$ by the convolution rule for integral series. The summand is therefore bounded by $p^{I_0+B+i_2}|e!|\,|B!|\,|n!|$.

   For any finite list of summands, the strong triangle inequality gives a bound by the largest summand norm, by induction on the list length starting with the empty sum. If the sum is nonzero, a maximizing summand is nonzero. Apply this first to the $n$-sum, then to the count sum and then to the $i$-sum, exactly as `closure_sum` is used in `term_bound` and `TermBound_of`. This yields the displayed factorial bound for the norm of the entire entry with one set of valid counts and a supported $n$. A zero sum is allowed even when many summands are nonzero.

4. **Turn the factorial bound into a site bound.** A supported $n$ in $Q_\beta$ comes from some supported $n_0$ in $Q$: a nonzero finite coefficient sum has a nonzero contributor. In each shift expansion, $n\le n_0$ and $|n|+B=|n_0|$. Thus $\sum_{a,b} n_{s,a,b}\le L_s$ and $|n|+B=\sum_s L_s$. For $j<E$ group $q_{s,j}=\sum_b\beta_{s,j,b}$, and extend by zero for $j\ge E$. This vanishes off $H$. From $d\le e$, each individual $p^{2j+1}\beta_{s,j,b}\le e_{s,b}$, so $p^{2j+1}q_{s,j}\le A_s$. The integer $B!$ is divisible by $\prod_{s,j} q_{s,j}!$, again by a multinomial coefficient. Therefore the exponent in the factorial norm bound is at most $I_0+B+i_2-V_e-V_q-V_n$, with $V_e,V_q,V_n$ respectively the sums of $p$-adic valuations of the coordinate factorials of $e,q,n$.

   For an integer $m\ge0$, counting multiples of $p^k$ in $m!$ gives $v_p(m!)=\sum_{k\ge1}\lfloor m/p^k\rfloor=(m-s_p(m))/(p-1)$, where $s_p$ is the digit sum. The second equality follows by summing the geometric sum contributed by each digit. Hence $v_p(m!)\ge m/(p-1)-\ell(m)$. At each site the $e$-coordinates are bounded by $A_s$ and the $n$-coordinates by $L_s$, so the respective digit losses are at most $r_1\ell(A_s)$ and $r_0r_1\ell(L_s)$. For the $q$-coordinates each positive $q_{s,j}$ implies $p^{2j+1}\le A_s$ and $q_{s,j}\le A_s$. Thus $j<\ell(A_s)$ and their digit losses total at most $\ell(A_s)^2$. Outside $H$ this loss is zero. Combining the three estimates and the degree identity gives $V_e+V_q+V_n\ge D/(p-1)-\Delta$.

   Since $p i_2\le |n|\le\sum_s L_s$, we have $i_2\le\gamma\sum_s L_s$ using $1/p\le p/(p^2-1)$. The real denominators $p$, $p-1$, $p^2-1$ are positive. Substituting $1/(p-1)=\gamma+\rho$ gives the claimed exponent, since $\sum_s A_s=\sum_{s\in H}A_s$. The supported coefficient also proves $Q_\beta\ne0$. These are the arithmetic and support steps used in `star_norm` and the conclusion of `EntryStar_of`. $\square$

**Remark (consumption and scope).** On the $a=1$ route, `Top.entryStar` is the first argument of `entryExcessBound_of` at `KOneConsequence.lean:43`. That call also takes `hitsCapPos`, `entry_a_one_bound` and `chargeLemma`. It uses the nonzero Hasse coefficient and the witnessed top budgets to pass from the term-dependent exponent to the excess gain. The resulting `Top.entry_a_one` supplies `gauss_a_one_generic`, which supplies `kernel_a_one_generic` through `kernel_a_one_generic_of_gauss`. Section 8.4.5.1 gives the downstream argument. The premise on $F$ is a class membership assertion. For the actual theta kernel the uniform class theorem and the bridge from the global lift carry their separate `[Lean]` statements and `[Open]` textbook proofs. The computation above concerns finite coefficients.

**Source map.** The archive is A2 (Lean v4.33.1), SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. The source table gives paths from the archive's `lean/` directory. The LUMI guide identifies the mechanism and lists the factorial step among its unread proofs [Community]. For classical background on the ultrametric coefficient norm, see Kedlaya's course notes. [LUMI, lines 149–158](https://github.com/aapolipponen/rh-lean-check-lumi/blob/c6d0e2bc06ae4562d6656c6ef118739670d19eeb/docs/04-chain-and-one-half.md#L149-L158) · [Kedlaya, *Tate algebras*, pp. 1–2, Gauss norm definition and Lemma 1(c)](https://kskedlaya.org/18.727/tate-algebras.pdf) · [Publication source map](../sources/SOURCES.md#ch08-first-gauss-entrystar-sources)

| Reading | Declaration and archive location |
|---|---|
| Definitions | `src/Formalism/GaussJetBounds/StatementI.lean:13–14`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/OddLogRelation.lean:76–79`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/CyclicPowerClassOfExpEquiv.lean:81–87`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/StatementE.lean:32–189`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/StatementAB.lean:49–56,95–114`; `src/Formalism/GrowthSums/StatementA.lean:63–65`. |
| R3, entry and its norm conversion | `EntryStar_of` and `StarEntryOperators` in `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/NormLeOfDvd.lean:18–403`; `Top.entryStar` in `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/KOneConsequence.lean:37–41`. |
| R3, finite-term supplier | `closure_sum`, `fact_dvd`, `term_bound` and `TermBound_of` in `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/NormNatCastLeOfDvd.lean:267–314,397–487,495–543`. |
| R3, other direct suppliers | `decomposition_of_hh` in `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/EDecomp.lean:498–546`; `class_substitution` in `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/TopsChoicePartB.lean:65–84`, via `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FinalS.lean:28`; `jet_pair_linearity` in `src/Formalism/GaussJetBounds/GaussJetProofs/ConstantCoeffAevalLinP.lean:236–278`; `gainFactorialInequality` in `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/ABArith.lean:15–183`; `hasseDerivSupport` and `minorProdBlockDegree` in `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/MinorProdBlockDegree.lean:275–289,329–347,351–358`. |
| Hasse interfaces used by `TermBound_of` | `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/KOneConsequence.lean:25–26`; the coefficient calculation above gives a self-contained proof of the parts used here. The archive's induction for `e_one_identity_of` is read in [§8.4.10.1](#84101-from-directional-hasse-coefficients-to-minor-capacity). The production proof of `e_one_integral_of` is read in [§8.4.10.2](#84102-integral-hasse-coefficients-and-the-two-degrees-of-a-translation). `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/FinsuppStepInduction.lean:189,446`. |
| Existing consumption | `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/KOneConsequence.lean:43`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/EGaussK.lean:186,192–197,213–214`. |
| Deeper inputs [Lean] / [Open] | `theorem_s_uniform` at `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/OmegaOfTraceDuality.lean:31–32`; `first_kernel_law_global_small` at `src/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/FirstKernelSmallOfFrameTwist.lean:124`. |

### 8.4.7 Frame changes and integral normalization in local interpolation

**Motivation [Expository].** The hypothesis of `adm7` starts with a lower bound for the coefficients of a column-test polynomial in the source frame variables. The target lattice is detected by Fock pairings with bideterminants in a different frame. The Hecke edge introduces entries $p^{-1}$ in the change of coordinates. To transfer the bounds, we first express each changed pairing by an actual column test. We then combine its scalar with the lattice normalization before applying the valuation inequality.

The local interpolation interface `adm7` is introduced in [§8.4.5](#845-from-the-single-kernel-expansion-to-the-low-term-lattice-bound-lowtermbound). The separate selection-service manuscript (§8.4.6) locates its supply as the eleventh conjunct of `admitted`. The statement is `FormalGroupSystem.lean:613–622` and the call is `AdmissibleEntriesOfKernelLaw.lean:62–73`. The source and destination tuples and their edge relation are fixed before the choice of frame.

**Example [Expository].** Work over $R=\mathbb Z_5$ in $\mathbb Q_5^2$. Take $g=\operatorname{diag}(10,1)$, $g'=\operatorname{diag}(1,3)$, $D=\operatorname{diag}(1/5,1)$ and $h'=g'D$. These bases generate $5Re_1+Re_2$, $R^2$, and $(1/5)Re_1+Re_2$ respectively. The last inclusion from $R^2$ has quotient of order $5$. The target coordinates of $(a,b)^t$ are $(5a,b/3)^t$.

For the even matrix calculation let $x=(1,2)^t$ and $d=\left(\begin{smallmatrix}5&1\\0&2\end{smallmatrix}\right)$. Then $d^t x=(5,5)^t$ and $z=(g d g'^{-1})^t g^{-t}x=(5,5/3)^t$. Applying $(g'D)^t$ gives $(1,5)^t=D d^t x$. In a column of height one, the two row choices give $1=5^{-1}5^0\cdot5$ and $5=5^{-1}5^1\cdot5$. The same extracted denominator applies to both tests. The second test has a compensating power of $5$ in its column polynomial.

For the scalar calculation take a single even block in the exponent table below with $i=w=e=1$, $e_0=0$, $e_1=-1$, $\lambda=0$ and $M=1$. The determinant orders are $n=1$ and $n'=0$. Then $S_1=1/5$, $s=1$, $s'=3/5$ and $U=\det(g)/5=2$. The combined scalar is $A=2/3$. For $q=(5,10)^t$, the vector $h'Aq=(2/3,20)^t$ lies in $5h'R^2$ because its target coordinates are $(10/3,20/3)^t$.

For a counterexample to the unit-cancellation argument with merely integral residual factors, replace the target residual factor $3$ by $5$ and keep the claimed exponent $n'=0$. The target frame is still invertible over the field. Its determinant order has increased by one and the residual factor $5$ has inverse $1/5$ outside $R$. With the stated exponents the combined scalar is $2/5$ and the target coordinates of the resulting vector are $(2,4)^t$, outside $5R^2$. For the new lattice, recomputing $n'=1$ restores the length ratio and gives $A=2$. These are explicit matrix and lattice calculations in the two local steps of the proof.

**Definitions [Lean, read].** Fix a system $X$, prime $p$, step $j$, characteristic-zero coefficient field $K_c$ with the archive's $K_0(p)$ and $K_f$ algebra structures, and write $\iota:K_f\to K_c$ for scalar extension. In a block $b=(v,s_b)$, write $\Gamma_b=\mathrm{mF}(j,b,g_v)$ and $\Gamma'_b=\mathrm{mF}(j+1,b,g'_v)$ for the images of the source frame and the intermediate target frame. The map `mF` applies the $s_b$-fold Frobenius and the place embedding entrywise and reindexes the matrix. The diagonal $D_b$ has $p^{-1}$ on the first $i=i_0(v)$ positions and $1$ elsewhere. Write $c_b=\mathrm{cX}(j,b)$ for the number of columns, $\ell_{bk}=\mathrm{colHt}(v,j+1,s_b,k)$ for their heights, $M_b=\sum_{k<c_b}\min(\ell_{bk},i)$, and $e_b=\mathrm{eX}(j,b)$ for the even source determinant exponent. Define $U=\mathrm{numericalIdentityScalar}$ as the product of the odd factors $\iota(\det\Gamma_b)^{-c_b}\iota(\det(\Gamma'_bD_b))^{c_b}$ and the even factors $\iota(\det\Gamma_b)^{e_b}p^{-M_b}$. The Fock normalization is $C_T=\prod_b\mathrm{cN}(K_c,\nu_T(j,b))$, nonzero in characteristic zero. See `src/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/NumericalIdentityScalar.lean:18–29,39–51` and `src/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/NuTAntitone.lean:55–65`.

**Lemma (pairing in the edge frame, `xMid_of`) [Lean, read].** Assume `XShape`, `XA`, `XB`, `TransposedFrameImageBlockwise`, `XC` and `XG`. Fix $\varphi=(g,g')$ for the source and intermediate target tuples, the indices $i_0$ and injective row choices $I_{bk}$ for the target minors. Let $G_x$ be the product of the source polynomials `HgX` evaluated at $x:\mathrm{FrI}(j)\to K_f$, acted on by the inverse source matrices and renamed into the full variables. Let $T_I$ be the product of target bideterminants acted on by $(\Gamma'_bD_b)^t$, renamed and extended to $K_c$. Their initial minors use the rows $I_{bk}$ and sizes `szT`, namely $\ell_{bk}$ in the even blocks and the complementary sizes in the odd blocks. There are a column choice $J$ of type `ColCh` and a sign $\epsilon=\pm1$, fixed before $f$ and $x$, such that
$\langle\mathrm{delF}(G_x,\mathrm{linSub}(\mathrm{bc}_\varphi,f)),T_I\rangle_F
=\epsilon U C_T\,\mathrm{ev}_{\iota x}(\mathrm{applyD}(\mathrm{PI}(j,J,i_0),f))$
for every series $f$ in the `ZA` variables and every $x$. See `src/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/NumericalIdentityScalar.lean:39–51`.

*Proof.* Evaluation of `HgX` gives `srcN` blockwise. The inverse row action in the odd block moves $\Gamma_b$ onto the parameter array and contributes $\det(\Gamma_b^{-1})^{c_b}$. The even action moves $\Gamma_b^{-t}$ onto the array. The square array of its first rank-many columns then has determinant multiplied by $\det(\Gamma_b)^{-1}$, so the source determinant twist contributes $\det(\Gamma_b)^{e_b}$ when extracted. The mapped inverse matrices really are inverses since `mF` preserves products and identity. Pull the product of source scalars through the linear pairing. See `src/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/ProdItePow.lean:91–107,273–288,321–352,508–516` and `src/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/YVMapRowAct.lean:56–91`.

The `XA` identity rewrites `subD` of the source product as the product of tgtD. Its supplier `xA_of` uses `polDel_hv`, the common source and target heights in the odd case, and `highest_vector_full_holds` in the even case to separate the full-height determinants from the shortened shape. Evaluate the kernel variables at a temporary array $d_0$. The `XC` supplier commutes evaluation with the highest-vector determinants, producing `tgtN` evaluated on the transpose of the block variable matrix applied to the parameter array. `TransposedFrameImageBlockwise` splits the substitution sum using `bc_ne` and inserts the entries of the frame matrices using bc_same. In one block put $d=\mathrm{dM}(d_0)$ and $y=x_B$. The even input is $z=(\Gamma d\Gamma'^{-1})^t\Gamma^{-t}y$, and the odd input is $z=(\Gamma^{-t} d\Gamma'^t)^t\Gamma y$. See `src/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/SubDRenameHvE.lean:77–130` and `src/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/TransposedFrameImageBlockwiseHolds.lean:132–182`.

Put $h=\Gamma'D$ and $w=d^t y$. The identities `z_even` and `z_odd` give $h^t z=Dw$ in the even case and $h^{-1}z=D^{-1}w$ in the odd case. Both follow by reversing the order under transpose and cancelling inverse products. The inverse in the odd case is $D^{-1}\Gamma'^{-1}$. For an even minor of height $\ell$, the selected rows of $Dw$ contribute $p^{-a}$ where $a$ is the count below $i$. Injectivity gives $a\le\min(\ell,i)$, so $p^{-a}=p^{-\min(\ell,i)}p^{\min(\ell,i)-a}$. Take the original row choices as the selected indices and extract $p^{-M_b}$ from the block. For the odd pairing, transferring the row action to the highest vector contributes $\det(h)^{c_b}$. The odd Fock formula uses a matrix with coordinate unit columns indexed by $I_{bk}$. Extend this injection to a permutation and expand on the unit columns to get the complementary indices and the permutation sign. The complementary minor of $D^{-1}w$ contributes $p^a$. Both cases give a determinant with entries $w_{J(i'),i}$ and the exponent `colExp` after extraction. The Fock formulas contribute their respective `cN` factors. See `src/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/ProdItePow.lean:115–229,237–256,362–414` and `src/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/HighestVectorFullHolds.lean:33–83,153`.

Assemble the choices with `IstOf` and multiply the signs. Injective block renaming gives disjoint variables, so the Fock monomial matchings and factorial weights factor blockwise. The lemmas `eval_colFac` and `eval_PI` recover the determinant product and powers of the actual `PI` at $(x,d_0)$. The lemma `scal` uses multiplicativity of determinant, the inverse identity and commutation of determinant with scalar extension to assemble the source and target factors into $U$. See `src/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/ProdItePow.lean:301–308,422–469,482–497,504–544` and `src/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/CoefficientProductHolds.lean:30–94`.

To return from all evaluations at $d_0$ to the pairing with $f$, use XB. It moves the series substitution onto the dual polynomial. The substitution is blockwise and so preserves each block degree, including the restriction GoodDeg. The supplier identifies the coefficients of the evaluated identity using polynomial extensionality over the infinite field. Applying the target Fock form as a linear functional consequently gives a finite derivative-weighted sum. The lemma `pair_of_hyp` extracts its constant scalar and uses `XG` to identify the sum with the evaluation of applyD. For `XG`, each determinant in `PI` is homogeneous of its column height in its block, and the sum of heights gives `GoodDeg` throughout the support. Thus `derAt` there is the factorial-weighted coefficient used in applyD. The identity holds for the whole input series. $\square$ See `src/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/TransposedFrameImageBlockwiseHolds.lean:17–56,67–130,204–261` and `src/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/ProdItePow.lean:44–57,471–480`.

**Lemma (normalized scalar integrality, `xUnit_of`) [Lean, read].** Assume `XShape`, $p\ne0$ in $K_c$, and that the image of $O$ lies in the subring $O_c$. This lemma only requires a field $K_c$ over $K_f$. Let the field-invertible matrices $g_v,g'_v$ span the prescribed local lattices of $L,L''$ over $W_v$, and suppose $i_0(v)\le r$. Put $e_{0b}=\mathrm{eJ}(j,v,s_b)$, $e_{1b}=\mathrm{eJ}(j+1,v,s_b)$, $s=\mathrm{sX}(j,g)=\prod_b\det(\Gamma_b)^{-e_{0b}}$, and $s'=\prod_b\det(\Gamma'_bD_b)^{-e_{1b}}$. Let $S_1=\prod_v p^{N'_v+\mathrm{vm}_v(\mathrm{len}_v L-\mathrm{len}_v L'')}$, with $N'_v$ and $\mathrm{vm}_v$ evaluated at $j+1$. Then $A=\iota(S_1s(s')^{-1})U$ belongs to $O_c$. See `src/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/NumericalIdentityScalar.lean:61–74` and `src/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/SzTLe.lean:40–41`.

*Proof.* Write $a\sim_n$ if $a=u p^n$ with $u,u^{-1}\in O_c$, the relation Sim. The witnesses used for determinants are nonzero. Multiplication adds the exponents, inversion negates them, and an integer power $k$ multiplies the exponent by $k$. This follows by multiplying or inverting the witnesses and applying the integer-power identities for $p\ne0$. Induction gives the finite product rule, and at exponent zero `Sim.mem` gives membership in $O_c$. See `src/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/SumIccEqRange.lean:21–67`.

Let $n_v=\mathrm{ord}_p\det(g_v)$ and $n'_v=\mathrm{ord}_p\det(g'_v)$ in the fraction field of $W_v$. Write a nonzero element there as a quotient and factor numerator and denominator in the DVR. This gives a unit of $W_v$ times $p^{\mathrm{ord}_p}$. The formula $\sigma(x)=x^p+p y$ for $x\in W_v$ proves by induction that each iterate maps $W_v$ into itself. Apply it both to the unit and to its inverse. The embedding compatibility and the hypothesis on the image of $O$ send both into $O_c$, while the ring maps fix $p$ and the matrix reindexing preserves determinant. This gives $\iota(\det\Gamma_b)\sim_{n_v}$. The bound on $i$ and `two_r` give $i\le m+1\le\mathrm{NJ}(j+1)$. Hence exactly $i$ diagonal factors are $p^{-1}$ and $\iota(\det(\Gamma'_bD_b))\sim_{n'_v-i}$. See `src/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/DetOfColSpanEq.lean:48–87` and `src/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/SumIccEqRange.lean:131–156,197–252`.

The length is minus the determinant order. For two bases of the same lattice, the columns of each basis are integral combinations of the other. The two coefficient matrices multiply to the identity by cancellation over the field. Their determinants multiply to one over $W_v$, so their orders are zero. This shows that the determinant order in `lenLat` is independent of its chosen basis and gives $\mathrm{len}_v L=-n_v$ and $\mathrm{len}_v L''=-n'_v$. See `src/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/DetOfColSpanEq.lean:89–133` and `src/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/SumIccEqRange.lean:158–168`.

At a place write $n=n_v$, $n'=n'_v$, $i=i_0(v)$, $w_b=w(v,j+1,s_b)$ and $\lambda_b=\sum_{a=1}^i\mathrm{lamI}(\mathrm{lam0}_v,s_b,a)$. Distributing the exponent of $A$ over the blocks gives the following terms.

| Factor | Even block | Odd block |
|---|---|---|
| $p^{N'_v}$ | $\lambda_b$ | $i w_b$ |
| Length ratio | $w_b(n'-n)$ | $-w_b(n'-n)$ |
| $s$ | $-e_{0b}n$ | $-e_{0b}n$ |
| $(s')^{-1}$ | $e_{1b}(n'-i)$ | $e_{1b}(n'-i)$ |
| $U$ | $e_bn-M_b$ | $-c_bn+c_b(n'-i)$ |

For the even block, $M_b=\lambda_b+iw_b$. Count boxes in the first $i$ rows of the antitone shape. Column $k$ contributes $\min(\ell_{bk},i)$ and each of the first $i$ rows contributes its full length. On those rows `nuv_lam` expresses the length as $\mathrm{lamI}+w_b$. The natural-to-integer casts use nonnegativity of nuv. The last two `XShape` identities give even $e_b=e_{0b}+w_b$ and $e_{1b}=-w_b$, and odd $c_b=w_b-e_{0b}$ and $e_{1b}=e_{0b}$. The even sum reduces to $w_b(n'-n)-w_b(n'-i)+w_bn-iw_b=0$. In the odd sum the coefficient of $n$ is $w_b-e_{0b}-c_b=0$ and the coefficients of $n'$ and $i$ are its negative and itself. This is place_arith. In `xUnit_of`, `hU` treats the last row, `h1` the first, `h2` and the inverse of `h3` the second, `h4` the third, and the inverse of `h5` the fourth. The product has exponent zero, so `Sim.mem` proves the claim. $\square$ See `src/Formalism/SharpRestriction/GrowthBounds/FormalGroupSystem.lean:72–74,357–359`, `src/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/XShape.lean:174–220` and `src/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/SumIccEqRange.lean:71–125,170–193,253–308`.

**Remarks and the arguments to `adm7` [Lean, read].** In `xPair`, the edge identity identifies the image of the final target basis $h'$ with $\Gamma'_bD_b$. Source interpolation contributes $s$, and the normalized target functional contributes $C_T^{-1}\iota(S_1(s')^{-1})$. The pairing lemma cancels $C_T^{-1}$ and gives the polynomial $\epsilon A\,\mathrm{applyD}(\mathrm{PI}(j,J,i_0),f)$. For each coefficient $a$, the valuation test for $\epsilon Aa$ is $(\epsilon A)^d(a^d p^{-m})$ for $d>0$ and $m\le gd$. Both factors lie in $O_c$, which is geX_mul. Thus a scalar of nonnegative valuation suffices in the consumer. The proof of scalar cancellation uses local units and their inverses to track exact powers. Repeated target rows give zero minors. The target reconstruction in [§8.4.8](#848-from-target-pairings-to-the-lattice-bound) uses $s'\ne0$ to cancel a field scalar at the last step. See `src/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/GeXZero.lean:9–17`, `src/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/NuTAntitone.lean:55–99` and `src/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/AdmissibleGeneralLatticeTuple.lean:35–80`.

The actual supplier `lattice_shape_middle_holds` passes `frame_shape_identity_holds`, `lattice_shape_a_holds`, `frame_change_pairing_holds`, `transposed_frame_image_blockwise_holds`, `frame_change_compatibility_holds` and `frame_change_group_action_holds` to xMid_of. The same shape theorem feeds `xUnit_of` to give lattice_shape_unit_holds. These occupy `hMid` and `hU` in pending_tuple_admissible_of_shape. That proof takes $K_c=\mathbb C_p$, $O_c=\mathrm{OcC}(p)$, scalar extension from $E$, and the integral-image proof from pendT.Oc_K. It forwards $j,\mathrm{La},c',L',L'',i_0$ and the two lattice, index and edge hypotheses to admissible_general_lattice_tuple. `XEdge` supplies $g'$ for $L''$ and $h'$ for $L'$, and the source basis comes from exists_frm. The frame is fixed before $f$, the level, and the source vector. In the conclusion the factor $\prod_v p^{N'_v}$ is outside `kerF`, the length ratio inside `kerF`, and the target closure is `inLatC` for $L'$. See `src/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/LatticeShapeMiddleHolds.lean:16–28`, `src/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/FinalOf.lean:15–21` and `src/Formalism/SharpRestriction/GrowthBounds/FormalGroupSystem.lean:510–527,613–622`.

At the call that fills the eleventh conjunct of `admitted`, the series family parameter $F$ is `FrecG` with the local data of pendG. This is the family passed to `pendT` by its definition. The projection `ThF` uses the resulting normalized series family. The definition `thFOf` reindexes the variables of $F$ using `pos`, with the target and source coordinates in that order. The constructions `thGeo` and `thFN` act on that family before it is passed as ThF. In the pending structure `DelF` is `delF` and `len` is the lattice length used above. See `src/Formalism/LocalToGlobal/InertKernelTheory/StatementAdmAt.lean:21–27`, `src/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AdmissibleEntriesOfKernelLaw.lean:62–69`, `src/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/InvarianceIffAdditiveMapsExist.lean:54`, `src/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/ConditionIffAdditiveMaps.lean:38–43`, `src/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/InvarianceRepresentativesTrivial.lean:308–310,396–399,431–434` and `src/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/WittFractionAlgebraCp.lean:53–60,69–74`.

In `entry_mem`, the source tuple is the class representative $\mathrm{La}(x,y)$ and the source vector is the value of $G$ there, integral by mem_Int_iff. The series passed to the frame witness is $f=\mathrm{ThZA}(\mathrm{ThA}(j,\mathrm{La}(x,y),(c',L''),\varphi))$. `ThZA` substitutes `coordZA` into the actual kernel series and `EntB` supplies all column and frame coefficient bounds. The subsequent `linSub` is the frame substitution. The identity `ThF_frm` identifies its result with `ThF`, so `adm7` bounds the summand ker. The production proof `thF_frm` first composes the substitutions so that `coordZA` after `invF` yields `linI` on each variable, and `linF` composed with `linI` yields the original variable. Substitution by the resulting identity leaves the full series intact. See `src/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SubstZOfXCoordZA.lean:266–281`. The class-weight denominator is a separate operation controlled by `wt_inv` and `inLatC_smulC`, costing at most $d_G(j)$. See `src/Formalism/SharpRestriction/GrowthBounds/FormalGroupSystem.lean:384–394,464–470,515–520` and `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/KernelSumOfClassData.lean:206–239`.

**Reading boundary.** The highest-weight Fock formula behind `pairing_even_holds` and the generic invertible-matrix identity `pairO_inv` behind `pairing_odd_holds` are [Lean] inputs here. The odd supplier proves the identity over the fraction field of a generic polynomial matrix, descends it by injectivity, and then specializes the entries to the given array. This specialization works even for singular arrays. The matrix inverses used in the changed pairing belong to the frames. At the arithmetic boundary the site data supply `setting.frob`, `setting.ι_comp`, `setting.p_unif` and std.two_r. Their construction, `FrecG`, `descent_core` and the geometric production of `CM2` retain the [Lean]/[Open] scope of the selection-service manuscript. The pairing tests pass to `tgt_abs` in [§8.4.8](#848-from-target-pairings-to-the-lattice-bound). See `src/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean:481–526` and `src/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/SumIccEqRange.lean:131–139,161–168,197–218,233–242`.

LUMI records the jet-bound and chain-accumulation outlines and its reading of the gain identity [Community]. [LUMI, fixed revision, lines 149–158](https://github.com/aapolipponen/rh-lean-check-lumi/blob/c6d0e2bc06/docs/04-chain-and-one-half.md#L149-L158).

All Lean locations in this subsection refer to [archive A2](../sources/SOURCES.md#a2), SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`.

[Publication source map](../sources/SOURCES.md#ch08-frame-target-second-gauss-sources)

### 8.4.8 From target pairings to the lattice bound

The estimate in [§8.4.7](#847-frame-changes-and-integral-normalization-in-local-interpolation) controls scalar tests of a polynomial output. The next step
asks whether the output belongs to a specified target lattice ball. This
requires two pieces of information. The output must lie in the correct
rational span, and the tests must recover its coordinates in the integral
lattice. A common scalar in the Fock pairing matters when its valuation is
positive.

**Example (a target frame and a boundary coordinate) [Expository].**
Work over $O=\mathbb Z_{(5)}$, $K=K_c=\mathbb Q$, with one block in the
degree-one model of shape $(1,0)$. Write $x_1,x_2$ for the variables of the
first column. The integral Weyl and dual Weyl lattices in this model both have
basis $x_1,x_2$, and their Fock matrix is the identity. With
$H=\operatorname{diag}(5,1)$ the target generators become $x_1/5,x_2$,
while the tests become $5x_1,x_2$. For $y=5x_1+125x_2$, the two readings are
$25$ and $125$. Thus the minimum coordinate valuation is exactly $2$, and
$y$ belongs to the radius-$5^{-2}$ ball. The coefficient $5$ of $x_1$ in the
ambient monomial basis would give the wrong target level.

**Example (a Fock scalar of positive valuation) [Expository].**
Use the one-variable, weight-five model over the same ring, with identity
frame. The generator and integral test are both $x^5$, and their pairing is
$5!=120$. At level $g=1$, $y=5x^5$ gives $600=120\cdot5$ and lies exactly on
the boundary. For $y=x^5$, the raw pairing $120$ is divisible by $5$, but
the normalized reading is $1$, of valuation zero. The test at level $1$
requires a pairing in $120\cdot5O$. Both polynomials are already in the
rational span.

**Definitions (the target ball and its scalar tests).**

Let $O$ be a principal ideal domain with characteristic-zero fraction field
$K$, and let $K_c/K$ be a field extension. Use finitely many blocks $b$
of square matrix variables with injective joint renaming $r_b$ into the
target variables. For each block use an antitone highest weight $\nu_b$,
the integral Weyl module $D_b$ and the integral dual Weyl module $D_b'$,
both embedded in the polynomial ring over $K$. Let $W_b$ be the rational dual
Weyl space. Write $R(A)$ for the row action and $H_b$ for an invertible target
matrix over $K$. The pulled-back lattice is
$\Delta_b=\{F:R(H_b)F\in D_b\}$, the archive's `deltaL`. In what follows,
scalar extension of polynomials to $K_c$ is implicit.

Given an additive subgroup $M$ of $K_c$, write $\mathcal L_H(M)$ for the
additive subgroup generated by the products $a\prod_b r_b(F_b)$ with
$a\in M$ and $F_b\in\Delta_b$. The local choice $M=M_g$ is `MG`, the set of
coefficients satisfying `geX`. For every integer $a$ and positive integer
$d$ with $a\le gd$, a coefficient $u$ in $M_g$ must have
$u^d p^{-a}\in O_c$, where $O_c$ is the given valuation subring of $K_c$.
Multiplication by an element of $O_c$ preserves this property by taking the
$d$th power. For addition, when both terms are nonzero the valuation-ring
condition makes one a multiple of the other by an element of $O_c$, so the
sum is an integral multiple of one of the terms. The case of a zero summand
is immediate. If $O_c$ comes from a real valuation with $v(p)=1$, the
condition is equivalent to $v(u)\ge g$ by density of the rationals.
In this situation the ball below is the one defined by the maximum absolute
value of the coordinates in the pulled-back product basis. The source uses
the power tests, which also specify the bound without choosing a real
valuation on the abstract coefficient field.

**Lemma (the normalized block duals) [Lean, read].**
Assume the finite semistandard basis for $D_b'$, Weyl inclusion over $O$ and $K$, Weyl equality
over $K$, base change for the Weyl generators, nondegeneracy of the Fock
form on $W_b$, and the integral dual-Weyl criterion `Top.dualWeylIn`.
There is an $O$-basis $e_{b,i}$ of $D_b$ spanning $W_b$ over $K$ and a family
$e'_{b,i}\in D_b'$ with pairings
$\langle e_{b,i},e'_{b,k}\rangle=C_b\delta_{ik}$, where
$C_b=\langle \mathrm{hw}_{\nu_b},\mathrm{hw}_{\nu_b}\rangle$.

*Proof.* The Weyl module lies in the finite integral dual Weyl module and is
torsion-free in the ambient polynomial space, so it is finite free over
the principal ideal domain. Its basis remains independent over $K$ by
clearing denominators. Weyl generators over $K$ come from integral
generators by base change, and Weyl equals dual Weyl over $K$, so the basis
spans $W_b$. Take its ordinary Fock dual $d_{b,k}$ in $W_b$ and put
$e'_{b,k}=C_bd_{b,k}$. Pairing with any $P\in D_b$ gives $C_b$ times the
$k$th integral coordinate of $P$. The integral dual-Weyl criterion puts
$e'_{b,k}$ in $D_b'$. This is the construction `dual_bases_holds`. The
highest-weight norm supplier `Top.hWNorm` gives a positive natural number
for $C_b$, hence its image is nonzero and commutes with scalar extension.
$\square$

**Theorem (conditional target comparison) [Lean, read].**
Keep the block hypotheses of the lemma and the row stability of $W_b$.
Put $C=\prod_b C_b$. Suppose $y$ belongs to the $K_c$-span of products
$\prod_b r_b(F_b)$ with $F_b\in W_b$. If for every $Q_b\in D_b'$ the Fock
pairing satisfies
$\langle y,\prod_b r_b(R(H_b^{\mathsf T})Q_b)\rangle\in C M$,
then $y\in\mathcal L_H(M)$. If $M$ is stable under $O$-multiples and
the integral standard-monomial span theorem applies, it is sufficient to test
the bideterminants of a single prescribed list of column heights in each
block, with shape $\nu_b$. The prescribed heights may include zeros.

*Proof.* Row stability and invertibility let us first apply $R(H_b)$ to
each rational factor, then expand in the basis from the lemma and apply
$R(H_b^{-1})$ back. By distributivity in the blocks and scalar extension, this
gives $y=\sum_i u_i E_i$, indexed by tuples of basis indices, where
$E_i=\prod_b r_b(R(H_b^{-1})e_{b,i_b})$. Define
$E'_k=\prod_b r_b(R(H_b^{\mathsf T})e'_{b,k_b})$. The Fock transpose rule
moves the inverse row action to the second argument where it cancels the
transpose action. The Fock product rule then gives
$\langle E_i,E'_k\rangle=C\delta_{ik}$. Indeed the joint renaming distinguishes
all tuples of monomial exponents and the factorial weights multiply on
disjoint variable sets. A differing block index therefore gives a zero
factor, and identical tuples give $C$.

By bilinearity the reading on $E'_k$ equals $Cu_k$. By hypothesis the same
reading equals $Ca$ for some $a\in M$. Cancel $C$ in $K_c$ to get $u_k=a$.
Each factor of $E_i$ before renaming lies in $\Delta_b$, since applying
$R(H_b)$ gives the integral basis element. Each term in the expansion is
therefore a generator of the ball. In particular the $E_i$ are independent,
as pairing a zero combination with the $E'_k$ forces all its coefficients to
vanish. Conversely, each $F_b\in\Delta_b$ has integral coordinates in the
pulled-back basis. Expanding any generator gives coefficients in $M$ when
$M$ is stable under $O$-multiples. This proves the coordinate description
for $M_g$. The cancellation
uses exactly $C\ne0$, so it also applies when $C$ is a nonunit in $O_c$.

For the restricted tests, consider the polynomials whose pairing with $y$
belongs to $CM$ after scalar extension. They form an $O$-submodule by
bilinearity and the assumed $O$-stability. In each block the integral span
theorem expresses $Q_b$ by bideterminants of shape $\nu_b$. Taking
coefficients to $K$ commutes with minors by the determinant formula.
The entry of the shape at row $t$, counted from $1$, counts columns of
height at least $t$. Subtract consecutive counts to recover the
multiplicity of each positive height. Thus every such bideterminant can
be written using the prescribed list by moving the column selections
along height-preserving bijections and using the empty determinant $1$
at height zero. Row action and renaming are linear, and multiplying the
block expansions gives the required pairing condition for all $Q_b$.
$\square$

**The frames that occur in the kernel.**

**Corollary (local comparison on a Hecke edge) [Lean, read].**
Take the actual system $X$ with `XShape`, `XBrS`, `XBrT`, `XInj`,
`XSpanN`, `XMid`, `XUnit` and `XEdge`, with the valuation ring above
containing the image of $O=X.G.O$. Fix $j<X.\mathrm{mm}$, a lattice source $\mathrm{La}$,
the next component $c'$, a lattice tuple $L'$, and a tuple $L''$ equal to
$L'$ on index-zero components and related by the required positive-index
edges on the others. The place indices $i_0(v)$ lie in the allowed range
$i_0(v)\le r$. There is a frame $\phi$ for $(\mathrm{La},(c',L''))$,
chosen before the series, source vector, and bound. For every series $f$
whose tested coefficients of every $\operatorname{applyD}(X.PI(j,I,i_0),f)$
are in $M_g$ at a real level $g$, and every $G$ in the source tuple lattice, one has
$$(\prod_v p^{N'_v})\,
  Y.\mathrm{kerF}(j,\mathrm{La},(c',L''),\operatorname{linSub}(bc(\phi),f),G)
 \in \mathcal B_Y(j+1,g,L').$$
Here $\mathcal B_Y(j+1,g,L')$ denotes the ball defined by `inLatC`.
The exponent $N'_v$ is `Nprime` at step $j+1$ and index $i_0(v)$.
The model $Y$ is the actual pending model `pendT`.

*Proof.* The edge input supplies the target part $g'$ of $\phi$ at $L''$
and a frame $h'$ at $L'$. It makes their block matrices satisfy
$H_b=m_F(h'_b)=m_F(g'_b)D_b^{\mathrm{edge}}$, with
$D_b^{\mathrm{edge}}$ the `DgX` matrix. Choose the source part of $\phi$
from a frame for the source and $L'$. Write $s'=s_X(j+1,h')$ for the
product of determinant characters at the destination. It is nonzero.
The edge identity expresses it using the matrices $m_F(g'_b)D_b^{\mathrm{edge}}$
that occur in the tests. Let $S_1$ be the product of the gain and the ratio of
length powers,
$$S_1=\left(\prod_v p^{N'_v}\right)
 \frac{\prod_v p^{\mathrm{vm}(v,j+1)\mathrm{len}(v,j,\mathrm{La}.2)}}
 {\prod_v p^{\mathrm{vm}(v,j+1)\mathrm{len}(v,j+1,L'')}}.$$
Put $P=\mathrm{delF}(j,G,\operatorname{linSub}(bc(\phi),f))$.
The theorem is applied to $y=(S_1/s')P$.

Here `xSpan` supplies the rational span independently of the coefficient
bound. Its proof tests by a linear functional annihilating the target
span and uses the source interpolation with coefficient subgroup zero.
The normal-form image condition `XSpanN` annihilates the source generators
under this functional. Source branching extends the vanishing to every
integral $G$, which rules out a separating functional. The target shape
`nuT` is antitone and is the shape of the prescribed column heights
`szT`: on the even branch these are the column heights themselves, and on
the odd branch they are the complementary heights. The shape identity
also identifies `nuT` with the weight of the target lattice at step $j+1$.

For injective column selections `xPair` evaluates the normalized pairing
with $y$ as a scalar in $M_g$ times $C$. The source interpolation uses the
coefficient bound after multiplication by the integral scalar from
`XUnit` and the sign from `XMid`, as shown in [§8.4.7](#847-frame-changes-and-integral-normalization-in-local-interpolation). A repeated selection
in a column gives a repeated row in the initial minor and hence a zero
product and a zero reading. These are all the prescribed tests, so
`tgt_bidet` places $y$ in $\mathcal L_H(M_g)$.

For each generator of this ball, `XBrT` puts
$s'\prod_b r_b(F_b)$ in the actual tuple lattice at $L'$. Multiplying by $s'$
commutes with the coefficient $a\in M_g$ and extends by addition and
negation to the whole ball. On $y$ this multiplication cancels $s'^{-1}$
and gives $S_1 P$. The length ratio in $S_1$ is the ratio in
`kerF`. This is the claimed ball inclusion. In `pending_tuple_admissible`
the coefficient field and valuation subring are those of the pending
$\mathbb C_p$ model, and `geX` and the target closure become `geC` and
`inLatC`. $\square$

**Consumption by the whole kernel and the low-term bound.**

The producer `admissible_general_of_kernel_law` inserts `pending_tuple_admissible` into the packet alongside the supplied kernel laws and signature matching. In `entry_mem`, `adm7` is taken from the eleventh conjunct of `admitted`.
`ArchimedeanSignatureMatching` supplies the class-sum description, using
the ordinary sum before the last step and the supplied last-step class data
there. For every source in this sum, the edge relation ensures that $L''$
is a lattice tuple. The actual series passed to the frame-specific
conclusion is `ThZA (ThA … φ)`, and `EntB` supplies its coefficients at
level $g$ in that frame. The chain input in `Int` supplies an integral
local $G$. The identity `ThF_frm` replaces the substituted series by
`ThF`, so the comparison bounds the normalized actual local kernel
`ker` in the ball at $L'$.

Addition preserves the ball. For each class weight $N$ the hypotheses give
$0<N$ and $v_p(N)\le d_G(j)$. With the common integral scalar $c_K$, one has
$p^{d_G(j)} c_K/N\in O_c$. Thus multiplying a class contribution at level
$g$ by $c_K/N$ puts it at level $g-d_G(j)$. This loss enters after target
comparison. Descent gives the actual entry of the scaled lattice with
exponent $\lceil e_O(g-d_G(j))\rceil$. The equivariance and finite Hecke
neighbor sum in `formB_of` give the same bound for `FormB`.

The statement `LowTermBound` uses further inputs. In the positive
ramification branch `lift_bound_of_integrality` passes `FormB`,
the whole-kernel entry estimates `EntCondition`, the alternate-expansion
result `Conclusion4`, linearity and integral preservation under the
auxiliary operations to the chain induction. On generators of `Iprod`,
the induction composes the selected one-step estimates. At a place in the
generator's selected subset, a step uses the alternate branch when
$G_n(v,k)-PR_n(v,k)\ge G_{0n}(v,k)$. Its gain before the alternate-branch
cost is $G_n(v,k)$, with actual cost $X.\mathrm{Conclusion}_2(v,k)\le PR_n(v,k)$.
Otherwise the step uses $G_{0n}(v,k)$. At each step the lattice estimate
spends $d_G(j)$, and the induction carries the real cumulative level to
the corresponding ceiling exponent. The
comparison in `basic₂` charges each omitted selected place against its
initial $S(v)$ allowance. With the four hypotheses on $G_n,G_{0n},PR_n,S$
in [§8.4.5](#845-from-the-single-kernel-expansion-to-the-low-term-lattice-bound-lowtermbound), the resulting terminal level is
$$
\sum_{k=1}^{m}
  \left(\sum_{v\in VV}\max(G_n(v,k)-PR_n(v,k),G_{0n}(v,k))
       +\sum_{v\notin VV}G_{0n}(v,k)\right)
   -\sum_{j=0}^{m-1}d_G(j).
$$
The packet proof treats $e_O=0$ separately with
`low_term_bound_of_eO_eq_zero_of_aux0` and `form_valuation_of_bound`.
It then installs the low-term estimate as the final field of
`Conclusion₂`. The target comparison supplies the conversion from the
entry bounds to the lattice at each step. The numerical gains and the
geometric production of the entry bounds remain separate hypotheses in
this derivation. [§8.4.9](#849-the-second-gauss-bound-and-the-even-position-loss) follows the second Gauss estimate into the entry condition used here.

**Source map.** All paths are relative to the extracted root of [A2](../sources/SOURCES.md#a2),
SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`.

| Step | Archive location |
|---|---|
| Normalized coordinates and target reconstruction | `src/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/FockRSmulLeft.lean:11–64,78–177,192–201` |
| Integral Weyl basis and normalized Fock duals | `src/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/PolyKTorsionFree.lean:17–40,44–124` |
| Product pairing and multilinear span | `src/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/CoefficientProductHolds.lean:15–94`, `src/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/InterpolationHolds.lean:33–70` |
| Prescribed bideterminants and their reordering | `src/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/TgtBidet.lean:20–74`, `src/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/ShapeEvenHolds.lean:133–152,158–223` |
| Coefficient ball, rational span and local tests | `src/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/GeXZero.lean:9–52`, `src/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/HinjX.lean:19–60`, `src/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/NuTAntitone.lean:17–99` |
| Two frames and packaging | `src/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/NumericalIdentityScalar.lean:76–84`, `src/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/XFacts.lean:46–76`, `src/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/AdmissibleGeneralLatticeTuple.lean:17–80`, `src/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/FinalOf.lean:15–21`, `src/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/LatticeShapeMiddleHolds.lean:26–28` |
| Integral weight shift | `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/InLatCSmulC.lean:14–27,105–123` |
| Actual pending model, kernel and chain | `src/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AdmissibleEntriesOfKernelLaw.lean:62–73`, `src/Formalism/SharpRestriction/GrowthBounds/FormalGroupSystem.lean:515–527,613–622,708–716`, `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/KernelSumOfClassData.lean:178–239,255–277`, `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/LiftBoundOfIntegrality.lean:103`, `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/PrvAndKernelCommutationUpToUnitsOfRests.lean:80–108` |

**Reading boundary.** The block comparison uses the graded Weyl inputs
`sSBasis`, `weylLeDual`, `sw_weyl_eq`, `Top.nondegK`,
`Top.dualWeylIn`, `Top.hWNorm`, the Fock row-action and base-change
identities, and `standardMonomialSpanDomain`
(`src/Formalism/GradedWeylDivisibility/FinalC.lean:37–38`).
Their deeper proofs are [Lean] inputs here. The local conclusion uses the
named shape, branching, disjointness, span, frame-pairing, scalar and
edge suppliers in `pending_tuple_admissible`. The geometric construction
of the joint site, `FrecG`, `CM2`, the kernel laws and the other conjuncts
of `admitted` retain the named scope of the formal-group and selection-service inputs. In particular the
highest-weight Fock pairing and `pairO_inv`
(`src/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean:374`),
and the descent proof `descent_core`
(`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/DescentCore.lean:98`)
are named inputs. The LUMI guide gives community context for the jet
estimate and induction over the chain. [LUMI, lines 149–158](https://github.com/aapolipponen/rh-lean-check-lumi/blob/c6d0e2bc06ae4562d6656c6ef118739670d19eeb/docs/04-chain-and-one-half.md#L149-L158)

[Publication source map](../sources/SOURCES.md#ch08-frame-target-second-gauss-sources)

### 8.4.9 The second Gauss bound and the even-position loss

**Motivation [Expository].** The comparison in [§8.4.8](#848-from-target-pairings-to-the-lattice-bound) needs coefficient bounds for the local tests. A determinantal jet tests a formal kernel against a product of minors. The second bound on the unshifted jet uses a common degree budget for paired top terms and single terms starting at even positions. The single terms starting at odd positions have their own bound, which combines a top-degree constraint with the capacity of the residual minors. This second estimate supplies a zero-index alternative in the entry condition for the lattice chain.

**Examples [Expository].** Work over $K=\mathbb Q_5(\pi)$ with $p=5$, $\pi^{24}=5$, $v(5)=1$, and the radius-one Gauss valuation, the minimum coefficient valuation. Take $S=TT=\mathbb Z/2$ and $r_0=r_1=1$, suppressing the two singleton indices in $Y_s,Z_s$. In both examples the scaled input $F(Z)=\mathrm{Th}(\pi Z)$ is integral. This gives the kernel class condition with $U_0=F$ and $U_i=0$ for $i>0$.

1. For one height-one column at the odd site the operator is $Y_1 Z_1$. Take $\mathrm{Th}=\pi^{-1}Z_1$. The scaled jet is $Y_1$, of Gauss valuation $0$, and the unscaled jet is $\pi^{-1}Y_1$, of valuation $-1/24$. The top count is one, the residual capacity is zero, and the common logarithmic loss is $2$. The first bound omits shift $1$ and gives $1/120-2$, while the second gives $5/24-2$, an improvement of $1/5$.
2. For two height-one columns at the even site the operator is $Y_0^2 Z_0^2$. Take $\mathrm{Th}=5\pi^{-2}Z_0^2$. The factorial pairing gives $10Y_0^2$ on $F$ and $10\pi^{-2}Y_0^2$ on $\mathrm{Th}$, of Gauss valuations $1$ and $11/12$. The top count is two, the residual capacity is zero, and the logarithmic loss is again $2$. The first threshold is $2/120-2$ and the second is $10/24-2-2=-43/12$. The first gives the stronger bound here.

**Definitions.** Let $p>2$ be prime and let $K$ be a characteristic-zero ultrametric normed field with $|p|=p^{-1}$. Put $v(x)=-\log_p|x|$ for nonzero $x$ and $v(0)=+\infty$. Let $S=\mathbb Z/(2\nu)$ with $\nu>0$, and fix $TT\subset S$. Write $O$ for its odd sites and $V=TT\setminus O$. Parity uses the least nonnegative representative. At site $s$ take $\mathrm{colN}(s)$ minors. Minor $c$ has height $q_{sc}\le r_0$, uses the first $q_{sc}$ rows of the matrix with entries $\sum_a Y_{sia}Z_{sab}$, and selects columns by $I_{sc}:\mathrm{Fin}(q_{sc})\to\mathrm{Fin}(r_1)$. The frame variables $Y$ are independent. The jet $J(H)$ pairs this product with $H$ in the kernel variables $Z$ by matching monomials and multiplying their coefficients with the coordinate factorials.

The top factors are the height-one factors at sites in $TT$. Let $A_s$ be their number, $B_s$ the number of remaining factors at $s$, and $L_s$ the sum of the heights of those remaining factors. These are `alG`, `capG` and `lsG`. Write $d=\sum_{s,c}q_{sc}=\sum_s(A_s+L_s)$, $\rho=1/(p^2-1)$ and $\gamma=p\rho$. With $\ell(0)=0$ and $\ell(m)=1+\lfloor\log_p m\rfloor$ for $m>0$, the common loss is $\Delta=\sum_s(r_1\ell(A_s)+r_0r_1\ell(L_s))+\sum_{s\in TT}\ell(A_s)^2$.

For $t\ge0$ put $\delta_t=2t+1$, $a_{st}=A_s/p^{\delta_t}$ and $m_{st}=\min(a_{st},B_{s+\delta_t})$. Site indices are taken modulo $2\nu$. Let $D_s$ be the set of least nonnegative representatives of $s'-s$ for the opposite-parity sites $s'\in TT$. The two thresholds are
$G_1=\sum_{s\in TT}\sum_{t\ge0,\ \delta_t\notin D_s}(a_{st}-m_{st})-\Delta$
and
$G_2=\gamma\sum_{s\in TT}A_s-\sum_{s\in O}\sum_{t\ge0}m_{st}-\Delta-\sum_{s\in V}A_s$.
In $G_1$ exclusion is tested against the natural number $\delta_t$. A larger shift congruent to an excluded representative can still contribute. Each sitewise series is dominated by $\sum_t a_{st}=\gamma A_s$. The formulas are `excessGain` and `gainG` minus the even top count, respectively.

For coordinates $(a,b)$, the formal series `sPos` at $s$ is
$H_s(Z;a,b)=\sum_{l\ge0}(-1)^l Z_{s-2l,a,b}^{p^{2l}}$. The class reference
series is $hhS(p,u)=\sum_{s,a,b}u_s H_s(Z;a,b)^pH_{s+1}(Z;a,b)$. These
sums are taken coefficientwise. See `CyclicPowerClassOfExpEquiv.lean:81–87`.

**Theorem (the second unshifted Gauss bound) [Lean, read].** Suppose $\pi^{p^2-1}=p$ in $K$, $|u_s|\le1$, and $F(Z)=\mathrm{Th}(\pi Z)$ belongs to `InClass` for $(p,hhS(p,u))$. In this class each degree-$m$ coefficient agrees with that of $\sum_{i=0}^m p^{-i}hhS^i U_i$ for a family of integral series $U_i$. Then $v([Y^n]J(\mathrm{Th}))\ge G_2$ for every frame coefficient. The scaled estimate is $v([Y^n]J(F))\ge G_2+\rho d$. The first Gauss bound, `kernel_a_one_generic` (`EGaussK.lean:213–214`), gives the bounds with $G_1$ on the same inputs. Its proof is in the separate first-bound manuscript (§8.4.5.1). Both apply, so the unscaled threshold can be taken to be $\max(G_1,G_2)$.

**Lemma (even top degree and odd residual capacity) [Lean, read].** Write $e(s,b)$ for the number of top factors at site $s$ using column $b$. For a nonzero entry, take the finite `EntryStar` witness from the separate finite-jet manuscript (§8.4.5.2) with paired multiplicities $\alpha_\phi$ and single multiplicities $\beta_{s,t,b}$ for $0\le t<E$. Put $i_{st}=\sum_b\beta_{s,t,b}$, with $i_{st}=0$ for $t\ge E$. Then
$\sum_\phi\alpha_\phi+\sum_{s\in V}\sum_t i_{st}\le\sum_{s\in V}A_s$
and $i_{st}\le m_{st}$.

**Proof.** A paired term $\phi=(x,h,k,a,b)$ uses two top slots in column $b$, at sites $x-2h$ and $x+1-2k$, with positive degree costs $p^{1+2h}$ and $p^{2k}$. When $\alpha_\phi>0$, both sites lie in $TT$. Their difference is odd, and reduction modulo $2\nu$ preserves parity. Thus exactly one lies in $V$. A single term $(s,t,b)$ uses $p^{\delta_t}$ degrees in the top slot $(s,b)$ and its source belongs to $TT$ when its multiplicity is positive. The witness bounds the combined top consumption at each slot by $e(s,b)$. Sum over all even top slots. Each paired occurrence and each even-source single occurrence contributes at least one unit. Reordering the finite sums yields the first inequality.

For fixed $(s,t)$, retain only the contribution from $(s,t,b)$ in the top inequality for $(s,b)$ and then sum over $b$. This yields $p^{\delta_t}i_{st}\le A_s$. The corresponding low directions are at the single site $s+\delta_t$ in their respective columns $b$. They share the vector with entries $\xi_{sa}^{p^{\delta_t}}$, where $\xi_{sa}=Y_{s0a}$ after evaluation at the Gauss point. In the Hasse translation, a residual minor at another site is independent of these direction parameters. A minor at the target site has degree at most one in them. Each perturbed column gains a scalar multiple of the same row-evaluated vector. Two replacement columns are proportional, even with other translation parameters present. The conclusion also holds for repeated column indices and empty determinants. Distributing the Hasse orders over the product now gives zero whenever this family has more than $B_{s+\delta_t}$ hits. This is `HitsCapPos`. The witness has a nonzero coefficient in that translation, giving $i_{st}\le B_{s+\delta_t}$. Division by the positive $p^{\delta_t}$ and the capacity inequality give the minimum. For $t\ge E$ the inequality follows from nonnegativity.

**Proof of the theorem.** Evaluate the frame at the radius-one Gauss point in $K(Y)$ with the multiplicative norm $\|P/Q\|_{\mathrm G}=\max_n|[Y^n]P|/\max_n|[Y^n]Q|$ for $Q\ne0$. This gives the maximum of the coefficient norms. Constants embed isometrically, and each frame variable has norm one. Group the height-one factors in $TT$ as powers of the forms $\sum_a \xi_{sa}Z_{sab}$, and leave the remaining minors as factors indexed by the residual columns. This is the operator identity of `EGauss.struct`. The scaled series maps coefficientwise to the Gauss field. The integral coefficient series $U_i$ stay integral and $hhS$ maps to the series for the mapped parameters, so the class condition is preserved. The top exponents vanish outside $TT$, the row vectors are integral and the three entry statistics equal $A_s,B_s,L_s$. The entry therefore meets `EntryHyp`.

A zero entry satisfies the estimate. For a nonzero entry, `EntryStar` gives valuation at least
$W=\gamma\sum_{s\in TT}A_s-\sum_\phi\alpha_\phi-\sum_{s,t}i_{st}-\Delta+\rho d$.
The support and regrouping of the single terms give the indicated sum. The even budget pays the paired multiplicities and the even-source single multiplicities at once. The odd-source multiplicities are bounded by $\sum_{s\in O}\sum_{0\le t<E}m_{st}$. Each $m_{st}$ is nonnegative and at most $(A_s/p)(p^{-2})^t$. Since $p^{-2}<1$, the full series converges and bounds the finite sum. The inequality $W\ge G_2+\rho d$ is the calculation in `cappedGainSubLE` that yields `EntryCappedBound`. Taking each coefficient's norm below the evaluated Gauss norm gives `gauss_a_two_generic`.

The determinant expansion is homogeneous of degree $d$ in $Z$. In the factorial pairing every coefficient of $F$ that is used has therefore acquired the same multiplier $\pi^d$. Hence $J(F)=\pi^dJ(\mathrm{Th})$. The relation on $\pi$ gives $|\pi|=p^{-\rho}$. Dividing by its positive $d$th power removes exactly $\rho d$ from the threshold. This proves `kernel_a_two_generic`.

**Equality and failure of the class premise [Expository].** If $TT$ consists only of odd sites, $D_s$ and $V$ are empty and the identity $\sum_t a_{st}=\gamma A_s$ gives $G_1=G_2$. In the first calculation above, replacing $\mathrm{Th}$ by $5^{-3}\pi^{-1}Z_1$ gives valuation $-3-1/24<G_2$. The scaled linear coefficient is nonintegral. Each term of $hhS$ is a product of two positive-degree series, so a degree-one coefficient in the class comes from the integral $U_0$.

**Corollary (the branch used in the lattice bound) [Lean, read].** Fix the admitted packet $D,X,Y$, a place $v$, and $j<X.\mathrm{mm}$. In `ea_A2U` the field is the extension $K'$ of `ea_NormExt`, with `vp` as $\pi$. The dimensions are $\nu=X.G.P.n'(v)/2$, $r_0=NN(X.G.P.m,X.t,j)$ and $r_1=NN(X.G.P.m,X.t,j+1)$. The equivalence `ea_e` sends the place's top set to $TT$ and transports $u$ by precomposition with its inverse. The counts and heights come from `nuv` at coordinate $1$ and `colHt` at level $j+1$. The map `ea_Ic` selects the given column indices at this place. The series input is $\mathrm{Th}=\mathrm{resV}(\mathrm{ea_eps},F_{\mathrm{loc}})$. In the norm test $F_{\mathrm{loc}}$ is the scalar extension of the theta-coordinate series of $\exp(-Y.\mathrm{PhAt}(j,v))U$, with $U$ integral in parameter coordinates. The class premise comes from `ea_RestSU` and is transferred to the scaled restriction by `ea_BrClass`. At this call $5\le p$ implies $2<p$.

The test applies to the unweighted `PIv`. For each coefficient of `applyD`, `ea_BrJet` gives zero or an equal coefficient of $J(\mathrm{Th})$. In the nonzero case `ea_BrNum` identifies the first threshold with $X.\mathrm{g0v}(v,j+1)$, the unshifted `gainG` with $X.\mathrm{gv}(v,j+1)$, and the even top count with $X.\mathrm{alEven}(v)$. Thus `ea_A2U` calls `ea_lowN` with $g=X.\mathrm{gv}(v,j+1)-X.\mathrm{alEven}(v)$. The zero coefficient satisfies the same norm inequality. The test commutes with scalar extension. The valuation ball cuts out $Y.Oc$ on the original coefficient field. If $b>0$ and $a/b\le g$, a coefficient $x$ with $|x|\le p^{-g}$ has $|x^bp^{-a}|\le p^{a-bg}\le1$. This proves `geC` and then `LowAt` at $g$, the assertion `PlacewiseLowerBoundEvenShift` supplied by `second_lemma_place_bound`.

Fix $j$ and the indices $i_0(v)$ and rational thresholds $g_P(v)$ in `EntCondition`. The premises `PlaceB` give three cases. At index zero with a supplied `LowAt`, use that premise. At index zero with $g_P(v)\le X.\mathrm{gv}(v,j+1)-X.\mathrm{alEven}(v)$, use the second bound and monotonicity. In both cases `PIvS` at zero equals `PIv`. At $1\le i_0(v)\le X.G.P.r$ with $g_P(v)\le X.\mathrm{gv}(v,j+1)$, use the separate `RestBU`. These placewise estimates are the inputs to `RestPlaces`, which gives `EntB` at $\sum_v g_P(v)$.

In `rests` this route supplies `R.Ent`. The first bound supplies `R.U2` through the first place theorem. In the positive-ramification case the packet proof invokes `lift_bound_of_integrality` with `R.Ent`, `FormB`, the alternate-form data `Conclusion4`, the fraction-field and nonvanishing premises, the linearity and commutation package, and initial-lattice stability under `yv`. To see where the loss is paid, take the selected list $B$ at a step of `main_ind` and put $g_P(v)=G_n(v,j+1)$ on $B$ and $g_P(v)=G_{0n}(v,j+1)$ elsewhere. On expanding the correction operators, a summand at a selected place has Hecke index $i_0(v)=r-l$. Index zero occurs at $l=r$, where the coefficient has valuation at least $X.\mathrm{alEven}(v)$. Let $A=\sum_{v\in B,\ i_0(v)=0}X.\mathrm{alEven}(v)$. The product scalar has valuation at least $A$ by `Zop_gen` and `ZL_mem`. In `ZL_bound` use $g_Q(v)=g_P(v)-X.\mathrm{alEven}(v)$ on those zero-index selected places and $g_Q(v)=g_P(v)$ elsewhere. The numerical zero-index alternative applies because $G_n(v,j+1)\le X.\mathrm{gv}(v,j+1)$. Unselected places have index zero and use the supplied baseline. The $g_Q(v)$ may be real. For any strict target below their sum, choose rational thresholds just below each $g_Q(v)$, keeping their sum above the target. Monotonicity retains the local tests and `EntCondition` applies. The lattice bound uses the ceiling of the gain times the ramification index, so a sufficiently small shift down preserves that ceiling. This is the passage through `ent_strict` and `formB_lim`. After the lattice comparison the summand has threshold $\sum_v g_P(v)-A-X.dG(j)$ before the scalar. Multiplying by the scalar restores $A$. The valuation inequality is preserved under integral linear combinations, so the entire step has threshold $\sum_v g_P(v)-X.dG(j)$. The commutation in `main_ind` then subtracts the penalty for $B$. The baseline `LowAt` and the gain, penalty and slack conditions are further premises of `LowTermBound`. Under these conditions the induction adds the step gains, followed by the numerical comparison and ceiling in [§8.4.5](#845-from-the-single-kernel-expansion-to-the-low-term-lattice-bound-lowtermbound). The zero-ramification case uses `Conclusion0` and the absence of places at that index.

**Reading boundary.** The proof covers the second generic estimate from the finite entry witness and its direct use in the zero-index numerical branch. The positive-index hypothesis comes from `kernel_b_generic`. Its production, including `EntryB_of` and `BCore`, is developed in [§8.4.10](#8410-the-positive-hecke-index-and-the-weighted-gauss-bound). The named inputs here include `theorem_s_uniform`, the deeper supply of `restGc`, `KGLt.first_kernel_law_global_small` and `thetaLocalModels_of_splitUnramified_joints`. The finite entry witness is the named input `Top.entryStar` (`KOneConsequence.lean:39–41`). The first and second generic bounds concern the same jet. The production call here uses the second threshold in the numerical zero-index alternative.

**Sources.** [A2](../sources/SOURCES.md#a2) has SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. The LUMI guide identifies the first jet bound and the class and accumulation context [Community]. The polynomial Gauss norm is the finite case of Kedlaya's definition and multiplicativity lemma. [LUMI, lines 149–158](https://github.com/aapolipponen/rh-lean-check-lumi/blob/c6d0e2bc06ae4562d6656c6ef118739670d19eeb/docs/04-chain-and-one-half.md#L149-L158) · [Kedlaya, Tate algebras, pp. 1–2, Lemma 1(c)](https://kskedlaya.org/18.727/tate-algebras.pdf)

| Reading scope | A2 archive paths and lines |
|---|---|
| Definitions | `src/Formalism/GrowthSums/StatementA.lean:63–65,104–112`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/StatementAB.lean:95–101`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/StatementE.lean:93–120,153–184,201–211`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/StatementG.lean:19–29`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/StatementGK.lean:34–46,63–87`; `src/Formalism/SharpRestriction/GrowthBounds/FormalGroupSystem.lean:522–533,708–716`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/PlaceB.lean:27–28`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/OddLogRelation.lean:76–79`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/CyclicPowerClassOfExpEquiv.lean:81–87` |
| R3, even budget and saturation by capacity | `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/EntryATwoAndB.lean:17–168,220–266`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/MinorProdBlockDegree.lean:11–56`; `src/Formalism/GrowthSums/FactorialBaseGrowth/PathBasisOfCount.lean:10–37`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/KOneConsequence.lean:44` |
| R3, Gauss reduction and division by the uniformizer | `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/EGaussK.lean:16–32,38–101,103–144,158–164,188,199–204,216–217`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/EKernel.lean:18–84` |
| R3, place norm and entry consumers | `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaGeCOfNorm.lean:37–69,71–108,110–147,156–192,194–196,211–222`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/FirstTheoremPlaceBound.lean:17–26`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/AuxUOfFirstTheoremPlaceBound.lean:40–73`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/RestEntOf.lean:60–63` |
| R3, selected summand and chain consumer | `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/AofUpdate.lean:91–170,172–217`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/RamifiedLatticeOfChainEstimates.lean:46–94`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/YEPEComm.lean:127–185`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/LiftBoundOfIntegrality.lean:103–174`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/PrvAndKernelCommutationUpToUnitsOfRests.lean:80–105` |
| Named inputs, no new R3 claim | `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/EGauss.lean:111`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/FinsuppStepInduction.lean:227,746`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EbBrJet.lean:41`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaDegreeMapDomain.lean:162`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/GainOfCapacityLoss.lean:252`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/CommonEigenvectorThird.lean:21`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/EGaussK.lean:219–220`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/OmegaOfTraceDuality.lean:31–32`; `src/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/FirstKernelSmallOfFrameTwist.lean:124` |

[Publication source map](../sources/SOURCES.md#ch08-frame-target-second-gauss-sources)

### 8.4.10 The positive Hecke index and the weighted Gauss bound

The correction operator at a place uses Hecke index $i=r-l$ in its $l$th summand. At $l=r$, the scalar coefficient compensates the even-position loss of the unweighted jet in §8.4.9. At $l<r$, the weighted jet itself supplies the full threshold. The weight measures which columns a minor uses and depends on the parity of its site.

**Zero and first index [Expository].** Take $p=5$, $\pi^{24}=5$, $S=TT=\mathbb Z/2$, and $r _ 0=r _ 1=1$. Suppress the singleton row and column indices. With $u _ 0=1,u _ 1=0$, the lowest homogeneous term of $hhS(5,u)$ is $Z _ 0^5Z _ 1$ of degree six, since each $sPos$ starts with $Z _ s$ and its next possible degree is $25$. Set $F=hhS(5,u)/5$ and $\mathrm{Th}(Z)=F(Z/\pi)$. This gives the class condition with $U _ 1=1$ and every other $U _ m=0$. Take five height-one factors at the even site and one at the odd site, all using column $0$. The test is $Y _ 0^5Y _ 1 Z _ 0^5 Z _ 1$. Its factorial pairing with $F$ gives $(5!1!/5)Y _ 0^5Y _ 1=24Y _ 0^5Y _ 1$. Pairing with $\mathrm{Th}$ gives $24\pi^{-6}Y _ 0^5Y _ 1$ of Gauss valuation $-1/4$.

At $i=0$ the selected column set is empty and the weight is $1$. At $i=1$ the odd factor contributes one unit of exponent and each even factor contributes $1-1=0$. The coefficient becomes $120\pi^{-6}$, of valuation $3/4$. Here $A _ 0=5,A _ 1=1$, and $B _ s=L _ s=0$. The loss is $\Delta=(2+1)+(2^2+1^2)=8$. The second threshold is $6(5/24)-8-5=-47/4$ and the third is $6(5/24)-8=-27/4$. The actual valuation increases by one and the guaranteed lower bound increases by five. In the correction expansion these tests occur at $l=r$ and $l=r-1$, respectively.

**Definitions.** Retain the jet $J$, frame data, top counts $A _ s$, residual counts $B _ s$, residual heights $L _ s$, total degree $d$, and logarithmic loss $\Delta$ of §8.4.9. Write $O$ and $V$ for the odd and even sites in $TT$. Set $J _ i^{\mathrm{col}}=\lbrace b\in\mathrm{Fin}(r _ 1): b<i\rbrace $ and $k _ {sc}=\vert \operatorname{im} I _ {sc}\cap J _ i^{\mathrm{col}}\vert $. For minor height $q _ {sc}$ put
$E _ i=\sum _ {s\ \mathrm{even},c}(\min(q _ {sc},i)-k _ {sc})+\sum _ {s\ \mathrm{odd},c}k _ {sc}$.
Since $k _ {sc}\le\min(q _ {sc},i)$, the subtraction agrees with natural-number subtraction. An odd minor contributes the number of selected columns. An even minor contributes the shortfall from the maximum possible number of selected columns. Enlarging $i$ can redistribute the weight between the factors. With $\rho=1/(p^2-1)$, $\gamma=p\rho$, $\delta _ t=2t+1$ and $m _ {st}=\min(A _ s/p^{\delta _ t},B _ {s+\delta _ t})$, the full threshold is
$G=\gamma\sum _ {s\in TT}A _ s-\sum _ {s\in O}\sum _ {t\ge0}m _ {st}-\Delta$.
The target site is read modulo $2\nu$. This is `gainG`, and the second threshold is $G _ 2=G-\sum _ {s\in V}A _ s$.

**Theorem (positive-index Gauss estimate) [Lean, read].** Let $p>2$ be prime and $K$ a characteristic-zero ultrametric normed field with $\vert p\vert =p^{-1}$. Use the frame data of §8.4.9 with $\nu>0$, heights $q _ {sc}\le r _ 0$, and arbitrary column maps into $\mathrm{Fin}(r _ 1)$. Assume $\pi^{p^2-1}=p$, $\vert u _ s\vert \le1$, and $F(Z)=\mathrm{Th}(\pi Z)$ lies in `InClass` for $(p,hhS(p,u))$. Then for each $i\ge1$ and each frame coefficient $n$,
$v(p^{E _ i}[Y^n]J(F))\ge G+\rho d$ and $v(p^{E _ i}[Y^n]J(\mathrm{Th}))\ge G$.
The estimate on the underlying coefficient is therefore $v([Y^n]J(\mathrm{Th}))\ge G-E _ i$. At index zero §8.4.9 gives $G _ 2$. The class premise means that each coefficient of degree $m$ agrees with that of $\sum _ {k=0}^m p^{-k}hhS(p,u)^k U _ k$ for a family of integral series $U _ k$.

**Lemma (the entry payment) [Lean, read].** Group the top factors and let $e(s,b)$ count the factors in slot $(s,b)$. Let $Q$ be the product of residual minors, indexed by $c$ with site $s _ c$ and column map $I _ c$. For any column set $J _ 0$, define $P$ by two alternatives. The slot is even and $b\notin J _ 0$, or it is odd and $b\in J _ 0$. Put
$N=\sum _ {(s,b)\in P}e(s,b)+\sum _ {c:\thinspace s _ c\ \mathrm{odd}}\vert \operatorname{im} I _ c\cap J _ 0\vert $.
For a nonzero entry take the finite `EntryStar` witness of §8.4.5.2. Write $a=\sum _ \phi\alpha _ \phi$ for its paired count and $i _ {st}=\sum _ b\beta _ {s,t,b}$ for its single count, extended by zero outside the finite range. Then
$a+\sum _ {s\in V,t}i _ {st}\le N$ and $0\le i _ {st}\le m _ {st}$.

**Proof.** A pair has the same column at both ends and their sites differ by an odd shift. Exactly one of the two slots is in $P$. The pair consumes at least one degree there. A single from $(s,t,b)$ consumes $p^{\delta _ t}$ degrees at $(s,b)$. Sum the common top-degree budget over $P$. It pays $a$ and all singles whose source slot belongs to $P$. The even-source singles still to be paid use columns in $J _ 0$ and target an odd site.

Group those remaining directions by their target $y$. In the Hasse translation, a residual minor at another site has degree zero in the parameters of this group. At $y$, each chosen determinant column is affine linear in its own parameters, so the degree in the group is at most $\vert \operatorname{im} I _ c\cap J _ 0\vert $. A repeated column makes the determinant zero throughout the translation. The degree bound holds with other parameters present. Degrees add over the product, and the witness's surviving Hasse coefficient therefore uses at most the sum of these degrees for each $y$. Summing over odd targets proves `low_pay` using `HitsColumnsPos_of` and pays the remaining even-source singles.

For the second inequality use the capacity estimate of §8.4.9. For a fixed source and shift, the top degree gives $p^{\delta _ t}i _ {st}\le A _ s$. All directions in that family share the vector with coordinates $\xi _ {sa}^{p^{\delta _ t}}$ at $s+\delta _ t$, so a residual determinant can take at most one hit from the family. This gives the bound $B _ {s+\delta _ t}$. The column-count argument for payment allows many distinct direction vectors at a target. $\square$

**Proof of the theorem.** Recall the factorial calculation behind `EntryStar`. Pairing $Z^\kappa$ with a series $H$ gives $\bigl(\prod _ x\kappa _ x!\bigr)[Z^\kappa]H$. A term with $m$ occurrences of $hhS$ carries the class denominator $p^m$. The estimate $v _ p(n!)=(n-s _ p(n))/(p-1)$ uses the base-$p$ digit sum $s _ p(n)$, with $s _ p(n)/(p-1)\le\ell(n)$. The top-slot, residual-coordinate and grouped single-order errors give the three terms of $\Delta$. The grouped orders occur from Hasse derivatives, with each single hit taking the place of one residual degree in the factorial count. Thus the linear contribution is $d/(p-1)=(\gamma+\rho)d$. In total, occurrences using at least $p$ residual degrees cost at most $\gamma\sum _ s L _ s$, since $\gamma\ge1/p$. The other occurrence costs are $a$ and $\sum _ {s,t}i _ {st}$. The resulting cited entry estimate is
$W=\gamma\sum _ {s\in TT}A _ s-a-\sum _ {s,t}i _ {st}-\Delta+\rho d$.
Multiplying the entry by $p^N$ adds $N$ to the valuation. The factorial orders and their logarithmic losses are already included in $W$.

In `BCore` set $\mathrm{paid}=N-a$. The lemma gives $\sum _ {s\in V,t}i _ {st}\le\mathrm{paid}$. Split the single count in $W+N$ by parity and absorb the even count into this payment. For the odd count, each nonnegative $m _ {st}$ is at most $(A _ s/p)(p^{-2})^t$, so the full convergent sum bounds its finite subsums. This gives $W+N\ge G+\rho d$. A zero entry also meets the bound. This is `EntryB_of` with `cappedGainBound` as its arithmetic step.

Evaluate the frame at the radius-one Gauss point of $K(Y)$, as in §8.4.9. The embedding is isometric on constants, the evaluated finite polynomial norm is the maximum coefficient norm, and the class condition transports coefficientwise. Grouping the top factors preserves $A _ s,B _ s,L _ s$. Take $J _ 0=J _ i^{\mathrm{col}}$. For a top factor, $\min(1,i)=1$, so its contribution to $N$ is exactly its contribution to $E _ i$. Odd residual contributions agree by the image counts. Even residual factors contribute a nonnegative shortfall to $E _ i$ and zero to $N$. Thus $N\le E _ i$ and $p^{-E _ i}\le p^{-N}$. This gives the scaled coefficient estimate by `GaussBK_of`.

The determinant product is homogeneous of degree $d$ in $Z$. Hence $J(F)=\pi^d J(\mathrm{Th})$ and $v(\pi)=\rho$ by $\pi^{p^2-1}=p$. Removing $\rho d$ from the threshold proves `KernelBK_of`, instantiated as `kernel_b_generic`. $\square$

**Failure at the zero-index boundary [Expository].** Keep the field, sites, dimensions and $u$ of the first calculation. Take $F=5^{-50}hhS(5,u)^{50}$ with class witness $U _ {50}=1$ and every other $U _ m=0$. Take 250 even and 50 odd height-one factors in column $0$. Only the lowest term of each factor of $hhS$ contributes in degree $300$, so $[Z _ 0^{250}Z _ 1^{50}]F=5^{-50}$. The scaled frame coefficient is $250!50!/5^{50}$. Legendre's formula gives $v _ 5(250!)=50+10+2=62$ and $v _ 5(50!)=10+2=12$. Its valuation is $62+12-50=24$. Undoing the scaling subtracts $300/24=25/2$, giving $23/2$. Here $B _ s=L _ s=0$, $\ell(250)=4$, $\ell(50)=3$ and $\Delta=4+3+4^2+3^2=32$. Thus $G=300(5/24)-32=61/2$. At $i=0$, $E _ 0=0$ and $23/2<61/2$. The second threshold $G _ 2=61/2-250=-439/2$ holds. At $i=1$, $E _ 1=50$ and $23/2+50=123/2\ge61/2$. The precise failure in the proof at $i=0$ is $N\le E _ 0$. The empty selected set gives $N=250$ from the even tops, while $\min(1,0)=0$ gives $E _ 0=0$.

**Corollary (the mixed-index lattice step) [Lean, read].** Assume the admitted packet, the norm extension, class, jet and numerical bridges of Theorem 8.6, the zero-index bound of §8.4.9, and `RestPlaces`. Then the positive-index theorem gives `RestBU` and the place bounds together give `EntCondition`. With `FormB` and the hypotheses of `ZL_bound`, the correction product on an integral input has step threshold $\sum _ v g _ P(v)-X.dG(j)$, where $g _ P$ is bounded by the full local gain at selected places and the baseline `LowAt` holds at the others.

**Proof.** In `ea_BU` the dimensions are $\nu=n'(v)/2$, $r _ 0=NN(X.G.P.m,X.t,j)$ and $r _ 1=NN(X.G.P.m,X.t,j+1)$. The relabelling `ea_e` identifies the place’s slots with the cyclic index and transports the top set and integral parameters. Counts use `nuv` at coordinate $1$, heights use `colHt` at level $j+1$, and `ea_Ic` is the actual column map. The input $\mathrm{Th}$ is the restriction `resV (ea_eps X v j)` of the norm-extended theta-coordinate series tested in `ea_lowN`. Here $\pi$ is the root `vp` in `ea_NormExt`, and `ea_BrClass` supplies the class premise on the scaled restriction. At this call $5\le p$.

The test is `PIvS` at index $i$. In `ea_brScale` the product of the factors $p^{\mathrm{colExp}}$ is a single power of $p$, which linearity pulls out of `applyD`. The occurrence counts in `colExp` and image counts in $E _ i$ agree for injective column choices. A tested factor with a repeated column gives a zero determinant and hence a zero jet. The bridge `ea_BrJet` then either gives zero or identifies an unweighted coefficient with a frame coefficient. `ea_BrNum` identifies $G$ with $X.\mathrm{gv}(v,j+1)$. The ball test of Lemma 8.5 converts the norm bound to `geC`. For integers $a,b$ with $b>0$ and $a/b\le g$, $\vert x^bp^{-a}\vert \le p^{a-bg}\le1$. The ball cuts out $Y.Oc$ on the original coefficient field. This yields `LowAtI` at $\mathrm{gv}(v,j+1)$ for $1\le i\le r$, the assertion `RestBU`.

For rational place thresholds `restEnt_of_rest` uses baseline `LowAt` or the bound $\mathrm{gv}(v,j+1)-\mathrm{alEven}(v)$ at $i=0$. At $1\le i\le r$, it uses `RestBU` and monotonicity. `RestPlaces` combines the local tests into `EntB` at the sum of the thresholds. The actual packet `rests` supplies this field from `second_lemma_place_bound` and `hecke_place_bound`. Its first-kernel input supplies the separate `VolumeRatio₂` field.

Expand `Zop` over $0\le l\le r$ at each selected place. The index update is $i _ 0(v)=r-l$. The scalar is $(-1)^l\mathrm{cl}(v,m,j+1,l)$ times a unit power. It has valuation at least zero, strengthened to $\mathrm{alEven}(v)$ when $l=r$. At unselected places use index zero with the baseline. Let $A$ be the sum of $\mathrm{alEven}(v)$ over selected places with $i _ 0(v)=0$. Define real thresholds $g _ Q(v)$ by subtracting $\mathrm{alEven}(v)$ from $g _ P(v)$ at precisely those places. The positive branches use the full $g _ P(v)$.

For any $g'<g=\sum _ v g _ Q(v)$ take $\epsilon=(g-g')/(\vert \mathrm{Pl}\vert +1)$ and choose $q _ v\in\mathbb Q$ between $g _ Q(v)-\epsilon$ and $g _ Q(v)$. Their sum exceeds $g'$ even for an empty set of places, and every place premise persists by monotonicity. This gives `EntB` at every strict $g'<g$. For the lattice comparison put $x=e _ O(g-d _ G(j))$, where $e _ O$ is its ramification index, and $\eta=(x-\lceil x\rceil+1)/(e _ O+1)>0$. The inequalities $\lceil x\rceil-1<x-e _ O\eta\le\lceil x\rceil$ show that `FormB` at $g-\eta$ gives the same ceiling exponent as at $g$. This is the endpoint passage through `ent_strict` and `formB_lim`. The lattice uniformizer in the ceiling and the root $\pi$ in jet normalization enter through different identities.

The threshold before applying the scalar is $\sum _ v g _ P(v)-A-d _ G(j)$. The scalar restores $A$. The threshold survives integral linear combinations, giving `ZL_bound`. In the positive-ramification `LowTermBound` proof, `main_ind` subtracts the selected-list commutation penalty `PrS` and adds the step thresholds. The invocation of `lift_bound_of_integrality` requires the gain, penalty and slack premises of §8.4.5, the fraction field, nonzero $p$, `LinD`, `FormB`, `Conclusion4`, and stability of the initial integral lattice under `yv`. $\square$

**Reading boundary and sources.** The first two kernels, finite `EntryStar` estimate and two frame-integrality arguments are cited from §§8.4.5.1–8.4.5.2, 8.4.7 and 8.4.9. The class supply through `theorem_s_uniform`, `restGc`, `ea_restSExpV_of` and `restSIntA` stays at the named-input level here, as do `ea_brClass` and `theorem_of_alternate_form`. The Hasse vanishing producers `minor_hits` and `e_one_vanish_of` are read in [§8.4.10.1](#84101-from-directional-hasse-coefficients-to-minor-capacity). The numerical, jet and norm supplies are developed in §§8.4.11–13. The theta geometry behind `KGLt.first_kernel_law_global_small`, `thetaLocalModels_of_splitUnramified_joints` and `KerAtMu` retains its prior boundary. LUMI gives navigation for the class, first jet and accumulation [Community]. Kedlaya gives the definition and multiplicativity of the Gauss norm used in the polynomial case. [LUMI, lines 149–158](https://github.com/aapolipponen/rh-lean-check-lumi/blob/c6d0e2bc06ae4562d6656c6ef118739670d19eeb/docs/04-chain-and-one-half.md#L149-L158) · [Kedlaya, Tate algebras, pp. 1–2](https://kskedlaya.org/18.727/tate-algebras.pdf)

**Lean source map.** Paths are relative to archive A2. Its joined SHA-256 is `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`.

| Reading scope | A2 paths and lines |
|---|---|
| Definitions and input statements | `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/StatementAB.lean:95–101,131–140`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/StatementE.lean:176–189,211–222`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/StatementGK.lean:47–61,88–102`; `src/Formalism/GrowthSums/StatementA.lean:63–69,104–106`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/CyclicPowerClassOfExpEquiv.lean:81–87`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/OddLogRelation.lean:76–79` |
| R3, entry payment and arithmetic | `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/EntryATwoAndB.lean:27–214,268–345`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/MinorProdBlockDegree.lean:58–106`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/ABArith.lean:240–258`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/KOneConsequence.lean:32–34,45` |
| R3, weighted Gauss transfer | `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/EGauss.lean:207–246`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/EGaussK.lean:166–184,190,206–211,219–220` |
| R3, place and chain consumers | `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaApplyDScale.lean:12–139`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaGeCOfNorm.lean:224–239`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/FirstTheoremPlaceBound.lean:28–30`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/AuxUOfFirstTheoremPlaceBound.lean:66–73`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/RestEntOf.lean:60–63`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/RamifiedLatticeOfChainEstimates.lean:46–94`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/AofUpdate.lean:91–217`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/PrvAndKernelCommutationUpToUnitsOfRests.lean:80–105` |
| Named or previously treated proofs | `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/EGaussK.lean:38–144,222–256`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/EKernel.lean:53–83`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/OmegaOfTraceDuality.lean:31–32`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/FinsuppStepInduction.lean:227,746`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaRestSExpVOf.lean:260`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/AtPiEqRescale.lean:64`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/CommonEigenvectorThird.lean:21`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NmRestNormOfPlace.lean:21`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EbBrJet.lean:41`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaDegreeMapDomain.lean:162`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/GainOfCapacityLoss.lean:252`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean:561`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/YEPEComm.lean:127–185`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/LiftBoundOfIntegrality.lean:103–174`; `src/Formalism/SharpRestriction/GrowthBounds/FormalGroupSystem.lean:405–422`; `src/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/FirstKernelSmallOfFrameTwist.lean:124` |

#### 8.4.10.1 From directional Hasse coefficients to minor capacity

A local entry estimate needs to know which coefficients of a translated product of minors can survive. Each direction is supplied with a site, a column, and a vector in the original row coordinates. Even a tall minor can admit only one hit from a family with a common row vector. For directions aimed at selected columns the relevant bound is the number of distinct eligible columns. The proofs below explain why these restrictions hold for a single minor and how they propagate through a product. The finite entry calculation in [§8.4.5.2](#8452-from-a-finite-jet-expansion-to-entrystar) already explains the factorial pairing by expanding a monomial. Here we follow the archive's induction on direction exponents, which supplies the actual pairing identity used in that calculation.

**Example 1 (two columns sharing a direction) [Expository].** Take a $2\times2$ minor with the identity row frame, two selected columns and entries $x,y,z,w$. Add $(1,1)$ to the first column with parameter $u$ and to the second with parameter $v$. Write $D=xw-yz$, $A=w-y$ and $B=x-z$. Direct expansion gives
$$
\begin{vmatrix}x+u&y+v\\z+u&w+v\end{vmatrix}
=(x+u)(w+v)-(y+v)(z+u)=D+Au+Bv .
$$
For comparison, keep the first direction and change the second vector to $(1,0)$, so that the bottom right entry is $w$. The two complete lists of possible Hasse coefficients are

| Parameter monomial | Common vector | Independent vectors |
|---|---:|---:|
| $1$ | $D$ | $D$ |
| $u$ | $A$ | $A$ |
| $v$ | $B$ | $-z$ |
| $uv$ | $1-1=0$ | $-1$ |

Every other coefficient is zero in both cases, since each column has its own linear parameter. The missing $uv$ coefficient is the determinant of the two replacement columns. In the common-vector case it vanishes even in characteristic two. The independent-vector calculation keeps the same site and column choices and gives a nonzero coefficient in every characteristic.

Take two copies of the common-vector minor at the same site, using the same parameters on both. The resulting coefficients, in orders $1,u,v,u^2,uv,v^2$, are
$$
D^2,\quad 2DA,\quad 2DB,\quad A^2,\quad 2AB,\quad B^2.
$$
All higher coefficients vanish. The two factors each allow at most one hit from $\{u,v\}$, yet a single direction can occur twice across the product. Over $\mathbb F_2$ the coefficient $A^2$ of $u^2$ remains nonzero as a polynomial, even though the second ordinary $u$ derivative is zero. The coefficient of $uv$ also vanishes there, at the allowed total order two. This illustrates the direction of the capacity implication.

**Example 2 (two directions competing for one column) [Expository].** At a site with four available columns, select columns $1,2,3$ in the identity row frame of size three. For this calculation specialize the unshifted selected columns to $(x,1,0)$, $(0,y,1)$ and $(1,0,z)$. This specialization is made on the base variables after substitution and commutes with coefficient extraction in the direction parameters. In column $1$ put $u$ along $(1,0,0)$ and $v$ along $(1,1,1)$. Put $w$ along $(0,1,0)$ in column $2$ and $h$ along $(0,0,1)$ in column $3$. The translated determinant is
$$
\begin{vmatrix}x+u+v&0&1\\1+v&y+w&0\\v&1&z+h\end{vmatrix}
=(x+u+v)(y+w)(z+h)+1+v-v(y+w).
$$
The row and column labels in the table are to be multiplied to read the parameter monomial.

| | $1$ | $u$ | $v$ | $uv$ |
|---|---:|---:|---:|---:|
| $1$ | $xyz+1$ | $yz$ | $yz+1-y$ | $0$ |
| $w$ | $xz$ | $z$ | $z-1$ | $0$ |
| $h$ | $xy$ | $y$ | $y$ | $0$ |
| $wh$ | $x$ | $1$ | $1$ | $0$ |

Every coefficient with any exponent at least two is zero. Add a fifth direction along $(1,0,0)$ in column $4$ at the same site and a sixth along $(1,0,0)$ in column $1$ at a different site. Both parameters are absent from the displayed determinant, and all coefficients using either of them are zero. The cubic coefficient of $uwh$ is $1$, while $uv$ vanishes despite the independence of the two direction vectors. To isolate the role of the column, move $v$ to column $2$ with its vector unchanged, and set $w=h=0$ for the coefficient comparison. The coefficient of $uv$ is now
$$
\det\!\begin{pmatrix}1&1&1\\0&1&0\\0&1&z\end{pmatrix}=z .
$$
If instead the selection itself repeats column $1$, for instance with list $(1,1,3)$, the two copies remain equal under every shift and the entire determinant vanishes.

**Definitions [Lean, read].** Let $K$ be a field, $\iota$ the set of base variables and $\kappa$ a finite set of direction labels. For $b_k\in K^\iota$ put
$$
S_bQ=Q\!\left(X+\sum_{k\in\kappa}t_k b_k\right),\qquad H_\beta Q=[t^\beta]S_bQ,
$$
where $\beta:\kappa\to\mathbb N$ has finite support. The archive calls these `shiftPoly` and `hasseDir`. Write $e_k$ for the function supported at $k$ with value one, $\beta!=\prod_k\beta_k!$ for the natural-number factorial product, and $|\beta|_W=\sum_{k\in W}\beta_k$ for the order in a chosen set $W\subseteq\kappa$. In field identities the natural-number factorial products are cast into $K$. Taking coefficients of translation in this way extends the usual multivariable Hasse derivative, which uses the coordinate directions. [Dvir, Kopparty, Saraf and Sudan, *Extensions to the Method of Multiplicities*, arXiv PDF p. 6, Definition 2](https://arxiv.org/pdf/0901.2529v2#page=6)

For minors let $\iota=\sigma\times\operatorname{Fin}(r_0)\times\operatorname{Fin}(r_1)$, where $\sigma$ is the site set with decidable equality. A direction $k$ has site $\operatorname{pos}(k)$, row vector $\xi_k\in K^{r_0}$ and original column $\operatorname{col}(k)$. Its value at $(s,a,j)$ is $\xi_k(a)$ if $s=\operatorname{pos}(k)$ and $j=\operatorname{col}(k)$, and zero otherwise. This is `colDir`. The minor `minorAt` at $s$ has height $l$, row frame $T\in K^{l\times r_0}$ and column map $I:\operatorname{Fin}(l)\to\operatorname{Fin}(r_1)$. Its column at slot $c$ is $T X_{s,I(c)}$, using the vector of old rows in the chosen column. Thus the translation changes that column by
$$
\sum_{\substack{k:\ \operatorname{pos}(k)=s\\\operatorname{col}(k)=I(c)}} t_k T\xi_k .
$$
The map $I$ may repeat values. No inverse, rank condition, or normalization is imposed on $T$.

**Lemma A (pairing with a directional shift) [Lean, read].** When $\iota$ is finite, let $L_k=\sum_x b_k(x)X_x$ as a power series, and put $\langle Q,G\rangle=\sum_\alpha [X^\alpha]Q\,\alpha!\,[X^\alpha]G$. The sum is over the finite support of $Q$. For every $\beta$ and formal power series $G$, the identity `e_one_identity_of` is
$$
\left\langle Q,\left(\prod_k L_k^{\beta_k}\right)G\right\rangle
=\beta!\langle H_\beta Q,G\rangle .
$$

**Proof.** The one-coordinate adjunction used in `jetPair_X_mul` follows by testing $Q=aX^\alpha$. If $\alpha_x=0$, multiplication by $X_x$ gives no coefficient at $\alpha$, and $\partial_x Q=0$. Otherwise write $\alpha=\mu+e_x$. The coefficient on the series side becomes $[X^\mu]G$, and the equality of weights is $\alpha!=(\mu_x+1)\mu!$. Linearity gives the adjunction for polynomials. Summing with weights $b_k(x)$ gives $\langle Q,L_k G\rangle=\langle D_k Q,G\rangle$ for $D_k=\sum_x b_k(x)\partial_x$.

On a generator $X_x$ the $t_k$ derivative of the translated polynomial is $b_k(x)$. The Leibniz rule, linearity and the constant case extend $S_b D_k=\partial_{t_k} S_b$ to all polynomials. Taking coefficients yields
$$
H_\beta(D_k Q)=(\beta_k+1)H_{\beta+e_k}Q.
$$
This uses the formal derivative in a polynomial ring and multiplies by the indicated field scalar.

In `finsupp_step_induction` one starts at the zero function, then adds each new support coordinate with its full multiplicity. For an already treated function $f$ and a new coordinate $a$, the inner induction proves the assertion at $f+n e_a$ for all $n\ge0$. Its base is the assertion at $f$. Its step uses $f+(n+1)e_a=(f+n e_a)+e_a$. Hence it suffices to prove the step from $\beta$ to $\beta+e_k$. Fix the field, the variable and direction sets, and the family $b$. The assertion at each $\beta$ quantifies over both $Q$ and $G$, so the induction hypothesis accepts the differentiated polynomial. For $\beta=0$ the translated constant coefficient is $Q$ and the two products are units. In the step, factor out one $L_k$, move it across the pairing, and apply the hypothesis to $D_k Q$ and $G$. The coefficient identity then changes the scalar from $\beta!$ to $\beta!(\beta_k+1)=(\beta+e_k)!$. This proves the equality even if the scalar vanishes in $K$. $\square$

**Lemma B (capacity of a product) [Lean, read].** Fix $W\subseteq\kappa$. Suppose each $f_c$, $c\in\operatorname{Fin}(C)$, satisfies $H_\alpha f_c=0$ whenever $|\alpha|_W>m_c$, for some natural number $m_c$. Then $\displaystyle H_\beta\bigl(\prod_c f_c\bigr)=0$ whenever $\displaystyle|\beta|_W>\sum_c m_c$. This is `e_one_vanish_of`.

**Proof.** The substitution $S_b$ is a polynomial algebra map. Multiplying two translated polynomials and collecting $t^\beta$ gives the finite convolution
$$
H_\beta(fg)=\sum_{\alpha+\gamma=\beta}H_\alpha f\,H_\gamma g .
$$
The archive inducts on the number $C$ of factors with the family, capacities, $W$ and output order available in the assertion. For $C=0$, the polynomial is $1$. The strict inequality implies $\beta\ne0$, and $H_\beta 1=0$. For positive $C$, separate the initial factor $f_0$ from the tail. In each split $\alpha+\gamma=\beta$, either $|\alpha|_W>m_0$, or
$$
|\gamma|_W=|\beta|_W-|\alpha|_W>\sum_{c\ne0}m_c .
$$
In the first case the initial coefficient is zero. In the second the tail coefficient is zero by induction, using the factors and capacities indexed by successors. Thus every summand vanishes. The argument leaves the orders on $\kappa\setminus W$ arbitrary, including in each split. $\square$

**Lemma C (which hits kill a minor) [Lean, read].** For the translated minor above, `minor_hits` says that $H_\beta(\mathrm{minorAt})=0$ if any of the following holds.

1. Some direction label $k$ occurs with $\beta_k\ge2$.
2. Distinct labels $k,k'$ both occur, have the same site, and satisfy $\xi_k=\xi_{k'}$ or $\operatorname{col}(k)=\operatorname{col}(k')$.
3. Some occurring $k$ has $\operatorname{pos}(k)\ne s$ or $\operatorname{col}(k)\notin\operatorname{im} I$.

**Proof.** The archive uses `degLE` to bound $|\alpha|_W$ for every nonzero coefficient. A finite sum inherits a common bound, since a nonzero coefficient must have a nonzero summand. A product inherits the sum of the bounds by convolution. Constants and variables outside $W$ have bound zero, and each variable in $W$ has bound one. The finite-product bound starts with the constant $1$ and adds the bound for each inserted factor. In the determinant expansion there is one entry from each column, so uniform bounds for the individual columns add. Transposition gives the corresponding statement for rows. Substitution commutes with the determinant by the signed product formula, giving precisely the translated columns above.

For the **column bound** in `hits_col`, let $J$ be a set of original columns containing every column aimed at by labels from $W$ whose site is $s$. If $I$ is injective, a slot with $I(c)\in J$ has $W$-degree at most one and each other slot has degree zero. The sum of the slot bounds is $\lvert\operatorname{im} I\cap J\rvert$, since each chosen original column appears once. If $I$ is noninjective, choose distinct slots with equal images. Their columns agree before translation, and the determinant is zero by alternation. Translation preserves that zero. This equal-column rule holds over the polynomial coefficient ring in every characteristic.

For the **common-vector bound** in `hits_row`, suppose $\xi_k=\xi_0$ for every $k\in W$. Write the translated matrix as $M'+v\eta^{\mathsf T}$, where $M'$ retains the unshifted entries and all directions outside $W$, $v=T\xi_0$, and $\eta_c$ is the sum of $t_k$ for $k\in W$ aimed at the site and column of slot $c$. Two increments selected in distinct columns would be scalar multiples of the same $v$. The archive implements this alternation using a row pivot in `degLE_det_rankOne`. If $v=0$, every entry has $W$-degree zero. Otherwise choose $i_0$ with $v_{i_0}\ne0$. Leave that row unchanged and add $-v_i/v_{i_0}$ times it to each other row $i$. The determinant is preserved because the added term would use the same row twice. The resulting row $i\ne i_0$ is $M'_i-(v_i/v_{i_0})M'_{i_0}$, of degree zero in $W$. The pivot row has degree at most one. The row bound therefore gives degree at most one for the determinant. The sole division is by a nonzero field entry of $v$. This argument also covers the empty minor by the zero-vector case.

Now apply these bounds with the actual sets occurring in `minor_hits`.

- In case 1 take $W=\{k\}$ in the common-vector bound. Its order is at least two.
- In the equal-vector branch of case 2 take $W=\{k,k'\}$ in that bound. In the equal-column branch take the same $W$ in the column bound with $J=\{\operatorname{col}(k)\}$. Its intersection with the selected columns has size at most one. In both branches the order on $W$ is at least two. The signature includes equality of the two sites. The proof discards that equality in both branches because each bound already handles site compatibility through the indicator in the translated columns.
- In the wrong-site branch of case 3 take $W=\{k\}$ and $J=\varnothing$. The assumption on $J$ is vacuous. In the missing-column branch take $W=\{k\}$ and $J=\{\operatorname{col}(k)\}$, whose intersection with $\operatorname{im}I$ is empty. In both branches the degree bound is zero and the order on $W$ is positive. $\square$

**Remark (handoff and reading scope).** Lemmas B and C supply the two inputs of each published capacity wrapper. In [§8.4.9](#849-the-second-gauss-bound-and-the-even-position-loss) `HitsCapPos_of` uses the budget of one per residual minor at the target site and zero away from it. In [§8.4.10](#8410-the-positive-hecke-index-and-the-weighted-gauss-bound) `HitsColumnsPos_of` uses $\lvert\operatorname{im}I_c\cap J\rvert$ at the target site and zero away from it. In A2, `Top.entry_a_one` and `Top.entry_a_two` take `Top.hitsCapPos`. The positive-index `Top.entryB` takes both `Top.hitsCapPos` and `Top.hitsColumnsPos`. Lemma A feeds the finite entry estimate by a separate edge through `TermBound_of`, which also takes the homogeneous integrality input `e_one_integral_of`. [§8.4.10.2](#84102-integral-hasse-coefficients-and-the-two-degrees-of-a-translation) reads that production body. The theta-class supply and the local interpolation hypothesis `adm7` retain their existing reading scope.

The proofs above are the book's local reading of Levent Alpöge with Claude's A2 archive, SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. The local proof reading and the examples are author-level textbook work. The exact example check certifies the displayed polynomial calculations. The earlier same-source preliminary reviews and the distinct-source audits concern their respective published consumer sections. The earlier first-gain record reports a fixed-version kernel replay of the import closure containing this file. Its declaration-by-declaration axiom table covers the earlier first-gain results. Independent review of the new English exposition and a declaration-level audit for its three producers remain open. [Source register](../sources/SOURCES.md#ch08-hasse-minor-capacity-sources)

| Proof or use | Declaration and A2 location |
|---|---|
| Translation, pairing and support induction | `StatementAB.lean:16–33`; `FrobeniusLiftNorms/FinsuppStepInduction.lean:20–50,63–120,128–168,172–222`. |
| Convolution and factor induction | `StatementAB.lean:43–47`; `FrobeniusLiftNorms/FinsuppStepInduction.lean:35–40,54–61,227–248`. |
| Degree and determinant bounds and the three hit conditions | `StatementAB.lean:49–66`; `FrobeniusLiftNorms/FinsuppStepInduction.lean:464–596,604–742,746–783`. |
| Existing wrapper and finite-entry consumers | `FrobeniusLiftNorms/MinorProdBlockDegree.lean:36–106`; `FrobeniusLiftNorms/NormNatCastLeOfDvd.lean:397–418,495–543`; `KOneConsequence.lean:25–28,33–45`. |

The paths in the table are relative to `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/`.

#### 8.4.10.2 Integral Hasse coefficients and the two degrees of a translation

**Motivation [Expository].** In the finite entry estimate, moving a low linear factor across the jet pairing changes the polynomial operator. The new operator still needs integral coefficients for the norm estimate. It also has a prescribed degree when the starting operator is homogeneous. Section 8.4.5.2 already establishes the coefficient bound by expanding a translation, and Lemma A of §8.4.10.1 supplies the pairing. The archive proves the coefficient and degree properties of one translated polynomial and then extracts the same coefficient in each argument. We follow that production proof. [Finite entry estimate](#8452-from-a-finite-jet-expansion-to-entrystar) · [Pairing](#84101-from-directional-hasse-coefficients-to-minor-capacity)

**Example 1 [Expository].** Work over $K=\mathbb Q_3$ with $|3|=1/3$. Take
$Q=(x+y)(x+2y)=x^2+3xy+2y^2$ and directions $(1,1)$ and $(-1,1)$, with parameters $s$ and $t$. Replacing $x,y$ by $x+s-t,y+s+t$ sends the two linear factors to $x+y+2s$ and $x+2y+3s+t$. Multiplying gives the full translation
$$
Q(x+s-t,y+s+t)=Q+(5x+7y)s+(x+y)t+6s^2+2st.
$$
The coefficients at $1,s,t,s^2,st,t^2$ are respectively $Q,5x+7y,x+y,6,2,0$. All higher orders give zero. The nonzero coefficients at orders $0,1,2$ have base degrees $2,1,0$. All scalar coefficients have norm at most one, including the constant $6$ of norm $1/3$ and the constant $2$ of norm one.

**Example 2 [Expository].** Work over $K=\mathbb F_2((u))$ with $|u|=1/2$, using the norm determined by the least exponent of $u$. Take $Q=x^2y+uy^3$, with directions $(1,1)$ and $(0,1)$. Since cross terms in a square vanish in characteristic two, the full calculation is
$$
\begin{aligned}
Q(x+s,y+s+t)
&=\bigl(x^2+uy^2+(1+u)s^2+ut^2\bigr)(y+s+t)\\
&=Q+(x^2+uy^2)(s+t)+(1+u)ys^2+uyt^2\\
&\quad +(1+u)s^3+(1+u)s^2t+ust^2+ut^3 .
\end{aligned}
$$
Thus the mixed order-two coefficient at $st$ is zero. The two pure order-two coefficients have base degree one, and all four order-three coefficients are scalars. Every coefficient of parameter degree greater than three is zero. The scalars lie in $\mathbb F_2[[u]]$ and the order-two coefficient at $s^2$ has a unit coefficient $1+u$. For the ordinary directional derivation $D_s=\partial_x+\partial_y$, one has $D_sQ=x^2+uy^2$ and $D_s^2Q=0$. The relation $D_s^2Q=2![s^2]Q(x+s,y+s+t)$ holds with $2!=0$ in $K$. Extracting the coefficient gives $(1+u)y$ directly, even though $2!$ has no inverse.

**Definitions.** Let $K$ be a normed field with an ultrametric norm, let $I$ be any set of base variables, and let $J$ be a finite set of directions. A direction family $b$ has entries $b_{ji}\in K$ for $j\in J$ and $i\in I$. For finitely supported natural multi-indices $n$ on $I$ and $\beta$ on $J$, use $|n|=\sum_i n_i$ and $|\beta|=\sum_j\beta_j$. Write
$$
S_bQ=Q\left(\left(X_i+\sum_{j\in J}b_{ji}t_j\right)_{i\in I}\right),
\qquad H_\beta Q=[t^\beta]S_bQ .
$$
These are `shiftPoly b Q` and `hasseDir b β Q`. In Lean, $S_bQ$ lives in `MvPolynomial κ (MvPolynomial ι K)`, or $(K[X_i:i\in I])[t_j:j\in J]$. Its outer coefficient $[t^\beta]$ is an inner polynomial, and the inner coefficient $[X^n]$ is a scalar in $K$. In the polynomial ring on the disjoint union of the two variable sets, that scalar is the coefficient of $X^nt^\beta$. A coordinate translation gives the classical multivariable Hasse convention. [A2, `StatementAB.lean:19–41`](../sources/SOURCES.md#ch08-hasse-integral-translation-sources) · [Dvir–Kopparty–Saraf–Sudan, arXiv:0901.2529v2, PDF p. 6, Definition 2 and (1)](https://arxiv.org/pdf/0901.2529v2#page=6)

Put $\mathcal O=\{a\in K:|a|\le1\}$. The original `opInt K ι` is the subring of base polynomials with all scalar coefficients in $\mathcal O$. The subring `biInt K ι κ` consists of outer polynomials whose every outer coefficient belongs to `opInt K ι`. Both tests use the original norm on $K$. For an outer polynomial $F$, `biHom d F` means that every nonzero double coefficient $[X^n][t^\beta]F$ has $|n|+|\beta|=d$. Thus the two degrees can vary individually and have a fixed sum. In the first example, $s^2$ and $xs$ have degree pairs $(0,2)$ and $(1,1)$ respectively. [A2, `ThmAOp.lean:14–39` and `FinsuppStepInduction.lean:260–261,370–397`](../sources/SOURCES.md#ch08-hasse-integral-translation-sources)

**Lemma (integral and homogeneous directional Hasse coefficients) [Lean, read].** For every such $K,I,J$, every $b$, every $\beta$, and every base polynomial $Q$, the production theorem `e_one_integral_of` proves the following three assertions in `HasseDerivIntegralHomogeneous`.

1. If all coefficients of $Q$ and all entries of $b$ have norm at most one, then every coefficient of $H_\beta Q$ has norm at most one.
2. For every $d\in\mathbb N$, if $Q$ is homogeneous of degree $d$, then $H_\beta Q$ is homogeneous of degree $d-|\beta|$, interpreted as subtraction in $\mathbb N$.
3. For every $d\in\mathbb N$, if $Q$ is homogeneous of degree $d$ and $d<|\beta|$, then $H_\beta Q=0$.

**Proof.** The archive uses one expansion in both branches. The generator `shiftGen b i` is the sum of the outer constant embedding of $X_i$ and the terms $b_{ji}t_j$, with $b_{ji}$ embedded as an inner constant and then as an outer constant. The equality `shiftPoly_eq` is definitional. The finite polynomial evaluation formula in `shiftPoly_expand` gives
$$
S_b Q=\sum_{m\in\operatorname{supp}Q}([X^m]Q)
    \prod_{i\in\operatorname{supp}m}(S_b X_i)^{m_i}.
$$
The supports belong to $Q$ and to each exponent $m$, so this formula works even for infinite $I$. The scalar factors in this display are embedded in both layers. [A2, `FinsuppStepInduction.lean:20–25,254–258`](../sources/SOURCES.md#ch08-hasse-integral-translation-sources)

*The two subrings.* In the original `opInt`, coefficient convolution for multiplication is a finite sum of products of coefficients. A product has norm at most one by multiplicativity. A finite sum of such products has norm at most one by the strong triangle inequality. Addition uses the two-term version, negation preserves the norm, and the constant polynomials $0$ and $1$ qualify. This packages the coefficient estimate of §8.4.5.2 at the inner layer. At the outer layer the same convolution uses the ring operations of `opInt`. Closure there shows that every outer coefficient of a product stays in `opInt`. This is the multiplication field of `biInt`. Its addition, negation, zero and unit fields also follow by taking outer coefficients and using the corresponding inner closure. [A2, `ThmAOp.lean:14–39` and `FinsuppStepInduction.lean:372–397`](../sources/SOURCES.md#ch08-hasse-integral-translation-sources)

The inner constant of norm at most one and each inner variable belong to `opInt` by their coefficient formulas (`C_mem_opInt`, `X_mem_opInt`). An outer constant with integral inner coefficient and each outer variable belong to `biInt` (`C_mem_biInt`, `X_mem_biInt`). The only possibly nonzero outer coefficient in these last two tests is the specified inner polynomial or the inner unit, respectively. In particular the outer constant made from $X_i$ and every term $b_{ji}t_j$ are in `biInt` under the direction bound. Their sum gives each shifted generator. The coefficient bound on $Q$ puts every double constant in the expansion in `biInt`. Closure under powers, products and finite sums then proves `shiftPoly_mem_biInt`. The first field of `e_one_integral_of` applies that membership at $\beta$ and then at $n$. [A2, `FinsuppStepInduction.lean:401–442,446–448`](../sources/SOURCES.md#ch08-hasse-integral-translation-sources)

*The two degrees.* The outer constant of an inner homogeneous polynomial of degree $a$ satisfies `biHom a`, since any nonzero coefficient has parameter degree zero. An outer variable satisfies `biHom 1`, with base degree zero. Addition and finite sums preserve the predicate at a common total degree. For products, the proof opens convolution twice. A nonzero double coefficient has a nonzero contributor from some split of $\beta$ and some split of $n$. Each factor in that contributor has the degree prescribed by its own predicate, and the degrees add. Iterating gives the power and finite product rules. It follows that `shiftGen b i` satisfies `biHom 1`. If $Q$ is homogeneous of degree $d$, every $m$ in its support has $|m|=d$. Its shifted monomial in the expansion has degree $\sum_i m_i\cdot1=d$, and the double scalar multiplying it contributes degree zero. This proves `biHom_shiftPoly` for the very same $S_bQ$ used above. [A2, `FinsuppStepInduction.lean:260–364` and `BiHomSum.lean:3–17`](../sources/SOURCES.md#ch08-hasse-integral-translation-sources)

In the formal proof, Mathlib's `IsHomogeneous` uses weight one on base variables. The local `weight_one_eq` identifies `Finsupp.weight 1 n` with `n.degree`, using Mathlib's `Finsupp.degree_eq_weight_one` in the reverse orientation. `biHom_C` rewrites the inner hypothesis to a degree equality. In `biHom_shiftPoly`, rewriting the goal $\operatorname{degree}(m)=d$ by the reverse of the local identity lets the input homogeneity apply to the nonzero coefficient at $m$. The product's degree is put in support-sum form by `Finsupp.degree_apply`. On output, fix $\beta$ and take a nonzero coefficient at $n$. The established predicate gives $|n|+|\beta|=d$, where `Finsupp.degree_eq_sum` converts the degree of $\beta$ to the sum over all labels. In the second field of `e_one_integral_of`, Lean rewrites the output weight by `weight_one_eq` and uses natural-number arithmetic to get $|n|=d-|\beta|$. In the third field, $d<|\beta|$ makes a nonzero coefficient impossible. Extensionality then gives the zero polynomial. This last field gives actual vanishing even though natural-number subtraction alone would assign degree zero in the second field. $\square$ [A2, `FinsuppStepInduction.lean:224–225,321–331,352–364,449–458`](../sources/SOURCES.md#ch08-hasse-integral-translation-sources)

**Remarks.** The degree fields require only homogeneity in addition to the common signature. The zero polynomial satisfies the homogeneity predicate for every $d$, and its shift is zero. If a direction is zero, the translation is independent of its parameter, so all coefficients of positive order in that direction vanish. If all directions are zero, the only potentially nonzero slice is $H_0Q=Q$. The substitutions, convolutions and coefficient tests apply in every field characteristic allowed by the signature.

The integrality hypotheses can each be tested separately. In Example 1, divide only the first direction by $3$, which amounts to substituting $s/3$ for $s$. The order $(1,0)$ coefficient is $(5x+7y)/3$ and both scalar coefficients have norm $3$. The original $Q$ is still integral and homogeneous. Alternatively, keep both directions and replace $Q$ by $Q/3$. Then the coefficient at $t$ is $(x+y)/3$, again with both scalar norms equal to $3$. The directions are still integral, and both translated polynomials retain total degree two on nonzero double coefficients. [Expository]

**The actual finite-term consumer [Lean, read].** In `KOneConsequence.lean:26,37`, `Top.e_one_integral` is `e_one_integral_of`, and `Top.termBound` is `TermBound_of e_one_identity e_one_integral`. In each multinomial term, `ETerm.term_bound` uses the low-linear-factor multiplicities as $\beta$. The input polynomial $Q$ is the low operator in the product `topMonoP e * lowPoly Q`. Line 416 invokes the published pairing identity on that product with directions extended by zero on the top variables. Then `hasseDir_topLow` puts the shifted product in the form `topMonoP e * lowPoly (hasseDir b β Q)`. The top monomial has been fixed by the shift. The base variables in $H_\beta Q$ are renamed into the low summand. Via `jetPair_topLow`, the sum uses coefficients at $n\in\operatorname{supp}(H_\beta Q)$, and line 434 uses this same $\beta,n$ in the witness. [A2, `NormNatCastLeOfDvd.lean:104–112,122–158,386–390,411–418,434`](../sources/SOURCES.md#ch08-hasse-integral-translation-sources)

The scalar named `cR` at line 457 is precisely $[X^n]H_\beta Q$. Line 477 applies `(h2 K Lw κ b β Q).1 hQ hb n` to bound its norm by one. Here $b$ is the original family on the low variables and the norm is the same one used for all the other factors of the term. This use takes the first field only. `TermBound_of` uses the original homogeneity of $Q$ and $|e|+d_Q=D$ at lines 503–510 to restrict the unshifted pairing to degree $D$. It forwards both Hasse supplies at line 539. In the next layer `Top.entryStar` passes `Top.hasseDegree`, the separate support theorem `hasseDerivSupport`. The call at `NormLeOfDvd.lean:375` recovers an original supported exponent $n_0$ with $n\le n_0$ and $|n|+|\beta|=|n_0|$. Line 390 uses its equality in the norm comparison. This supplies the sitewise information used in the existing entry argument. [Finite entry estimate](#8452-from-a-finite-jet-expansion-to-entrystar) · [Declaration ledger](../sources/SOURCES.md#ch08-hasse-integral-translation-sources)

This is an author-level local R3 reading of A2's production bodies and their direct use sites. The pinned archive and Mathlib versions are recorded in the source register. The exact finite calculations check the examples. The existing pairing and capacity results keep their recorded review scopes. The deeper class supplies `theorem_s_uniform`, `restGc` and `first_kernel_law_global_small`, and the lattice comparison hypothesis `adm7`, retain the named boundaries of the earlier sections. Independent review of this exposition and declaration-level kernel evidence for this reading remain open. [Source register](../sources/SOURCES.md#ch08-hasse-integral-translation-sources)

#### 8.4.10.3 Hasse iteration in characteristic $p$

The [standalone section](08-hasse-iteration-p-typical-generators-and-kernels.md) uses the iteration law and Lucas digits to generate Hasse operators and compute their coordinate common kernel. It explains the loss of detection under the factorial pairing and the direction of the minor-capacity implication.

### 8.4.11 Partition multiplicities, residual capacities, and the numerical bridge `ea_brNum`

**Motivation [Expository].** Sections 8.4.5.1, 8.4.9, and 8.4.10 established three ultrametric Gauss bounds — `kernel_a_one_generic`, `kernel_a_two_generic`, and `kernel_b_generic` — on the frame jet of a single local kernel restricted to place $v$ at lift step $j < X.\mathrm{mm}$. Those three theorems speak the language of a generic determinantal operator on $S = \mathbb Z/(2\nu)\mathbb Z$: they take an abstract column count $\mathrm{colN}(s)$ and column-height array $\mathrm{hts}(s, c)$, extract the height-one top count $A _ s = \mathrm{alG}(s)$, leave $B _ s = \mathrm{capG}(s)$ residual minors of total degree $L _ s = \mathrm{lsG}(s)$, and output thresholds $G _ 1 = \mathrm{excessGain}$, $G _ 2 = G - \sum _ {s \in V} A _ s$, and $G = \mathrm{gainG}$. Yet the lattice chain of Section 8.4.5 (`VolumeRatio₂`, `EntCondition`, `ZL_bound`, and `LowTermBound`) speaks a completely different language: its step gains $X.\mathrm{g0v}(v, j+1) = \mathrm{gA}$, $X.\mathrm{gv}(v, j+1) = \mathrm{gB}$, and even-top compensation $X.\mathrm{alEven}(v)$ are defined directly from the Harish-Chandra base weight $\lambda _ 0(v)$ and the step-shift sequence $w(v)$ on $\mathrm{Fin}(n')$ (`src/Formalism/SharpRestriction/GrowthBounds/FormalGroupSystem.lean:28–70,321–326,355`).

Why do these two descriptions agree on the nose for every step $j < X.\mathrm{mm}$, and how do the weight and shift parameters simultaneously control the top count, the residual minor capacity, and the logarithmic factorial loss of the **same** restricted kernel? The answer is a classical conjugate-partition calculation on the shifted row-length profile $\nu _ {j+1}(s, i)$ (`[Stanley2012, §1.8, p. 68]`; compare Mathlib's `YoungDiagram.rowLen` and `YoungDiagram.colLen` in `Mathlib/Combinatorics/Young/YoungDiagram.lean:274,322`). Viewing $\nu _ {j+1}(s, 1) \ge \nu _ {j+1}(s, 2) \ge \dots \ge \nu _ {j+1}(s, N _ {j+1}) \ge 0$ as the rows of a Young diagram, the determinantal test at site $s$ builds one minor for each column $0 \le c < \nu _ {j+1}(s, 1)$, of height $h _ c = \operatorname{card}\lbrace i : c < \nu _ {j+1}(s, i)\rbrace $. Reflecting the diagram across its main diagonal turns two arithmetic facts into immediate consequences of dominance and monotonicity in `X.std v`:

1. **Multiplicity of height one cancels the step shift.** Columns of height $h _ c = 1$ form the exact half-open interval $[\nu _ {j+1}(s, 2), \nu _ {j+1}(s, 1))$. Because both $\nu _ {j+1}(s, 1) = \lambda _ 0(s, 0) + w _ {j+1}(s)$ and $\nu _ {j+1}(s, 2) = \lambda _ 0(s, 1) + w _ {j+1}(s)$ lie in the head block, their difference $\lambda _ 0(s, 0) - \lambda _ 0(s, 1)$ is **independent of the step $j+1$ and of $w _ {j+1}(s)$**.
2. **Residual minors absorb the step shift and double-count the remaining boxes.** All remaining columns stay in the residual minor product $Q$: on $TT$, there are $\nu _ {j+1}(s, 2) = \lambda _ 0(s, 1) + w _ {j+1}(s)$ columns of height $h _ c \ge 2$ (growing with $w _ {j+1}(s)$ along the chain), while off $TT$ all $\nu _ {j+1}(s, 1)$ columns remain residual. Counting boxes by columns versus rows equates $\sum _ {c} h _ c - A _ s$ with $\sum _ i \nu _ {j+1}(s, i) - \mathrm{al}(s)$, matching the residual degree sum and the digit-sum loss $\Delta$.

Before stating the definitions, we record an exact declaration check on the two spellings in the archive [Lean, read]: **`ea_BrNum` and `ea_brNum` are distinct declarations, not alternate spellings of one theorem.** In `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaGeCOfNorm.lean:177–193`, `ea_BrNum` (capital `B`) is a `def ... : Prop` packaging the three numerical identities for `(g0v, gv, alEven)` and entering `ea_A1U` (`:198`), `ea_A2U` (`:211`), and `ea_BU` (`:224`) as an explicit hypothesis `(hN : ea_BrNum X)`. In `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/GainOfCapacityLoss.lean:252–256`, `ea_brNum` (lowercase `b`) is the producer `theorem` proving `ea_BrNum X` from `X.std v` and the conjugate-partition lemmas of `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaNuTwoLeOne.lean:14–201`; it is passed as the real argument `(ea_brNum X)` at all three production call sites in `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/FirstTheoremPlaceBound.lean:22,26,30`. (The community guide `[LUMI, docs/04, line 152]` and its underlying report `frontier-f-divisibility.md:253–262` mention only `ea_BrNum` on the `ea_A1U` / `gA` branch [Community], without distinguishing the `Prop` interface from `ea_brNum` or tracing the second and third conjuncts consumed by `ea_A2U` and `ea_BU`.)

**Worked examples [Expository].** Both examples satisfy every clause of `Std` (`src/Formalism/SharpRestriction/GrowthBounds/FormalGroupSystem.lean:89–102`) at the minimal allowed prime $p = 5$, with even orbit length $n' = 2$ ($\nu = 1$, $S = \mathbb Z/2\mathbb Z = \lbrace 0, 1\rbrace $, site $0$ even and site $1$ odd), minimal positive Hecke rank $r = 1$, and active top set $TT = \lbrace 0, 1\rbrace $, so $\gamma _ 5 = \frac{5}{24}$, $\mathrm{oddT}(TT) = \lbrace 1\rbrace $, $TT \setminus \mathrm{oddT}(TT) = \lbrace 0\rbrace $, and $\mathrm{dSet}(TT, 0) = \mathrm{dSet}(TT, 1) = \lbrace 1\rbrace $.

1. **Minimal nonzero parameters and minimal nonzero Hecke index ($i = 1$).** Take $k _ 1 = 1$ (minimal with $2r = 2 \le k _ 1 + 1 = 2$), $t = 0$, $m = 1$, $c = 0$, and step $j = 0 < 1$, so the target step is $J = j + 1 = 1$ with source and target dimensions $r _ 0 = \mathrm{NN}(1, 0, 0) = 2$ and $r _ 1 = \mathrm{NN}(1, 0, 1) = 3$. Put $\lambda _ 0(0) = (2, 0)$, $\lambda _ 0(1) = (1, 0)$, and $w _ 1(0) = 0$, $w _ 1(1) = 1$ (checking `IsDominant`, `IsBaseWeight` with $a = (2, 1)$ and $b = (0, 0)$, and `w_low`: $0 \le w _ 1(s)$ and $-\lambda _ 0(s, 1) = 0 \le w _ 1(s)$).

   - *Row profiles and conjugate columns at $J = 1$.* At the even site $s = 0$, the two head rows ($i = 1, 2$) and single tail row ($i = 3$, block $\ell = 1$) are

     $$
     \nu _ 1(0) = (2 + 0,\ 0 + 0,\ -0 + 0) = (2, 0, 0).
     $$

     Thus $\mathrm{colN}(0) = 2$, and for $c \in \lbrace 0, 1\rbrace $ the column heights $h _ c = \operatorname{card}\lbrace 1 \le i \le 3 : c < \nu _ 1(0, i)\rbrace $ are $(h _ 0, h _ 1) = (1, 1)$. The height-one interval is $[\nu _ 1(0, 2), \nu _ 1(0, 1)) = [0, 2) = \lbrace 0, 1\rbrace $, giving $A _ 0 = \mathrm{alG}(0) = 2 = 2 - 0 = \mathrm{al}(0)$, residual minor count $B _ 0 = \mathrm{capG}(0) = 2 - 2 = 0 = \nu _ 1(0, 2)$, and residual degree $L _ 0 = \mathrm{lsG}(0) = (1 + 1) - 2 = 0$.

     At the odd site $s = 1$, the shift $w _ 1(1) = 1$ gives the staircase profile

     $$
     \nu _ 1(1) = (1 + 1,\ 0 + 1,\ -1 + 1) = (2, 1, 0).
     $$

     Again $\mathrm{colN}(1) = 2$, with column heights $(h _ 0, h _ 1) = (2, 1)$ satisfying $h _ c \le r _ 0 = 2$. Column $c = 0 \in [0, 1)$ has height $2$ and stays as a $2 \times 2$ residual minor, while column $c = 1 \in [\nu _ 1(1, 2), \nu _ 1(1, 1)) = [1, 2)$ has height $1$ and becomes a top linear form: $A _ 1 = 1 = \lambda _ 0(1, 0) - \lambda _ 0(1, 1)$ (canceling $w _ 1(1) = 1$), $B _ 1 = 2 - 1 = 1 = \nu _ 1(1, 2)$, and $\sum _ {c=0}^1 h _ c = 2 + 1 = 3 = 2 + 1 + 0 = \sum _ {i=1}^3 \nu _ 1(1, i)$, so $L _ 1 = 3 - 1 = 2$.

   - *Loss and the three conjuncts of `ea_BrNum`.* Since $\ell _ 5(2) = \ell _ 5(1) = 1$ and $\ell _ 5(0) = 0$, the loss is

     $$
     \Delta = \bigl(3 \cdot 1 + 6 \cdot 0\bigr) + \bigl(3 \cdot 1 + 6 \cdot 1\bigr) + \bigl(1^2 + 1^2\bigr) = 3 + 9 + 2 = 14.
     $$

     In `excessGain` (`g0v`), the natural-number test $2e + 1 \in \mathrm{dSet}(TT, s) = \lbrace 1\rbrace $ excludes $e = 0$ at both sites, but leaves every $e \ge 1$ ($2e + 1 = 3, 5, \dots \notin \lbrace 1\rbrace $) active. For $s = 0$, the partner $0 + (2e+1) \equiv 1 \pmod 2$ has $B _ 1 = 1 > 2/5^{2e+1}$, contributing $0$. For $s = 1$, the partner $1 + (2e+1) \equiv 0 \pmod 2$ has $B _ 0 = 0$, contributing $\sum _ {e \ge 1} 5^{-(2e+1)} = \frac{1/125}{1 - 1/25} = \frac{1}{120}$. In `gainG` (`gv`), the odd source $s = 1$ meets $B _ 0 = 0$ at every $e \ge 0$, so $\min(5^{-(2e+1)}, 0) = 0$ and $\gamma _ 5(A _ 0 + A _ 1) = \frac{5}{24}(2 + 1) = \frac{5}{8}$. Finally, `alEven` sums over $TT \setminus \mathrm{oddT}(TT) = \lbrace 0\rbrace $ and equals $A _ 0 = 2$. All three identities hold:

     $$
     \mathrm{g0v}(v, 1) = \frac{1}{120} - 14 = -\frac{1679}{120}, \qquad \mathrm{gv}(v, 1) = \frac{5}{8} - 14 = -\frac{107}{8}, \qquad \mathrm{alEven}(v) = 2.
     $$


   - *Minimal nonzero Hecke index $i = 1$ versus $i = 0$, and the integer ceiling endpoint.* Choose injective columns in $\mathrm{Fin}(3)$: $I(0, 0) = (1)$ and $I(0, 1) = (2)$ at $s = 0$, and $I(1, 0) = (0, 1)$ and $I(1, 1) = (2)$ at $s = 1$. At $i = 0$ ($\ell = r = 1$ in `Zop`), the scaling exponent $E _ 0$ (`ea_Exp`) is $0$ and `ea_A2U` gives threshold $\mathrm{gv} - \mathrm{alEven} = -\frac{107}{8} - 2 = -\frac{123}{8}$, which the scalar $\mathrm{cl}(v, m, 1, 1)$ of valuation $\ge \mathrm{alEven}(v) = 2$ lifts back to $-\frac{107}{8}$. At the minimal nonzero index $i = 1$ ($\ell = 0$, selected column set $J _ 1^{\mathrm{col}} = \lbrace 0\rbrace $), the two even height-one minors miss column $0$ and contribute shortfall $(1 - 0) + (1 - 0) = 2$, while the odd $2 \times 2$ minor hits column $0$ once and the odd $1 \times 1$ minor misses it, contributing $1 + 0 = 1$; thus $E _ 1 = 3$ (`PIvS` carries $5^{E _ 1} = 5^3$) and `ea_BU` directly supplies full level $\mathrm{gv}(v, 1) = -\frac{107}{8}$. If $e _ O = 8$ and $d _ G(0) = 0$, then $x = \mathrm{gv}(v, 1) e _ O = -107 \in \mathbb Z$ lies on an exact integer boundary of $\lceil \cdot \rceil$: `formB_lim` sets $\delta = \frac{x - \lceil x \rceil + 1}{e _ O + 1} = \frac{1}{9} > 0$, shifting $x$ to $(-\frac{107}{8} - \frac{1}{9}) \cdot 8 = -107 - \frac{8}{9} \in (-108, -107]$, whose ceiling remains $-107$.

2. **Degeneracy with multiplicity (repeated top weights and repeated tail blocks).** Take $k _ 1 = 2$ ($3$ head rows), $t = 1$ (each tail block has multiplicity $t + 1 = 2$), $m = 2$, $r = 1$ ($2r = 2 \le k _ 1 + 1 = 3$), $c = 1$, and $j = 1 < 2$, so $J = j + 1 = 2$ with $r _ 0 = \mathrm{NN}(2, 1, 1) = 5$ and $r _ 1 = \mathrm{NN}(2, 1, 2) = 7$. At the even site $s = 0$, give the top weight multiplicity two by setting $\lambda _ 0(0) = (1, 1, -1)$ with shifts $w _ 1(0) = 1$, $w _ 2(0) = 2$; at the odd site $s = 1$, set $\lambda _ 0(1) = (3, 1, -1)$ with constant shifts $w _ 1(1) = w _ 2(1) = 1$ (attaining the sharp `w_low` boundary $-\lambda _ 0(s, 2) = 1 = w _ 1(s)$ at both sites and the `w_mono` equality boundary at $s = 1$).

   - *Degenerate row multiplicities and empty height-one interval.* At $J = 2$ ($N _ 2 = 7$: head $i \in \lbrace 1, 2, 3\rbrace $, first tail block $i \in \lbrace 4, 5\rbrace $ with $\ell = 1$, last tail block $i \in \lbrace 6, 7\rbrace $ with $\ell = 2$):

     $$
     \nu _ 2(0) = (3, 3, 1, 1, 1, 0, 0), \qquad \nu _ 2(1) = (4, 2, 0, 0, 0, 0, 0).
     $$

     At $s = 0$, the part $3$ has multiplicity $2$, the part $1$ has multiplicity $3$ (merging the third head row with the two $\ell = 1$ tail rows $-w _ 1(0) + w _ 2(0) = 1$), and the last block vanishes. Its $\mathrm{colN}(0) = 3$ conjugate column heights are $(h _ 0, h _ 1, h _ 2) = (5, 2, 2)$ — notice $h _ 0 = 5 = r _ 0$ attains the sharp upper bound of `ea_colH_le`, and **no column has height $1$** because the half-open interval $[\nu _ 2(0, 2), \nu _ 2(0, 1)) = [3, 3) = \emptyset$ is empty (`[Stanley2012, §1.8, p. 68]`). Even though $0 \in TT$, the top count degenerates to $A _ 0 = \mathrm{alG}(0) = 3 - 3 = 0$ ($\ell _ 5(0) = 0$), turning all $B _ 0 = \mathrm{capG}(0) = 3$ columns into residual minors of total degree $L _ 0 = 5 + 2 + 2 - 0 = 9 = 3 + 3 + 1 + 1 + 1 + 0 + 0$.

     At $s = 1$, five rows vanish at the `0 ≤ nu` endpoint ($i = 3$ by $\lambda _ 0(1, 2) + w _ 2(1) = 0$ and $i = 4, 5, 6, 7$ by $w _ 1(1) = w _ 2(1)$), giving $\mathrm{colN}(1) = 4$ and column heights $(2, 2, 1, 1)$, so $A _ 1 = 4 - 2 = 2$, $B _ 1 = 2$, and $L _ 1 = 6 - 2 = 4$.

   - *Complete saturation of the odd-power series.* Here $\ell _ 5(9) = 2$ and $\ell _ 5(2) = \ell _ 5(4) = 1$, so

     $$
     \Delta = \bigl(7 \cdot 0 + 35 \cdot 2\bigr) + \bigl(7 \cdot 1 + 35 \cdot 1\bigr) + \bigl(0^2 + 1^2\bigr) = 70 + 42 + 1 = 113.
     $$

     Because the multiplicity degeneracy at $s = 0$ moved all three columns into $B _ 0 = 3$, the odd source $s = 1$ ($A _ 1 = 2$) now faces partner capacity $B _ 0 = 3 > \frac{2}{5} \ge \frac{2}{5^{2e+1}}$ at **every** shift $e \ge 0$. Consequently:
     - in `excessGain` (`g0v`), $\max(2/5^{2e+1} - 3, 0) = 0$ for every $e \ge 1$ (and $e = 0$ is excluded by $1 \in \mathrm{dSet}$), so the positive series collapses to $0$;
     - in `gainG` (`gv`), $\min(2/5^{2e+1}, 3) = 2/5^{2e+1}$ for every $e \ge 0$, whose geometric sum $\sum _ {e \ge 0} 2/5^{2e+1} = 2\gamma _ 5$ cancels $\gamma _ 5(A _ 0 + A _ 1) = 2\gamma _ 5$ identically;
     - in `alEven`, $A _ 0 = 0$, so the zero-index even-position loss vanishes!

     Hence all three components of `ea_BrNum` collapse to exact integers:

     $$
     \mathrm{g0v}(v, 2) = -113, \qquad \mathrm{gv}(v, 2) = -113, \qquad \mathrm{alEven}(v) = 0, \qquad \mathrm{gv}(v, 2) - \mathrm{alEven}(v) = -113.
     $$

     (Meanwhile, if a column choice $I$ repeats a target column inside one of the $h _ c \ge 2$ residual minors — say $I(0, 1) = (0, 0)$ on the $2 \times 2$ minor $c = 1$ — then `colFac` has two identical columns and vanishes identically, so `ea_brScale` and `ea_BrJet` take their zero disjunct before `ea_BrNum` is invoked; for injective choices such as $I(0, 0) = (0,1,2,3,4)$, $I(0, 1) = (1, 2)$, $I(0, 2) = (0, 3)$, $I(1, 0) = (0, 1)$, $I(1, 1) = (2, 3)$, $I(1, 2) = (0)$, $I(1, 3) = (4)$, one checks $E _ 1 = (0 + 1 + 0) + (1 + 0 + 1 + 0) = 3$ at $i = 1$.)

**Definitions [Lean, read].** Fix a prime $p$ and a formal-group system $X : \mathrm{Sys}\ p$ (`src/Formalism/SharpRestriction/GrowthBounds/FormalGroupSystem.lean:264–278`). At each place $v : X.\mathrm{Pl}$ (`Fin X.G.P.nV`) and step index $j < X.\mathrm{mm}$ (with target lift index $J = j + 1 \in [1, X.\mathrm{mm}]$), the projection `X.std v` supplies the validity predicate `Std p n' k1 t m c r TT a b lam0 w` (`:89–102`, instantiated at $n' = X.G.P.n'(v)$, $k _ 1 = X.G.P.m$, $t = X.t$, $m = X.\mathrm{mm}$, $c = X.\mathrm{Fl}.c$, $r = X.G.P.r$, $TT = X.\mathrm{TT}(v)$, $\lambda _ 0 = X.G.P.\mathrm{lam0}(v)$, $w = X.w(v)$), which conjoins:

- $p \ge 5$ prime, $n' \ge 2$ even (so $\nu := n'/2 \ge 1$ and $n' = 2\nu$, `ea_neZero` and `ea_hn` at `EaGeCOfNorm.lean:110–115`), $r \ge 1$, $2r \le k _ 1 + 1$ (hence $k _ 1 \ge 1$), and $m \ge 1$;
- dominance `IsDominant lam0` (`∀ s, Antitone (lam0 s)`, `src/Formalism/SharpRestriction/GrowthBounds/UnramifiedQuadraticSetting.lean:65`) and `IsBaseWeight TT a b c lam0` (`:59–64`);
- initial lower bound `w_low` ($c \le w _ 1(s)$ and $-\lambda _ 0(s, k _ 1) \le w _ 1(s)$ for all $s$) and chain monotonicity `w_mono` ($w _ \ell(s) \le w _ {\ell+1}(s)$ for $1 \le \ell < m$).

Set $N _ J := \mathrm{NN}(k _ 1, t, J) = k _ 1 + 1 + J(t + 1)$ (`FormalGroupSystem.lean:26`), so the step-$j$ kernel has source rank $r _ 0 = N _ j = N _ {J-1}$ and target rank $r _ 1 = N _ {j+1} = N _ J$.

1. **System-side row lengths and gains on $\mathrm{Fin}(n')$ (`FormalGroupSystem.lean:23–70,321–326,355,396–400`).** Writing $\mathrm{lamI}(\lambda _ 0, s, i) = \lambda _ 0(s, i-1)$ for $1 \le i \le k _ 1 + 1$ (and $0$ otherwise), the shifted row-length profile at step $J$ is

   $$
   \nu _ J(s, i) = \mathrm{nu}(t, \lambda _ 0, w, J, s, i) := \begin{cases}
   \lambda _ 0(s, i-1) + w _ J(s), & 1 \le i \le k _ 1 + 1, \cr
   -w _ {\lfloor (i - (k _ 1 + 2))/(t + 1) \rfloor + 1}(s) + w _ J(s), & k _ 1 + 1 < i \le N _ J, \cr
   0, & \text{otherwise},
   \end{cases}
   $$

   with conjugate column height $h _ {J,s}(c) = X.\mathrm{colHt}(v, J, s, c) := \operatorname{card}\lbrace 1 \le i \le N _ J : c < \nu _ J(s, i)\rbrace $ (`ea_colH`, `EaNuTwoLeOne.lean:14–15`). From $\nu _ J$ the archive defines the integer statistics (`:33–49`):

   $$
   \mathrm{al}(s) := \mathbf{1} _ {s \in TT}\bigl(\mathrm{lamI}(\lambda _ 0, s, 1) - \mathrm{lamI}(\lambda _ 0, s, 2)\bigr), \qquad \mathrm{cap} _ J(s) := \begin{cases} \nu _ J(s, 2), & s \in TT, \cr  \nu _ J(s, 1), & s \notin TT, \end{cases}
   $$


   $$
   \mathrm{lsz} _ J(s) := \sum _ {i = 1}^{N _ J} \nu _ J(s, i) - \mathrm{al}(s), \qquad \mathrm{lgp} _ p(x) := \begin{cases} 0, & x \le 0, \cr  1 + \lfloor \log _ p(x.\mathrm{toNat}) \rfloor, & x > 0, \end{cases}
   $$


   $$
   \mathrm{de} _ J := \sum _ {s \in \mathrm{Fin}(n')} \Bigl(N _ J\thinspace \mathrm{lgp} _ p(\mathrm{al}(s)) + N _ {J-1} N _ J\thinspace \mathrm{lgp} _ p(\mathrm{lsz} _ J(s))\Bigr) + \sum _ {s \in TT} \mathrm{lgp} _ p(\mathrm{al}(s))^2,
   $$

   and from these the three place numbers consumed by the chain: $X.\mathrm{g0v}(v, J) := \mathrm{gA}(p, t, TT, \lambda _ 0, w, J)$ (`:66–70,325`), $X.\mathrm{gv}(v, J) := \mathrm{gB}(p, t, TT, \lambda _ 0, w, J)$ (`:57–61,323`), and $X.\mathrm{alEven}(v) := \sum _ {s \in TT,\thinspace  s\text{ even}} \mathrm{al}(s)$ (`:355`).

2. **Real call arguments and the interface `ea_BrNum` on $\mathbb Z/(2\nu)\mathbb Z$ (`EaGeCOfNorm.lean:117–193`, `StatementG.lean:19–30`, `StatementA.lean:104–113`).** The canonical value-preserving equivalence $e _ v : \mathrm{Fin}(n') \xrightarrow{\sim} S _ v := \mathbb Z/(2\nu)\mathbb Z$ (`ea_e X v = ea_eS (ea_hn X v)`, `s ↦ (s.val : ZMod (2*ν))`, `:117–130`) transports $TT$ to $TT _ v := TT.\mathrm{map}(e _ v)$ (`ea_TT X v`, `:143`) and passes to the generic Gauss theorems at $(v, j)$ the exact column-count and height functions (`ea_colN` and `ea_hts`, `:132–135`)

   $$
   \mathrm{colN} _ v(\bar s) := \bigl(\nu _ {j+1}(e _ v^{-1}(\bar s), 1)\bigr).\mathrm{toNat}, \qquad \mathrm{hts} _ v(\bar s, c) := X.\mathrm{colHt}\bigl(v, j+1, e _ v^{-1}(\bar s), c.\mathrm{val}\bigr),
   $$

   together with column selections `ea_Ic X v j I` (`:140–141`) and variable restriction `ea_eps X v j` (`:145–147`). On $\mathbb Z/(2\nu)\mathbb Z$, the frame statistics are natural numbers (`StatementG.lean:19–30`, `StatementAB.lean:95–102`):

   $$
   \mathrm{alG}(\bar s) := \mathbf{1} _ {\bar s \in TT _ v}\thinspace \operatorname{card}\lbrace c : \mathrm{hts} _ v(\bar s, c) = 1\rbrace , \qquad \mathrm{capG}(\bar s) := \mathrm{colN} _ v(\bar s) - \mathrm{alG}(\bar s), \qquad \mathrm{lsG}(\bar s) := \sum _ c \mathrm{hts} _ v(\bar s, c) - \mathrm{alG}(\bar s),
   $$

   with natural-number digit length $\mathrm{lgN} _ p(x)$ ($0$ at $x = 0$, $1 + \lfloor \log _ p x \rfloor$ for $x > 0$) and loss $\mathrm{deLoss}(p, N _ j, N _ {j+1}, TT _ v, \mathrm{alG}, \mathrm{lsG})$. The proposition `ea_BrNum X : Prop` (`EaGeCOfNorm.lean:177–193`) asserts that for every $v : X.\mathrm{Pl}$ and every $j < X.\mathrm{mm}$:

   $$
   \mathrm{excessGain}\bigl(p, TT _ v, \mathrm{dSet}(TT _ v), \mathrm{alG}, \mathrm{capG}, \mathrm{deLoss}\bigr) = X.\mathrm{g0v}(v, j+1),
   $$


   $$
   \mathrm{gainG}\bigl(p, TT _ v, \mathrm{oddT}(TT _ v), \mathrm{alG}, \mathrm{capG}, \mathrm{deLoss}\bigr) = X.\mathrm{gv}(v, j+1),
   $$


   $$
   \sum _ {\bar s \in TT _ v \setminus \mathrm{oddT}(TT _ v)} \bigl(\mathrm{alG}(\bar s) : \mathbb R\bigr) = X.\mathrm{alEven}(v).
   $$


**Lemma (conjugate column heights, multiplicity summation, and `ea_brNum`) [Lean, read].** *Let $p$ be prime and let $X : \mathrm{Sys}\ p$. Fix a place $v : X.\mathrm{Pl}$ with `h := X.std v` and a step $j < X.\mathrm{mm}$, and put $J = j + 1 \in [1, X.\mathrm{mm}]$.*

1. *Every row length at step $J$ is nonnegative and dominated by the first two head rows (`ea_nu_nonneg`, `ea_nu_le_two`, `ea_nu_two_le_one`, `ea_nu_le_one`, `EaNuTwoLeOne.lean:45–95`): for all $s \in \mathrm{Fin}(n')$,*

   $$
   0 \le \nu _ J(s, i) \quad (\forall i \in \mathbb N), \qquad \nu _ J(s, i) \le \nu _ J(s, 2) \le \nu _ J(s, 1) \quad (2 \le i \le N _ J).
   $$

   *Moreover, $\nu _ {j+1}(s, i) = 0$ throughout the last tail block $N _ j < i \le N _ {j+1}$ (`ea_nu_last`, `:96–104`), so every column height satisfies $\mathrm{hts} _ v(\bar s, c) \le N _ j = r _ 0$ (`ea_colH_le`, `:106–119`; `ea_hp`, `EaGeCOfNorm.lean:137–138`).*
2. *For each $s \in \mathrm{Fin}(n')$, a column index $0 \le x < \nu _ J(s, 1)$ has height $h _ {J,s}(x) = 1$ if and only if $\nu _ J(s, 2) \le x$, cutting out the half-open interval $[\nu _ J(s, 2), \nu _ J(s, 1))$ of cardinality $\lambda _ 0(s, 0) - \lambda _ 0(s, 1)$ (`ea_colH_eq_one`, `ea_card_one`, `EaNuTwoLeOne.lean:126–178`), while summing column heights over $0 \le x < \nu _ J(s, 1)$ equals the row sum $\sum _ {i = 1}^{N _ J} \nu _ J(s, i)$ (`ea_sum_colH`, `:179–201`). Consequently, for every $\bar s \in \mathbb Z/(2\nu)\mathbb Z$ with $s = e _ v^{-1}(\bar s)$ (`ea_alG`, `ea_capG`, `ea_lsG`, `GainOfCapacityLoss.lean:74–138`),*

   $$
   \bigl(\mathrm{alG}(\bar s) : \mathbb Z\bigr) = \mathrm{al}(s), \qquad \bigl(\mathrm{capG}(\bar s) : \mathbb Z\bigr) = \mathrm{cap} _ J(s), \qquad \bigl(\mathrm{lsG}(\bar s) : \mathbb Z\bigr) = \mathrm{lsz} _ J(s).
   $$

3. *Transporting cyclic shifts and parity subsets along $e _ v$ identifies $\mathrm{deLoss} = \mathrm{de} _ J$ (`ea_deLoss`, `:173–190`) and establishes all three conjuncts of `ea_BrNum X` (`gain_of_capacity_loss`, `ea_gainG`, `ea_sumEven`, `ea_brNum`, `:192–256`).*

*Proof.*

1. *Positivity, second-row dominance, and row-height bound.* From `h.r_pos` ($1 \le r$) and `h.two_r` ($2r \le k _ 1 + 1$) we have $1 \le k _ 1$, so both $i = 1$ and $i = 2$ belong to the head range $[1, k _ 1 + 1]$, where $\nu _ J(s, 1) = \lambda _ 0(s, 0) + w _ J(s)$ and $\nu _ J(s, 2) = \lambda _ 0(s, 1) + w _ J(s)$ (`ea_nu_head`, `EaNuTwoLeOne.lean:29–33`). By induction along `h.w_mono`, $w _ \ell(s) \le w _ {\ell'}(s)$ whenever $1 \le \ell \le \ell' \le m$ (`std_w_le_w_of_le`, `:39–43`).
   - For $1 \le i \le k _ 1 + 1$, antitone dominance `h.dom` gives $\lambda _ 0(s, k _ 1) \le \lambda _ 0(s, i-1)$ and `h.w_low` gives $-\lambda _ 0(s, k _ 1) \le w _ 1(s) \le w _ J(s)$, so $\nu _ J(s, i) = \lambda _ 0(s, i-1) + w _ J(s) \ge 0$.
   - For $k _ 1 + 1 < i \le N _ J$, integer division gives $\ell := \lfloor (i - (k _ 1 + 2))/(t + 1) \rfloor + 1 \in [1, J]$ (`ea_block_le`, `:23–27`), so $\nu _ J(s, i) = -w _ \ell(s) + w _ J(s) \ge 0$ (`ea_nu_nonneg`, `:45–60`). Outside $[1, N _ J]$, $\nu _ J(s, i) = 0$ by definition.

   Next, $\lambda _ 0(s, 1) \le \lambda _ 0(s, 0)$ gives $\nu _ J(s, 2) \le \nu _ J(s, 1)$ (`ea_nu_two_le_one`, `:81–86`). For any $2 \le i \le N _ J$: if $i \le k _ 1 + 1$, then $\lambda _ 0(s, i-1) \le \lambda _ 0(s, 1)$ (`ea_lamI_anti`, `:17–21`) gives $\nu _ J(s, i) \le \nu _ J(s, 2)$; if $k _ 1 + 1 < i \le N _ J$, then combining $w _ 1(s) \le w _ \ell(s)$, $-\lambda _ 0(s, k _ 1) \le w _ 1(s)$, and $\lambda _ 0(s, k _ 1) \le \lambda _ 0(s, 1)$ yields

   $$
   \nu _ J(s, i) = -w _ \ell(s) + w _ J(s) \le -w _ 1(s) + w _ J(s) \le \lambda _ 0(s, k _ 1) + w _ J(s) \le \lambda _ 0(s, 1) + w _ J(s) = \nu _ J(s, 2)
   $$

   (`ea_nu_le_two`, `:62–80`), whence $\nu _ J(s, i) \le \nu _ J(s, 1)$ for all $1 \le i \le N _ J$ (`ea_nu_le_one`, `:88–94`). At $J = j + 1$, if $N _ j < i \le N _ {j+1}$, then $j(t+1) \le i - (k _ 1 + 2) < (j+1)(t+1)$, so $\lfloor (i - (k _ 1 + 2))/(t+1) \rfloor = j$, giving $\nu _ {j+1}(s, i) = -w _ {j+1}(s) + w _ {j+1}(s) = 0$ (`ea_nu_last`, `:96–104`). For any $x \in \mathbb N$, $x < 0$ is impossible, so $\lbrace 1 \le i \le N _ {j+1} : x < \nu _ {j+1}(s, i)\rbrace  \subseteq [1, N _ j]$, whose cardinality is at most $N _ j = r _ 0$ (`ea_colH_le`, `:106–119`).

2. *Height-one interval and Ferrers double-counting.* Since $k _ 1 \ge 1$, $N _ J \ge 2$ (`ea_NN_two`, `:120–124`). Fix $x \in \mathbb N$ with $x < \nu _ J(s, 1)$, and let $S _ x := \lbrace 1 \le i \le N _ J : x < \nu _ J(s, i)\rbrace $.
   - If $\lvert S _ x \rvert = 1$ and $x < \nu _ J(s, 2)$, then both $1 \in S _ x$ and $2 \in S _ x$, so $\lbrace 1, 2\rbrace  \subseteq S _ x$ forces $2 \le \lvert S _ x \rvert = 1$, a contradiction.
   - Conversely, if $\nu _ J(s, 2) \le x < \nu _ J(s, 1)$, then $1 \in S _ x$, whereas every $2 \le i \le N _ J$ satisfies $\nu _ J(s, i) \le \nu _ J(s, 2) \le x$ by part (1) and hence $i \notin S _ x$; thus $S _ x = \lbrace 1\rbrace $ has cardinality $1$ (`ea_colH_eq_one`, `:126–155`).

   Because $0 \le \nu _ J(s, 2) \le \nu _ J(s, 1)$, filtering $x \in \mathrm{range}(\nu _ J(s, 1).\mathrm{toNat})$ by $\lvert S _ x \rvert = 1$ produces the exact interval `Ico (nu ... 2).toNat (nu ... 1).toNat`, of size

   $$
   \nu _ J(s, 1).\mathrm{toNat} - \nu _ J(s, 2).\mathrm{toNat} = \nu _ J(s, 1) - \nu _ J(s, 2) = \bigl(\lambda _ 0(s, 0) + w _ J(s)\bigr) - \bigl(\lambda _ 0(s, 1) + w _ J(s)\bigr) = \lambda _ 0(s, 0) - \lambda _ 0(s, 1)
   $$

   (`ea_card_one`, `:156–178`). Reindexing `Fin N` to `range N` (`ea_card_fin`, `GainOfCapacityLoss.lean:34–44`) and splitting on $s \in TT$ gives $(\mathrm{alG}(\bar s) : \mathbb Z) = \mathrm{al}(s)$ (`ea_alG`, `:74–85`).

   Similarly, $(\mathrm{colN} _ v(\bar s) : \mathbb Z) = \nu _ J(s, 1)$ by nonnegativity (`ea_cN_cast`, `:87–89`). When $s \in TT$, $\mathrm{al}(s) = \nu _ J(s, 1) - \nu _ J(s, 2)$ (`ea_al_eq`, `:91–98`) and $\nu _ J(s, 2) \ge 0$ imply $\mathrm{alG}(\bar s) \le \mathrm{colN} _ v(\bar s)$ in $\mathbb N$, so natural-number subtraction casts without truncation (`Nat.cast_sub`):

   $$
   \bigl(\mathrm{capG}(\bar s) : \mathbb Z\bigr) = \nu _ J(s, 1) - \bigl(\nu _ J(s, 1) - \nu _ J(s, 2)\bigr) = \nu _ J(s, 2) = \mathrm{cap} _ J(s),
   $$

   while for $s \notin TT$, $\mathrm{alG}(\bar s) = 0$ and $\mathrm{capG}(\bar s) = \nu _ J(s, 1) = \mathrm{cap} _ J(s)$ (`ea_capG`, `:100–122`).

   For the box sum (`ea_sum_colH`, `EaNuTwoLeOne.lean:179–201`), write each $\lvert S _ x \rvert$ as $\sum _ {i = 1}^{N _ J} \mathbf{1} _ {x < \nu _ J(s, i)}$ and exchange the two finite sums (`Finset.sum_comm`):

   $$
   \sum _ {x = 0}^{\nu _ J(s, 1).\mathrm{toNat} - 1} \lvert S _ x \rvert = \sum _ {i = 1}^{N _ J} \operatorname{card}\bigl\lbrace 0 \le x < \nu _ J(s, 1).\mathrm{toNat} : x < \nu _ J(s, i)\bigr\rbrace .
   $$

   Since $0 \le \nu _ J(s, i) \le \nu _ J(s, 1)$ for every $1 \le i \le N _ J$, the inner filter is simply `range (nu ... i).toNat`, of cardinality $\nu _ J(s, i).\mathrm{toNat} = \nu _ J(s, i)$ in $\mathbb Z$. Moreover, $\mathrm{alG}(\bar s)$ counts columns with $h _ c = 1 \le h _ c$, so $\mathrm{alG}(\bar s) \le \sum _ c h _ c$ in $\mathbb N$; applying `Nat.cast_sub` gives $(\mathrm{lsG}(\bar s) : \mathbb Z) = \sum _ {i=1}^{N _ J} \nu _ J(s, i) - \mathrm{al}(s) = \mathrm{lsz} _ J(s)$ (`ea_lsG`, `GainOfCapacityLoss.lean:123–138`).

3. *Cyclic transport and assembly of `ea_brNum`.* For every $x \in \mathbb N$, $\mathrm{lgN} _ p(x) = \mathrm{lgp} _ p(x : \mathbb Z)$ (`ea_lg`, `:46–51`). Since $(\mathrm{alG}(\bar s) : \mathbb Z) = \mathrm{al}(s)$ and $(\mathrm{lsG}(\bar s) : \mathbb Z) = \mathrm{lsz} _ J(s)$ are nonnegative integers, their `lgN` and `lgp` values coincide, and summing along the bijection $e _ v$ (`ea_eS`) on `univ` and `TT` (`ea_sum_tT`, `:156–157`) proves $\mathrm{deLoss}(p, N _ {J-1}, N _ J, \dots) = \mathrm{de} _ J$ (`ea_deLoss`, `:173–190`; at $J = j + 1$, $N _ {J-1} = N _ j$ definitionally). Next, $e _ v$ preserves `.val` (`ea_eS_val`, `:13–15`), sends `posAdd s k` to $e _ v(s) + k$ in $\mathbb Z/(2\nu)\mathbb Z$ (`ea_eS_posAdd`, `:19–22`), sends $(s'.\mathrm{val} + n' - s.\mathrm{val}) \bmod n'$ to $(e _ v(s') - e _ v(s)).\mathrm{val}$ (`ea_eS_sub_val`, `:24–31`, giving `ea_dSet` at `:146–155`), and maps `TT.filter IsOddPos` and `TT.filter (¬ IsOddPos)` onto $\mathrm{oddT}(TT _ v)$ and $TT _ v \setminus \mathrm{oddT}(TT _ v)$ (`:211–218,238–246`). Combining this with $\mathrm{gamP}(p) = \frac{p}{p^2 - 1} = \mathrm{gam}(p)$ (`:219–220`) rewrites `excessGain` to $\mathrm{gA} = X.\mathrm{g0v}(v, j+1)$ (`gain_of_capacity_loss`, `:192–202`), `gainG` to $\mathrm{gB} = X.\mathrm{gv}(v, j+1)$ (`ea_gainG`, `:204–224`), and the even top sum to $X.\mathrm{alEven}(v)$ (`ea_sumEven`, `:226–249`), completing `ea_brNum` (`:252–256`). $\square$

**Theorem (conditional counting–valuation bridge to the place bounds and mixed-index lattice chain) [Lean, read].** *Let $p$ be prime, let $D$ be a chain datum, let $X : \mathrm{Sys}\ p$ and $Y : \mathrm{Pend}\ X$, and assume `hA : admitted D X Y`. Assume the named bridges `hG : RestGc p`, `hJ : ea_BrJet X`, `ea_brClass X`, `nm_restNorm_of_place Y`, and `ea_restSU X Y hG` (from `ea_restSExpV_of`, `restBeta`, `th_restGcV_of`, and `restSIntA`), and cite from §§8.4.5.1–8.4.5.2, 8.4.9, and 8.4.10 the three generic Gauss bounds (`kernel_a_one_generic`, `kernel_a_two_generic`, `kernel_b_generic`) and the positive-index scaling bridge `ea_brScale X`.*

1. **Same-kernel place bounds (`first_theorem_place_bound`, `second_lemma_place_bound`, `hecke_place_bound`, `FirstTheoremPlaceBound.lean:20–30`; `ea_A1U`, `ea_A2U`, `ea_BU`, `EaGeCOfNorm.lean:198–240`).** *Passing the unconditional witness `hN := ea_brNum X` into the three callback wrappers yields, for every $v : X.\mathrm{Pl}$ and $j < X.\mathrm{mm}$:*
   - *`Y.LowAt j v (X.g0v v (j+1))` (giving `VolumeRatio₂ D X Y` via `auxU_of_firstTheoremPlaceBound`, `AuxUOfFirstTheoremPlaceBound.lean:64`);*
   - *`Y.LowAt j v (X.gv v (j+1) - X.alEven v)` (`PlacewiseLowerBoundEvenShift X Y D`, `:50–51`);*
   - *`LowAtI X Y j v i (X.gv v (j+1))` for every $1 \le i \le X.G.P.r$ (`RestBU X Y D`, `:53–54`).*
2. **Reconnection to the positive-Hecke lattice chain (`restEnt_of_rest`, `AuxUOfFirstTheoremPlaceBound.lean:66–74`; `ent_strict`, `formB_lim`, `form_of_place`, `RamifiedLatticeOfChainEstimates.lean:46–95`; `Zop_gen`, `ZL_mem`, `ZL_bound`, `AofUpdate.lean:91–218`).** *Assume in addition `RestPlaces X Y D`, the jet-to-lattice implication `FormB X Y` (supplied via §§8.4.6–8.4.8), linearity `LinD X`, unit valuations `vEqK (u v l) 0` ($1 \le \ell \le X.\mathrm{mm}$), and the `Zop` scalar valuations `vGeK (X.cl v (m v) (j+1) l) 0` for $\ell \le r$ together with `vGeK (X.cl v (m v) (j+1) r) (X.alEven v)` at $\ell = r$. Then `EntCondition X Y` holds, and for every duplicate-free list `vs` of places, every real assignment $g _ P : X.\mathrm{Pl} \to \mathbb R$ satisfying $g _ P(v) \le X.\mathrm{gv}(v, j+1)$ on `vs` and `Y.LowAt j v (g_P v)` outside `vs`, and every integral chain vector $G \in X.\mathrm{Int}(j)$,*

   $$
   X.\mathrm{vGe}\Bigl(j + 1,\ \mathrm{ZL}\ X\ u\ m\ (j + 1)\ \mathrm{vs}\ (X.\mathrm{Kz}\ j\ G),\ \sum _ {v} g _ P(v) - X.\mathrm{dG}(j)\Bigr).
   $$

   *Combined with `Conclusion4` and the gain/penalty/slack hypotheses of §8.4.5, iterating across the $m$ steps proves `LowTermBound D X Y`.*

*Proof.*

1. *From `ea_brNum X` to the three `geC` place bounds.* Fix $v$ and $j < X.\mathrm{mm}$ (where $2 < p$ holds by `ea_two_lt`, `EaGeCOfNorm.lean:194–196`, from `(X.std v).five_le`). Each of `ea_A1U`, `ea_A2U`, and `ea_BU` invokes `ea_lowN` (`:91–108`) at the normed extension $E$ (`ea_NormExt Y`) supplied by `nm_restNorm_of_place Y v`. Given an arbitrary parameter-integral residual factor $U$ (`IntR Y.Oc (inParamK p Y.Kc U)`), `ea_restSU` (using the Dwork lemma `hA.1 p` and `BeProp` `hA.2.2.2.1`) constructs a tuple $u$ in the unit ball of $E.K'$ placing $\mathrm{atPi}(\pi, F)$ in `ea_InClassA` relative to $\mathrm{hhA}(u)$ for $F = X.\mathrm{ThZA}(\exp _ S(-Y.\mathrm{PhAt}(j, v)) \cdot U)$, and `ea_brClass X` moves that class expansion to the restricted series $\mathrm{Th} = \mathrm{resV}(\varepsilon _ v, F)$ on $\mathbb Z/(2\nu)\mathbb Z$, where $\varepsilon _ v$ denotes `ea_eps X v j`.
   - In `ea_A1U` (`:198–209`) and `ea_A2U` (`:211–222`), the polynomial test is the unweighted determinant product $X.\mathrm{PIv}(j, I, v)$. For each frame multi-index $n$, `hJ : ea_BrJet X` either gives coefficient $0$ (whose norm $0 \le p^{-g}$ is automatic) or identifies it with a coefficient $n'$ of `frameJet ... Th`. Applying `kernel_a_one_generic` bounds that norm by $p^{-\mathrm{excessGain}}$, which the **first** conjunct `← (hN v j hj).1` of `hN := ea_brNum X` rewrites to $p^{-X.\mathrm{g0v}(v, j+1)}$; applying `kernel_a_two_generic` bounds the **same** coefficient by $p^{-(\mathrm{gainG} - \sum _ {\bar s \in TT _ v \setminus \mathrm{oddT}(TT _ v)} \mathrm{alG}(\bar s))}$, which the **second and third** conjuncts `← (hN v j hj).2.1` and `← (hN v j hj).2.2` rewrite to $p^{-(X.\mathrm{gv}(v, j+1) - X.\mathrm{alEven}(v))}$.
   - In `ea_BU` (`:224–240`), for $1 \le i \le r$, the test is the weighted product `PIvS X j I (fun _ => i) v`. First `ea_brScale X` either gives $0$ (when a minor repeats a column) or factors out $(p : E.K')^{E _ i}$ (`E_i := ea_Exp X v j i I`) times the unweighted `PIv` reading (`:230–233`). Then `ea_BrJet` either gives $0$ or matches `frameJet ... Th`, and `kernel_b_generic` bounds the product norm by $p^{-\mathrm{gainG}}$, which the **second** conjunct `← (hN v j hj).2.1` rewrites to $p^{-X.\mathrm{gv}(v, j+1)}$.

   In all three branches, `ea_applyD_map` pulls the norm bound back along $\iota : Y.Kc \to E.K'$ and `ea_geC_of_norm` (`:53–69`) converts $\lVert \iota(x) \rVert \le p^{-g}$ into $Y.\mathrm{geC}\ x\ g$.

2. *Matching the zero- and positive-index branches in `ZL_bound`.* Given rational place levels $q : X.\mathrm{Pl} \to \mathbb Q$ satisfying `PlaceB X Y j v (i0 v) (q v)` everywhere, `restEnt_of_rest` (`AuxUOfFirstTheoremPlaceBound.lean:66–74`) dispatches each place $v$ to one of three sources: at $i _ 0(v) = 0$ with a baseline `LowAt`, it uses `lowAtI_zero` (`PIvS` at index $0$ equals `PIv`, `:23–30,40–42`); at $i _ 0(v) = 0$ with $q(v) \le X.\mathrm{gv}(v, j+1) - X.\mathrm{alEven}(v)$, it applies monotonicity `LowAt.mono` to `PlacewiseLowerBoundEvenShift`; at $1 \le i _ 0(v) \le r$ with $q(v) \le X.\mathrm{gv}(v, j+1)$, it applies `LowAtI.mono` to `RestBU`. Passing the resulting `LowAtI` witnesses to `RestPlaces` proves `EntCondition X Y`.

   Now expand the folded operator $\mathrm{ZL}\ X\ u\ m\ (j+1)\ \mathrm{vs}\ (X.\mathrm{Kz}\ j\ G)$ along the duplicate-free list `vs`. At each $v \in \mathrm{vs}$, `Zop` sums $(-1)^\ell X.\mathrm{cl}(v, m _ v, j+1, \ell) \cdot X.\mathrm{Ttu}(v, u _ v, r - \ell, j+1, -)$ over $0 \le \ell \le r$ (`FormalGroupSystem.lean:352–353`), updating the Hecke index at $v$ to $i _ 0(v) = r - \ell \in [0, r]$ while keeping $i _ 0(w) = 0$ for $w \notin \mathrm{vs}$. By induction along `vs` (`Zop_gen` and `ZL_mem`, `AofUpdate.lean:91–171`), the output lies in the $O$-span of generators $a \cdot \mathrm{TtL}\ X\ (j+1)\ i _ 0\ \mathrm{vs}\ (X.\mathrm{Kz}\ j\ G')$ with $G' \in X.\mathrm{Int}(j)$ and scalar $a \in X.G.Kf$ of valuation `vGeK a (Aof X i0 vs)`, where

   $$
   \mathrm{Aof}(X, i _ 0, \mathrm{vs}) := \sum _ {v \in \mathrm{vs},\thinspace  i _ 0(v) = 0} \bigl(X.\mathrm{alEven}(v) : \mathbb R\bigr).
   $$

   Indeed, the unit product $\prod _ {\ell'=1}^{j+1} u _ v(\ell')^{-(r-\ell)}$ and sign $(-1)^\ell$ have exact valuation $0$; for $\ell < r$ ($i _ 0(v) = r - \ell \ge 1$), $\mathrm{cl}$ has valuation $\ge 0$; and at the sole zero-index term $\ell = r$ ($i _ 0(v) = 0$), `hcr` supplies valuation $\ge X.\mathrm{alEven}(v)$, adding `(if r - l = 0 then X.alEven v else 0)` to `Aof` (`Aof_update`, `:74–89,125–139`).

   For each generator in `Gen X j vs`, set $g _ Q(v) := g _ P(v) - \mathbf{1} _ {v \in \mathrm{vs} \land i _ 0(v) = 0}\thinspace X.\mathrm{alEven}(v)$ (`:185–186`). Then `PlaceB X Y j v (i0 v) (g_Q v)` holds at every $v$: outside `vs`, $i _ 0(v) = 0$ and $g _ Q(v) = g _ P(v)$ satisfies `LowAt`; on `vs` with $i _ 0(v) \ge 1$, $g _ Q(v) = g _ P(v) \le X.\mathrm{gv}(v, j+1)$ enters the positive Hecke clause; on `vs` with $i _ 0(v) = 0$, $g _ Q(v) = g _ P(v) - X.\mathrm{alEven}(v) \le X.\mathrm{gv}(v, j+1) - X.\mathrm{alEven}(v)$ enters the even-shifted clause — matching the exact even-top deduction identified by `(hN v j hj).2.2`! Applying `form_of_place` (`RamifiedLatticeOfChainEstimates.lean:90–95`, justified below at the real/integer endpoints) yields lattice valuation $\sum _ v g _ Q(v) - X.\mathrm{dG}(j) = \sum _ v g _ P(v) - \mathrm{Aof}(X, i _ 0, \mathrm{vs}) - X.\mathrm{dG}(j)$ before $a$, and multiplying by $a$ (`vGe_smul`, `AofUpdate.lean:206–209`) cancels $-\mathrm{Aof}$ against $+\mathrm{Aof}$ to give $\sum _ v g _ P(v) - X.\mathrm{dG}(j)$. Closure of `vGe` under $0$, addition, and $O$-multiples (`:210–216`) finishes `ZL_bound`, which feeds `main_ind` and `lift_bound_of_integrality` as in §§8.4.5 and 8.4.10. $\square$

**Quantifier order and integer-rounding endpoints [Lean, read].** Three endpoint mechanisms prevent off-by-one or truncation losses across the counting–valuation bridge:

1. *Exactness of `.toNat` and truncating $\mathbb N$-subtraction (`EaNuTwoLeOne.lean:45,162,199`; `GainOfCapacityLoss.lean:88,111,126`; `EaGeCOfNorm.lean:152`).* On the frame side, `ea_colN`, `capG`, `lsG`, and `ea_Exp` are typed in $\mathbb N$, where `.toNat` clamps negative integers to $0$ and `-` truncates below $0$. The `Std` inequalities $0 \le \nu _ J(s, i) \le \nu _ J(s, 2) \le \nu _ J(s, 1)$ for $2 \le i \le N _ J$, $\mathrm{alG}(\bar s) \le \mathrm{colN} _ v(\bar s)$, $\mathrm{alG}(\bar s) \le \sum _ c h _ c$, and $k _ {sc} \le \min(q _ {sc}, i)$ hold **inclusively down to zero** (including the degenerate endpoints $\nu _ J(s, 1) = \nu _ J(s, 2)$, $\nu _ J(s, i) = 0$, and $i = 0$), so every `.toNat` and `Nat.cast_sub` is lossless in $\mathbb Z$ and $\mathbb R$.
2. *Order of quantifiers from frames to integer-pair ball tests (`FormalGroupSystem.lean:522,613–622`; `EaGeCOfNorm.lean:53–69,91–108`).* At fixed $(v, j)$, `adm7` chooses the lattice frame $\varphi$ **before** the series $f$, real threshold $g$, and source vector $G$. Inside `ea_lowN`, the hypothesis `hK` quantifies universally over all ultrametric extensions $(K', \pi, u, F)$ before `ea_lowN` instantiates $(K', \pi)$ at `nm_restNorm_of_place Y v` and $u$ at the witness of `ea_restSU` (which may depend on the residual series $U$ and $(K', \pi)$, but **not** on the column choice $I$ or frame exponent $n$). Finally, `Y.geC x g` encodes $g \in \mathbb R$ without assuming a discrete valuation on $Y.Kc$ by requiring $x^b p^{-a} \in Y.Oc$ for all $a \in \mathbb Z$ and $b \in \mathbb N _ {>0}$ with $a \le g b$; at a rational boundary $g = a/b$, the exponent $-g b + a = 0$ gives $(p : \mathbb R)^0 = 1$, so `ea_geC_of_norm` holds **inclusively** at the endpoint $a = g b$.
3. *Strict rational approximation below $g$ and left-continuity of the lattice ceiling $\lceil \cdot \rceil$ (`RamifiedLatticeOfChainEstimates.lean:46–95`).* Because `EntCondition` quantifies over rational tuples $q : X.\mathrm{Pl} \to \mathbb Q$ whereas `g_Q : X.Pl → ℝ` is real-valued, `ent_strict` (`:46–63`) fixes any strict lower target $g' < g := \sum _ v g _ Q(v)$, defines

   $$
   \varepsilon := \frac{g - g'}{\lvert \mathrm{Pl} \rvert + 1} > 0
   $$

   (where $+1$ in the denominator avoids division by zero even at the empty-place endpoint $\lvert \mathrm{Pl} \rvert = 0$, giving $\lvert \mathrm{Pl} \rvert\thinspace \varepsilon < g - g'$), and chooses $q _ v \in \mathbb Q \cap (g _ Q(v) - \varepsilon, g _ Q(v))$ by density of $\mathbb Q$, obtaining `EntB X Y j i0 g'` for **every** $g' < g$. Next, `formB_lim` (`:65–89`) recovers the **closed** endpoint $g$ on the lattice: `X.vGe (j+1) T (g - X.dG j)` means membership in $\varpi^{\lceil x \rceil} X.\mathrm{Int}(j+1)$ at $x := (g - X.\mathrm{dG}(j))\thinspace e _ O$, where $\varpi = X.\mathrm{vp}$ and $p \sim \varpi^{e _ O}$. Unlike the floor $\lfloor x \rfloor$ (which jumps down by $1$ under any negative perturbation at $x \in \mathbb Z$), the ceiling $\lceil x \rceil$ satisfies $\lceil x \rceil - 1 < x \le \lceil x \rceil$ and is **left-continuous** at every real $x$, including integer endpoints $x \in \mathbb Z$ where $x - \lceil x \rceil + 1 = 1 > 0$. Setting

   $$
   \delta := \frac{x - \lceil x \rceil + 1}{e _ O + 1} > 0
   $$

   (where $+1$ handles the formal degenerate endpoint $e _ O = 0$) gives $0 \le \delta e _ O < x - \lceil x \rceil + 1$, hence

   $$
   \lceil x \rceil - 1 < x - \delta e _ O = (g - \delta - X.\mathrm{dG}(j))\thinspace e _ O \le x \le \lceil x \rceil \implies \bigl\lceil (g - \delta - X.\mathrm{dG}(j))\thinspace e _ O \bigr\rceil = \lceil x \rceil.
   $$

   Applying `FormB` at the strict level $g - \delta < g$ therefore places the output in $\varpi^{\lceil (g - X.\mathrm{dG}(j))\thinspace e _ O \rceil} X.\mathrm{Int}(j+1)$ with zero rounding loss.

**Reading boundary and sources.** The R3 `[Lean, read]` scope added in this subsection covers the entire shape and conjugate-partition file `EaNuTwoLeOne.lean`, the entire numerical bridge file `GainOfCapacityLoss.lean` (ending at `ea_brNum`), the `ea_BrNum` interface and three consumer wrappers in `EaGeCOfNorm.lean`, their call sites in `FirstTheoremPlaceBound.lean`, and the direct place-to-chain assembly in `AuxUOfFirstTheoremPlaceBound.lean`, `RamifiedLatticeOfChainEstimates.lean`, and `AofUpdate.lean`. The three generic Gauss bounds (`kernel_a_one_generic`, `kernel_a_two_generic`, `kernel_b_generic`), `ea_brScale`, the finite witness `EntryStar`, the two-frame identities `xMid_of`/`xUnit_of`, and the target comparison `tgt_abs` are cited from §§8.4.5.1–8.4.5.2 and 8.4.7–8.4.10 with their respective review boundaries preserved. We do **not** claim R3 here for the remaining named inputs: `eb_brJet` (`EbBrJet.lean:41`), `ea_brClass` (`EaDegreeMapDomain.lean:162`), `ea_restSExpV_of` (`EaRestSExpVOf.lean:260`), `restBeta`, `restGc`, and `th_restGcV_of` (`BiadditiveSecondVariable.lean:137`, `CommonEigenvectorThird.lean:21`, `ThRestGcVOf.lean:27`), `restSIntA` (`AtPiEqRescale.lean:64`), `nm_restNorm_of_place` (`NmRestNormOfPlace.lean:21`), `en_places_add` (`KernelProductForm.lean:51`), `theorem_s_uniform` (`OmegaOfTraceDuality.lean:31–32`), the deeper Hasse vanishing suppliers `minor_hits` and `e_one_vanish_of` (`FinsuppStepInduction.lean:227,746`), `theorem_of_alternate_form` (`TheoremOfAlternateForm.lean:561`, supplying `Conclusion4`, `LinD`, and the `cl` bounds), `descent_core` (`DescentCore.lean:98`), or the global theta-lift geometry behind `KGLt.first_kernel_law_global_small`, `modelsOK_of_joints`, `jointData_at_p_and_adelicDatum_nonempty`, `CM2`, and `KerAtMu` `[Lean]`/`[Open]`.

For classical combinatorial background on Ferrers/Young diagrams, conjugate partitions, and the part-multiplicity identity $m _ i(\lambda') = \lambda _ i - \lambda _ {i+1}$, see `[Stanley2012, §1.7, p. 65, and §1.8, p. 68]` ([Author PDF](https://math.mit.edu/~rstan/ec/ec1.pdf)) and Jake Levinson's formalization `Mathlib/Combinatorics/Young/YoungDiagram.lean:186–350` at the archive's pinned Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`; for the polynomial Gauss norm, see `[Kedlaya, Tate algebras, pp. 1–2, Lemma 1(c)](https://kskedlaya.org/18.727/tate-algebras.pdf)`; and for the community outline of the `ea_A1U` / `gA` branch, see `[LUMI, docs/04, lines 149–158](https://github.com/aapolipponen/rh-lean-check-lumi/blob/c6d0e2bc06ae4562d6656c6ef118739670d19eeb/docs/04-chain-and-one-half.md#L149-L158)` [Community].

**Lean source map.** All paths are relative to `lean/` in archive [A2](../sources/SOURCES.md), joined SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`.

| Scope | Declarations and A2 archive locations |
|---|---|
| System & frame definitions | `lamI`, `NN`, `nu`, `al`, `cap`, `lsz`, `lgp`, `de`, `gam`, `IsOddPos`, `gB`, `dSet`, `gA`, `Std`, `Sys`, `vsc`, `vGe`, `gv`, `g0v`, `Zop`, `alEven`, `nuv`, `colHt`, `colFac`, `colExp`, `PIv`, `geC`, `LowAt` in `src/Formalism/SharpRestriction/GrowthBounds/FormalGroupSystem.lean:23–70,89–102,264–278,309–326,352–355,396–423,522–540`; `posAdd`, `IsBaseWeight`, `IsDominant` in `src/Formalism/SharpRestriction/GrowthBounds/UnramifiedQuadraticSetting.lean:56–66`; `rhoP`, `gamP`, `gainG`, `excessGain` in `src/Formalism/GrowthSums/StatementA.lean:63–66,104–113`; `lgN`, `deLoss` in `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/StatementAB.lean:95–102`; `dSet`, `oddT` in `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/StatementE.lean:163–167`; `alG`, `capG`, `lsG` in `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/StatementG.lean:19–30` |
| R3, conjugate column heights & box sum | `ea_colH`, `ea_lamI_anti`, `ea_block_le`, `ea_nu_head`, `ea_nu_tail`, `std_w_le_w_of_le`, `ea_nu_nonneg`, `ea_nu_le_two`, `ea_nu_two_le_one`, `ea_nu_le_one`, `ea_nu_last`, `ea_colH_le`, `ea_NN_two`, `ea_colH_eq_one`, `ea_card_one`, `ea_sum_colH` in `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaNuTwoLeOne.lean:14–201` |
| R3, cyclic transport & `ea_brNum` producer | `ea_eS_val`, `ea_eS_symm_val`, `ea_eS_posAdd`, `ea_eS_sub_val`, `ea_card_fin`, `ea_lg`, `ea_cN`, `ea_hT`, `ea_tT`, `ea_mem_tT`, `ea_alG`, `ea_cN_cast`, `ea_al_eq`, `ea_capG`, `ea_lsG`, `ea_dSet`, `ea_sum_tT`, `ea_alG_R`, `ea_capG_R`, `ea_deLoss`, `gain_of_capacity_loss`, `ea_gainG`, `ea_sumEven`, `ea_brNum` in `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/GainOfCapacityLoss.lean:13–256` |
| R3, `ea_BrNum` interface & place consumers | `ea_geC_of_norm`, `ea_lowN`, `ea_neZero`, `ea_hn`, `ea_eS`, `ea_S`, `ea_e`, `ea_colN`, `ea_hts`, `ea_hp`, `ea_Ic`, `ea_TT`, `ea_eps`, `ea_Exp`, `ea_BrNum`, `ea_two_lt`, `ea_A1U`, `ea_A2U`, `ea_BU` in `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaGeCOfNorm.lean:53–69,91–155,177–240`; `first_theorem_place_bound`, `second_lemma_place_bound`, `hecke_place_bound` in `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/FirstTheoremPlaceBound.lean:20–30` |
| R3, positive-Hecke chain & endpoint consumers | `PIvS`, `PIvS_zero`, `LowAtI`, `lowAtI_zero`, `LowAtI.mono`, `PlacewiseLowerBoundEvenShift`, `RestBU`, `RestPlaces`, `auxU_of_firstTheoremPlaceBound`, `restEnt_of_rest` in `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/AuxUOfFirstTheoremPlaceBound.lean:14–74`; `EntCondition`, `PlaceB.mono`, `EntB.mono`, `ent_strict`, `formB_lim`, `form_of_place` in `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/RamifiedLatticeOfChainEstimates.lean:15–95`; `ZL`, `Aof`, `Gen`, `Aof_update`, `Zop_gen`, `ZL_mem`, `ZL_bound` in `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/AofUpdate.lean:47–218` |
| Cited predecessors (no re-proof here) | `kernel_a_one_generic` (§8.4.5.1), `EntryStar_of` (§8.4.5.2), `xMid_of` and `xUnit_of` (§8.4.7), `tgt_abs` (§8.4.8), `kernel_a_two_generic` (§8.4.9), `kernel_b_generic` and `ea_brScale` (§8.4.10) |
| Read separately `[Lean, read]` | `ea_brClass` (`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaDegreeMapDomain.lean:162–172`), [§8.4.12.1](08-single-place-class-restriction.md#84121-why-restriction-to-one-place-preserves-the-same-inclass-witness). |
| Named unread inputs `[Lean]` / `[Open]` | `eb_brJet` (`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EbBrJet.lean:41`); `ea_restSExpV_of` (`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaRestSExpVOf.lean:260`); `restBeta`, `restGc`, `th_restGcV_of` (`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/BiadditiveSecondVariable.lean:137`, `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/CommonEigenvectorThird.lean:21`, `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/ThRestGcVOf.lean:27`); `restSIntA` (`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/AtPiEqRescale.lean:64`); `nm_restNorm_of_place` (`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NmRestNormOfPlace.lean:21`); `en_places_add` (`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/KernelProductForm.lean:51`); `theorem_s_uniform` (`src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/OmegaOfTraceDuality.lean:31–32`); `minor_hits`, `e_one_vanish_of` (`src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/FinsuppStepInduction.lean:227,746`); `theorem_of_alternate_form` (`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean:561`); `descent_core` (`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/DescentCore.lean:98`); global theta models (`src/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/FirstKernelSmallOfFrameTwist.lean:124`, `src/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThetaLocalModelsOfSplitUnramifiedJoints.lean:11`) |

### 8.4.12 Transporting the restricted kernel jet to the three frames

**Motivation [Expository].** The place operator is written in coordinates for all places, with coefficients in a polynomial ring of frame variables. The generic Gauss bounds use the coordinates of a single place and one square frame matrix at each cyclic position. Applying those bounds requires identifying the finite jets and accounting for the extra monomials in the ambient frame ring.

**Example 1 (least positive order).** Use two sites $s=0,1$, old rank two and new rank three. Keep one height-one shape column at $s=0$, selecting matrix column $b=0$, and use no minors at $s=1$. Write $t _ 0,t _ 1$ for row zero of the old frame and $x _ 0,x _ 1$ for the entries of the selected coordinate column. The operator is $P=t_0x _ 0+t_1x _ 1$. Take $G=7+2x _ 0+3x _ 1+9x _ 0^2+4y$, with $y$ in a different matrix column. The two contributing exponents have degree and factorial one, so the frame jet is $2t _ 0+3t _ 1$. The constant and quadratic terms are outside the degree slice, and $y$ has no matching operator monomial. The coefficient of a frame variable at another place is zero. Setting both selected linear coefficients to zero makes the entire frame jet zero. Translating $x _ 0$ to $x _ 0+u$ gives $P+t_0u$, with Hasse coefficient $t _ 0$ at order one and zero at every higher order. At Hecke index zero there are no selected columns below the index and the scaling exponent is zero. At index one the even-site exponent is $\min(1,1)-1=0$. Moving the factor to site one gives odd-site exponent one and scaling factor $p$.

**Example 2 (repeated height and reduction).** Keep five height-two shape columns at one site, all selecting the ordered pair $(0,1)$. The examples are local polynomial calculations with test series. For a square old frame $T$ and selected coordinate submatrix $\begin{pmatrix}x&y\cr z&w\end{pmatrix}$, the full operator is $\det(T)^5Q$ where $Q=(xw-yz)^5$. Its coordinate terms are $(-1)^k\binom5k x^{5-k}w^{5-k}y^kz^k$ for $0\le k\le5$. With $G=x^5w^5+x^4w^4yz+x^9+x^{11}$, the degree-nine and degree-eleven terms drop out, and the degree-ten terms contribute $(5!)^2-5(4!)^2=14400-2880=11520$ over $\mathbb Q _ 5$. Thus the jet is $11520\det(T)^5$, with scalar valuation one since $11520=5\cdot2304$. The repeated height gives no height-one factor at this site. Repeating an index *within* one selection, for instance replacing $(0,1)$ by $(0,0)$, gives two equal columns and makes the entire jet zero for every series.

At $T=I _ 2$ translate $x$ to $x+u$. Modulo five, $(xw-yz+uw)^5=Q+w^5u^5$. The fifth Hasse coefficient is $w^5$ while the fifth ordinary derivative is zero, being $5!w^5$ before reduction. In particular even $x^5$ has fifth Hasse coefficient $1$ at the origin and ordinary fifth derivative $0$ in characteristic five. The factorial-weighted pairing in this example reduces to zero, while the Hasse coefficient still detects the surviving shift. In general $\partial^a=a!D^{[a]}$, so recovering a Hasse coefficient by division requires $a!$ to be invertible. [Johan Commelin, Mathlib, Hasse derivatives](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Polynomial/HasseDeriv.lean#L62-L142)

**Definitions [Lean, read].** Fix $X,v,j$ and use ranks $N _ 0=N _ j$ and $N _ 1=N _ {j+1}$. The position set is $S=\mathbb Z/(2\lfloor n'(v)/2\rfloor)\mathbb Z$. The bijection `ea_e` preserves representative values. At position $s$ there are $C _ s$ shape columns, numbered from zero to $C _ s-1$, where $C _ s$ is `ea_colN`, the first shape row at $j+1$ converted to a natural number. Write $h _ {sc}$ for the height `ea_hts`. The proof `ea_hp` bounds $h _ {sc}$ by $N _ 0$. The selected index $I _ {sc}(r')$ in `ea_Ic` is obtained by applying the original choice $I$ at place $v$, original position $e _ v^{-1}(s)$, shape column $c$, and within-minor index $r'<h _ {sc}$. Its value is less than $N _ 1$. The shape column determines how large a determinant to take, and the selected indices determine which rectangular matrix columns enter it.

Let $P _ {\rm loc}$ be the product over $s,c$ of the determinants with entries $\sum _ {a<N _ 0}T _ {sra}Z _ {sa,I _ {sc}(r')}$. This is `eb_Pc`, the operator in `frameJet`. The coordinate embedding $\epsilon$ of `ea_eps` sends $(s,a,b)$ to $(v,e _ v^{-1}(s),a,b)$ in `X.ZA j`. The frame embedding $\phi$ of `eb_phi` sends $(s,i,a)$ to $(v,e _ v^{-1}(s),i,a)$ in `X.FrI j`, using the natural value of the finite row index $i$. Write $\epsilon _ {\ast}\mu$ for exponent transport and $\mu!=\prod _ x\mu _ x!$. The restricted series $G$ of `resV` has $[Z^\mu]G=[Z^{\epsilon _ {\ast}\mu}]F$. For $P=\sum _ \mu P _ \mu(T)Z^\mu$, the frame jet is the finite polynomial $\sum _ \mu P _ \mu(T)\mu![Z^\mu]G$. With no minors the operator is $1$ and reads the constant term.

**Lemma (finite jet and coefficient transport [Lean, read]).** For every field $K$, series $F$ on `X.ZA j`, and choice $I$, one has
$\operatorname{applyD}(X.\operatorname{PIv}(j,I,v),F)=\operatorname{rename} _ \phi(\operatorname{frameJet}(C,h,h\le N _ 0,I,G))$.
The pairing uses only degree $D=\sum _ {s,c}h _ {sc}$ of $G$. An ambient frame exponent outside the image of $\phi _ {\ast}$ has zero coefficient. In the image its coefficient equals the local coefficient at the unique preimage.

**Proof.** The two maps are injective by equality of tuple entries, since the cyclic reindexing is bijective and a finite index is determined by its value. For one minor, `eb_fac` commutes the integer coefficient cast and the two renamings through the determinant. Entrywise they send $T _ {sra}Z _ {sa,I _ {sc}(r')}$ to the term with the row value and original column choice used in `Sys.colFac`. In the product, the site bijection reindexes the outer factors and the finite column product becomes the product over the original range $0,\ldots,C _ s-1$. This proves `eb_poly`.

The determinant expansion gives $h _ {sc}$ coordinate factors per term. Hence every surviving coordinate exponent of $P _ {\rm loc}$ has degree $D$. Two series agreeing through degree $D$ have difference of order at least $D+1$. For this difference all coefficients $[U^\mu]G(0+U)$ at order $D$ vanish, so every summand of its frame jet is zero. This is the truncation consequence of the finite coefficient pairing. A cast can kill an operator coefficient, but the sum can still run over the original support, with those terms zero. This is the support extension `eb_J_subset` used by `eb_applyD`.

Under coordinate rename the support indices are transported by $\epsilon _ {\ast}$ without collisions. Their factorial products are unchanged because the nonzero exponents have the same values on the image of the old support. Their paired series coefficients are exactly those of $G$. These termwise equations give `eb_w_mapDomain` and `eb_J_rename`. Finally `eb_J_map` moves frame rename across the sum and the scalar weights. Together these steps prove `eb_jet`. In `eb_brJet` the case split tests whether the ambient exponent has the form $\phi _ {\ast}n'$. If it does, injectivity gives the exact local coefficient at $n'$. Otherwise every monomial in the renamed polynomial misses the exponent. This proves `ea_BrJet` over an arbitrary field. [Archive A2](../sources/SOURCES.md)

**Directional vanishing and the frame conditions.** In the residual-minor calculation the Hasse operator reads $[U^\beta]Q(Z+\sum _ k b _ k U _ k)$, with $b _ k$ supported at a prescribed site and column. This translation acts on the operator, and its order $\vert \beta\vert $ counts the shifted factors. For a homogeneous residual polynomial $Q$ of degree $d$, a term at $Z^nU^\beta$ chooses exactly $\vert \beta\vert $ of its $d$ factors from the translation. Thus $\vert n\vert +\vert \beta\vert =d$ and the Hasse polynomial vanishes for $\vert \beta\vert >d$. Integral coefficients and directions give integral Hasse coefficients since the expansion uses only sums and products. These are the coefficient arguments of `e_one_integral_of`. Under the finite pairing a product of linear series forms moves across to this Hasse operator with a multiplier $\beta!$, as calculated in §8.4.5.2.

To see the selected-column test, restrict to direction parameters at a fixed site with columns in a set $J$. A minor at any other site is independent of these parameters. Within the site only selected columns in $J$ can contribute, each at most once by determinant multilinearity. Repeated selected columns make the determinant identically zero. For a family sharing a direction vector in the old rows, two replacement columns are proportional after applying the frame, so each affected factor also has family degree at most one. In the coefficient of a product, the family orders add over the individual factors. If the total exceeds the sum of the individual allowances, every splitting of the coefficient between factors contains a zero. Thus a surviving truncated-pairing term pays at most the available number of residual minors for the common-vector family and at most the sum of $\vert \operatorname{im} I _ {sc}\cap J\vert $ for the selected-column family. This explains, at the coefficient level, the support conditions used by the generic frames. The source proofs of `minor_hits` and `e_one_vanish_of` are given in [§8.4.10.1](#84101-from-directional-hasse-coefficients-to-minor-capacity).

One concrete production step occurs in `term_bound`. After the low linear forms have moved to the operator, a monomial term with combined top and residual exponent $m$ pairs against a monomial multiple $Z^\delta V$ of the remaining series. The coefficient $\lbrack Z^m\rbrack (Z^\delta V)$ is zero unless $\delta\le m$ coordinatewise. Otherwise it is $[Z^{m-\delta}]V$. The proof splits on the inequality before forming the validity witness, since subtraction in natural exponents truncates. A surviving witness takes the residual exponent $n$ in the support of the Hasse polynomial, and the top inequalities follow from $\delta\le m$. In the remaining series $V=Z _ 0^k(Y _ 0^l U _ 0)$, the factor $Z _ 0$ has low degree at least $p$ in every nonzero term. Thus a nonzero coefficient of $V$ has low degree at least $pk$. Since the low part of $m-\delta$ has degree at most $\vert n\vert $, the witness satisfies $pk\le \vert n\vert $. Together with the selected-column tests above this gives the degree and shift budgets that the entry estimates consume.

**Theorem (conditional place-to-lattice use [Lean, read]).** Under the packet hypotheses, including `admitted D X Y`, use the local norm and class supplies of §8.4.5 and the cited numerical, scaling and generic Gauss estimates. In the generic estimates $K'$ has characteristic zero, $\Vert p\Vert =p^{-1}$, $p>2$ and $v _ p^{p^2-1}=p$. Then the transported coefficients of the actual restricted kernel have the three place levels $g0v(v,j+1)$, $gv(v,j+1)-\operatorname{alEven}(v)$, and $gv(v,j+1)$, the last for $1\le i\le r$. More precisely, each level $g$ is a coefficient bound $\Vert a\Vert \le p^{-g}$ in the normalized extension and a bound $Y.\operatorname{geC}(a,g)$ after descent. With the packet's lattice inputs these yield its `LowTermBound`.

**Proof.** Before extension the kernel in `ea_lowN` is the `ThZA` substitution of the product of the parameter-mapped $\operatorname{expS}(-Y.\operatorname{PhAt}(j,v))$ and an integral input series $U$. The callback receives its mapped series $F$ in a normalized extension $K'$ and a unit-ball parameter $u$. The assumption on $\operatorname{atPi}(v _ p,F)$ is passed to `ea_brClass`, which gives the class of the rescaled restricted series. The rescaling multiplies the coefficient of exponent $\mu$ by $v _ p^{\vert \mu\vert }$ and commutes with restriction because $\epsilon _ {\ast}$ preserves degree. The jet in the bounds uses the unscaled restricted series.

In `ea_A1U` and `ea_A2U`, a zero coefficient satisfies the norm estimate directly. In the other branch the bridge supplies the local index $n'$ for the corresponding generic kernel. Both kernels receive $C,h$, the height bound and $I _ {sc}$ of the lemma, together with the class of the same restricted series and $u$ reindexed by $e _ v^{-1}$. The first conjunct of `ea_brNum` identifies the first level. The second and third conjuncts identify the even-loss level.

For `ea_BU`, the cited `ea_brScale` first gives zero or the scalar $p^{E _ i}$ times the coefficient of the unweighted operator. The bridge acts on that unweighted coefficient. For each minor put $q=\vert \operatorname{im} I _ {sc}\cap [0,i)\vert $. The generic exponent is $q$ at an odd site and $\min(h _ {sc},i)-q$, with natural subtraction, at an even site. At $i=0$ both expressions are zero. The third kernel requires $i>0$ and gives the full level using the second numerical conjunct. Hence the zero-index lattice term uses the second bound with its even-position loss. Output exponent zero is a separate endpoint. It has preimage zero under $\phi _ {\ast}$ at every Hecke index.

In `rests`, lines 100–102 of `PrvAndKernelCommutationUpToUnitsOfRests.lean`, the three place-bound calls each take exactly `eb_brJet X`. The first supplies `U2` via `auxU_of_firstTheoremPlaceBound`, and the other two supply `Ent` via `restEnt_of`. When $e _ O>0$, the packet uses `lift_bound_of_integrality` with `R.Ent` and the alternate-form input `p4`. The local levels enter the lattice iteration through `ZL_bound` as in §§8.4.8 and 8.4.11. The scalar valuation lower bound compensates the zero-index even loss in the closed step bound. When $e _ O=0$ the packet uses `low_term_bound_of_eO_eq_zero_of_aux0`.

In the explicit lattice conclusion, write $M$ for the chain length, $V$ for the selected places, $G _ n$ for the proposed gains bounded by `gv`, $P _ n$ for the upper bounds on the local period losses `X.Conclusion₂ v J`, and $G _ n^0$ for the levels satisfying `Y.LowAt` at the preceding steps. Assume the total positive excess $\sum _ J \max(G _ n(v,J)-P _ n(v,J)-G _ n^0(v,J),0)$ is at most $S(v)$ at each selected place. For every $F _ 0$ in the input ideal product `X.Iprod S V`, the output `X.chainK M F₀` satisfies `X.vGe` at level
$\sum _ {J=1}^{M}\bigl(\sum _ {v\in V}\max(G _ n(v,J)-P _ n(v,J),G _ n^0(v,J))+\sum _ {v\notin V}G _ n^0(v,J)\bigr)-\sum _ {j=0}^{M-1}X.\operatorname{dG}(j)$.
The resulting `p5D : LowTermBound D X Y` is the last field of `Conclusion₂`. The reader `unit_bound_of_sum_over_primes` projects that field at line 270 of `JointsTw.lean`. Its `UAt_of` applies the bound to the gain, low-term and period-loss functions at line 127.

**Remark (reading record).** The mathematics and formal proofs are those of Levent Alpöge with Claude, archive A2, SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. Local R3 covers the bridge and direct polynomial transport. The separate class proof is in [§8.4.12.1](08-single-place-class-restriction.md#84121-why-restriction-to-one-place-preserves-the-same-inclass-witness). The proof bodies supplying `ea_restSExpV_of`, `restGc`, `restSIntA`, `nm_restNorm_of_place`, `theorem_of_alternate_form` and the deep theta geometry retain their reading boundaries [Lean] [Open]. The two Hasse suppliers have their own local reading in [§8.4.10.1](#84101-from-directional-hasse-coefficients-to-minor-capacity). The three Gauss bounds, `EntryStar`, `ea_brNum` and the positive Hecke step are cited at the levels of their own subsections.

| Role | Archive A2 source |
| --- | --- |
| Jet transport [Lean, read] | `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EbBrJet.lean:14–48` and `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EbWMapDomain.lean:13–121` |
| Coordinates and operators | `src/Formalism/SharpRestriction/GrowthBounds/FormalGroupSystem.lean:247–259,376–423`, `src/Formalism/GaussJetBounds/StatementH.lean:19–22`, `src/Formalism/GaussJetBounds/StatementP.lean:19–31` |
| Class callback and three consumers | `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaGeCOfNorm.lean:91–108,109–175,198–240`, `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/FirstTheoremPlaceBound.lean:20–30` |
| Directional coefficient interfaces | `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/StatementAB.lean:18–70`, `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/FinsuppStepInduction.lean:189,227,446,746`, `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/NormNatCastLeOfDvd.lean:397–456` |
| Generic frame assumptions [Lean] | `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/StatementGK.lean:63–103` |
| Packet and lattice readers | `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/PrvAndKernelCommutationUpToUnitsOfRests.lean:79–108`, `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/AofUpdate.lean:172–218`, `src/Formalism/SharpRestriction/GrowthBounds/JointsTw.lean:243` |

[§8.4.12.1](08-single-place-class-restriction.md#84121-why-restriction-to-one-place-preserves-the-same-inclass-witness) follows the production proof of `ea_brClass` and the transport of the same full-series witness.

### 8.4.13 The normalized local norm supply `nm_restNorm_of_place`

**Motivation [Expository].** Lemma 8.5 (`ea_lowN`) and the three place bounds of Theorem 8.6 take a hypothesis `hNm : ea_RestNorm Y`, and until now this chapter has treated it as a named input: Theorem 8.6 lists `nm_restNorm_of_place` among the inputs to its proof, and Sections 8.4.11–8.4.12 use that input for the counting and jet arguments. This subsection reads the proof. The question it answers is elementary but load-bearing. A pending datum `Y : Pend X` (`src/Formalism/SharpRestriction/GrowthBounds/FormalGroupSystem.lean:447`) carries a field $K _ c$ and a subring $O _ c \subseteq K _ c$ with three purely algebraic axioms — $O _ c$ is a valuation ring (`Oc_val`, `:453`), it has "rank one relative to $p$" (`Oc_rank1`, `:457`), and it pulls back along $K _ f \to K _ c$ to the integers of the host field (`Oc_K`, `:455`) — but **no norm, no metric, and no topology**. The Gauss bounds `kernel_a_one_generic`, `kernel_a_two_generic`, `kernel_b_generic` of Sections 8.4.5.1, 8.4.9, 8.4.10, on the other hand, are statements about $\lVert\cdot\rVert$ on an ultrametric normed field $K'$ containing a root $\pi$ of $\pi^{p^2-1} = p$. To use them one has to **manufacture a normed field from the valuation ring $O _ c$ alone**, in such a way that (i) the unit ball of $K'$ pulls back to exactly $O _ c$, (ii) $\lVert p \rVert = p^{-1}$ so that exponents are measured in units of $v _ p$, and (iii) $K'$ contains the uniformizer $\pi$ that the kernel side uses. The archive does this in three short files, `RationalLowerBounds.lean`, `NmNEqZero.lean`, `NmPinvOfPlace.lean`, capped by the 23-line file `NmRestNormOfPlace.lean`.

The construction is classical. Define a real valuation by rational approximation from membership tests $x^b p^{-a} \in O _ c$, exponentiate it to an absolute value, complete, pass to the algebraic closure with the spectral norm (Bosch–Güntzer–Remmert, Theorem 3.2.4/2). First, the remaining algebraic hypothesis to supply is that $p^{-1} \notin O _ c$, and this is where the place $v$ enters: the theorem `nm_restNorm_of_place Y v` uses $v$ **solely** to prove `0 < X.eO`, that is, that $p$ is not a unit of the host integers $O$ (`eO_pos`, `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean:618`). Second, the membership test $x^b p^{-a} \in O _ c$ that defines the valuation is **literally the same test** as the predicate `Y.geC x g` (`FormalGroupSystem.lean:522`) that the place bounds conclude. So the normalization "measure in units of $v _ p$" is not a convention imposed from outside; it is forced by the shape of `geC`.

**Exact declaration check [Lean, read].** The file `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NmRestNormOfPlace.lean` has 23 lines and two theorems:

- `nm_restNorm (Y : Pend X) (h : (p : Y.Kc)⁻¹ ∉ Y.Oc) : ea_RestNorm Y` (`:15–19`);
- `nm_restNorm_of_place (Y : Pend X) (v : X.Pl) : ea_RestNorm Y := nm_restNorm Y (nm_pinv_of_place Y v)` (`:21`).

Here `ea_RestNorm Y` is `Nonempty (ea_NormExt Y)` (`EaGeCOfNorm.lean:51`), and `ea_NormExt Y` (`:37–47`) is a structure with a type `K'`, instances `NormedField K'`, `IsUltrametricDist K'`, `Algebra (K0 p) K'`, `Algebra Y.Kc K'`, `IsScalarTower (K0 p) Y.Kc K'`, an element `vp : K'`, and three propositions: `vp_pow : vp ^ (p ^ 2 - 1) = (p : K')`, `norm_p : ‖(p : K')‖ = (p : ℝ)⁻¹`, and `ball : ∀ x : Y.Kc, ‖algebraMap Y.Kc K' x‖ ≤ 1 ↔ x ∈ Y.Oc`. Three facts follow from the declarations alone and matter below. (a) The conclusion `ea_RestNorm Y` does **not** mention $v$: the three call sites `FirstTheoremPlaceBound.lean:22,26,30` pass `nm_restNorm_of_place Y v` for the same $Y$ and the same bound variable $v$, but they could equally have passed `nm_restNorm Y h` for any proof $h$. (b) `ea_RestNorm Y` is a `Prop` (a `Nonempty`), so the normed field is extracted only inside proofs — in `ea_lowN` by `obtain ⟨E⟩ := hNm` (`EaGeCOfNorm.lean:103`) — and no two uses of the hypothesis are ever required to produce the same $K'$. (c) `ea_NormExt` records no completeness and no algebraic closedness of $K'$: `nm_ext` proves `IsAlgClosed K'` but `nm_restNorm` discards it (the `-` in its `obtain` pattern, `:16`); algebraic closedness is used once, inside `nm_ext`, to produce $\pi$.

**Worked examples [Expository].** The two examples instantiate the abstract hypothesis `nm_Hyp` defined below, and use the integer-pair test underlying `geC` at rational endpoints. Full `Pend` data require the image of every Witt integer in $W(\overline{\mathbb F} _ p)$ to lie in $O _ c$. In either example such a map would send $p$ to the maximal ideal of $O _ c$ and induce an embedding of the field $\overline{\mathbb F} _ p$ into the finite residue field. Thus the examples have the scope of the abstract valuation and extension lemmas.

1. **Unramified norm model.** Take $K=\mathbb Q _ p$ and $R=\mathbb Z _ p$, with uniformizer $p$ and the usual valuation $v _ p$.

   - *The four clauses of `nm_Hyp`.* `one_lt`: $1 < p$. `val`: for $x \neq 0$ either $v _ p(x) \ge 0$ or $v _ p(x^{-1}) = -v _ p(x) \ge 0$. `rk`: for $x \ne 0$ with $v _ p(x) = k$, take $n = \max(k, 0)$ so that $v _ p(p^n/x) = n - k \ge 0$; and if $x^{-1} \notin \mathbb Z _ p$, then $k \ge 1$ and $x^1/p$ has valuation $k - 1 \ge 0$. `pinv`: $v _ p(p^{-1}) = -1 < 0$.
   - *The rational lower bounds of $x = p^2 u$, $u \in \mathbb Z _ p^\times$.* The set $\lbrace a/b : b > 0,\ x^b p^{-a} \in \mathbb Z _ p\rbrace $ is $\lbrace a/b : 2b - a \ge 0\rbrace  = \mathbb Q \cap (-\infty, 2]$, whose supremum is $2$. So `nm_v` returns $v _ p(x) = 2$, with the endpoint $a/b = 2$ attained (e.g. $a = 2$, $b = 1$: $x p^{-2} = u \in \mathbb Z _ p$). The absolute value is $N(x) = p^{-2}$, and $N(p) = p^{-1}$.
   - *The normed extension.* The completion of $(\mathbb Q _ p, N)$ is $\mathbb Q _ p$ itself; its algebraic closure $\overline{\mathbb Q} _ p$ with the spectral norm is the unique extension of $\vert \cdot\vert  _ p$. The archive's $\pi$ is any root of $\pi^{p^2-1} = p$, so $\lVert \pi \rVert = p^{-1/(p^2-1)}$: this is the Newton slope $\frac{1}{p^2-1}$ of the height-two formal group that opened this chapter (Section 8.1).
   - *A `geC` test at a rational endpoint.* For $x = p$ and $g = 1$: `geC p 1` demands $p^b p^{-a} \in \mathbb Z _ p$ for all $a \le b$, i.e. $b - a \ge 0$, true, with $a = b$ giving exactly the unit $1$. For $x = p^2 u$ and $g = 3/2$: $\lVert x \rVert = p^{-2} \le p^{-3/2}$, and indeed $a \le \tfrac32 b$ gives $v _ p(x^b p^{-a}) = 2b - a \ge b/2 \ge 0$.

2. **Ramified norm model.** Fix $\alpha$ with $\alpha^2=p$, and take $K=\mathbb Q _ p(\alpha)$ and $R=\mathbb Z _ p[\alpha]$. The uniformizer is $\alpha$ and the ramification index is two. Write $w$ for the valuation normalized by $w(p)=1$, so $w(\alpha)=1/2$ and $w(R\setminus\lbrace 0\rbrace )=\tfrac12\mathbb Z _ {\ge 0}$.

   - *The four clauses of `nm_Hyp`.* The prime satisfies $1<p$, and $w(x^{-1})=-w(x)$ gives the valuation-ring dichotomy for $x\ne0$. For $x=\alpha^k u$ with $u\in R^\times$, the first part of `rk` holds with $n=\max(0,\lceil k/2\rceil)$, since $w(p^n/x)=n-k/2\ge0$. If $x^{-1}\notin R$ then $k>0$, and the second part holds with $n=\lceil 2/k\rceil$, since $w(x^n/p)=nk/2-1\ge0$. Finally $w(p^{-1})=-1$, so $p^{-1}\notin R$.
   - *The rational lower bounds of $x = \alpha$.* $(\alpha)^b p^{-a} \in R$ iff $w\big((\alpha)^b p^{-a}\big) = \tfrac b2 - a \ge 0$ iff $a/b \le \tfrac12$. So `rationalLowerBounds` is $\mathbb Q \cap (-\infty, \tfrac12]$, `nm_v` $(\alpha) = \tfrac12$, attained at $(a, b) = (1, 2)$ with $(\alpha)^2 p^{-1} = 1$, and $N(\alpha) = p^{-1/2}$. Multiplicativity (`nm_v_mul`) then gives $N(\alpha \cdot \alpha) = p^{-1} = N(p)$, consistent with `nm_N_p`.
   - *Two uniformizers, one unit of measurement.* On the lattice side, Section 8.4.5 Remark 4 recorded that a level $g$ becomes the exponent $\lceil g e _ O \rceil$ of $\varpi$ (`vsc`, `FormalGroupSystem.lean:309`). Here $e _ O = 2$, so the level $g = \tfrac12$ is the single power $\varpi^1 = \alpha$, while on the kernel side the same level is read off as $N(\alpha) = p^{-1/2}$. The two sides agree because `nm_v` is normalized by $N(p) = p^{-1}$, not by $N(\varpi) = p^{-1}$. Had the archive normalized by the uniformizer of $O _ c$, the Gauss bounds (which are stated in powers of $p$) would have had to be rescaled by $e _ O$ at every place.
   - *A `geC` test at the endpoint.* `geC (√p) (1/2)` demands $(\alpha)^b p^{-a} \in R$ whenever $a \le b/2$: the valuation is $\tfrac b2 - a \ge 0$. At the endpoint $a = b/2$ (even $b$) the element is the unit $1$, so the test is inclusive, exactly as `ea_geC_of_norm` proves in general from $p^{-gb + a} = p^0 = 1$.
   - *The extension field.* The field $K$ is complete because it is a finite extension of $\mathbb Q _ p$. In its algebraic closure with the spectral norm, choose any root $\pi$ of $\pi^{p^2-1}=p$. The image of the fixed $\alpha$ still satisfies $\alpha^2=p$. Multiplicativity gives $\lVert\alpha\rVert^2=\lVert p\rVert=p^{-1}$, hence $\lVert\alpha\rVert=p^{-1/2}$, as computed from $R$.

**Definitions [Lean, read].** Throughout, $K$ is a field, $R \subseteq K$ a subring, $p$ a natural number (`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/RationalLowerBounds.lean:9`).

1. *The hypothesis `nm_Hyp R p` (`:7–11`)* is a `Prop`-structure with four fields: `one_lt : 1 < p`; `val : ∀ x : K, x ∈ R ∨ x⁻¹ ∈ R`; `rk : ∀ x : K, x ≠ 0 → (∃ n : ℕ, (p : K) ^ n / x ∈ R) ∧ (x⁻¹ ∉ R → ∃ n : ℕ, x ^ n / (p : K) ∈ R)`; `pinv : (p : K)⁻¹ ∉ R`. The field `rk` says that $p$ is "cofinal" in both directions: every element is dominated by a power of $p$, and every non-unit of $R$ has a power divisible by $p$. This is the archive's rendering of "rank one" without introducing a value group.
2. *The membership test `nm_P R p x a b : Prop := x ^ b * (p : K) ^ (-a) ∈ R` (`:48`)*, for $a \in \mathbb Z$ and $b \in \mathbb N$; the *rational lower bounds* `rationalLowerBounds R p x := {q : ℝ | ∃ a b, 0 < b ∧ q = a / b ∧ nm_P R p x a b}` (`:50`); and the *valuation* `nm_v R p x : ℝ := sSup (rationalLowerBounds R p x)` (`:52`). (For $x = 0$ the set is all of $\mathbb Q$, unbounded; Lean's `sSup` returns $0$ by convention, and every theorem about `nm_v` carries $x \ne 0$.)
3. *The absolute value `nm_N R p x : ℝ := if x = 0 then 0 else (p : ℝ) ^ (-nm_v R p x)` (`NmNEqZero.lean:13`)*, with real exponentiation, and its packaging `nm_abs (h : nm_Hyp R p) : AbsoluteValue K ℝ` (`:76–81`) whose fields are `nm_N_mul`, `nm_N_nonneg`, `nm_N_eq_zero`, and the triangle inequality derived from the ultrametric inequality `nm_N_add`.
4. *From a pending datum.* For `Y : Pend X`, `nm_hyp Y (h : (p : Y.Kc)⁻¹ ∉ Y.Oc) : nm_Hyp Y.Oc p` is the record `⟨hp.out.one_lt, Y.Oc_val, Y.Oc_rank1, h⟩` (`NmPinvOfPlace.lean:35–36`): the first three fields are supplied verbatim by `Fact p.Prime` and the `Pend` axioms `Oc_val` and `Oc_rank1`, and the fourth is the only hypothesis that has to be *proved*.

**Lemma (why $p^{-1} \notin O _ c$: `nm_pinv_of_eO`, `nm_pinv_of_place`) [Lean, read].** *Let `Y : Pend X`. If `0 < X.eO`, then `(p : Y.Kc)⁻¹ ∉ Y.Oc`. In particular, for every place `v : X.Pl`, `(p : Y.Kc)⁻¹ ∉ Y.Oc`.*
`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NmPinvOfPlace.lean:14–33`.

*Proof.* Suppose $p^{-1} \in O _ c$ (`:15`).

1. *The host integers inject into the host field.* `algebraMap_inj Y he : Function.Injective (algebraMap X.G.O X.G.Kf)` (`PrimeCastNeZero.lean:28–47`). Its proof: if $a \ne 0$ in the DVR $O$ maps to $0$, write $a = \varpi^n u$ (`IsDiscreteValuationRing.associated_pow_irreducible`), so $\varpi$ maps to $0$; then $p \cdot u' = \varpi^{e _ O}$ (`eO_spec`) maps to $0$, and since $e _ O > 0$ this forces $p \mapsto 0$ in $K _ f$ or $u' \mapsto 0$; the first contradicts `pKf_ne Y` (`:20–26`: $p \ne 0$ in $K _ f$ because $p \ne 0$ in `K0 p`, a fraction field of Witt vectors over $\overline{\mathbb F} _ p$, `prime_cast_ne_zero`, `:14`), the second contradicts $u'$ being a unit. (`algebraMap_inj` is the one place where $e _ O > 0$ is used in this lemma; the hypothesis `he` reappears at step 4.)
2. *$p \ne 0$ in $O$ and in $K _ f$* (`:17–22`): $p = 0$ in $O$ would give $\varpi^{e _ O} = 0$ by `eO_spec`, contradicting `X.unif.ne_zero`; injectivity transports this to $K _ f$.
3. *Descend $p^{-1}$ to $O$.* The image of $p^{-1} \in K _ f$ in $K _ c$ is $p^{-1} \in O _ c$ by hypothesis (`map_inv₀`, `map_natCast`, `:23`). By `Oc_K` it lies in `X.intK` (`FormalGroupSystem.lean:313`, the image of $O$), so `mem_intK` (`TheoremOfAlternateForm.lean:41`) gives $a \in O$ with $a \mapsto p^{-1}$ (`:24`).
4. *Conclude.* Then $p a \mapsto p \cdot p^{-1} = 1$, so by injectivity $p a = 1$ in $O$ (`:26–27`), i.e. $p$ is a unit of $O$. By `eO_spec`, $\varpi^{e _ O}$ is then a unit, hence (as $e _ O > 0$) $\varpi$ is a unit (`isUnit_pow_iff`), contradicting `X.unif.not_isUnit` (`:29–30`). $\square$

*Proof of `nm_pinv_of_place` (`:32–33`).* Apply the above with `eO_pos X v : 0 < X.eO` (`TheoremOfAlternateForm.lean:618–646`). We read `eO_pos`: if $e _ O = 0$ then `eO_spec` says $p$ is associated to $\varpi^0 = 1$, i.e. $p$ is a unit of $O$. But the Hida setting at $v$ (`X.G.P.setting v`, `DataG.lean:48`) makes $O$ integral over the local ring $W _ v$ in which $p$ is a uniformizer (`hS.p_unif`, `hS.finite`), and the unital map to the nonzero ring $O$ has proper kernel. Since $W _ v$ is local, the kernel of $W _ v\to O$ is contained in its unique maximal ideal $(p)$. By lying-over (`Ideal.exists_ideal_over_maximal_of_isIntegral`) there is a maximal ideal $Q$ of $O$ with $Q \cap W _ v = (p)$, whence $p \in Q$ is a unit in a proper ideal — a contradiction. The fields `p_unif` and `finite` of `HidaSetting` are read here as statements only. $\square$

**Lemma (the valuation is well defined and $p$-normalized) [Lean, read].** *Assume `h : nm_Hyp R p` and $x \ne 0$.*

1. *`nm_T_nonempty` (`:56–61`) and `nm_T_bdd` (`:63–77`): the set of rational lower bounds of $x$ is nonempty and bounded above, so `nm_v R p x` is a genuine supremum, and `nm_le_v` (`:79–82`): every $a/b$ in the set is $\le$ `nm_v R p x`.*
2. *`nm_v_p` (`:205–220`): `nm_v R p p = 1`.*
3. *`nm_v_nonneg_iff` (`:200–203`): `0 ≤ nm_v R p x ↔ x ∈ R`.*
4. *`nm_v_mul` (`:167–172`): `nm_v (x * y) = nm_v x + nm_v y` for $x, y \ne 0$; `nm_v_add` (`:222–239`): `min (nm_v x) (nm_v y) ≤ nm_v (x + y)` for $x, y, x + y \ne 0$.*

*Proof.*

1. Nonempty: `rk` applied to $x^{-1}$ gives $n$ with $p^n x \in R$, i.e. `nm_P x (-n) 1` and $-n/1$ is in the set (`:57–61`). Bounded: `rk` applied to $x$ gives $n$ with $p^n/x \in R$; if $x^b p^{-a} \in R$ then $(p^n/x)^b \cdot x^b p^{-a} = p^{nb - a} \in R$, and `nm_zpow_mem_iff` (`:30–46`, proved from `pinv` via the root lemma `nm_root`, `:21–28`: $y^k \in R \Rightarrow y \in R$ in a valuation ring) forces $nb - a \ge 0$, i.e. $a/b \le n$ (`:65–77`). The supremum then exists in $\mathbb R$ and `le_csSup` gives `nm_le_v`.
2. Lower bound: $(a, b) = (1, 1)$ gives $p \cdot p^{-1} = 1 \in R$, so $1 \le$ `nm_v p`. Upper bound: if $p^b p^{-a} = p^{b - a} \in R$ then $b - a \ge 0$ by `nm_zpow_mem_iff`, so $a/b \le 1$ (`:206–220`).
3. ($\Leftarrow$) `nm_v_nonneg` (`:174–179`): $x \in R$ is the test $(a, b) = (0, 1)$. ($\Rightarrow$) `nm_v_neg` (`:181–198`): if $x \notin R$, then `rk` for $x^{-1}$ (note $(x^{-1})^{-1} = x \notin R$) yields $n$ with $x^{-n}/p \in R$; $n = 0$ would put $p^{-1}$ in $R$ against `pinv`, so $n \ge 1$ and `nm_P x⁻¹ 1 n` holds, giving `nm_v x⁻¹ ≥ 1/n > 0`; by `nm_v_inv` (`:145–165`), `nm_v x = -nm_v x⁻¹ < 0`.
4. The additive inequality `nm_v_mul_ge` (`:106–126`) is the product rule `nm_P_mul` (`:92–104`) for tests — $x^b p^{-a} \in R$ and $y^{b'} p^{-a'} \in R$ imply $(xy)^{bb'} p^{-(ab' + a'b)} \in R$ — pushed through the two suprema. Equality uses the dichotomy `nm_dich` (`:84–90`): for every test $(a, b)$ either `nm_P x a b` or `nm_P x⁻¹ (-a) b`, a direct reading of `val`. From it, `nm_v_inv` shows `nm_v x + nm_v x⁻¹ = 0` (if the sum were negative, a rational $q$ strictly between `nm_v x` and `-nm_v x⁻¹` would, by `nm_dich`, be a lower bound of one side exceeding the supremum, `:150–164`), and then `nm_v (xy) + nm_v y⁻¹ ≤ nm_v x` gives the reverse inequality (`:169–172`). For `nm_v_add`, `val` applied to $x/y$ gives $x/y \in R$ or $y/x \in R$; in the first case $x + y = y(1 + x/y)$ with $1 + x/y \in R$, so `nm_v (x + y) = nm_v y + nm_v (1 + x/y) ≥ nm_v y` (`:223–239`). $\square$

**Lemma (the absolute value `nm_abs`) [Lean, read].** *Under `h : nm_Hyp R p`, `nm_N R p` is an absolute value on $K$ with `nm_N_add : nm_N (x + y) ≤ max (nm_N x) (nm_N y)` (`NmNEqZero.lean:45–62`), `nm_N_p : nm_N p = p⁻¹` (`:64–65`), and `nm_N_le_one : nm_N x ≤ 1 ↔ x ∈ R` (`:67–74`).*

*Proof.* Multiplicativity, positivity and the zero law are `nm_v_mul` exponentiated (`:30–43`, using $p > 1$, `nm_pR`, `:21`). The ultrametric inequality is `nm_v_add` exponentiated with the monotone-decreasing map $t \mapsto p^{-t}$ (`:45–62`). `nm_N_p` is `nm_v_p` with `Real.rpow_neg_one`. `nm_N_le_one` is `nm_v_nonneg_iff` after rewriting $1 = p^0$ and using strict monotonicity of $t \mapsto p^t$ (`:72–74`). The `AbsoluteValue` structure needs the ordinary triangle inequality; it is `max_le_add_of_nonneg` applied to `nm_N_add` (`:81`). $\square$

**Lemma (extension to an algebraically closed ultrametric field, `nm_extG`) [Lean, read].** *Let $K$ be a field, $N$ an absolute value on $K$ satisfying $N(x + y) \le \max(N x, N y)$, and $c \in K$ with $1 < N(c)$. Then there exist a type $K'$ with a `NormedField` structure, an `Algebra K K'` structure, such that `IsUltrametricDist K'`, `IsAlgClosed K'`, and $\lVert \mathrm{algebraMap}\ x \rVert = N(x)$ for all $x \in K$.*
`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NmNEqZero.lean:83–126`.

*Proof.* We expand this proof in full, since it is the one genuinely analytic step of the supply.

1. *Make $K$ a normed field.* `N.toNormedField` (`Mathlib/Analysis/Normed/Field/Basic.lean`, `AbsoluteValue.toNormedField`) installs the norm $\lVert x \rVert = N(x)$ on $K$ (`:87–88`).
2. *Naturals are bounded by $1$.* By induction, $N(n) \le 1$ for all $n \in \mathbb N$: $N(0) = 0$, and $N(n + 1) \le \max(N(n), N(1)) \le 1$ by the ultrametric hypothesis (`:89–95`). This is the only use of `hna`.
3. *Complete.* Let $\widehat K$ be `UniformSpace.Completion K`, a normed field with $\lVert \iota x \rVert = \lVert x \rVert$ (`UniformSpace.Completion.norm_coe`). Natural numbers map to natural numbers (`:96–97`), so $\lVert n \rVert \le 1$ in $\widehat K$ (`:98–101`), and Mathlib's criterion `IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one` makes $\widehat K$ ultrametric (`:102–103`). The element $c$ with $\lVert c \rVert > 1$ shows $\widehat K$ is nontrivially normed (`:104–106`). (Completeness of $\widehat K$ is Mathlib's generic `CompleteSpace (Completion α)` instance and is found by instance search at `:107–108`.)
4. *Algebraic closure with the spectral norm.* Let $L$ be `AlgebraicClosure` of $\widehat K$. Since $\widehat K$ is a complete, nontrivially normed, ultrametric field and $L/\widehat K$ is algebraic, `spectralNorm.normedField` makes $L$ a normed field (`:107–108`) and `spectralNorm_extends` says $\lVert \mathrm{algebraMap}\ z \rVert = \lVert z \rVert$ for $z \in \widehat K$ (`:109–111`). This uses the multiplicative extension assertion of Bosch–Güntzer–Remmert, *Non-Archimedean Analysis*, Theorem 3.2.4/2, as formalized in `Mathlib/Analysis/Normed/Unbundled/SpectralNorm.lean`; its hypotheses are exactly `NontriviallyNormedField`, `IsUltrametricDist`, `CompleteSpace` for the base and `Algebra.IsAlgebraic` for the extension, which is why steps 2–3 were needed.
5. *Assemble.* The algebra structure $K \to \widehat K \to L$ is the composite ring homomorphism (`:112–114`). $L$ is algebraically closed by construction (`inferInstance`, `:115`). $L$ is ultrametric by the natural-number criterion again, since $\lVert n \rVert _ L = \lVert n \rVert _ {\widehat K} \le 1$ (`:116–121`). Finally $\lVert \mathrm{algebraMap}\ x \rVert _ L = \lVert \iota x \rVert _ {\widehat K} = \lVert x \rVert _ K = N(x)$ (`:122–126`). $\square$

**Theorem (the normalized local norm supply) [Lean, read].** *Let `Y : Pend X` with `h : (p : Y.Kc)⁻¹ ∉ Y.Oc`. Then there is a normed field $K'$ with an algebra structure over $K _ c$ such that*

1. *$K'$ is ultrametric and algebraically closed;*
2. *$\lVert p \rVert _ {K'} = p^{-1}$;*
3. *for every $x \in K _ c$, $\lVert x \rVert _ {K'} \le 1 \iff x \in O _ c$;*
4. *there is $\pi \in K'$ with $\pi^{p^2 - 1} = p$*

*(`nm_ext`, `NmPinvOfPlace.lean:38–63`), and consequently `ea_RestNorm Y` holds (`nm_restNorm`, `NmRestNormOfPlace.lean:15–19`); in particular `nm_restNorm_of_place Y v : ea_RestNorm Y` for every place $v$ (`:21`).*

*Proof.*

1. `nm_hyp Y h : nm_Hyp Y.Oc p` (`:35–36`), as recorded in Definition 4.
2. *$c = p^{-1}$ has $N(c) > 1$* (`:44–48`): $N(p^{-1}) = N(p)^{-1} = (p^{-1})^{-1} = p > 1$ by `nm_N_p` and `nm_pR`.
3. Apply `nm_extG` to `nm_abs (nm_hyp Y h)`, with `nm_N_add` as the ultrametric hypothesis and $c = p^{-1}$ (`:49–50`). This gives $K'$, ultrametric and algebraically closed, with $\lVert \mathrm{algebraMap}\ x \rVert = N(x)$.
4. *Norm of $p$* (`:52–54`): $\lVert p \rVert _ {K'} = N(p) = p^{-1}$ (`map_natCast`, `nm_N_p`).
5. *Unit ball* (`:55–57`): $\lVert \mathrm{algebraMap}\ x \rVert \le 1 \iff N(x) \le 1 \iff x \in O _ c$ by `nm_N_le_one`.
6. *The uniformizer $\pi$* (`:58–63`): $p \ge 2$ gives $p^2 \ge 4$, so $p^2 - 1 > 0$, and `IsAlgClosed.exists_pow_nat_eq` produces $\pi$ with $\pi^{p^2-1} = p$.
7. *Packaging* (`NmRestNormOfPlace.lean:15–19`): make $K'$ a `K0 p`-algebra by composing `algebraMap (K0 p) Y.Kc` with `algebraMap Y.Kc K'` (`:17`), which makes the scalar tower `IsScalarTower (K0 p) Y.Kc K'` hold by `rfl` (`:18`); then `⟨ea_NormExt.mk K' vp hvp hpn hball⟩ : Nonempty (ea_NormExt Y)` (`:19`), the fields being $\pi$, `vp_pow`, `norm_p`, `ball` from steps 6, 4, 5. The clause `IsAlgClosed K'` is dropped. $\square$

#### Wiring the same pending datum and place

**Theorem (wiring the supply into the three place bounds) [Lean, read].** *Fix `D`, `X`, `Y`, a place $v$, a step $j < X.\mathrm{mm}$, and `hA : admitted D X Y`. Let $E$ be any `ea_NormExt Y`, in particular the one supplied by `nm_restNorm_of_place Y v`, and write $K' = E.K'$, $\pi = E.\mathrm{vp}$. Then at each of the three production call sites `FirstTheoremPlaceBound.lean:22,26,30`:*

1. *(Containment of the Witt–$\pi$ ring in the unit ball, `ea_Rp_le_ball`, `EaGeCOfNorm.lean:71–89`.)* `Rp p K' π ≤ ea_ball K'`: the subring generated by the image of the Witt vectors $W(\overline{\mathbb F} _ p)$ and by $\pi$ (`Rp`, `FormalGroupSystem.lean:194`) lies in $\lbrace \lVert x \rVert \le 1\rbrace $ (`ea_ball`, `EaGeCOfNorm.lean:14–31`, a subring because the norm is ultrametric).
2. *(The kernel factor lands in the class, via `ea_restSU`.)* Given a parameter-integral residual factor $U$, `hS` produces $u : \mathrm{Fin}(n^{\prime} _ v) \to K'$ with $\lVert u _ s \rVert \le 1$ and the class membership of $\mathrm{atPi}(\pi, F)$ relative to $\mathrm{hhA}(u)$ (`:104–105`), using items 1 and `(E.ball x).2` (the direction $x \in O _ c \Rightarrow \lVert x \rVert \le 1$).
3. *(The Gauss bound at level $g$.)* The universally quantified hypothesis `hK` is instantiated at $(K', \pi, u, F)$ with `E.vp_pow` and `E.norm_p` (`:106`), giving $\lVert [n]\thinspace  \mathrm{applyD}(P _ I) F \rVert \le p^{-g}$ with*
   - *$g = X.\mathrm{g0v}(v, j+1)$ for `ea_A1U` (by the first conjunct of `ea_brNum`, `:207`), consumed as `VolumeRatio₂` (`EntryBoundOfHypotheses`, `AuxUOfFirstTheoremPlaceBound.lean:56`);*
   - *$g = X.\mathrm{gv}(v, j+1) - X.\mathrm{alEven}(v)$ for `ea_A2U` (second and third conjuncts, `:220`), consumed as `PlacewiseLowerBoundEvenShift` (`:50`);*
   - *$g = X.\mathrm{gv}(v, j+1)$ for `ea_BU` at Hecke index $1 \le i \le r$ (second conjunct, after `ea_brScale` has pulled out $p^{\mathrm{Exp}}$, `:236–237`), consumed as `RestBU` through `LowAtI` (`:53,32`).*
4. *(Back to $O _ c$: `ea_geC_of_norm`, `EaGeCOfNorm.lean:53–69`.)* Rewriting the coefficient through `ea_applyD_map` (`:107`), the bound $\lVert \mathrm{algebraMap}\ x \rVert \le p^{-g}$ for $x \in K _ c$ yields `Y.geC x g`: for $0 < b$ and $a \le g b$, $\lVert x^b p^{-a} \rVert \le p^{-gb} \cdot p^{a} = p^{-gb + a} \le 1$, and `E.ball` in the direction $\lVert \cdot \rVert \le 1 \Rightarrow \in O _ c$ (`← E.ball`, `:56`) puts $x^b p^{-a}$ in $O _ c$.*

*Proof.* Item 1: the closure of a set lies in a subring iff the generators do (`Subring.closure_le`, `:73`). A Witt generator maps through the scalar tower (`IsScalarTower.algebraMap_apply (K0 p) Y.Kc E.K'`, `:76`) to the image of an element of $O _ c$ by `Y.witt_mem_integers_Cp` (`FormalGroupSystem.lean:454`), so its norm is $\le 1$ by `(E.ball _).2` (`:77`). For $\pi$: $\lVert \pi \rVert^{p^2-1} = \lVert p \rVert = p^{-1} \le 1$ (`:84–88`, with `E.vp_pow`, `E.norm_p`), and a nonnegative real whose $(p^2-1)$-st power is $\le 1$ is itself $\le 1$ (`pow_le_one_iff_of_nonneg`, `:89`; $p^2 - 1 \ne 0$ from $p \ge 2$, `:80–83`). Items 2–4 are the body of `ea_lowN` (`:103–108`) read with $E$ the extracted witness; the three level identifications are the `rw [← (hN v j hj).1]`, `rw [← (hN v j hj).2.1, ← (hN v j hj).2.2]`, and `rw [← (hN v j hj).2.1]` lines in `ea_A1U`, `ea_A2U`, `ea_BU` (`:207,220,237`), whose right-hand sides are the three conjuncts of `ea_BrNum` (`:177–192`) read in Section 8.4.11. In item 4 the three rewrites `map_mul, map_pow, map_zpow₀, map_natCast` move the test element $x^b p^{-a}$ into $K'$, `norm_mul, norm_pow, norm_zpow, E.norm_p` compute its norm as $\lVert x \rVert^b (p^{-1})^{-a}$, and the real-exponent calculation `:57–69` compares with $p^{-gb + a} \le 1$ using $-gb + a \le 0$. $\square$

The three calls share `D, X, Y, hA, v, j` with `hA : admitted D X Y` and $j<X.\mathrm{mm}$. For each parameter-integral $U$, choose one witness $E$ of `ea_RestNorm Y` and use the same restricted kernel $\mathrm{resV}(\varepsilon _ v,F)$ over $E.K'$ and the same class witness $u$ before choosing the column map $I$ or coefficient $n$. Here $F$ is the scalar extension of the `ThZA` expression in `ea_lowN`. The class premise concerns its $\pi$-scaled restriction, while the frame jet tests the original restriction. The shared column data are `ea_colN`, `ea_hts`, `ea_hp`, and `ea_Ic`.

| Call in `FirstTheoremPlaceBound.lean` | Same-place test and order of operations | Gain rewrites from `ea_brNum X` | Consumption |
|---|---|---|---|
| `first_theorem_place_bound`, line 22 | `ea_A1U` tests `PIv`. Apply `eb_brJet`, then `kernel_a_one_generic` in the nonzero branch. | First conjunct, `excessGain = g0v v (j+1)`. | `EntryBoundOfHypotheses` supplies `VolumeRatio₂` through `auxU_of_firstTheoremPlaceBound`. |
| `second_lemma_place_bound`, line 26 | `ea_A2U` tests the same `PIv` using `eb_brJet` and `kernel_a_two_generic`. | Second and third conjuncts, `gainG = gv v (j+1)` and even top sum `= alEven v`. | `PlacewiseLowerBoundEvenShift` supplies the numerical zero-index case at `gv - alEven`. A supplied baseline `LowAt` is the other index-zero input. |
| `hecke_place_bound`, line 30 | `ea_BU` tests `PIvS` at $1\le i\le r$. Apply `ea_brScale` first, then `eb_brJet`, and apply `kernel_b_generic` with the factor $p^{E _ i}$. | Second conjunct, `gainG = gv v (j+1)`. | `RestBU` supplies the positive-index case of `restEnt_of_rest`. For the selected correction term $i=r-l$, only $l=r$ uses the even-shifted bound and its scalar compensation. |

All three calls pass `nm_restNorm_of_place Y v`, the class-producing hypothesis `ea_restSU X Y hG`, the jet hypothesis `hJ` (instantiated by `eb_brJet X` in `rests`), and `ea_brClass X`. Both directions of `E.ball` are used. Integrality supplies the norm-bounded Witt generators and the inputs to the class construction, and the norm inequality returns the coefficient test to the same $Y.O _ c$ at the closed `geC` endpoint. The resulting `EntCondition` still uses `RestPlaces`, and the lattice step still uses `FormB` and the scalar hypotheses of `ZL_bound`. [Publication source and review map](../sources/SOURCES.md#ch08-positive-hecke-jet-norm-sources)

**Remarks [Expository].**

1. *Both directions of `ball` are consumed.* The direction $x \in O _ c \Rightarrow \lVert x \rVert \le 1$ is used in `ea_Rp_le_ball` (`:77`) and in `ea_lowN` (`:105`) to certify that the Witt–$\pi$ ring and the integral inputs sit in the unit ball; the converse $\lVert x \rVert \le 1 \Rightarrow x \in O _ c$ is used once, in `ea_geC_of_norm` (`:56`), to return from the normed field to `geC`. A one-directional inclusion would break the argument at one end or the other.
2. *The role of the place $v$.* The place enters `nm_restNorm_of_place` only through `eO_pos X v`, i.e. only to certify $e _ O > 0$. For fixed $Y$ any single witness can be reused at all applicable places and steps, because `hK` quantifies over **all** such fields before any choice is made (Section 8.4.11, Remark 2).
3. *Why $\lVert p \rVert = p^{-1}$ is forced.* `geC x g` tests $x^b p^{-a} \in O _ c$ for $a \le g b$; translating to a norm requires $\lVert p \rVert^{-a} \lVert x \rVert^b \le 1$ to follow from $\lVert x \rVert \le p^{-g}$, which holds exactly when $\lVert p \rVert = p^{-1}$. The definition of `nm_v` as a supremum of ratios $a/b$ from the *same* test makes `nm_v p = 1` automatic (`nm_v_p`), rather than a choice.
4. *Completeness and algebraic closedness are scaffolding.* `ea_NormExt` records neither. They are used only inside `nm_ext` — completeness and nontriviality to invoke the spectral-norm extension theorem, algebraic closedness to produce $\pi$ — and then forgotten. In particular, the Gauss bounds of Sections 8.4.5.1, 8.4.9, 8.4.10 never use completeness of $K'$.
5. *The hypothesis `rk` is genuinely needed twice.* Its first half bounds the rational lower bounds from above (`nm_T_bdd`) and makes them nonempty (`nm_T_nonempty`); its second half, together with `pinv`, shows non-integral elements have negative valuation (`nm_v_neg`). When the second part of `rk` is dropped, an inverse of an infinitesimal nonunit can lie outside $R$ with $N(x)=1$. The implication $N(x)\le1\Rightarrow x\in R$ can then fail. For an integral element the test $(a,b)=(0,1)$ still gives $N(x)\le1$ whenever the rational cut is defined.
6. *Unused interface.* `isFractionRing_of_pos_eO` (`PrimeCastNeZero.lean:49–59`) shows $K _ f$ is the fraction field of $O$ when $e _ O > 0$; it is proved alongside `algebraMap_inj` but not used on the `nm_restNorm` path.

**Reading boundary and sources.** This subsection adds R3 `[Lean, read]` for the complete files `NmRestNormOfPlace.lean:1–23`, `NmPinvOfPlace.lean:1–63`, `NmNEqZero.lean:1–128`, `RationalLowerBounds.lean:1–240`, and `PrimeCastNeZero.lean:1–60`, for `mem_intK` (`TheoremOfAlternateForm.lean:41–43`) and `eO_pos` (`:618–646`, with the `HidaSetting` fields `p_unif` and `finite` read as statements), and for the consumers `ea_ball`, `ea_NormExt`, `ea_RestNorm`, `ea_geC_of_norm`, `ea_Rp_le_ball`, `ea_lowN` (`EaGeCOfNorm.lean:14–108`) together with the `hNm` threading through `ea_A1U`, `ea_A2U`, `ea_BU` (`:198–240`) and `FirstTheoremPlaceBound.lean:20–30`. The Mathlib declarations `AbsoluteValue.toNormedField`, `UniformSpace.Completion.norm_coe`, `IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one`, `spectralNorm.normedField`, `spectralNorm_extends`, and `IsAlgClosed.exists_pow_nat_eq` are cited at the pinned Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` with their statements checked against the current Mathlib documentation on 2026-11-24 [Lean]; their proofs are not read here. The classical source for the extension step is Bosch–Güntzer–Remmert, *Non-Archimedean Analysis*, Theorem 3.2.4/2. Its hypotheses are recorded in the pinned implementation. Everything else named in Theorem 8.6 keeps its prior boundary: `ea_restSU` and its suppliers `ea_restSExpV_of`, `restBeta`, `th_restGcV_of`, `restSIntA`; the Gauss bounds and `ea_brScale` (Sections 8.4.5.1–8.4.5.2, 8.4.9, 8.4.10); `ea_brNum` (Section 8.4.11); the jet bridge `eb_brJet` (Section 8.4.12); `ea_brClass`; and the deeper Hasse and theta geometry `[Lean]`/`[Open]`. Archive A2, joined SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`; per-file SHA-256 for the five supply files: `NmRestNormOfPlace.lean` `3b85939350dd344acae78e50070a6507e8051ba6a42eea2f339ff614dcb0160e`, `NmPinvOfPlace.lean` `f60b2ece5ab314515505aead7c5f70bfa4636fa24e763ffe90d352baec2c7d3c`, `NmNEqZero.lean` `8a3bec99cbd771806f243ba6c72685b14a69964033fa982cac227d85c397451a`, `RationalLowerBounds.lean` `91796f014139fc032029bb751f304a73814243d3814fa58e40cb39577573df09`, `PrimeCastNeZero.lean` `48df0e8745d6fba11d8afff853d7711c3f915a6f89e43bcddd50f95efd5066b0`. [Mathlib `SpectralNorm`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Normed/Unbundled/SpectralNorm.html) · [Mathlib `Field/Ultra`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Normed/Field/Ultra.html) · [Mathlib `AbsoluteValue.toNormedField`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Normed/Field/Basic.html#AbsoluteValue.toNormedField)

| Role | Declaration | Source |
|---|---|---|
| Consumer interface | `ea_NormExt`, `ea_RestNorm`, `ea_ball`, `ea_mem_ball` | `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaGeCOfNorm.lean:14–51` |
| Consumers | `ea_geC_of_norm`, `ea_Rp_le_ball`, `ea_lowN`; `ea_A1U`, `ea_A2U`, `ea_BU` | `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaGeCOfNorm.lean:53,71,91,198,211,224` |
| Production call sites | `first_theorem_place_bound`, `second_lemma_place_bound`, `hecke_place_bound` | `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/FirstTheoremPlaceBound.lean:20–30` |
| Supply (top) | `nm_restNorm`, `nm_restNorm_of_place` | `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NmRestNormOfPlace.lean:15,21` |
| Supply ($p^{-1} \notin O _ c$, hypothesis record, extension) | `nm_pinv_of_eO`, `nm_pinv_of_place`, `nm_hyp`, `nm_ext` | `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NmPinvOfPlace.lean:14,32,35,38` |
| Supply (absolute value and extension theorem) | `nm_N`, `nm_pR`, `nm_N_mul`, `nm_N_eq_zero`, `nm_N_add`, `nm_N_p`, `nm_N_le_one`, `nm_abs`, `nm_extG` | `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NmNEqZero.lean:13,21,30,38,45,64,67,76,83` |
| Supply (valuation) | `nm_Hyp`, `nm_p_ne`, `nm_root`, `nm_zpow_mem_iff`, `nm_P`, `rationalLowerBounds`, `nm_v`, `nm_T_nonempty`, `nm_T_bdd`, `nm_le_v`, `nm_dich`, `nm_P_mul`, `nm_v_mul_ge`, `nm_v_one`, `nm_v_inv`, `nm_v_mul`, `nm_v_nonneg`, `nm_v_neg`, `nm_v_nonneg_iff`, `nm_v_p`, `nm_v_add` | `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/RationalLowerBounds.lean:7,15,21,30,48,50,52,56,63,79,84,92,106,128,145,167,174,181,200,205,222` |
| Supply (host injectivity) | `prime_cast_ne_zero`, `pKf_ne`, `algebraMap_inj`, `isFractionRing_of_pos_eO` | `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/PrimeCastNeZero.lean:14,20,28,49` |
| Host data read | `WW`, `K0`, `Rp`, `Sys` (`vp`, `unif`, `eO`, `eO_spec`), `vsc`, `intK`, `Pend` (`Oc_val`, `witt_mem_integers_Cp`, `Oc_K`, `Oc_rank1`), `geC`; `mem_intK`, `eO_pos`; `HidaSetting` (statement only) | `src/Formalism/SharpRestriction/GrowthBounds/FormalGroupSystem.lean:111,113,194,264–273,309,313,447–457,522`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean:41,618`; `src/Formalism/SharpRestriction/GrowthBounds/DataG.lean:48` |
| Mathlib cited `[Lean]` | `AbsoluteValue.toNormedField`, `UniformSpace.Completion.norm_coe`, `IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one`, `spectralNorm.normedField`, `spectralNorm_extends`, `IsAlgClosed.exists_pow_nat_eq` | Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`: `Mathlib/Analysis/Normed/Field/Basic.lean`, `Mathlib/Analysis/Normed/Group/Completion.lean`, `Mathlib/Analysis/Normed/Field/Ultra.lean`, `Mathlib/Analysis/Normed/Unbundled/SpectralNorm.lean`, `Mathlib/FieldTheory/IsAlgClosed/Basic.lean` |
| Named inputs retained `[Lean]` / `[Open]` | `ea_restSU` and suppliers; `kernel_a_one_generic`, `kernel_a_two_generic`, `kernel_b_generic`, `ea_brScale`, `ea_brNum`, `eb_brJet`, `ea_brClass` | as in Sections 8.4.5.1–8.4.12 |

### 8.4.14 Producing `ea_RestSU`: logarithmic-coordinate integrality (`restSIntA`) and the exponential-factor reduction (`ea_restSExpV_of`)

**Motivation [Expository].** Every one of the three place bounds of Theorem 8.6 carries the hypothesis `hS : ea_RestSU X Y`, and Lemma 8.5 (`ea_lowN`) is where it is consumed: `hS` is what turns the kernel factor $\mathrm{ThZA}(\exp(-\mathrm{PhAt}_{j,v})\,U)$, after rescaling by $\pi$, into a series with the class expansion $\sum_i p^{-i}\,\mathrm{hhA}(u)^i g_i$ on which the Gauss bounds act. In the production file this hypothesis is supplied by a single line (`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/FirstTheoremPlaceBound.lean:17–18`):

```text
theorem ea_restSU (hG : RestGc p) : ea_RestSU X Y :=
  ea_restSU_of X Y (ea_restSExpV_of X (restBeta p) (th_restGcV_of X hG))
```

and the only caller of the three place bounds, `rests` (`PrvAndKernelCommutationUpToUnitsOfRests.lean:97–102`), passes `hG := restGc p`. Lemma 8.4 read the outer link `ea_restSU_of` and listed its two inner inputs, `ea_restSExpV_of` and `restSIntA`, among the declarations "whose statements we read but whose proofs we did not read". This subsection reads both proofs in full, together with their supply (`genInt`, `inParam_map`, `exists_mu`, `lamF_mem`, `log_at`, `atPi_map_ThZA`, `ea_reduce`), and keeps three deeper inputs named: the theorem `restBeta` (the "beta" exponential is $W$-integral after the logarithmic change of variables), the theorem `restGc` with its place-wise transport `th_restGcV_of` (the Gauss-type exponential $\exp(-G)$ in logarithmic $\pi$-coordinates equals $\exp(-(\pi^{p+1}/p)\,\mathrm{hhA}(u))$ times an integral factor), and the geometric construction behind `admitted`.

The mathematics that the two proofs share is a single change of variables. The formal group of this chapter has logarithm $\ell(T)=\sum_{j\ge0}p^{-j}T^{p^{2j}}$, a series with denominators that grow like $p^{(n-1)/(p^2-1)}$ in degree $n$; this is the height-two slope $\frac{1}{p^2-1}$ of Section 8.1 seen on the coefficients of the inverse series $e=\ell^{-1}$. The archive's residual factor $U$ is integral *in logarithmic coordinates*: the hypothesis of `ea_RestSU` is `IntR Y.Oc (inParamK p Y.Kc U)`, i.e. $U(\ell(X_1),\ell(X_2),\dots)$ has coefficients in $O_c$, not $U$ itself. The quantity that the Gauss bounds need is $U(\pi L_1,\pi L_2,\dots)$ for the linear forms $L_i=\mathrm{coordZA}_i$ and the root $\pi^{p^2-1}=p$. The bridge is the identity
$$\ell\bigl(\pi\,\mu(L)\bigr)=\pi L,\qquad \mu:=\lambda^{-1},\quad \lambda(T):=\pi^{-1}\ell(\pi T),$$
where $\lambda$ has coefficients in $R_p=W[\pi]$ and leading term $T$, so that $\mu$ exists and is $R_p$-integral. Hence $U(\pi L)=\bigl(U\circ\ell\bigr)(\pi\mu(L))$ is a substitution of integral zero-constant-term series into an integral series, and is integral. The same identity, applied to the exponential $\exp(-\Phi)$ of the phase, moves it into logarithmic coordinates where `RestBeta` and `RestGc` describe it. "Exponential growth" (the denominators of $e$), "normalization" (the root $\pi$ with $\pi^{p^2-1}=p$, whose powers cancel exactly those denominators), and "integrality" (closure of $R'$-integral series under substitution) are therefore not three separate mechanisms but one: the rescaling by $\pi$ is the logarithm's own normalization.

**Exact declaration check [Lean, read].** We quote the five statements that carry the argument; the notation is that of Sections 8.4.4–8.4.5.

- `ea_RestSU X Y` (`EntryAOneParity.lean:106–113`). Under `DworkLemma p` and `BeProp p Y.be`: for every place $v$, step $j$, series $U\in K_c[[X_{EA_j\sqcup EA_j}]]$ with `IntR Y.Oc (inParamK p Y.Kc U)`, every field $K'$ with compatible algebra maps from `K0 p` and $K_c$, every subring $R'\subseteq K'$ and $\pi\in K'$ with $\pi^{p^2-1}=p$, `Rp p K' vp ≤ R'` and $O_c\to R'$, there is $u:\mathrm{Fin}(n'_v)\to R'$ with `ea_InClassA X R' j (X.hhA K' j v u) (atPi vp (map (ThZA Y.Kc j (map (expS p (-Y.PhAt j v)) * U))))`.
- `RestSIntA X` (`KernelExpansionOfRestrictions.lean:41–46`). For all $j$, fields $K_1$, subrings $R_1\subseteq K_1$, series $U$ with `IntR R1 (inParamK p K1 U)`, fields $K'$ over $K_1$ and `K0 p`, subrings $R'$, roots $\pi$, with `Rp p K' vp ≤ R'` and $R_1\to R'$: `IntR R' (atPi vp (map (algebraMap K1 K') (X.ThZA K1 j U)))`.
- `ea_RestSExpV X` (`EaRestSExpV.lean:15–26`). Under `DworkLemma p`, for every `be` with `BeProp p be`, every $j$, $v$, every tower $K_0\to K_1\to K'$ and root $\pi\in K'$: there are $u$ with entries in `Rp p K' vp` and an `Rp`-integral $V$ with
  $$\mathrm{atPi}\bigl(\pi,\ \mathrm{ThZA}(\exp(-\textstyle\sum_e \mathrm{be}(X_{\mathrm{inl}(v,e)},X_{\mathrm{inr}(v,e)})))\bigr)=\mathrm{expK}\bigl(-(\pi^{p+1}/p)\,\mathrm{hhA}(u)\bigr)\,V .$$
  There is no $U$, no $R'$ and no $O_c$ in this statement: it concerns the exponential factor alone, over the fixed ring `Rp`.
- `RestBeta p` (`DworkExponentialRestrictions.lean:15–17`). If $5\le p$ and `DworkLemma p`, then for every `be` with `BeProp p be` there is $c\in W$ with $\sigma^2(c)=c$ and `E0 p (inParam p be - Gser p (wK p c) (wK p (sigW p c)))`.
- `ea_RestGcV X` (`EaRestSExpVOf.lean:249–258`). For every $c\in W$ with $\sigma^2(c)=c$, every $j$, $v$, field $K'$ over `K0 p`, root $\pi$, and every $\mu$ with $\mu(0)=0$ and `subst μ (lamF p vp) = X`: there are $u$ with entries in `Rp` and `Rp`-integral $V$ with
  $$\bigl(\exp(-\mathrm{ea\_GtV}_{j,v}(c,\sigma c))\bigr)\bigl(\pi\mu(\mathrm{coordZA})\bigr)=\mathrm{expK}\bigl(-(\pi^{p+1}/p)\,\mathrm{hhA}(u)\bigr)\,V,$$
  where `ea_GtV X j v c c' = ∑ e, ren ![inl ⟨v,e⟩, inr ⟨v,e⟩] (Gser p c c')` (`:245–247`) and the substitution is `tOf vp μ (X.coordZA K' j)`.

Three facts follow from the declarations alone. (a) `ea_RestSExpV` is quantified over *all* roots $\pi$ and *all* towers, so the choice of normed field made later in Lemma 8.5 is free; and `ea_RestGcV` is quantified over *all* right inverses $\mu$ of $\lambda$, so the specific $\mu$ produced by `exists_mu` (with coefficients in `Rp`) may be fed to it. (b) The number $5\le p$ enters the production of `ea_RestSU` exactly once, as the first argument of `RestBeta`, and is discharged by `(X.std v).five_le` (`EaRestSExpVOf.lean:262`; `FormalGroupSystem.lean:92`). (c) The phase `Y.PhAt j v` is *definitionally* the sum $\sum_e\mathrm{be}(X_{\mathrm{inl}(v,e)},X_{\mathrm{inr}(v,e)})$ (`FormalGroupSystem.lean:506–508`), so the general `Simeq` hypothesis of the reduction lemma is satisfied by reflexivity (`ea_Simeq_refl`, `EaRestSExpVOf.lean:227`): the production path never uses a phase that is merely *equivalent* to the standard one.

**Worked examples [Expository].** We compute the two mechanisms in the smallest cases: the integrality transfer of `restSIntA` in one variable for $p=5$, and the boundary of the exponential bound `piFact` that fixes the exponent $p+1$ in $\pi^{p+1}/p$.

1. **One-variable `restSIntA` for $p=5$ (minimal nondegenerate case).** Here $\ell(T)=\mathrm{lgF}=T+\tfrac15T^{25}+\tfrac1{25}T^{625}+\cdots$ (`OddLogRelation.lean:13–14`; `logF`, `FormalGroupSystem.lean:126–127`). Let $\pi$ satisfy $\pi^{24}=5$, so $v_p(\pi)=\tfrac1{24}$, and let $R_p=W[\pi]$.

   - *The rescaled logarithm.* $\lambda(T)=\pi^{-1}\ell(\pi T)=\sum_n\pi^{n-1}\ell_nT^n=T+\tfrac{\pi^{24}}{5}T^{25}+\tfrac{\pi^{624}}{25}T^{625}+\cdots=T+T^{25}+5^{24}T^{625}+\cdots$, since $\pi^{624}=(\pi^{24})^{26}=5^{26}$. In general the coefficient at $n=p^{2j}$ is $\pi^{(p^2-1)(1+p^2+\cdots+p^{2j-2})}p^{-j}=p^{(1+p^2+\cdots+p^{2j-2})-j}$, a nonnegative power of $p$ (`lamF_mem`). The leading coefficient is $1$ and the constant term is $0$.
   - *Its inverse.* Write $\mu=T+aT^{25}+bT^{49}+cT^{73}+\cdots$ and solve $\lambda(\mu(T))=\mu+\mu^{25}+\cdots=T$ degree by degree: $\mu^{25}=T^{25}+25aT^{49}+\bigl(25b+\binom{25}{2}a^2\bigr)T^{73}+\cdots$, so $a=-1$, $b=25$, $c=-(25\cdot25+300)=-925$:
     $$\mu(T)=T-T^{25}+25T^{49}-925T^{73}+\cdots\in\mathbb Z[[T]]\subseteq R_p[[T]].$$
   - *The formal-group exponential and its denominators.* Solving $\ell(e(Y))=Y$ with $e=Y+c_{25}Y^{25}+c_{49}Y^{49}+c_{73}Y^{73}+\cdots$: $e^{25}=Y^{25}+25c_{25}Y^{49}+\bigl(25c_{49}+300c_{25}^2\bigr)Y^{73}+\cdots$, and $e+\tfrac15e^{25}=Y$ gives $c_{25}=-\tfrac15$, $c_{49}=1$, $c_{73}=-\tfrac{25+12}{5}=-\tfrac{37}{5}$. So $e$ is **not** integral, and its denominators recur: $v_5(c_{25})=-1$, $v_5(c_{73})=-1$, while $v_5(c_{49})=0$.
   - *The identity $e(\pi Y)=\pi\mu(Y)$.* Coefficientwise: $c_{25}\pi^{25}=-\pi^{25}/5=-\pi$; $c_{49}\pi^{49}=\pi^{49}=25\pi$; $c_{73}\pi^{73}=-37\pi^{73}/5=-37\pi^{49}=-925\pi$. These are exactly $\pi\cdot(-1)$, $\pi\cdot25$, $\pi\cdot(-925)$, the coefficients of $\pi\mu$. The denominators of $e$ are absorbed by $\pi^n$ because $v_p(c_n)\ge-\tfrac{n-1}{p^2-1}$, which is precisely what $e(\pi Y)=\pi\mu(Y)$ with $\mu$ integral asserts.
   - *The transfer.* Take the one-variable residual factor $U(Y)=1+e(Y)$ over $K_1=K_0(\pi)$ with $R_1=R_p$. Then $\mathrm{inParamK}(U)=1+e(\ell(Y))=1+Y$, so the hypothesis `IntR R1 (inParamK U)` holds, while $U$ itself is *not* integral ($c_{25}=-\tfrac15$). With the linear form $L=Y$ (a `coordZA` with a single Witt coefficient $1$), the conclusion of `restSIntA` is the integrality of $U(\pi Y)=1+e(\pi Y)=1+\pi Y-\pi Y^{25}+25\pi Y^{49}-925\pi Y^{73}+\cdots$, which holds with all coefficients in $\pi R_p$. Without the rescaling the statement would be false, and without the logarithmic form of the hypothesis there would be nothing to transfer: the three ingredients (growth of $e$, the root $\pi$, closure of integral series under substitution) are each used.

2. **The exponent $p+1$ is the boundary of `piFact` (boundary-degenerate case).** The exponential factor produced by `ea_RestSExpV` is $\mathrm{expK}(-(\pi^{p+1}/p)\,h)$, and Lemma 8.4 applied `inClass_of_exp` with $c=\pi^{p+1}$, which needs $c^k/k!\in R_p$ for all $k$ (`piFact`, `NatCastInvMemRp.lean:52–70`, read in Section 8.4.4). Write $v=v_p$ with $v(\pi)=\tfrac1{p^2-1}$ and let $s_p(k)$ be the digit sum. Legendre's formula $(p-1)v(k!)=k-s_p(k)$ gives
   $$v\Bigl(\frac{(\pi^e)^k}{k!}\Bigr)=\frac{ek}{p^2-1}-\frac{k-s_p(k)}{p-1}.$$
   For $e=p+1$ this is $\tfrac{s_p(k)}{p-1}\ge\tfrac1{p-1}>0$ for $k\ge1$, with equality exactly at $k=p^m$: e.g. $k=p$ gives $c^p/p!=\pi^{p(p+1)}/(p\,(p-1)!)=\pi^{p+1}/(p-1)!$, an element of $R_p$ of valuation $\tfrac1{p-1}$ and not a unit. This is the archive's computation: `piFact` writes $k=(p-1)v(k!)+r$, uses $(\pi^{p+1})^{(p-1)v}=p^v$ (from $\pi^{(p+1)(p-1)}=p$, `:61–67`) and cancels $p^v$ against $k!=p^vm$, leaving $\pi^{(p+1)r}/m$ with $m$ a unit of $W$ (`natCast_inv_mem_Rp`, `:40–43`). For any smaller exponent $e\le p$ the bound fails: at $k=p^m$ the valuation is $\tfrac{ep^m}{p^2-1}-\tfrac{p^m-1}{p-1}$, which is $\ge0$ for all $m$ iff $e\ge p+1$; concretely for $p=5$, $e=5$, $k=25$: $\tfrac{125}{24}-6=-\tfrac{19}{24}<0$. So $v(\pi^{p+1})=\tfrac1{p-1}$ is the valuation of Dwork's constant $\pi_D$, $\pi_D^{p-1}=-p$ `[Dwork1960]`; by `piFact` the series $\exp(\pi^{p+1}x)$ has $R_p$-integral coefficients, while the explicit $1/p$ in $\pi^{p+1}/p$ is the loss that `inClass_of_exp` isolates as $p^{-i}$.

**Definitions [Lean, read].** All series are formal; `MvPowerSeries.subst` requires zero (nilpotent) constant terms (`MvPowerSeries.HasSubst`), and every substitution below is justified by a `constantCoeff = 0` lemma.

1. *Logarithm and logarithmic coordinates.* `logF p : PowerSeries (K0 p)` has coefficient $p^{-j}$ at $n=p^{2j}$ and $0$ otherwise (`FormalGroupSystem.lean:126–127`); its image in any $K'$ is `lgF K' p` (`map_logF`, `IntRPsubst.lean:155–160`; `OddLogRelation.lean:13`). `inParam p f := subst (fun i => subst (X i) (logF p)) f` and `inParamK p K1 f` with `lgF K1 p` (`FormalGroupSystem.lean:129–134`): substitute $\ell(X_i)$ for each variable. It is a ring homomorphism in $f$ (`th_inParam_sub`, `th_inParam_neg`, `th_inParam_sum`, `SubstitutionOfVariables.lean:139–155`), preserves zero constant terms (`th_inParam_const`, `:134`), commutes with renaming (`th_inParam_ren`, `:172`) and with field maps (`inParam_map`, `InParamMap.lean:99–120`; `th_inParamK_map`, `SubstitutionOfVariables.lean:51`).
2. *The ring `Rp` and the rescaling.* `Rp p K' vp` is the subring of $K'$ generated by the image of $W$ and $\pi$ (`FormalGroupSystem.lean:194–195`); `IntR R f` means every coefficient of $f$ lies in $R$ (`:123–124`). `atPi vp f` multiplies the coefficient of degree $n$ by $\pi^{|n|}$ (`:253–254`), and equals `MvPowerSeries.rescale (fun _ => vp) f` (`atPi_eq_rescale`, `AtPiEqRescale.lean:12–19`), i.e. the substitution $X_i\mapsto\pi X_i$.
3. *The rescaled logarithm and the substitution `tOf`.* `lamF p vp := mk fun n => vp ^ (n - 1) * coeff n (lgF K' p)` (`CyclicPowerClassOfExpEquiv.lean:35–36`), i.e. $\lambda(T)=\pi^{-1}\ell(\pi T)$ for $n\ge1$. For $\mu\in K'[[T]]$ and $L:\sigma\to K'[[X_\tau]]$, `tOf vp μ L i := subst (L i) (C vp * μ)` (`SubstitutionOfVariables.lean:17–19`), i.e. $i\mapsto\pi\mu(L_i)$.
4. *Integral exponentials.* `expK f` is the degree-truncated exponential $\sum_{k\le|n|}f^k/k!$ coefficientwise (`InClassOfExp.lean:52`), equal to `expS` over `K0 p` by definition (`FormalGroupSystem.lean:136–137`). `E0 p f` says $f(0)=0$ and $\exp(f)=1+h$ with $h$ a $W$-integral series with $h(0)=0$ (`IntegralExpRename.lean:61–63`). `Simeq p f g` says $(f-g)(0)=0$ and `E0`-type integrality of $\exp(\mathrm{inParam}(f-g))$ (`FormalGroupSystem.lean:139–142`). `ren φ f` renames variables along $\varphi$ (`IntegralExpRename.lean:88–89`); `sub2 p be x y = subst ![x, y] be` (`FormalGroupSystem.lean:144–145`).
5. *The series `Gser` and `hhA`.* `Gser p c c' = C c * Aser - C c' * Aser'` with `Aser`, `Aser'` the two-variable series supported on exponents $((p^2)^i,\,p(p^2)^j)$, $i\le j$, with coefficients $p^{-(i+j+1)}$ (`OddLogRelation.lean:20–29`); its constant term is $0$ (`th_Gser_const`, `DworkExponentialRestrictions.lean:44–51`). `X.hhA K' j v u = ∑ s, C (u s) * ∑ a b, (sSA s a b)^p * sSA (s+1) a b` with `sSA` the alternating series $\sum_l(-1)^lX_{(v,s-2l,a,b)}^{p^{2l}}$ (`FormalGroupSystem.lean:424–432`); its constant term is $0$ (`hhA_const`, `AllPlacesOfRestrictions.lean:23–26`). We read these as statements; their internal structure is used only through the two constant-term lemmas.

**Lemma 8.14a (the rescaled logarithm is `Rp`-integral and invertible: `lamF_mem`, `exists_mu`, `log_at`) [Lean, read].** *Let $K'$ be a field over `K0 p` and $\pi\in K'$ with $\pi^{p^2-1}=p$.*

1. *Every coefficient of `lamF p vp` lies in `Rp p K' vp`* (`IntRPsubst.lean:97–122`).
2. *There is $\mu\in K'[[T]]$ with $\mu(0)=0$, all coefficients in `Rp`, and `subst μ (lamF p vp) = X`* (`:124–153`).
3. *For such $\mu$ and any $L$ with $L(0)=0$: `subst (subst L (C vp * μ)) (lgF K' p) = C vp * L`, i.e. $\ell(\pi\mu(L))=\pi L$* (`InParamMap.lean:29–56`).

*Proof.*

1. The coefficient at $n$ is $\pi^{n-1}\sum_{j\le n}[n=p^{2j}]p^{-j}$. Fix $j$ with $n=(p^2)^j$. From $(p^2-1)j+1\le(p^2)^j$ (`mul_add_one_le_succ_pow`, `:90–95`, an induction on $j$), write $n-1=(p^2-1)j+m$. Then $\pi^{n-1}p^{-j}=\pi^{(p^2-1)j}\pi^mp^{-j}=p^j\pi^mp^{-j}=\pi^m\in R_p$ (`:109–120`; the case $\pi^{(p^2-1)j}=0$ is handled separately and gives $0$).
2. Let $l_0\in R_p[[T]]$ be `lamF` with coefficients coerced into `Rp` by (1) (`:127–131`). Its constant term is $0$ (`constantCoeff_lamF`, `LogarithmEquivalence.lean:201`) and its linear coefficient is $1$ (`coeff_one_lamF`, `:205`, using $2\le p$), a unit. Mathlib's `PowerSeries.substInvOfIsUnit l0 hu` is a right inverse: `subst (l0.substInvOfIsUnit hu) l0 = X` (`PowerSeries.subst_substInvOfIsUnit_right`), with zero constant term (`constantCoeff_substInvOfIsUnit`). Map everything along the inclusion $R_p\hookrightarrow K'$ (`ps_map_subst`, `LogarithmEquivalence.lean:172`) and set $\mu$ to be the image (`:146–153`). Integrality of $\mu$ is by construction: it was built over the ring $R_p$.
3. Coefficientwise, `rescale vp (lgF) = vp • lamF` (`hres`, `:40–48`): the $n$-th coefficient of $\ell(\pi T)$ is $\pi^n\ell_n=\pi\cdot\pi^{n-1}\ell_n$. Hence $\ell(\pi\mu)=\pi\lambda(\mu)=\pi T$ (`hsub`, `:49–54`, using `PowerSeries.subst_comp_subst_apply` and `rescale_eq_subst`), and substituting $L$ for $T$ (`:55–56`) gives $\ell(\pi\mu(L))=\pi L$. $\square$

**Lemma 8.14b (integrality transfers through logarithmic coordinates: `genInt`, `inParam_map`) [Lean, read].** *Let $R'\subseteq K'$ be a subring with `Rp p K' vp ≤ R'`.*

1. *(`genInt`, `InParamMap.lean:58–97`) If `IntR R' (inParamK p K' U)` and $L_i$ are $R'$-integral with $L_i(0)=0$, then `IntR R' (subst (fun i => C vp * L i) U)`, i.e. $U(\pi L)$ is $R'$-integral.*
2. *(`inParam_map`, `:99–120`) If `IntR R1 (inParamK p K1 U)` and $R_1\to R'$ under $K_1\to K'$, then `IntR R' (inParamK p K' (map (algebraMap K1 K') U))`.*

*Proof.*

1. Take $\mu$ from Lemma 8.14a(2) and set $M_i:=\pi\mu(L_i)$ (`:64`). Each $M_i$ has zero constant term (`cc_subst_lemma`, `:21–27,66`) and is $R'$-integral: the series $\pi\mu$ has coefficients $\pi\mu_n\in R_p\subseteq R'$ (`:67–74`), and substituting an integral zero-constant-term series into an integral series is integral (`IntR_subst`, `IntRPsubst.lean:53–71`: each coefficient of the substitution is a finite sum of products of coefficients, `MvPowerSeries.coeff_subst`). The key identity (`:80–95`) is
   $$U(\pi L)=\bigl(\mathrm{inParamK}\,U\bigr)(M),$$
   because $\mathrm{inParamK}\,U=U(\ell(X_i))$ and $\ell(M_i)=\pi L_i$ by Lemma 8.14a(3); formally, `subst_comp_subst_apply` composes the two substitutions and `log_at` identifies the inner one. Then `IntR_subst` applied to the integral series $\mathrm{inParamK}\,U$ and the integral $M$ gives the claim (`:96–97`).
2. `inParamK` commutes with `map (algebraMap K1 K')` (`:107–116`): `map_subst` moves the field map inside the substitution, and the coefficients $p^{-j}$ of `lgF` are fixed by any field map (`PowerSeries.coeff_map`, `IsScalarTower.algebraMap_apply`). So each coefficient of `inParamK p K' (map U)` is the image of a coefficient of `inParamK p K1 U`, which lies in $R_1$ and maps into $R'$ (`:117–120`). $\square$

**Theorem 8.14c (`restSIntA`) [Lean, read].** *`RestSIntA X` holds for every `X : Sys p`.*
`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/AtPiEqRescale.lean:64–71`.

*Proof.* Fix $j$, $K_1$, $R_1$, $U$ with `IntR R1 (inParamK p K1 U)`, and $K'$, $R'$, $\pi$ with `Rp ≤ R'`, $R_1\to R'$ (`:65`).

1. *Rescaling a substitution of linear forms* (`atPi_map_ThZA`, `:49–62`). `ThZA K1 j U = subst (coordZA K1 j) U` (`FormalGroupSystem.lean:392–394`). The field map passes inside the substitution (`MvPowerSeries.map_subst`) and `map_coordZA` (`:42–47`) identifies `map (coordZA K1 j x)` with `coordZA K' j x`, since the coefficients are images of Witt vectors and the tower is compatible. Then `atPi vp = rescale (fun _ => vp) = subst (vp • X)` (`atPi_eq_rescale`; `MvPowerSeries.rescale_eq_subst`), and composing substitutions (`subst_comp_subst_apply` with `HasSubst.smul_X`) gives `subst (fun x => atPi vp (coordZA K' j x)) (map U)`. Finally `atPi_coordZA` (`:38–40`, from `atPi_sum_C_mul_X_eq_C_mul`, `:23–36`): since each `coordZA K' j x` is a sum of monomials of total degree $1$, `atPi vp` multiplies it by $\pi$, i.e. `atPi vp (coordZA x) = C vp * coordZA x`. So
   $$\mathrm{atPi}\bigl(\pi,\ \mathrm{map}(\mathrm{ThZA}\,U)\bigr)=\bigl(\mathrm{map}\,U\bigr)\bigl(\pi\,\mathrm{coordZA}_{K'}\bigr).$$
2. Apply Lemma 8.14b(1) to $U':=\mathrm{map}\,U$ and $L:=\mathrm{coordZA}_{K'}$ (`:67–68`). Its hypothesis `IntR R' (inParamK p K' U')` is Lemma 8.14b(2). The linear forms have zero constant term (`coordZA_const`, `AllPlacesOfRestrictions.lean:28–31`) and are $R'$-integral (`:69–71`): each is a finite sum of `C (Witt image) * X`, and the Witt images lie in `Rp ≤ R'` (`W_mem_Rp`, `NatCastInvMemRp.lean:22–23`; `IntR_sum`, `IntR_mul`, `IntR_C`, `IntR_X`). $\square$

**Lemma 8.14d (integral exponentials: inversion, reflexivity) [Lean, read].**

1. *(`exists_expK_neg_eq_map_of_expK_eq_one_add`, `EaRestSExpVOf.lean:86–100`) If $z(0)=0$ and $\exp(z)=1+h$ with $h$ $W$-integral, $h(0)=0$, then $\exp(-z)$ is the image of a $W$-integral series.*
2. *(`ea_Simeq_refl`, `:227–239`) `Simeq p f f` for every $f$.*

*Proof.* (1) $1+h$ is a unit of $W[[X]]$ with inverse `invOfUnit (1 + h) 1` (`MvPowerSeries.mul_invOfUnit`, since the constant term is $1$). As $z(0)=0$, `expK_add` gives $\exp(-z)\exp(z)=\exp(0)=1$ (`th_expK_zero`), so $\exp(-z)=\exp(-z)\cdot(1+h)\cdot(1+h)^{-1}=(1+h)^{-1}$ (`:92–100`); `CharZero K0` is supplied by `charZero_K' p (K0 p)` (`NatCastInvMemRp.lean:74–84`). (2) $f-f=0$, `inParam p 0 = 0` (`th_inParam_sub`), and `expS p 0 = 1` because only the $k=0$ term of the truncated exponential survives (`:232–239`); take $h=0$. $\square$

**Lemma 8.14e (the exponential-factor reduction: `ea_reduce`) [Lean, read].** *Let $\sigma$ be finite, $A$ a finite index type with maps $a,b:A\to\sigma$, `be` with $\mathrm{be}(0)=0$, $c,c'\in K_0$ with $G:=\mathrm{Gser}(c,c')$, $G(0)=0$, and assume `E0 p (inParam p be - G)` (this is what `RestBeta` provides). Let $\Phi\in K_0[[X_\sigma]]$ with `Simeq p Φ (∑ x, sub2 p be (X (a x)) (X (b x)))`. Let $K'$, $\pi$, and $\mu$ be as in Lemma 8.14a(2), and let $L:\sigma\to K'[[X_\tau]]$ be `Rp`-integral with $L_i(0)=0$. Then there is an `Rp`-integral $V'$ with*
$$\bigl(\exp(-\Phi)\bigr)(\pi L)=\Bigl(\exp\bigl(-\textstyle\sum_{x\in A}\mathrm{ren}_{[a_x,b_x]}G\bigr)\Bigr)\bigl(\pi\mu(L)\bigr)\cdot V'.$$
`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaRestSExpVOf.lean:102–225`.

*Proof.* Write $S:=\sum_x\mathrm{be}(X_{a_x},X_{b_x})=\sum_x\mathrm{ren}_{[a_x,b_x]}\mathrm{be}$ (`hsubren`, `:137–139`), $G_s:=\sum_x\mathrm{ren}_{[a_x,b_x]}G$, $E:=\mathrm{inParam}\,\Phi-\mathrm{inParam}\,S$, and $Y:=\sum_x\mathrm{ren}_{[a_x,b_x]}(\mathrm{inParam}\,\mathrm{be}-G)$ (`:173–176`). All of $S$, $\Phi$, $G_s$, $E$, $Y$ have zero constant term (`:140–146,160–166`, from `th_inParam_const`, `th_ren_const`-type lemmas `hren0`).

1. *Decomposition in logarithmic coordinates* (`hdecomp`, `:156–159`). Since `inParam` is additive and commutes with renaming (`th_inParam_sum`, `th_inParam_ren`), $\mathrm{inParam}\,S=\sum_x\mathrm{ren}_{[a_x,b_x]}(\mathrm{inParam}\,\mathrm{be})=Y+G_s$ (`hInS`, `hY`, `:147–155`). Hence
   $$\mathrm{inParam}(-\Phi)=-G_s-(E+Y).$$
2. *Two integral exponentials* (`hWE`, `hWY`, `:177–210`). The `Simeq` hypothesis says $\exp(\mathrm{inParam}(\Phi-S))=\exp(E)=1+h$ with $h$ $W$-integral, so by Lemma 8.14d(1) $\exp(-E)$ is $W$-integral. For $Y$, the exponential of a finite sum of zero-constant-term series is the product of exponentials (`expK_add`, induction on the finset, `:182–190`); each factor $\exp(-\mathrm{ren}_{[a_x,b_x]}(\mathrm{inParam}\,\mathrm{be}-G))$ is the renaming of $\exp(-(\mathrm{inParam}\,\mathrm{be}-G))$ (`th_subst_expK`, `:209`), which is $W$-integral by `E0` and Lemma 8.14d(1); renaming and products preserve $W$-integrality (`:192–210`). Let $w_E,w_Y\in W[[X_\sigma]]$ be the two witnesses.
3. *The substitution.* The series $\pi\mu(L_i)$ (= `tOf vp μ L i`) have zero constant term (`hT0`, `:124–125`) and are `Rp`-integral (`hTint`, `:127–130`, by `IntR_psubst` since $\pi\mu_n\in R_p$). Define
   $$V':=\bigl(\mathrm{map}(w_E\,w_Y)\bigr)\bigl(\pi\mu(L)\bigr),$$
   `Rp`-integral by `IntR_subst` and `W_mem_Rp` (`:213–218`).
4. *The identity.* By the logarithmic change of variables (`subst_C_mul_map_eq_subst_tOf_map_inParam`, `:40–84`, the multivariable form of Lemma 8.14b(1)'s key step: $f(\pi L)=(\mathrm{inParam}f)(\pi\mu(L))$, using `subst_C_mul_lgF_eq_C_mul_X_of_inverse`, `:18–38`, which is Lemma 8.14a(3) for $L=X$),
   $$\bigl(\exp(-\Phi)\bigr)(\pi L)=\bigl(\mathrm{inParam}\,\exp(-\Phi)\bigr)(\pi\mu(L))=\bigl(\exp(\mathrm{inParam}(-\Phi))\bigr)(\pi\mu(L)),$$
   the last step because `inParam` is a substitution with zero-constant-term entries and commutes with `expK` (`hinExp`, `:167–170`; `th_subst_expK`). By step 1 and `expK_add` twice (`:222–224`), $\exp(\mathrm{inParam}(-\Phi))=\exp(-G_s)\exp(-E)\exp(-Y)=\exp(-G_s)\cdot\mathrm{map}(w_Ew_Y)$. Substituting $\pi\mu(L)$ is multiplicative (`MvPowerSeries.subst_mul`) and commutes with `map` and `expK` (`th_map_expK`, `:225`), which gives the displayed formula with $V'$ from step 3. $\square$

**Theorem 8.14f (`ea_restSExpV_of`) [Lean, read].** *If `RestBeta p` and `ea_RestGcV X`, then `ea_RestSExpV X`.*
`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaRestSExpVOf.lean:260–272`.

*Proof.* Fix `hD`, `be`, `hbe`, $j$, $v$, the tower $K_0\to K_1\to K'$ and $\pi$ (`:261`).

1. `RestBeta` at $5\le p$ (`(X.std v).five_le`) gives $c\in W$ with $\sigma^2c=c$ and `E0 p (inParam p be - Gser p (wK c) (wK (σ c)))` (`:262`).
2. `exists_mu` gives $\mu$ with $\mu(0)=0$, `Rp`-coefficients, and $\lambda(\mu)=T$ (`:263`).
3. `ea_RestGcV` at $c$, $j$, $v$, $K'$, $\pi$, $\mu$ gives $u$ with entries in `Rp` and an `Rp`-integral $V$ with $\bigl(\exp(-\mathrm{ea\_GtV}_{j,v}(c,\sigma c))\bigr)(\pi\mu(\mathrm{coordZA}))=\mathrm{expK}(-(\pi^{p+1}/p)\,\mathrm{hhA}(u))\,V$ (`:264`).
4. Lemma 8.14e with $A$ the index set `Eidx (n' v) (NN m t j) (NN m t (j+1))`, $a_e=\mathrm{inl}\langle v,e\rangle$, $b_e=\mathrm{inr}\langle v,e\rangle$, $\Phi=S$ itself (reflexivity, Lemma 8.14d(2)), the constant family of `E0` witnesses from step 1, and $L=\mathrm{coordZA}_{K'}$ (zero constant terms by `coordZA_const`; `Rp`-integral by `th_coordZA_int`, `DworkExponentialRestrictions.lean:78–89`) gives $V'$ (`:265–268`).
5. Return $u$, $V\cdot V'$ (`IntR_mul`). The goal is `atPi vp (map (ThZA K1 j (map (expS (-S))))) = expK(...) * (V * V')`. By `atPi_map_ThZA` and `map_map_tower` (`KernelExpansionOfRestrictions.lean:75–80`) the left side is $(\exp(-S))(\pi\,\mathrm{coordZA}_{K'})$; Lemma 8.14e rewrites it as $(\exp(-G_s))(\pi\mu(\mathrm{coordZA}))\cdot V'$; unfolding `ea_GtV` shows $G_s$ is exactly `ea_GtV X j v (wK c) (wK (σ c))`, so step 3 rewrites the first factor and `mul_assoc` finishes (`:269–272`). $\square$

**Corollary 8.14g (assembly of `ea_RestSU` at the three place bounds) [Lean, read].** *Assume `RestGc p`. Then `ea_RestSU X Y` for every `Y : Pend X`, and the hypothesis `hS` at each of the three call sites `FirstTheoremPlaceBound.lean:22,26,30` is the same term `ea_restSU X Y hG`. In the archive, `hG` is the theorem `restGc p` (`CommonEigenvectorThird.lean:21`), passed at `rests` (`PrvAndKernelCommutationUpToUnitsOfRests.lean:100–102`).*

*Proof.* `th_restGcV_of X hG : ea_RestGcV X` (`ThRestGcVOf.lean:27–57`): it instantiates `RestGc` at the place data of $v$, namely $n'=X.G.P.n'\,v$, $r_0=\mathrm{NN}(m,t,j)$, $r_1=\mathrm{NN}(m,t,j+1)$, the basis `X.om v`, with `five_le`, `two_le`, `even` from `X.std v` (`:29–31`), and transports the resulting identity from the variables `Zidx` of one place to `X.ZA j` by the injective renaming $z\mapsto\langle v,z\rangle$ (`:32–57`; `th_GtV_eq`, `:16–25`, identifies `ea_GtV` with the renamed `Gt`). We read the statement and the instantiation (`:27–33`); the renaming lemmas `th_ren_*`, `th_hhA_eq`, `th_coordZA_eq` (`ExpansionAllPlacesOfPlace.lean`) are cited `[Lean]`. Then `restBeta p : RestBeta p` (`BiadditiveSecondVariable.lean:137`, `[Lean]`), Theorem 8.14f and Lemma 8.4 give `ea_RestSU X Y`. The three call sites pass the identical term, so the $u$ chosen inside `ea_lowN` for the three levels `g0v`, `gv - alEven`, `gv` comes from one and the same supply, though `ea_lowN` makes its own existential choices of $R'$, $\pi$, $u$ at each use. $\square$

**Remarks [Expository].**

1. *Where the three mechanisms act in the consumer.* In Lemma 8.5 the ring $R'$ is the unit ball of the normed extension of Section 8.4.13, which contains `Rp` because $\lVert\pi\rVert=p^{-1/(p^2-1)}\le1$ and the Witt images lie in $O_c$ (`ea_Rp_le_ball`). Theorem 8.14c puts $W=\mathrm{atPi}(\pi,\mathrm{ThZA}\,U)$ in the ball (integrality); Theorem 8.14f writes the exponential factor as $\mathrm{expK}(-(\pi^{p+1}/p)h)V$ with $V$ in the ball (normalization by $\pi$); and `inClass_of_exp` with `piFact` converts $\mathrm{expK}(-(\pi^{p+1}/p)h)\,VW$ into $\sum_ip^{-i}h^ig_i$ with $g_i=((-\pi^{p+1})^i/i!)\,VW$ in the ball (exponential growth, bounded by Legendre). The Gauss bounds then estimate each $h^ig_i$ and pay $p^{-i}$ for the $i$-th term; the level $g$ is what survives.
2. *The logarithm is the normalization.* The only place where $\pi^{p^2-1}=p$ is used in this subsection is Lemma 8.14a(1): it makes $\lambda=\pi^{-1}\ell(\pi T)$ integral. Everything else is bookkeeping of substitutions. Equivalently, the rescaling $X\mapsto\pi X$ is the change of variables that makes the formal-group logarithm integral with unit linear term, and `exists_mu` is the resulting formal inverse function theorem over $R_p$. This is the formal-group counterpart of Section 8.1's Newton-polygon computation, and the archive never needs the formal group law itself: `logF` is defined directly as a series, and the functional equation $\ell(T)=T+\tfrac1p\ell(T^{p^2})$, of the type studied in `[Hazewinkel1978]`, is visible in its coefficients but is not invoked.
3. *Why the hypothesis is on `inParamK U`.* `ExtensionLocalCondition` (`FormalGroupSystem.lean:162–170`) and `admitted` phrase the integrality of the residual factor after the logarithmic change of variables. Example 1 shows this is the natural normalization: the factor $1+e(Y)$ is integral in logarithmic coordinates but not in geometric ones, and only the former integrality survives the rescaling. Had `admitted` asked for `IntR Y.Oc U`, Theorem 8.14c would be immediate (integral series, integral linear forms) but the geometric input would be stronger than what the theta-kernel construction provides.
4. *Generality not used in production.* `ea_reduce` allows a phase $\Phi$ merely `Simeq`-equivalent to the standard sum $S$; `ea_restSExpV_of` applies it with $\Phi=S$ (so $E=0$, $w_E=1$). The multi-place variants `RestSExpA`/`restSExpA_of` (`DworkExponentialRestrictions.lean:118–135`, with a product over all places) and the non-`A` variants `RestSExp`/`RestSInt`/`restSInt` (`KernelExpansionOfRestrictions.lean:12–27`; `InParamMap.lean:124–143`) are proved by the same lemmas and feed `Conclusion1` and `ExpansionsMultiply`, which Section 8.4.5's dependency diagram showed are packed but not read at the three read sites. The one-place-at-a-time form `ea_RestSExpV` is the one on the main path.
5. *What remains named.* The Frobenius-fixed element $c$ and the $W$-integrality of $\exp(-(\mathrm{inParam}\,\mathrm{be}-G))$ are `restBeta`, a 137-line-deep statement about the second variable of the biadditive series `be`; the identity $\exp(-G)(\pi\mu(\mathrm{coordZ}))=\exp(-(\pi^{p+1}/p)\mathrm{hhS}(u))V$ is `restGc`, which is where the specific series `Gser`, the dual bases `OmBasis` and the Frobenius-twisted monomials `sSer`/`sSA` interact. Neither is read here. In particular we have **not** verified that $\pi^{p+1}/p$ is the correct constant; we have verified that, given `restGc`, the constant is transported unchanged to `ea_RestSU` and that it is the unique exponent for which `piFact` holds (Example 2). The biadditive supply `restBeta` and its conditional `BetaIsG_of` assembly are read in [§8.4.16](#8416-the-biadditive-supply-restbeta-from-beprop-to-the-frobenius-fixed-class-of-gser) and [§8.4.17](#8417-assembling-betaisg-partial-coboundary-remainders-the-two-variable-support-test-and-the-frobenius-fixed-scalar).

**Reading boundary and sources.** This subsection adds R3 `[Lean, read]` for the complete files `EaRestSExpV.lean:1–49`, `EaRestSExpVOf.lean:1–274`, `AtPiEqRescale.lean:1–73`, `InParamMap.lean:1–145`, `IntRPsubst.lean:1–164`, `SubstitutionOfVariables.lean:1–259` (with `th_reduce`, `:199–256`, read as the single-place prototype of `ea_reduce`), `NatCastInvMemRp.lean:1–86`, and `IntegralExpRename.lean:1–127`; for `RestBeta`, `RestGc`, `th_Gser_const`, `th_be_const`, `th_coordZA_int` (`DworkExponentialRestrictions.lean:13–89`); for `RestSInt`, `RestSExpA`, `RestSIntA`, `map_map_tower`, `atPi_mul` (`KernelExpansionOfRestrictions.lean:22–92`); for `hhA_const`, `coordZA_const`, `ThZA_mul` (`AllPlacesOfRestrictions.lean:14–35`); for the statement and instantiation of `th_restGcV_of` (`ThRestGcVOf.lean:16–33`); and for `lamF`, `lgF`, `Gser`, `logF`, `inParam`, `inParamK`, `expS`, `Simeq`, `sub2`, `BeProp`, `Rp`, `atPi`, `coordZA`, `ThZA`, `sSA`, `hhA`, `PhAt` as definitions (`FormalGroupSystem.lean:123–147,194,253,384–394,424–432,506–508`; `OddLogRelation.lean:13–29`; `CyclicPowerClassOfExpEquiv.lean:35–36`). The Mathlib declarations `PowerSeries.substInvOfIsUnit`, `PowerSeries.subst_substInvOfIsUnit_right`, `PowerSeries.constantCoeff_substInvOfIsUnit`, `MvPowerSeries.rescale`, `MvPowerSeries.rescale_eq_subst`, `MvPowerSeries.subst_comp_subst_apply`, `MvPowerSeries.map_subst`, `MvPowerSeries.subst_mul`, `MvPowerSeries.hasSubst_of_constantCoeff_zero`, `MvPowerSeries.invOfUnit`, `MvPowerSeries.mul_invOfUnit`, `sub_one_mul_padicValNat_factorial`, and `WittVector.isUnit_of_coeff_zero_ne_zero` are cited `[Lean]` at the pinned commit, with statements checked against the current Mathlib documentation on 2026-11-25 (where the Legendre lemma now appears as `Nat.Prime.sub_one_mul_multiplicity_factorial`). Named inputs unchanged: `restBeta` (`BiadditiveSecondVariable.lean:137`), `restGc` (`CommonEigenvectorThird.lean:21`), the renaming lemmas of `ExpansionAllPlacesOfPlace.lean`, the Gauss bounds, `ea_brScale`, `ea_brNum`, `eb_brJet`, `ea_brClass`, `nm_restNorm_of_place` (Section 8.4.13), and the geometric construction behind `admitted`. The mathematics and formal proofs are those of Levent Alpöge with Claude, archive A2, SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`; the two worked examples and the three-mechanism reading are ours.

| Role | Declaration | Source |
|---|---|---|
| Assembly and call sites | `ea_restSU`; `first_theorem_place_bound`, `second_lemma_place_bound`, `hecke_place_bound`; `rests` | `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/FirstTheoremPlaceBound.lean:17–30`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/PrvAndKernelCommutationUpToUnitsOfRests.lean:97–102` |
| Consumer interface | `ea_RestSU`, `ea_InClassA`, `ea_restSU_of` (Lemma 8.4), `ea_three` (unused) | `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EntryAOneParity.lean:101,106`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaRestSExpV.lean:15,28,44` |
| Exponential factor (top) | `ea_GtV`, `ea_RestGcV`, `ea_restSExpV_of`, `ea_Simeq_refl`, `ea_reduce`, `subst_C_mul_lgF_eq_C_mul_X_of_inverse`, `subst_C_mul_map_eq_subst_tOf_map_inParam`, `exists_expK_neg_eq_map_of_expK_eq_one_add` | `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaRestSExpVOf.lean:245,249,260,227,102,18,40,86` |
| Integral factor (top) | `restSIntA`, `atPi_map_ThZA`, `map_coordZA`, `atPi_coordZA`, `atPi_eq_rescale` | `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/AtPiEqRescale.lean:64,49,42,38,12` |
| Logarithmic coordinates | `lgF_const`, `log_at`, `genInt`, `inParam_map`, `restSInt`; `tOf`, `th_inParamK_map`, `th_tOf_const`, `th_subst_log`, `th_inParam_const`, `th_inParam_sub`, `th_inParam_neg`, `th_inParam_sum`, `th_inParam_ren`, `Gt`, `th_reduce` | `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/InParamMap.lean:17,29,58,99,124`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/SubstitutionOfVariables.lean:17,51,69,76,134,139,145,151,172,196,199` |
| Rescaled logarithm and integrality | `IntR_add`, `IntR_zero`, `IntR_sum`, `IntR_X`, `IntR_subst`, `IntR_of_ps`, `IntR_psubst`, `lamF_mem`, `exists_mu`, `map_logF` | `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/IntRPsubst.lean:15,20,25,31,53,73,80,97,124,155` |
| Dwork constant and units | `pK'_ne`, `W_mem_Rp`, `vp_mem_Rp`, `natCast_unit`, `natCast_inv_mem_Rp`, `piFact`, `charZero_K'` | `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NatCastInvMemRp.lean:16,22,25,28,40,52,74` |
| Integral exponentials | `th_expK_zero`, `th_subst_expK`, `th_map_expK`, `E0`, `integralExp_zero`, `integralExp_add`, `integralExp_sum`, `ren`, `integralExp_rename` | `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/IntegralExpRename.lean:15,30,48,61,65,69,76,88,91` |
| Statements of the named inputs | `wK`, `RestBeta`, `RestGc`, `RestGcA`, `th_Gser_const`, `th_be_const`, `th_coordZA_int`, `restSExpA_of`; `th_GtV_eq`, `th_restGcV_of`; `restBeta`; `restGc` | `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/DworkExponentialRestrictions.lean:13,15,19,29,44,53,78,118`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/ThRestGcVOf.lean:16,27`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/BiadditiveSecondVariable.lean:137`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/CommonEigenvectorThird.lean:21` |
| Definitions read | `IntR`, `logF`, `inParam`, `inParamK`, `expS`, `Simeq`, `sub2`, `BeProp`, `Rp`, `DworkLemma`, `atPi`, `Std.five_le`, `coordZA`, `ThZA`, `sSA`, `hhA`, `Pend.PhAt`; `RestSInt`, `RestSExpA`, `RestSIntA`, `map_map_tower`, `atPi_mul`; `sSA_const`, `hhA_const`, `coordZA_const`, `ThZA_mul`; `lgF`, `Aser`, `Aser'`, `Gser`; `lamF`; `constantCoeff_lamF`, `coeff_one_lamF`, `ps_map_subst` | `src/Formalism/SharpRestriction/GrowthBounds/FormalGroupSystem.lean:123,126,129,132,136,139,144,147,194,225,253,92,384,392,424,429,506`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/KernelExpansionOfRestrictions.lean:22,29,41,75,82`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/AllPlacesOfRestrictions.lean:14,23,28,33`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/OddLogRelation.lean:13,20,24,28`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/CyclicPowerClassOfExpEquiv.lean:35`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/LogarithmEquivalence.lean:172,201,205` |
| Mathlib cited `[Lean]` | `PowerSeries.substInvOfIsUnit`, `PowerSeries.subst_substInvOfIsUnit_right`, `PowerSeries.constantCoeff_substInvOfIsUnit`, `PowerSeries.rescale_eq_subst`, `PowerSeries.subst_comp_subst_apply`, `MvPowerSeries.rescale`, `MvPowerSeries.coeff_rescale`, `MvPowerSeries.rescale_eq_subst`, `MvPowerSeries.subst_comp_subst_apply`, `MvPowerSeries.map_subst`, `MvPowerSeries.subst_mul`, `MvPowerSeries.HasSubst.smul_X`, `MvPowerSeries.hasSubst_of_constantCoeff_zero`, `MvPowerSeries.invOfUnit`, `MvPowerSeries.mul_invOfUnit`, `sub_one_mul_padicValNat_factorial`, `WittVector.isUnit_of_coeff_zero_ne_zero` | Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`: `Mathlib/RingTheory/PowerSeries/Substitution.lean`, `Mathlib/RingTheory/MvPowerSeries/Substitution.lean`, `Mathlib/RingTheory/MvPowerSeries/Inverse.lean`, `Mathlib/NumberTheory/Padics/PadicVal/Basic.lean`, `Mathlib/RingTheory/WittVector/DiscreteValuationRing.lean` |
| Named inputs retained `[Lean]` / `[Open]` | `restBeta`, `restGc` and the proof body of `th_restGcV_of` (renaming lemmas `th_ren_*`, `th_hhA_eq`, `th_coordZA_eq`, `th_IntR_ren`, `ExpansionAllPlacesOfPlace.lean`); `kernel_a_one_generic`, `kernel_a_two_generic`, `kernel_b_generic`, `ea_brScale`, `ea_brNum`, `eb_brJet`, `ea_brClass`; `admitted` | as in Sections 8.4.5.1–8.4.13 |

---

### 8.4.16 The biadditive supply `restBeta`: from `BeProp` to the Frobenius-fixed class of `Gser`

**Motivation [Expository].** Theorem 8.14f (`ea_restSExpV_of`) opens with a single call, `hB (X.std v).five_le hD be hbe` (`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaRestSExpVOf.lean:262`), and takes two things from it: an element $c\in W$ with $\sigma^2(c)=c$, which it hands to the `RestGc` transport `th_restGcV_of` at `:264`, and the integral-exponential statement `E0 p (inParam p be - Gser p (wK p c) (wK p (sigW p c)))`, which it hands to the reduction lemma `ea_reduce` at `:267` as the constant family `fun _ => hβ`. Sections 8.4.14 and 8.4.15 kept the theorem behind this call, `restBeta` (`BiadditiveSecondVariable.lean:137`), as a named input. This subsection reads its 155-line file in full, together with the two files it rests on in the `MultisetValuation/` directory (`BiadditiveFirstVariable.lean`, `IntegralExpParamOfEquivZero.lean`), and stops, by name, at the deep theorem it invokes: `Top.betaIsG` (`FinalS.lean:61–62`), the archive's classification of "series biadditive up to an integral exponential" as the class of $c\,\mathrm{Aser}-\sigma(c)\,\mathrm{Aser}'$.

Three ideas organise the file. First, there are two notions of equivalence in play. The system-level `Simeq p f g` (`FormalGroupSystem.lean:139–142`) asks that $\exp$ of the difference be $W$-integral *after* the logarithmic change of variables $X_i\mapsto\ell(X_i)$; the `G7.Simeq f g` of the theta-logarithm layer (`CyclicPowerClassOfExpEquiv.lean:22–23`) asks that $\exp(f-g)$ itself be integral. The map `inParam` carries the first to the second (Lemma 8.16a). Second, in logarithmic coordinates "additivity in a variable" is additivity along a formal group law $F$ with $\ell(F(x,y))=\ell(x)+\ell(y)$, because $\ell(F(X_1,X_2))=\ell(X_1)+\ell(X_2)$ is exactly what `inParam` does to $X_1+X_2$ (Lemma 8.16b). The law $F$ never appears in the statement of `RestBeta`; it is an auxiliary chosen inside the proof. Third, the Frobenius $\sigma$ of $W=W(\overline{\mathbb F}_p)$ enters through the conjugation symmetry `BeProp.conj`, through the Teichmüller lifts of the $(p^2-1)$-th roots of unity, and through the two congruences $\lVert p\rVert=p^{-1}$, $\lVert\sigma(a)-a^p\rVert\le p^{-1}$ that make $K_0=\mathrm{Frac}\,W$ an admissible field for `betaIsG`. The hypothesis $5\le p$ of `RestBeta` is consumed exactly once, as $2<p$.

**Exact declaration check [Lean, read].** We quote the statements that carry the argument; $K_0$ is `K0 p = FractionRing (WW p)`, $W$ is `WW p = WittVector p (AlgebraicClosure (ZMod p))`, $\sigma_W$ is `sigW p = WittVector.frobenius`, $\sigma_K$ is `sigK p`, and `wK p c` is the image of $c\in W$ in $K_0$ (`FormalGroupSystem.lean:109–118`; `DworkExponentialRestrictions.lean:13`).

- `RestBeta p` (`DworkExponentialRestrictions.lean:15–17`): $5\le p\ \to$ `DworkLemma p` $\to$ for every `be : MvPowerSeries (Fin 2) (K0 p)` with `BeProp p be`, there is $c\in W$ with $\sigma_W^2(c)=c$ and `E0 p (inParam p be - Gser p (wK p c) (wK p (sigW p c)))`.
- `theorem restBeta (p : ℕ) [Fact p.Prime] : RestBeta p` (`BiadditiveSecondVariable.lean:137–153`). The theorem has no hypothesis beyond primality: $5\le p$ and `DworkLemma p` are antecedents *inside* the proposition.
- `BeProp p be` (`FormalGroupSystem.lean:147–158`), four fields: `ab` (every nonzero coefficient has exponent $\ge1$ in both variables); `add1` (`Simeq p` of $\mathrm{be}(X_0+X_1,X_2)-\mathrm{be}(X_0,X_2)-\mathrm{be}(X_1,X_2)$ with $0$); `add2` (the same for $\mathrm{be}(X_0,X_1+X_2)-\mathrm{be}(X_0,X_1)-\mathrm{be}(X_0,X_2)$); `conj` (for every $\alpha\in W$ with $\sigma_W^2\alpha=\alpha$, `Simeq p` of $\mathrm{be}(\alpha X_0,X_1)$ with $\mathrm{be}(X_0,\sigma_W(\alpha)X_1)$).
- `E0 p f` (`IntegralExpRename.lean:61–63`): $f(0)=0$ and `expK f = 1 + map h` for some $h\in W[[X]]$ with $h(0)=0$. `Simeq p f g` (`FormalGroupSystem.lean:139–142`): $(f-g)(0)=0$ and `expS p (inParam p (f - g)) = 1 + map h` with the same kind of $h$. `G7.Simeq f g` (`CyclicPowerClassOfExpEquiv.lean:22–23`): $(f-g)(0)=0$ and `Integral (mvExp (f - g))`, where `Integral` means every coefficient has norm $\le1$ (`GaussJetBounds/Statement.lean:25–26`) and `mvExp f = PowerSeries.subst f (PowerSeries.exp K)` (`:28–29`).
- `IsLawOfLog p F` (`IsLawOfLog.lean:40–41`): $F(0)=0$, $F$ integral, and `cob F (lgF K p) = 0`, i.e. $\ell(F)=\ell(X_0)+\ell(X_1)$ with $\ell=$ `lgF` $=\sum_jp^{-j}T^{p^{2j}}$ (`OddLogRelation.lean:13–14`; equal to `logF p` over $K_0$ by `sx_logF_eq`). `swap2 H = H(X_1,X_0)`, `in3 f = f(X_0,X_1)` viewed in three variables, `d1 F H = H(F(X_0,X_1),X_2)-H(X_0,X_2)-H(X_1,X_2)`, `DivAB H` (coefficients with a zero exponent vanish) (`:24–36`).
- `BetaHyp p F be'` (`:89–96`): `DivAB be'`, `G7.Simeq (d1 F be') 0`, `G7.Simeq (d1 F (swap2 be')) 0`, and for every $\zeta\in K$ with $\zeta^{p^2-1}=1$, `G7.Simeq` of $\mathrm{be}'(\zeta X_0,X_1)$ with $\mathrm{be}'(X_0,\zeta^pX_1)$.
- `UnrOK K p σ` (`:13–15`): $p$ prime, $2<p$, $\lVert p\rVert=p^{-1}$, every nonzero norm is an integer power of $p$, and $\lVert\sigma(a)-a^p\rVert\le p^{-1}$ whenever $\lVert a\rVert\le1$.
- `BetaIsG` (`:98–103`): for every complete ultrametric normed field $K$ of characteristic zero with `UnrOK K p σ` and a primitive $(p^2-1)$-th root of unity, every $F$ with `IsLawOfLog p F` and every `be'` with `BetaHyp p F be'`, there is $c\in K$ with $\lVert c\rVert\le1$, $\sigma(\sigma(c))=c$ and `G7.Simeq be' (Gser p c (σ c))`. `Gser p c c' = C c * Aser - C c' * Aser'` with $\mathrm{Aser}=\sum_{i\le j}p^{-(i+j+1)}X_0^{p^{2i}}X_1^{p^{2j+1}}$ and $\mathrm{Aser}'$ the same with the variables exchanged (`OddLogRelation.lean:20–29`).

Four facts follow from the declarations and the first two lines of the proof. (a) `RestBeta` is about the *second* argument of `Gser` being $\sigma(c)$: this is not a convention; the low-degree truncation of Example 2 exhibits its mod-$p$ shadow as a necessary condition, and [§8.4.17](#8417-assembling-betaisg-partial-coboundary-remainders-the-two-variable-support-test-and-the-frobenius-fixed-scalar) derives the exact relation across all degrees. (b) The proof begins `intro h5 _ be hbe` (`:138`): the `DworkLemma p` hypothesis is discarded, and `h5 : 5 ≤ p` is used once, at `:143`, as `sx_unrOK (by omega)`, whose hypothesis is `2 < p`. Nothing in this file distinguishes $p=3$ from $p\ge5$. (c) `be` lives in geometric coordinates and `Gser` in logarithmic ones; the conclusion compares `inParam p be` with `Gser`, never `be` itself. (d) Everything is over the fixed field $K_0=\mathrm{Frac}\,W(\overline{\mathbb F}_p)$; the general $K$ of `BetaIsG` is specialised, and the output $c\in K_0$ with $\lVert c\rVert\le1$ is pulled back to $W$ by the unit-ball description `sx_norm_le_one_iff`.

**Worked examples [Expository].** The support of `be` is, by `ab`, contained in the quadrant $\{(n_0,n_1):n_0,n_1\ge1\}$; we call the smallest box containing the support its rectangle. We compute the two defects of `BeProp`, and the two biadditivity defects of `BetaHyp`, for the smallest legal rectangle and for the asymmetric two-corner block of $[1,p]\times[1,p]$ that is the leading part of `Gser`.

1. **The minimal rectangle $\{(1,1)\}$: the remainder vanishes, and `conj` forces $c=0$.** Let $\mathrm{be}=cX_0X_1$ with $c\in W$.
   - *`ab`, `add1`, `add2`.* The exponent condition holds. Both additivity defects vanish identically: $c(X_0+X_1)X_2-cX_0X_2-cX_1X_2=0$ and likewise in the second variable. So `Simeq p 0 0` is needed, and it holds with $h=0$: `inParam p 0 = 0` and `expS p 0 = 1` (Lemma 8.14d(2)). This is the case in which the biadditive remainder *actually vanishes*.
   - *`conj`.* For $\zeta\in K_0$ with $\zeta^{p^2-1}=1$ the two sides are $c\zeta X_0X_1$ and $c\zeta^pX_0X_1$, with difference $aX_0X_1$, $a:=c(\zeta-\zeta^p)$. In logarithmic coordinates this is $a\,\ell(X_0)\ell(X_1)$, whose monomials are $X_0^{p^{2i}}X_1^{p^{2j}}$ with coefficients $a\,p^{-(i+j)}$. The coefficient of $(X_0X_1)^p$ in $\exp(a\,\ell(X_0)\ell(X_1))$ is $a^p/p!$: a product of $m\le p$ monomials of this shape has bidegree $(p,p)$ only if every factor is $X_0X_1$ (each other factor has an exponent $\ge p^2>p$), and then $m=p$. For $p=5$ and $a=1$ this is $1/120$ (checked by exact rational arithmetic, `example-check.log`). So `conj` needs $v_p(a)\ge1/p$, i.e. $a\in pW$. Then the coefficient of $X_0^{p^{2k+1}}X_1^p$ is $(a/p^k)^p/p!$: the $X_1$-exponent $p$ forces $p$ factors all with $X_1$-exponent $1$, and $\sum_{r=1}^pp^{2i_r}=p^{2k+1}$ forces every $i_r=k$ (reduce mod $p^2$ and induct). Its valuation is $p(v_p(a)-k)-1$, nonnegative only if $v_p(a)\ge k+1$. Letting $k$ grow, $a=0$. For $p=5$, $a=5$, $k=1$: the coefficient of $X_0^{125}X_1^5$ is $1/120$ again, of valuation $-1$ (`example-check.log`).
   - *Consequence.* Take $\zeta$ a primitive $(p^2-1)$-th root of unity, which exists in $K_0$ (Lemma 8.16e). Then $\zeta^p\neq\zeta$, since $p\not\equiv1\pmod{p^2-1}$ (for $p=5$: $5\not\equiv1\pmod{24}$). Hence $c=0$: the minimal rectangle carries no nonzero `BeProp` series, and `RestBeta` holds for it with $c=0$, $\mathrm{Gser}(0,0)=0$ and `E0 p 0`. In the language of the deep layer, $c\,\ell(X_0)\ell(X_1)$ is exactly the "$\beta\,\ell(X_0)\ell(X_1)$" direction that `LemmaTwo` (`IsLawOfLog.lean:81–87`) isolates in every biadditive series, and `conj` is the hypothesis that kills it.
   - *Boundary when `conj` is deleted.* $\mathrm{be}=X_0X_1$ satisfies `ab`, `add1`, `add2`. The conclusion of `RestBeta` fails for it: for every $c\in W$, the coefficient of $(X_0X_1)^p$ in $\exp(\ell(X_0)\ell(X_1)-\mathrm{Gser}(c,\sigma c))$ is $1/p!$, because a `Gser` monomial has one exponent $\ge p$ and the other $\ge1$, so a product containing one has bidegree $(p,p)$ only if it is a single `Gser` monomial of bidegree $(p,p)$, and there is none. So no Frobenius-fixed $c$ exists, and the theorem is sharp with respect to its fourth hypothesis.

2. **The asymmetric two-corner block of $[1,p]^2$: the leading linear-$X_2$ term is integral and nonzero, and truncated `add2` forces $c'\equiv\sigma(c)\pmod p$ as a necessary condition.** Work in logarithmic coordinates with
   $$H:=\frac{c}{p}X_0X_1^p-\frac{c'}{p}X_0^pX_1,\qquad c,c'\in W,$$
   the two lowest monomials of $\mathrm{Gser}(c,c')$ (positions $(1,p)$ and $(p,1)$, coefficients $\pm1/p$). Write $Q(X_0,X_1):=\bigl((X_0+X_1)^p-X_0^p-X_1^p\bigr)/p$, a polynomial with coefficients $\binom pk/p$, all $p$-adic units; for $p=5$, $Q=X_0^4X_1+2X_0^3X_1^2+2X_0^2X_1^3+X_0X_1^4$. Write $N:=(X_0+X_1)^{p^2}-X_0^{p^2}-X_1^{p^2}$.
   - *The group law to first order.* From $\ell(F)=\ell(X_0)+\ell(X_1)$ and $\ell(T)=T+T^{p^2}/p+\cdots$: $F=X_0+X_1-N/p+(\text{terms of degree}\ge2p^2-1)$. The correction $N/p$ is integral since $p\mid\binom{p^2}k$ for $0<k<p^2$.
   - *The conjugation symmetry holds exactly.* $H(\zeta X_0,X_1)-H(X_0,\zeta^pX_1)=\frac cp(\zeta-\zeta^{p^2})X_0X_1^p-\frac{c'}p(\zeta^p-\zeta^p)X_0^pX_1=0$ because $\zeta^{p^2}=\zeta$ (for $p=5$: $25\equiv1\pmod{24}$). This is why `Gser` is supported on exponents $p^{2i}$ in one variable and $p^{2j+1}$ in the other.
   - *The second-variable remainder, term by term.* `swap2 H` $=-\frac{c'}pX_0X_1^p+\frac cpX_0^pX_1$, and
     $$\Psi:=\mathrm{d1}\,F\,(\mathrm{swap2}\,H)=\frac cp\bigl(F^p-X_0^p-X_1^p\bigr)X_2-\frac{c'}p\bigl(F-X_0-X_1\bigr)X_2^p=c\,Q(X_0,X_1)\,X_2+\frac{c'}{p^2}N(X_0,X_1)\,X_2^p+\cdots,$$
     where the dots are of $(X_0,X_1)$-degree $\ge p^2+p-1$ in the $X_2$-block and $\ge2p^2-1$ in the $X_2^p$-block. The remainder does not vanish, nor is the full series $\Psi$ integral: its lowest homogeneous piece $c\,Q(X_0,X_1)\,X_2$ (of $(X_0,X_1)$-degree $p$) is integral with unit coefficients, whereas the $X_2$-block acquires valuation $v_p(c)-1$ at $(X_0,X_1)$-bidegree $(p^2(p-1),p^2)$ from $F^p$, and the $X_2^p$-block already has coefficients $c'\binom{p^2}k/p^2$ of valuation $v_p(c')-1$ when $p\mid k$ (for $p=5$: $\binom{25}5/25=10626/5$).
   - *Dwork's test on the low-degree truncation of the $X_2^p$-block.* The archive's `DworkMv` (`CyclicPowerClassOfExpEquiv.lean:13–20`, statement read; `Top.dworkMv` named) says $\exp\Psi$ is integral iff every coefficient of $D:=\Psi^\sigma(X^p)-p\Psi(X)$ has norm $\le p^{-1}$, where $\Psi^\sigma(X^p)$ applies $\sigma$ to coefficients and $X_i\mapsto X_i^p$. Because $\ell$ has rational coefficients, any endomorphism $\sigma$ fixes $F$ (`LawSymm`), so the *complete* $X_2^p$-coefficient of $D$ for the two-corner polynomial $H$ is
     $$[D]_{X_2^p}=\frac{\sigma(c)}{p}\bigl(F(X_0^p,X_1^p)^p-X_0^{p^2}-X_1^{p^2}\bigr)+c'\bigl(F(X_0,X_1)-X_0-X_1\bigr).$$
     Truncate $(X_0,X_1)$ to total degree $\le p^2$ (written $\mathrm{trunc}_{\le p^2}$): there $F(X_0^p,X_1^p)^p$ reduces to $(X_0^p+X_1^p)^p=X_0^{p^2}+X_1^{p^2}+p\,Q(X_0^p,X_1^p)$ and $F(X_0,X_1)-X_0-X_1$ reduces to $-N(X_0,X_1)/p$. Since $(X_0+X_1)^{p^2}=(X_0^p+X_1^p+pQ)^p\equiv(X_0^p+X_1^p)^p\pmod{p^2}$, we have $N/p\equiv Q(X_0^p,X_1^p)\pmod p$ (for $p=5$: $\binom{25}{5k}/5\equiv1,2,2,1\pmod5$ for $k=1,2,3,4$ and $\binom{25}k/5\equiv0$ for $5\nmid k$, `example-check.log`). Hence
     $$\mathrm{trunc}_{\le p^2}[D]_{X_2^p}\equiv\bigl(\sigma(c)-c'\bigr)\,Q(X_0^p,X_1^p)\pmod p.$$
     This truncated degree-$p^2$ slice passes iff $c'\equiv\sigma(c)\pmod p$, which is therefore a *necessary* condition for `add2` (and likewise $c\equiv\sigma(c')\pmod p$ for `add1`, together $c\equiv\sigma^2(c)\pmod p$), **not** a sufficient condition for the full $X_2^p$-block of $H$. Indeed, take $c=c'=1$, which satisfies the congruence: $F$ is integral and its $X_0^{p(p-1)}X_1^p$ coefficient $b=-\binom{p^2}p/p$ is a $p$-adic unit ($-10626\equiv-1\pmod5$ at $p=5$). By Frobenius modulo $p$, $[F(X_0,X_1)^p]$ at $(p^2(p-1),p^2)$ is congruent to $b^p\not\equiv0\pmod p$, so $[F(X_0^p,X_1^p)^p/p]$ at $(X_0,X_1)$-bidegree $(p^3(p-1),p^3)$ has valuation $-1$, which the integral series $F(X_0,X_1)-X_0-X_1$ cannot cancel. Even the full $X_2^p$-block of the two-corner truncation fails to be integral.
   - *Boundaries and higher `Gser` terms.* If $c'\not\equiv\sigma(c)\pmod p$, for instance $c'=c$ with $c$ the Teichmüller lift of an element of $\mathbb F_{p^2}\setminus\mathbb F_p$, the coefficient of $X_0^{(p-1)p}X_1^pX_2^p$ (for $p=5$: $X_0^{20}X_1^5X_2^5$) in $D$ is a unit, so $\exp\Psi$ already fails integrality at total degree $p^2+p$. Conversely, even when $c'=\sigma(c)$ and $\sigma^2(c)=c$ ($c\in W^\times$), the two-corner polynomial $H$ fails both at $(X_0,X_1)$-degree $p^4$ inside the $X_2^p$-block (as just shown) and on the $X_2^{p^2}$-block, which receives $-\frac{\sigma(c')}p(F(X_0^p,X_1^p)-X_0^p-X_1^p)X_2^{p^2}=\frac{\sigma(c')}{p^2}N(X_0^p,X_1^p)X_2^{p^2}+\cdots$ of valuation $-1$ when $p\mid k$. In the full series `Gser` (`OddLogRelation.lean:20–29`), $(i,j)=(0,1)$ supplies the monomials $(1,p^3)$ and $(p^3,1)$ with coefficients $+c/p^2$ and $-c'/p^2$ (whose $j\ge1$ continuation completes $X^p/p$ into $g_0(X)$ and cancels the higher-degree poles of the $X_2^1$- and $X_2^p$-blocks), while $(i,j)=(1,1)$ supplies $(p^2,p^3)$ and $(p^3,p^2)$ with coefficients $+c/p^3$ and $-c'/p^3$ ($i+j+1=3$, not $2$), whose $j\ge1$ continuation cancels the $X_2^{p^2}$-block. Both all-orders cancellations are proved in [§8.4.17](#8417-assembling-betaisg-partial-coboundary-remainders-the-two-variable-support-test-and-the-frobenius-fixed-scalar) through `StepII_of` and `StepH_of`. Nothing in either example changes between $p=3$ and $p=5$; the only prime excluded by this file is $p=2$, through `UnrOK`.

**Definitions [Lean, read].**

1. *The model.* `kb p = AlgebraicClosure (ZMod p)`, `WW p`, `K0 p`, `sigW p`, `sigK p` (`FormalGroupSystem.lean:109–118`); `wK p c = algebraMap (WW p) (K0 p) c` (`DworkExponentialRestrictions.lean:13`). The norm on $K_0$ is the one of `WModel` (`WModel.nf`, a local instance in each file); the facts used are: $\lVert x\rVert\le1$ iff $x$ is the image of some $w\in W$ (`sx_norm_le_one_iff`, `PositivityConditionHolds.lean:21–23`, from `WModel.abv_le_one_iff`); $\lVert p\rVert=p^{-1}$ (`sx_norm_p`, `:32–34`, from `WModel.abv_p`); the norm is ultrametric (`sx_ultra`, `:36–38`); `(sigK p).toRingHom = WModel.sig p` (`sx_sigK_eq`, `:40–43`, by `IsLocalization.ringHom_ext`); $\lVert\sigma_K(a)-a^p\rVert\le p^{-1}$ for $\lVert a\rVert\le1$ (`sx_sig_frob`, `:45–48`, from `WModel.abv_sig`); $K_0$ is complete (`WModel.complete`, `WModel.lean:159`); $\sigma_K$ restricted to $W$ is $\sigma_W$ (`WModel.sig_coe`, `:129–131`). We read the five `PositivityConditionHolds` proofs; the `WModel` statements they rest on are cited `[Lean]`.
2. *Integrality and exponentials over $K_0$.* `Integral f` iff `IntS p f` (every coefficient is the image of a Witt vector; `sx_integral_iff`, `PositivityConditionHolds.lean:50–58`). `expS p f = mvExp f` when $f(0)=0$ (`sx_expS_eq`, `:60–`); both are the coefficientwise truncated exponential $\sum_{k\le|n|}f^k/k!$, so `E0 p f` says exactly $f(0)=0$ and $\exp f\in1+W[[X]]$. `expK` is `expS` over a general field (`InClassOfExp.lean:52`, Section 8.4.14).
3. *Logarithmic coordinates.* `inParam p f = f(ℓ(X_i))` (`FormalGroupSystem.lean:129–130`); its ring-homomorphism and constant-term properties are those of Section 8.4.14, Definitions 1; in addition `sx_inParam_X : inParam p (X i) = sx_lX p i` (`IntegralExpParamOfEquivZero.lean:41–43`) with `sx_lX p i = subst (X i) (logF p)`, and `sx_inParam_subst` (`:65–76`): if $a'_i$ satisfies $\ell(a'_i)=\mathrm{inParam}(a_i)$ for all $i$ (all with zero constant term), then $\mathrm{inParam}(f(a))=(\mathrm{inParam}f)(a')$, by composing the two substitutions in both orders (`MvPowerSeries.subst_comp_subst_apply`) and comparing the inner series variable by variable.
4. *Renaming.* `ren φ f = subst (fun k => X (φ k)) f` (`IntegralExpRename.lean:88–89`); `E0` is stable under renaming (`integralExp_rename`, `:91–107`: the exponential commutes with the substitution because the entries have zero constant term, `th_subst_expK`, and the $W$-witness is renamed by `MvPowerSeries.map_subst`). `th_ren_sub` and `th_ren_hasSubst` (`SubstitutionOfVariables.lean:157–163`) say renaming is subtractive and is a legal substitution.
5. *The operators of `BetaHyp`.* `in3`, `d1`, `swap2`, `DivAB`, `cob` as quoted above (`IsLawOfLog.lean:21–36`). The three substitution lemmas of the file (`sx_pair_hasSubst`, `sx_subst_pair`, `sx_subst_swap`, `BiadditiveSecondVariable.lean:15–35`) say: a pair $[u,v]$ with zero constant terms is a legal substitution; $(H(u,v))(b)=H(u(b),v(b))$ for a legal substitution $b$ (composition, then `fin_cases` on the two entries); and $(\mathrm{swap2}\,H)(u,v)=H(v,u)$ (compose with the pair $[X_1,X_0]$ and simplify `subst_X`).

**Lemma 8.16a (translating between the two equivalences) [Lean, read].** *For finite $\sigma$ and $f,g\in K_0[[X_\sigma]]$:*

1. *(`sx_simeq_of`, `IntegralExpParamOfEquivZero.lean:78–85`) `Simeq p f g` implies `G7.Simeq (inParam p f) (inParam p g)`.*
2. *(`integralExp_of_equiv`, `:87–104`) `G7.Simeq f g` implies `E0 p (f - g)`.*
3. *(`equiv_zero_of_integralExp`, `:106–111`) `E0 p f` implies `G7.Simeq f 0`.*
4. *(`integralExp_param_of_equiv_zero`, `:113–118`) `Simeq p f 0` implies `E0 p (inParam p f)`.*

*Proof.* (1) From `Simeq p f g`: $(f-g)(0)=0$, so $\mathrm{inParam}(f-g)$ has zero constant term (`th_inParam_const`), and `inParam` is subtractive (`th_inParam_sub`), giving the constant-term half. For the integrality half, `expS p (inParam (f-g)) = 1 + map w` is given; rewrite `expS` as `mvExp` (`sx_expS_eq`) and `Integral` as `IntS` (`sx_integral_iff`); the witness is $1+w\in W[[X]]$. (2) From `Integral (mvExp (f-g))` obtain, by `sx_integral_iff`, a $w\in W[[X]]$ with $\exp(f-g)=\mathrm{map}\,w$. The constant coefficient of $\exp(f-g)$ is $1$ (`constantCoeff_mvExp`, `LocalComponentGL.lean:267`, cited `[Lean]`), so the image of $w(0)$ is $1$ and, by injectivity of $W\to K_0$ (`IsFractionRing.injective`), $w(0)=1$. Take $h:=w-1$ (`:91–104`). (3) `E0 p f` gives $h$; the witness for `Integral (mvExp f)` is $1+h$ (`:110–111`). (4) is (2) after (1), using $\mathrm{inParam}\,0=0$ (`:115–118`). $\square$

**Lemma 8.16b (logarithmic coordinates turn addition into the group law) [Lean, read].** *Let $F$ satisfy `IsLawOfLog p F` over $K_0$, and let $u,v$ be series with zero constant term.*

1. *(`sx_log_law`, `BiadditiveFirstVariable.lean:59–74`) $\ell(F(u,v))=\ell(u)+\ell(v)$.*
2. *(`sx_law_const`, `:76–81`) $F(u,v)$ has zero constant term.*
3. *(`param_substitution_pair`, `:83–101`) If $\ell(x')=\mathrm{inParam}(x)$ and $\ell(y')=\mathrm{inParam}(y)$, all four with zero constant term, then $\mathrm{inParam}(\mathrm{be}(x,y))=(\mathrm{inParam}\,\mathrm{be})(x',y')$.*
4. *(`sx_eX`, `:103–106`) $\ell(X_i)=\mathrm{inParam}(X_i)$.*
5. *(`sx_divAB`, `:30–49`) If `BeProp p be` then `DivAB (inParam p be)`.*

*Proof.* (1) `cob F (lgF) = 0` unfolds to $\ell(F)=\ell(X_0)+\ell(X_1)$ as series in two variables (`linear_combination h0`, `:65–68`). Substitute $[u,v]$: on the left, substitution commutes with the one-variable substitution of $\ell$ because $F$ has zero constant term (`sx_subst_ps`, `IntegralExpParamOfEquivZero.lean:60–63`, a special case of `subst_comp_subst_apply`); on the right, `subst_add` and `subst_X` (`:69–74`). (2) is `MvPowerSeries.constantCoeff_subst_eq_zero` with $F(0)=0$. (3) is `sx_inParam_subst` (Definitions 3) for the two-element family $[x,y]$, $[x',y']$, with the three hypotheses checked by `fin_cases` (`:88–101`). (4) is the definition `sx_inParam_X`. (5) From `ab`, $X_i\mid\mathrm{be}$ (`MvPowerSeries.X_dvd_iff`: a coefficient with $n_i=0$ is zero, `:34–43`); `inParam` is multiplicative (`sx_inParam_mul`), $\mathrm{inParam}(X_i)=\ell(X_i)$, and $X_i\mid\ell(X_i)$ because $\ell(0)=0$ (`sx_X_dvd_lX`, `:22–28`). So $X_i\mid\mathrm{inParam}\,\mathrm{be}$ for $i=0,1$, which is `DivAB` (`:47–49`). $\square$

**Lemma 8.16c (biadditivity in the first variable: `biadditive_first_variable`) [Lean, read].** *If `IsLawOfLog p F` and `BeProp p be`, then `G7.Simeq (d1 F (inParam p be)) 0`.*
`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/BiadditiveFirstVariable.lean:111–137`.

*Proof.* Write $H:=\mathrm{inParam}\,\mathrm{be}$. The key identity (`:128–133`) is
$$\mathrm{d1}\,F\,H=\mathrm{inParam}\bigl(\mathrm{be}(X_0+X_1,X_2)-\mathrm{be}(X_0,X_2)-\mathrm{be}(X_1,X_2)\bigr).$$
Indeed `inParam` is subtractive, and Lemma 8.16b(3) applies to the three terms with $(x',y')=(\mathrm{in3}\,F,X_2)$, $(X_0,X_2)$, $(X_1,X_2)$: the only nontrivial side condition is $\ell(\mathrm{in3}\,F)=\mathrm{inParam}(X_0+X_1)$, which is Lemma 8.16b(1) with $u=X_0$, $v=X_1$ (in three variables) followed by additivity of `inParam` and Lemma 8.16b(4) (`ex`, `:119–121`). The right side is `E0` by `add1` and Lemma 8.16a(4), hence `G7.Simeq` to $0$ by Lemma 8.16a(3) (`:134–137`). $\square$

**Theorem 8.16d (biadditivity in the second variable: `biadditive_second_variable`) [Lean, read].** *If `IsLawOfLog p F` and `BeProp p be`, then `G7.Simeq (d1 F (swap2 (inParam p be))) 0`.*
`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/BiadditiveSecondVariable.lean:37–59`.

*Proof.* Write $H:=\mathrm{inParam}\,\mathrm{be}$, in two variables. The target is
$$\mathrm{d1}\,F\,(\mathrm{swap2}\,H)=(\mathrm{swap2}\,H)(F(X_0,X_1),X_2)-(\mathrm{swap2}\,H)(X_0,X_2)-(\mathrm{swap2}\,H)(X_1,X_2)=H(X_2,F(X_0,X_1))-H(X_2,X_0)-H(X_2,X_1),$$
where the second equality is `sx_subst_swap` three times (`:57–58`, with the constant-term hypotheses from Lemma 8.16b(2) and `sx_cX`). The hypothesis `add2` concerns $\mathrm{be}(X_0,X_1+X_2)-\mathrm{be}(X_0,X_1)-\mathrm{be}(X_0,X_2)$, in which the spectator variable is $X_0$ and the sum sits in positions $1,2$; `d1` places the spectator in position $2$ and the group law in positions $0,1$. The proof therefore has three steps.

1. *Into logarithmic coordinates* (`:39–46`). By `add2` and Lemma 8.16a(4), `E0 p (inParam p (add2-defect))`. Rewrite the defect with `th_inParam_sub` twice and Lemma 8.16b(3) three times: for the pair $(X_0,X_1+X_2)$ take $(x',y')=(X_0,F(X_1,X_2))$, using $\ell(F(X_1,X_2))=\ell(X_1)+\ell(X_2)=\mathrm{inParam}(X_1+X_2)$ (Lemma 8.16b(1), `sx_inParam_add`, `sx_eX`, `:43`); for $(X_0,X_1)$ and $(X_0,X_2)$ take the pairs themselves. The result is
   $$h_1:\ \texttt{E0 p}\bigl(H(X_0,F(X_1,X_2))-H(X_0,X_1)-H(X_0,X_2)\bigr).$$
   Here `F(X_1,X_2)` is `subst ![X 1, X 2] F`, with zero constant term by Lemma 8.16b(2) (`sx_law_const`, `:42`).
2. *Renaming* (`:47–54`). Apply `integralExp_rename` with $\varphi=[2,0,1]:\mathrm{Fin}\,3\to\mathrm{Fin}\,3$, i.e. $X_0\mapsto X_2$, $X_1\mapsto X_0$, $X_2\mapsto X_1$. `E0` is preserved. To see what the renamed series is, distribute `ren` over the two subtractions (`th_ren_sub`), unfold `ren` to a substitution, push it inside each $H(\cdot,\cdot)$ by `sx_subst_pair` (the family $k\mapsto X_{\varphi k}$ is a legal substitution, `th_ren_hasSubst`), and evaluate `subst_X` on the variables. The inner `F(X_1,X_2)` becomes `F(X_0,X_1)` by the same `sx_subst_pair`. The result is
   $$h_2:\ \texttt{E0 p}\bigl(H(X_2,F(X_0,X_1))-H(X_2,X_0)-H(X_2,X_1)\bigr).$$
3. *Conclusion* (`:55–59`). By Lemma 8.16a(3) it suffices to show `E0` of `d1 F (swap2 H)`. Unfold `d1` and `in3`, rewrite the three `swap2` substitutions by `sx_subst_swap`, and the goal is literally $h_2$. $\square$

The formal group law enters only through $\ell(F(u,v))=\ell(u)+\ell(v)$ and $F(0)=0$; no coefficient of $F$ is ever computed, and $F$ is not part of the statement. The renaming is forced by the asymmetric conventions of `add2` and `d1`, and is the only place where `integralExp_rename` (read in Section 8.4.14) is used on the main path to `RestBeta`.

**Lemma 8.16e (Teichmüller lifts of the roots of unity: `sx_root`) [Lean, read].** *If $\zeta\in K_0$ and $\zeta^{p^2-1}=1$, there is $w\in W$ with `wK p w = ζ`, $\sigma_W^2(w)=w$ and `wK p (sigW p w) = ζ ^ p`.*
`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/BiadditiveSecondVariable.lean:61–93`.

*Proof.* $p^2-1>0$ since $4\le p^2$ (`:63–66`). The residue field $\overline{\mathbb F}_p$ has a primitive $(p^2-1)$-th root of unity $\xi$ (`HasEnoughRootsOfUnity.exists_primitiveRoot`, `:68`; the instance for an algebraically closed field of characteristic prime to $p^2-1$ uses `neZero_cast`, `WittTeichmullerRoot.lean:12`). The Teichmüller map $x\mapsto[x]$, `WittVector.teichmuller p`, is injective because the zeroth coefficient of $[x]$ is $x$ (`teichmuller_coeff_zero`, `:69–72`), and $W\to K_0$ is injective (`IsFractionRing.injective`), so the image of $[\xi]$ in $K_0$ is a primitive $(p^2-1)$-th root of unity (`IsPrimitiveRoot.map_of_injective` twice, `:73–74`). Hence $\zeta=(\text{image of }[\xi])^k$ for some $k$ (`IsPrimitiveRoot.eq_pow_of_pow_eq_one`, `:76`). Set $w:=[\xi^k]=[\xi]^k$ (`:82`). Frobenius acts on Teichmüller lifts by $\sigma_W[x]=[x^p]=[x]^p$ (`WittVector.frobenius_eq_map_frobenius`, `map_teichmuller`, `frobenius_def`, `:77–80`). Then `wK p w = ζ` (`:83–85`); $\sigma_W^2(w)=w^{p^2}=w\cdot w^{p^2-1}=w$ since $(\xi^k)^{p^2-1}=1$ (`:81,86–90`); and `wK p (sigW p w) = ζ ^ p` (`:91–93`). $\square$

**Lemma 8.16f (the conjugation symmetry in logarithmic coordinates: `sx_conj`) [Lean, read].** *If `BeProp p be` and $\zeta\in K_0$ with $\zeta^{p^2-1}=1$, then `G7.Simeq` of $H(\zeta X_0,X_1)$ with $H(X_0,\zeta^pX_1)$, where $H=\mathrm{inParam}\,\mathrm{be}$.*
`:100–128`.

*Proof.* Take $w$ from Lemma 8.16e. `conj` at $\alpha=w$ (legal because $\sigma_W^2w=w$) gives `Simeq p` of $\mathrm{be}(\mathrm{wK}\,w\cdot X_0,X_1)$ with $\mathrm{be}(X_0,\mathrm{wK}(\sigma_Ww)\cdot X_1)$, i.e. of $\mathrm{be}(\zeta X_0,X_1)$ with $\mathrm{be}(X_0,\zeta^pX_1)$ (`h0`, `h1`, `:118–122`). Lemma 8.16a(1) turns this into `G7.Simeq` of the two `inParam` images (`:123`). Finally Lemma 8.16b(3) with $(x',y')=(\zeta X_0,X_1)$ and $(X_0,\zeta^pX_1)$: the side conditions $\ell(\zeta X_0)=\mathrm{inParam}(\zeta X_0)$ and $\ell(\zeta^pX_1)=\mathrm{inParam}(\zeta^pX_1)$ reduce, by `sx_inParam_C_mul` and `sx_inParam_X`, to $\ell(\zeta T)=\zeta\,\ell(T)$ for $\zeta^{p^2-1}=1$, which is `lgF_subst_C_mul` (`CoeffSubstLgFOfDegreeOne.lean:172`, cited `[Lean]`; it holds because every exponent of $\ell$ is a power of $p^2$ and $\zeta^{p^{2j}}=\zeta$), applied to $\zeta$ and to $\zeta^p$, which is again a $(p^2-1)$-th root of unity (`hζp`, `:106`). $\square$

**Proposition 8.16g (`sx_betaHyp`) [Lean, read].** *If `IsLawOfLog p F` and `BeProp p be`, then `BetaHyp p F (inParam p be)`* (`:130–132`). *Proof.* The four conjuncts are Lemma 8.16b(5), Lemma 8.16c, Theorem 8.16d and Lemma 8.16f. $\square$

**Lemma 8.16h (`sx_unrOK`) [Lean, read].** *If $2<p$, then `UnrOK (K0 p) p (sigK p).toRingHom`* (`:134–135`). *Proof.* The five conjuncts are `hp.out`, the hypothesis $2<p$, `sx_norm_p`, `WModel.abv_value` (every nonzero norm is an integer power of $p$; cited `[Lean]`) and `sx_sig_frob`. $\square$ This is the only place in the file where the size of $p$ matters.

**Theorem 8.16i (`restBeta`) [Lean, read].** *`RestBeta p` holds for every prime $p$.*
`src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/BiadditiveSecondVariable.lean:137–153`.

*Proof.* Introduce $5\le p$, discard `DworkLemma p`, and fix `be` with `hbe : BeProp p be` (`:138`).

1. *The field.* $K_0$ is ultrametric (`sx_ultra`) and complete (`WModel.complete`), registered as instances (`:139–140`).
2. *A law of the logarithm.* `Top.lawExists` (`FinalS.lean:43`, named: `formal_law_exists`, `CoeffSubstLgFOfDegreeOne.lean:306`) applied to $K_0$, $p$, `hp.out`, `sx_norm_p` gives $F$ with `IsLawOfLog p F` (`:141`).
3. *A primitive root.* `witt_teichmuller_root` (`WittTeichmullerRoot.lean:32`, named) at $d=2$ gives $\zeta_0\in W$ primitive of order $p^2-1$; its image in $K_0$ is primitive by `IsPrimitiveRoot.map_of_injective` (`:142,144`).
4. *The classification.* `Top.betaIsG` (`FinalS.lean:61–62`, named) at $K_0$, $\sigma_K$, `sx_unrOK (by omega)` (this is where $5\le p$ is used, as $2<p$), $\zeta_0$, $F$, $\mathrm{inParam}\,\mathrm{be}$ and Proposition 8.16g gives $c\in K_0$ with $\lVert c\rVert\le1$, $\sigma_K(\sigma_K(c))=c$ and `G7.Simeq (inParam p be) (Gser p c (σ_K c))` (`:143–144`).
5. *Back to $W$.* By `sx_norm_le_one_iff`, $c=\mathrm{wK}\,w$ for some $w\in W$ (`:145`). The identity `hs`: $\sigma_K(\mathrm{wK}\,x)=\mathrm{wK}(\sigma_Wx)$ (`:146–149`, from `sx_sigK_eq` and `WModel.sig_coe`) rewrites $\sigma_K(c)$ as $\mathrm{wK}(\sigma_Ww)$ and $\sigma_K(\sigma_K(c))$ as $\mathrm{wK}(\sigma_W^2w)$ (`:150–151`); injectivity of `wK` gives $\sigma_W^2(w)=w$ (`:152`).
6. *The exponential.* Lemma 8.16a(2) turns the `G7.Simeq` of step 4, now reading `G7.Simeq (inParam p be) (Gser p (wK p w) (wK p (sigW p w)))`, into `E0 p (inParam p be - Gser p (wK p w) (wK p (sigW p w)))` (`:153`). $\square$

**Corollary 8.16j (how `restBeta` is consumed: the $E/Y$ decomposition and the three place bounds) [Lean, read].** *In Theorem 8.14f the two outputs of `restBeta` go to two different consumers, and the three place bounds receive the same term.*

*Proof.* In `ea_restSExpV_of` (`EaRestSExpVOf.lean:260–272`), line `:262` destructures `hB (X.std v).five_le hD be hbe` as `⟨c, hc, hβ⟩`, with `hc : (sigW p)^[2] c = c` and `hβ : E0 p (inParam p be - Gser p (wK p c) (wK p (sigW p c)))`. The element $c$ and `hc` are the first two arguments of `hG : ea_RestGcV X` at `:264`, whose statement (`:249–258`) quantifies over `c : WW p` with `(sigW p)^[2] c = c`: the Frobenius-fixedness is what `RestGc` needs to form `Gt`/`ea_GtV` with the pair $(c,\sigma c)$ and to run the trace-dual contraction of Section 8.4.15. The witness `hβ` is passed to `ea_reduce` at `:267` as the family `fun _ => hβ` over the index set `Eidx`, i.e. one and the same `E0` for every $e$. Inside Lemma 8.14e this family produces $Y=\sum_e\mathrm{ren}_{[a_e,b_e]}(\mathrm{inParam}\,\mathrm{be}-\mathrm{Gser}(c,\sigma c))$ and the $W$-integral $w_Y$ with $\exp(-Y)=\mathrm{map}\,w_Y$: each factor $\exp(-\mathrm{ren}(\mathrm{inParam}\,\mathrm{be}-\mathrm{Gser}))$ is the renaming of $\exp(-(\mathrm{inParam}\,\mathrm{be}-\mathrm{Gser}))$, which is $W$-integral by `hβ` and Lemma 8.14d(1). Since the phase is the standard sum ($\Phi=S$, `ea_Simeq_refl`), $E=0$ and $w_E=1$, so the correction factor of Theorem 8.14f is $V'=\mathrm{map}(w_Y)(\pi\mu(\mathrm{coordZA}))$: *`RestBeta` is exactly the $W$-integrality of the $Y$-factor, and nothing else in the production of `ea_RestSU` uses `be` beyond `BeProp`.* Finally `ea_restSU X Y hG = ea_restSU_of X Y (ea_restSExpV_of X (restBeta p) (th_restGcV_of X hG))` (`FirstTheoremPlaceBound.lean:17–18`) is passed verbatim as the `hS` argument of `ea_A1U`, `ea_A2U`, `ea_BU` in `first_theorem_place_bound`, `second_lemma_place_bound`, `hecke_place_bound` (`:20–30`), so the three levels `g0v`, `gv - alEven`, `gv` of Lemma 8.5 draw on one application of `restBeta`, whose existential $c$ depends on `be` alone (the place $v$ enters the call only through the proof `(X.std v).five_le` of $5\le p$). $\square$

**Remarks [Expository].**

1. *Where $5\le p$ is used, and where it is not.* `RestBeta` carries $5\le p$ as an antecedent, and `ea_restSExpV_of` discharges it from `Std.five_le` (`FormalGroupSystem.lean:92`). Inside `restBeta` the hypothesis is used once, at `:143`, as `by omega : 2 < p`, to satisfy the second conjunct of `UnrOK`; the file would prove the same statement under $2<p$. Because `RestBeta p` carries $5\le p$ as an antecedent, `theorem restBeta` makes no substantive classification claim at $p=2$ or $p=3$; within `BiadditiveSecondVariable.lean`, excluding $p=2$ enters purely as the interface requirement $2<p$ of `UnrOK` (`IsLawOfLog.lean:14`), whereas `DworkMv` (`CyclicPowerClassOfExpEquiv.lean:13–20`) assumes only `p.Prime`. The genuine uses of $p\ge5$ on the main path are elsewhere (`RestGc`, `Std.five_le` in the frame data). Likewise `DworkLemma p` is an antecedent of `RestBeta` that this proof does not use; it is carried because `ea_RestSExpV` and `ea_RestSU` are phrased under it.
2. *Two coordinate systems, one equivalence.* `BeProp` is stated in geometric coordinates with the equivalence `Simeq p`, whose definition already contains `inParam`; `BetaHyp` and `BetaIsG` are stated in logarithmic coordinates with `G7.Simeq`. Lemma 8.16a(1) is the bridge, and Lemma 8.16b(3) is the reason the bridge is compatible with substitutions: a substitution $x\mapsto x'$ in geometric coordinates corresponds to $\ell(x')=\mathrm{inParam}(x)$. For $x=X_1+X_2$ this reads $\ell(x')=\ell(X_1)+\ell(X_2)$, which is solved by $x'=F(X_1,X_2)$. The formal group law is thus the geometric-coordinate shadow of addition in logarithmic coordinates, and `lawExists` is only needed to have a name for it.
3. *Why the second argument is $\sigma(c)$.* Example 2 shows on the degree-$p^2$ truncation of the $X_2^p$-block that `add2` for a series with leading corners $(c/p)X_0X_1^p-(c'/p)X_0^pX_1$ forces $c'\equiv\sigma(c)\pmod p$ as a necessary condition, and `add1` forces $c\equiv\sigma(c')\pmod p$. The exact statement, $c'=\sigma(c)$ and $\sigma^2(c)=c$ with $\lVert c\rVert\le1$, is what `betaIsG` returns. The archive's `FrobExprG` (`OddLogRelation.lean:51–56`) is the identity behind this: `frobVar p (Gser p c' c) - C p * Gser p c c'` is $p$ times an explicit series, so Frobenius on the variables exchanges the roles of $c$ and $c'$ up to $p$ times $c'g_0(X_0)\ell(X_1)-c\ell(X_0)g_0(X_1)$. Its proof (`frobenius_expression_g`, `TopsChoicePartA.lean:362–370`) and the assembly `BetaIsG_of` are read in [§8.4.17](#8417-assembling-betaisg-partial-coboundary-remainders-the-two-variable-support-test-and-the-frobenius-fixed-scalar).
4. *What `restBeta` does and does not decide.* It does not choose $c$; `betaIsG` does, and only up to the equivalence. It does not say that $c\neq0$. Example 1 shows that for the minimal rectangle $c=0$, and that `BeProp` is then only satisfied by $\mathrm{be}=0$. The series `be` on the main path is `Y.be` of the pending data (`Pend`), supplied by the geometric construction behind `admitted` together with `BeProp p Y.be` (`ExtensionLocalCondition`, `FormalGroupSystem.lean:162–170`); which $c$ it produces is not visible from this file.
5. *What remains named.* `Top.betaIsG := BetaIsG_of zeroCondition stepI stepII stepH stepIII stepIV swapRules simeqRules` (`FinalS.lean:61–62`; `BetaIsG_of`, `NormLiftLeOne.lean:32`), together with its steps and the Dwork criterion `dworkMv`; `Top.lawExists` (`formal_law_exists`); `witt_teichmuller_root`; the `WModel` norm facts `abv_p`, `abv_value`, `abv_sig`, `abv_le_one_iff`, `sig_coe`, `complete`; `lgF_subst_C_mul`; `constantCoeff_mvExp`. Of these, `BetaIsG_of`, `StepII_of`, `StepH_of`, `StepIII`, `StepIV_of`, `FrobExprG`, and `SwapRules` are read in [§8.4.17](#8417-assembling-betaisg-partial-coboundary-remainders-the-two-variable-support-test-and-the-frobenius-fixed-scalar), while the remaining declarations stay `[Lean]` with their statements read. The deep Witt-vector supply of Section 8.4.15 (`sx_dual`, `sx_mu_alt_int`, `sx_frob_sum`, `frobenius_congruence_witt`) is not touched by this subsection and keeps its status.

**Reading boundary and sources.** This subsection adds R3 `[Lean, read]` for the complete files `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/BiadditiveSecondVariable.lean:1–155` (`sx_pair_hasSubst`, `sx_subst_pair`, `sx_subst_swap`, `biadditive_second_variable`, `sx_root`, `sx_j`, `sx_rho` (unused definitions), `sx_conj`, `sx_betaHyp`, `sx_unrOK`, `restBeta`), `BiadditiveFirstVariable.lean:1–139` (`sx_lX_const`, `sx_X_dvd_lX`, `sx_divAB`, `sx_two`, `sx_log_law`, `sx_law_const`, `param_substitution_pair`, `sx_eX`, `sx_cX`, `biadditive_first_variable`), `IntegralExpParamOfEquivZero.lean:1–120` (`sx_logF_eq`, `sx_logF_const`, `sx_lX`, `sx_inParam_X`, `sx_inParam_add`, `sx_inParam_mul`, `sx_inParam_C_mul`, `sx_subst_ps`, `sx_inParam_subst`, `sx_simeq_of`, `integralExp_of_equiv`, `equiv_zero_of_integralExp`, `integralExp_param_of_equiv_zero`) and `PositivityConditionHolds.lean:17–58` (`sx_charZero`, `sx_norm_le_one_iff`, `sx_norm_le_inv_iff`, `sx_norm_p`, `sx_ultra`, `sx_sigK_eq`, `sx_sig_frob`, `sx_integral_iff`); it rereads `IntegralExpRename.lean:61–107` and `EaRestSExpVOf.lean:245–272` and `FirstTheoremPlaceBound.lean:14–32` from Section 8.4.14; and it reads as statements `RestBeta`, `RestGc` (`DworkExponentialRestrictions.lean:15–27`), `BeProp`, `Simeq`, `sub2`, `inParam`, `logF`, `IntS`, `IntR`, `expS`, `Std.five_le` (`FormalGroupSystem.lean:92,109–158`), `UnrOK`, `cob`, `swap2`, `in3`, `d1`, `DivAB`, `IsLawOfLog`, `LawExists`, `LemmaTwo`, `BetaHyp`, `BetaIsG` (`IsLawOfLog.lean:13–103`), `DworkMv`, `G7.Simeq`, `SimeqRules` (`CyclicPowerClassOfExpEquiv.lean:13–33`), `lgF`, `g0F`, `Aser`, `Aser'`, `Gser`, `frobVar`, `FrobExprG` (`OddLogRelation.lean:13–56`), `Integral`, `mvExp` (`GaussJetBounds/Statement.lean:25–29`), `WittTeichRoot` (`FormalGroupWitt/Statement.lean:172–174`), `DworkLemma` (`ArtinHasse/Statement.lean:46–49`), the `Top` wrappers `lawExists`, `betaIsG`, `dworkMv` (`FinalS.lean:33,43,61–62`), and the `WModel` statements listed in Remark 5 (`WModel.lean:42,51,97,129,142,159`). The Mathlib declarations `HasEnoughRootsOfUnity.exists_primitiveRoot`, `WittVector.teichmuller`, `WittVector.teichmuller_coeff_zero`, `WittVector.map_teichmuller`, `WittVector.frobenius_eq_map_frobenius`, `IsPrimitiveRoot.eq_pow_of_pow_eq_one`, `IsPrimitiveRoot.map_of_injective`, `IsFractionRing.injective`, `IsLocalization.ringHom_ext`, `MvPowerSeries.subst_comp_subst_apply`, `MvPowerSeries.hasSubst_of_constantCoeff_zero`, `MvPowerSeries.subst_X`, `MvPowerSeries.X_dvd_iff` and `PowerSeries.exp` are cited `[Lean]` at the pinned commit `0df444a360eaa60ab8c11dca51a86af692955474`, with statements and file locations checked against the pinned source on 2026-11-25 (`PowerSeries.exp` lives in `RingTheory/PowerSeries/Exp.lean` at that commit). Classical background: the exponential integrality criterion is Dwork's `[Dwork1960]`, the Teichmüller representatives and Witt vectors of a perfect residue field are `[SerreLocalFields]`, Chapter II. Named inputs unchanged beyond Remark 5: `restGc` and its supply (Section 8.4.15), the Gauss bounds, `ea_brScale`, `ea_brNum`, `eb_brJet`, `ea_brClass`, `nm_restNorm_of_place`, and the geometric construction behind `admitted`. The mathematics and formal proofs are those of Levent Alpöge with Claude, archive A2, SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`; the two worked examples, the reading of where $5\le p$ enters, and the consumer map are ours. Source reading and the book build are not Lean kernel verification.

| Role | Declaration | Source |
|---|---|---|
| Target and consumer | `RestBeta`; `restBeta`; `ea_restSExpV_of` (`:262,264,267`); `ea_restSU`, three place bounds | `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/DworkExponentialRestrictions.lean:15`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/BiadditiveSecondVariable.lean:137`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaRestSExpVOf.lean:260`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/FirstTheoremPlaceBound.lean:17,20,24,28` |
| Second variable (new proof body) | `sx_pair_hasSubst`, `sx_subst_pair`, `sx_subst_swap`, `biadditive_second_variable`, `sx_root`, `sx_conj`, `sx_betaHyp`, `sx_unrOK` | `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/BiadditiveSecondVariable.lean:15,19,29,37,61,100,130,134` |
| First variable and coordinate change (new proof body) | `sx_X_dvd_lX`, `sx_divAB`, `sx_log_law`, `sx_law_const`, `param_substitution_pair`, `sx_eX`, `sx_cX`, `biadditive_first_variable` | `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/BiadditiveFirstVariable.lean:22,30,59,76,83,103,108,111` |
| Two equivalences (new proof body) | `sx_logF_eq`, `sx_lX`, `sx_inParam_X`, `sx_inParam_add`, `sx_inParam_mul`, `sx_inParam_C_mul`, `sx_subst_ps`, `sx_inParam_subst`, `sx_simeq_of`, `integralExp_of_equiv`, `equiv_zero_of_integralExp`, `integralExp_param_of_equiv_zero` | `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/IntegralExpParamOfEquivZero.lean:17,25,41,45,50,55,60,65,78,87,106,113` |
| Norm model over $K_0$ (new proof body; `WModel` statements cited) | `sx_norm_le_one_iff`, `sx_norm_p`, `sx_ultra`, `sx_sigK_eq`, `sx_sig_frob`, `sx_integral_iff`, `sx_expS_eq`; `abv_p`, `abv_le_one_iff`, `abv_value`, `sig_coe`, `abv_sig`, `complete` | `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/PositivityConditionHolds.lean:21,32,36,40,45,50,60`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/WModel.lean:42,51,97,129,142,159` |
| Inherited from §8.4.14 | `E0`, `ren`, `integralExp_rename`; `th_inParam_const`, `th_inParam_sub`, `th_ren_hasSubst`, `th_ren_sub`; `ea_reduce`, `ea_Simeq_refl`, `ea_RestGcV` | `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/IntegralExpRename.lean:61,88,91`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/SubstitutionOfVariables.lean:134,139,157,161`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaRestSExpVOf.lean:102,227,249` |
| Definitions and statements read | `kb`, `WW`, `K0`, `sigW`, `sigK`, `IntS`, `IntR`, `logF`, `inParam`, `expS`, `Simeq`, `sub2`, `BeProp`, `Std.five_le`; `wK`; `UnrOK`, `cob`, `swap2`, `in3`, `d1`, `DivAB`, `IsLawOfLog`, `LawExists`, `LemmaTwo`, `BetaHyp`, `BetaIsG`; `DworkMv`, `Simeq`, `SimeqRules`; `lgF`, `g0F`, `Aser`, `Aser'`, `Gser`, `frobVar`, `FrobExprG`; `Integral`, `mvExp`; `WittTeichRoot`; `DworkLemma` | `src/Formalism/SharpRestriction/GrowthBounds/FormalGroupSystem.lean:92,109–158`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/DworkExponentialRestrictions.lean:13`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/IsLawOfLog.lean:13,21,24,27,30,35,40,43,81,89,98`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/CyclicPowerClassOfExpEquiv.lean:13,22,25`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/OddLogRelation.lean:13,16,20,24,28,34,51`; `src/Formalism/GaussJetBounds/Statement.lean:25,28`; `src/Formalism/FormalGroupWitt/Statement.lean:172`; `src/Formalism/ArtinHasse/Statement.lean:46` |
| Named deep inputs `[Lean]` | `Top.lawExists`, `Top.betaIsG`, `Top.dworkMv`; `BetaIsG_of`; `formal_law_exists`; `lgF_subst_C_mul`; `witt_teichmuller_root`, `neZero_cast`; `constantCoeff_mvExp` | `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FinalS.lean:43,61,33`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/NormLiftLeOne.lean:32`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/CoeffSubstLgFOfDegreeOne.lean:306,172`; `src/Formalism/FormalGroupWitt/FormalGroupWittProofs/WittTeichmullerRoot.lean:32,12`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/LocalComponentGL.lean:267` |
| Mathlib cited `[Lean]` | `HasEnoughRootsOfUnity.exists_primitiveRoot`; `WittVector.teichmuller`, `teichmuller_coeff_zero`, `map_teichmuller`; `WittVector.frobenius_eq_map_frobenius`; `IsPrimitiveRoot.eq_pow_of_pow_eq_one`, `IsPrimitiveRoot.map_of_injective`; `IsFractionRing.injective`; `IsLocalization.ringHom_ext`; `MvPowerSeries.subst_comp_subst_apply`, `hasSubst_of_constantCoeff_zero`, `subst_X`, `X_dvd_iff`; `PowerSeries.exp` | Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`: `Mathlib/RingTheory/RootsOfUnity/EnoughRootsOfUnity.lean`, `Mathlib/RingTheory/WittVector/Teichmuller.lean`, `Mathlib/RingTheory/WittVector/Frobenius.lean`, `Mathlib/RingTheory/RootsOfUnity/PrimitiveRoots.lean`, `Mathlib/RingTheory/Localization/FractionRing.lean`, `Mathlib/RingTheory/Localization/Defs.lean`, `Mathlib/RingTheory/MvPowerSeries/Substitution.lean`, `Mathlib/RingTheory/MvPowerSeries/Basic.lean`, `Mathlib/RingTheory/PowerSeries/Exp.lean` |
| Named inputs retained `[Lean]` / `[Open]` | the steps behind `betaIsG` (`StepII_of`, `StepH_of`, `StepIII`, `StepIV_of`, `swap_rules` read in [§8.4.17](#8417-assembling-betaisg-partial-coboundary-remainders-the-two-variable-support-test-and-the-frobenius-fixed-scalar); `zeroCondition`, `stepI`, `simeqRules`, `dworkMv`, `divDeriv`, `deIntegral`, `lawSymm`, `lemmaTwo` kept `[Lean]`); `restGc` and the Witt supply of §8.4.15; `kernel_a_one_generic`, `kernel_a_two_generic`, `kernel_b_generic`, `ea_brScale`, `ea_brNum`, `eb_brJet`, `ea_brClass`; `admitted` | as in Sections 8.4.5.1–8.4.15 |

---

### 8.4.17 Assembling `BetaIsG`: partial-coboundary remainders, the two-variable support test, and the Frobenius-fixed scalar

**Motivation [Expository].** Theorem 8.16i (`restBeta`, `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/BiadditiveSecondVariable.lean:137–153`) translated `BeProp p be` from geometric coordinates into `BetaHyp p F (inParam p be)` in logarithmic coordinates over $K_0=\mathrm{Frac}\,W(\overline{\mathbb F}_p)$ (via the coordinate bridge `inParam` of [§8.4.16](#8416-the-biadditive-supply-restbeta-from-beprop-to-the-frobenius-fixed-class-of-gser), cited here without re-proving) and handed the resulting logarithmic series to a single classification theorem, `Top.betaIsG` (`src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FinalS.lean:61–62`), assembled by `BetaIsG_of` (`src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/NormLiftLeOne.lean:32–56`). This subsection opens `BetaIsG_of` and expands in full its load-bearing remainder and assembly chain: `StepII_of` (`PartialCoboundaryLinear.lean:225–415`), `StepH_of` (`ConstantCoeffFirstTwoOfThree.lean:277–301`), `c_add_sigma_c_eq_zero : StepIII` (`:338–388`), `StepIV_of` (`:389–418`), the Frobenius identities `OddLogRelation`, `IdentityB`, `FrobExprG` (`TopsChoicePartA.lean:250–370`), and `swap_rules : SwapRules` (`ScalingSwapLemmas.lean:276–313`), while retaining the deeper analytic/formal-group suppliers `DworkMv`, `DivDeriv`, `DeIntegral`, `LawSymm`, `LemmaTwo` (and upstream `StepZero`, `StepI`, `SimeqRules`) as explicit conditional hypotheses.

Why is classifying a two-variable series $be$ that is biadditive *up to an integral exponential* (`G7.Simeq (d1 F be) 0` and `G7.Simeq (d1 F (swap2 be)) 0`) harder than classifying an honestly biadditive series? If $\mathrm{d1}\,F\,H=0$ and $\mathrm{d1}\,F\,(\mathrm{swap2}\,H)=0$, then $H$ is a scalar multiple $\beta\,\ell(X_0)\ell(X_1)$. Under `G7.Simeq`, however, $\exp(\mathrm{d1}\,F\,G)$ is merely integral; by Dwork's multivariable criterion (`DworkMv`), this means that the Frobenius-difference operator $\mathcal D_{p,\sigma}(\Psi):=\mathrm{frobVar}_p(\Psi^\sigma)-p\Psi$ applied to $\Psi=\mathrm{d1}\,F\,G$ has coefficients of norm at most $p^{-1}$. Dividing by $p$ introduces the normalized Dwork series $\mathrm{DeS}_{p,\sigma}(G):=p^{-1}\bigl(\mathrm{frobVar}_p(G^\sigma)-pG\bigr)$. The central obstacle is that $\mathrm{d1}\,F$ and $\mathrm{DeS}_{p,\sigma}$ *do not commute*: in the first slot of $G^\sigma$, $\mathrm{d1}\,F\,(\mathrm{frobVar}_p\,G^\sigma)$ substitutes $F(X_0,X_1)^p$, whereas $\mathrm{frobVar}_p\bigl((\mathrm{d1}\,F\,G)^\sigma\bigr)$ substitutes $F(X_0^p,X_1^p)=F(X_0,X_1)^p+p\,r$, and although the Frobenius congruence remainder $r$ is integral (`frob_congr`), $G^\sigma$ itself has unbounded $p$-adic denominators, so shifting an argument by $p\,r$ need not change $G^\sigma$ by an integral series.

Three mechanisms in the archive resolve this obstacle and assemble the Frobenius-fixed scalar:

1. *Derivative compensation and partial-coboundary remainder (`StepII_of`, `PartialCoboundaryLinear.lean:225`).* Once `StepZero` projects $be$ onto a series $G$ supported on the congruence locus `SuppOK` ($n_0,n_1\ge1$ and $n_0\equiv p n_1\pmod{p^2-1}$) and `StepI` isolates a bounded scalar $c$ for which $\partial_0 G-c\,\ell'(X_0)g_0(X_1)$ is integral (`DerivIs p G c`), subtracting $\sigma(c)\,\ell(X_0)g_0(X_1)$ from $G^\sigma$ produces an auxiliary series $\Phi$ whose $\partial_0\Phi$ *is* integral. The divided-derivative lemma (`DivDeriv`) then bounds $\Phi(F(X_0^p,X_1^p),X_2^p)-\Phi(F^p,X_2^p)$ by $p^{-1}$, while the subtracted product turns, through $g_0(T)=p^{-1}\ell(T^p)$ and $g_0(T^p)=\ell(T)-T$, into $\sigma(c)\,\mathrm{in3}(\mathrm{cob}_F(g_0))\,\ell(X_2)$ plus an integral linear-$X_2$ error controlled by `DeIntegral`.
2. *Constant-coefficient three-variable embedding and the two-variable support test (`StepH_of`, `ConstantCoeffFirstTwoOfThree.lean:277`).* Because $F(0)=0$ forces $(\mathrm{in3}\,F)(0)=0$ (`constantCoeff_first_two_of_three`), the three-variable partial coboundary $\mathrm{d1}\,F$ is well-defined and linear, sends $g_0(X_0)\ell(X_1)$ to $\mathrm{in3}(\mathrm{cob}_F(g_0))\,\ell(X_2)$, and annihilates $\ell(X_0)\ell(X_1)$. Subtracting *both* compensation products defines $\mathrm{Hser}_{p,\sigma}(G,\sigma c,\sigma c'):=\mathrm{DeS}_{p,\sigma}(G)-\sigma(c)\,g_0(X_0)\ell(X_1)-\sigma(c')\,\ell(X_0)g_0(X_1)$, whose partial coboundaries in both variables are integral (`StepII_of` on $G$ and on $\mathrm{swap2}\,G$). The two-variable coboundary classification (`LemmaTwo`) then writes $\mathrm{Hser}=\beta\,\ell(X_0)\ell(X_1)+R$ with $R$ integral, and `coeff_lg_lg_eq_zero` shows that $\ell(X_0)\ell(X_1)$ vanishes identically on the congruence locus $n_0\equiv p n_1\pmod{p^2-1}$ where $\mathrm{Hser}$ is supported, forcing $\mathrm{Hser}$ itself to be integral.
3. *Coupling the two scalars to $\sigma^2(c)=c$ and returning to `restBeta` (`StepIII`, `StepIV_of`, `BetaIsG_of`).* Along the infinite ray of bidegrees $(1,p^{2i+1})$ ($i\ge0$), `DerivIs p G c` bounds $G_{(1,p^{2i+1})}-c p^{-(i+1)}$ by $1$, while integrality of $\mathrm{Hser}_{p,\sigma}(G,\sigma c,\sigma c')$ bounds $-G_{(1,p^{2i+1})}-\sigma(c')p^{-(i+1)}$ by $1$ because $\mathrm{frobVar}_p(G^\sigma)$ vanishes at $n_0=1$. Adding the two bounds forces $\lVert(c+\sigma(c'))p^{-(i+1)}\rVert\le1$ for all $i\ge0$, hence $c+\sigma(c')=0$; applying the same argument to $\mathrm{swap2}\,G$ gives $c'+\sigma(c)=0$. Together these yield $\sigma^2(c)=c$ and $c'=-\sigma(c)$, identify $p\,\mathrm{Hser}_{p,\sigma}(G,\sigma c,-c)$ with $\mathcal D_{p,\sigma}\bigl(G-\mathrm{Gser}(p,c,\sigma c)\bigr)$ via `FrobExprG`, and hand $(c,\sigma^2 c=c,\mathrm{Simeq}\,be\,\mathrm{Gser}(p,c,\sigma c))$ back to `restBeta`.

**Worked examples [Expository].** As [§8.4.16](#8416-the-biadditive-supply-restbeta-from-beprop-to-the-frobenius-fixed-class-of-gser) Example 2 showed after revision, truncating `Gser` to a finite polynomial cannot certify the integrality of an infinite exponential series: high powers of $F$ create new $p^{-1}$ poles at degree $p^4$. Both calculations below therefore establish infinite-series statements algebraically across *all* bidegrees (using the exact identities of Lemma 8.17a and Theorem 8.17b together with `DivDeriv`, `DeIntegral`, and `DworkMv`), and then inspect individual bidegrees at $p=5$ only to display concrete rational cancellations.

1. **A nonzero Frobenius-twisted legal parameter ($c\in W(\mathbb F_{p^2})^\times$, $\sigma(c)\neq c$): all-orders verification and genuine cancellation on $X_2^p$ and $X_2^{p^2}$.** Let $p$ be an odd prime, work over $K_0=\mathrm{Frac}\,W(\overline{\mathbb F}_p)$ with Frobenius $\sigma=\sigma_K$, and fix a law $F$ with `IsLawOfLog p F`. For a concrete nonzero parameter that is genuinely twisted by $\sigma$, take $p=5$, choose $\bar\alpha\in\mathbb F_{25}\setminus\mathbb F_5$ with $\bar\alpha^2=2$ ($2$ is a quadratic nonresidue mod $5$), and let $c:=[\bar\alpha]\in W^\times$ be its Teichmüller lift. Because the Teichmüller map is multiplicative and $\sigma([\bar x])=[\bar x^p]$, we have $\lVert c\rVert=1$,
   $$\sigma(c)=[\bar\alpha^5]=[(\bar\alpha^2)^2\bar\alpha]=[4\bar\alpha]=[-1]\,[\bar\alpha]=-c\neq c,\qquad\sigma^2(c)=\sigma(-c)=-\sigma(c)=c.$$
   More generally, let $c,d\in W$ and consider the full two-variable series $B(c,d):=\mathrm{Gser}(p,c,d)=c\,\mathrm{Aser}-d\,\mathrm{Aser}'$.
   - *All-orders proof of `BetaHyp p F (B(c,σ c))` when $\sigma^2(c)=c$ (no finite truncation).* First, every monomial of $\mathrm{Aser}$ has bidegree $(p^{2i},p^{2j+1})$ ($0\le i\le j$), satisfying $p^{2i}\equiv1\equiv p^2\equiv p\cdot p^{2j+1}\pmod{p^2-1}$, and every monomial of $\mathrm{Aser}'$ has bidegree $(p^{2j+1},p^{2i})$, satisfying $p^{2j+1}\equiv p\equiv p\cdot p^{2i}\pmod{p^2-1}$. Thus `SuppOK p B(c,d)` and hence `DivAB B(c,d)` hold identically, and for every $\zeta\in K_0$ with $\zeta^{p^2-1}=1$ we have $\zeta^{n_0}=(\zeta^p)^{n_1}$ on the entire support, so $B(c,d)(\zeta X_0,X_1)-B(c,d)(X_0,\zeta^p X_1)=0$ identically (`Simeq` holds by reflexivity). Next set $G_2:=\mathrm{swap2}\,B(c,\sigma c)=c\,\mathrm{Aser}'-\sigma(c)\,\mathrm{Aser}=\mathrm{Gser}(p,-\sigma c,-c)$ and $\Psi:=\mathrm{d1}\,F\,G_2$. Since $\sigma^2(c)=c$, we have $G_2^\sigma=\mathrm{Gser}(p,-c,-\sigma c)$, and `FrobExprG` (Lemma 8.17a(2)) gives the exact all-orders identity
     $$\mathrm{DeS}_{p,\sigma}(G_2)=-c\,g_0(X_0)\ell(X_1)+\sigma(c)\,\ell(X_0)g_0(X_1),$$
     so $\mathrm{d1}\,F\,(\mathrm{DeS}_{p,\sigma}\,G_2)=-c\,\mathrm{in3}(\mathrm{cob}_F(g_0))\,\ell(X_2)$ because $\mathrm{cob}_F(\ell)=0$. Substituting this into the exact ring identity `key` of Theorem 8.17b (Step 5 below, applied to $G_2$ with scalar $c_2=-\sigma(c)$, so $\sigma(c_2)=-c$) cancels $\mathrm{d1}\,F\,(\mathrm{DeS}_{p,\sigma}\,G_2)-\sigma(c_2)\,\mathrm{in3}(\mathrm{cob}_F(g_0))\,\ell(X_2)$ identically and leaves, across *all* three-variable monomials at once,
     $$\mathcal D_{p,\sigma}(\Psi)=\Psi^\sigma(X^p)-p\Psi(X)=-p c\,\mathrm{in3}(\mathrm{cob}_F(g_0))\,X_2+\Bigl(\Phi_2\bigl(F(X_0^p,X_1^p),X_2^p\bigr)-\Phi_2\bigl(F(X_0,X_1)^p,X_2^p\bigr)\Bigr),$$
     where $\Phi_2:=G_2^\sigma+c\,\ell(X_0)g_0(X_1)$. Using $\ell(X_0)g_0(X_1)=\sum_{i,j\ge0}p^{-(i+j+1)}X_0^{p^{2i}}X_1^{p^{2j+1}}$ to subtract the $i\le j$ triangle $\mathrm{Aser}$, only the strict lower triangle $i>j$ survives:
     $$\Phi_2(X_0,X_1)=c\sum_{i>j\ge0}p^{-(i+j+1)}X_0^{p^{2i}}X_1^{p^{2j+1}}+\sigma(c)\sum_{0\le i\le j}p^{-(i+j+1)}X_0^{p^{2j+1}}X_1^{p^{2i}}.$$
     Differentiating term by term with respect to $X_0$ multiplies the two coefficients by $p^{2i}$ and $p^{2j+1}$, giving
     $$\partial_0\Phi_2(X_0,X_1)=c\sum_{i>j\ge0}p^{i-j-1}X_0^{p^{2i}-1}X_1^{p^{2j+1}}+\sigma(c)\sum_{0\le i\le j}p^{j-i}X_0^{p^{2j+1}-1}X_1^{p^{2i}}.$$
     Because $i>j\implies i-j-1\ge0$ and $i\le j\implies j-i\ge0$, *every* coefficient of $\partial_0\Phi_2$ has norm $\le1$! Writing $F(X_0^p,X_1^p)=F(X_0,X_1)^p+p\,r$ with $r$ integral (Lemma 8.17a(4), using $F^\sigma=F$ from `LawSymm`), `DivDeriv` bounds every coefficient of the $\Phi_2$-difference by $p^{-1}$, while `DeIntegral` bounds $-p c\,\mathrm{in3}(\mathrm{cob}_F(g_0))\,X_2$ by $p^{-1}$. Hence `DworkMv` proves `Integral (mvExp Ψ)`, i.e. `Simeq (d1 F (swap2 B(c,σ c))) 0` across all degrees, and applying the same argument to $(-d,-c)=(-\sigma c,-c)$ proves `Simeq (d1 F B(c,σ c)) 0`.
   - *Exact all-orders cancellation on the $X_2^p$-block.* Keep $c,d\in W$ general in $G_2=\mathrm{swap2}\,B(c,d)=c\,\mathrm{Aser}'-d\,\mathrm{Aser}$ to see how both relations $d=\sigma(c)$ and $c=\sigma(d)$ emerge. The $X_1^1$- and $X_1^p$-slices of $G_2$ are $[G_2]_{X_1^1}=c\sum_{j\ge0}p^{-(j+1)}X_0^{p^{2j+1}}=c\,g_0(X_0)$ ($i=0$, all $j\ge0$) and $[G_2]_{X_1^p}=-\frac dp X_0$ ($i=j=0$). Therefore $[\Psi]_{X_2^1}=c\,\mathrm{cob}_F(g_0)(X_0,X_1)$ and $[\Psi]_{X_2^p}=-\frac dp\bigl(F(X_0,X_1)-X_0-X_1\bigr)$, so the complete $X_2^p$-coefficient of $\mathcal D_{p,\sigma}(\Psi)$ is
     $$\bigl[\mathcal D_{p,\sigma}(\Psi)\bigr]_{X_2^p}=\sigma(c)\,\mathrm{cob}_F(g_0)(X_0^p,X_1^p)+d\bigl(F(X_0,X_1)-X_0-X_1\bigr).$$
     By Lemma 8.17a(1) ($g_0(T^p)=\ell(T)-T$) and $\mathrm{cob}_F(\ell)=0$, we have $g_0(F^p)-g_0(X_0^p)-g_0(X_1^p)=-(F-X_0-X_1)$, hence across *all* $(X_0,X_1)$-bidegrees simultaneously:
     $$\bigl[\mathcal D_{p,\sigma}(\Psi)\bigr]_{X_2^p}=\bigl(d-\sigma(c)\bigr)\bigl(F(X_0,X_1)-X_0-X_1\bigr)+\sigma(c)\Bigl(g_0\bigl(F(X_0^p,X_1^p)\bigr)-g_0\bigl(F(X_0,X_1)^p\bigr)\Bigr).$$
     Since $g_0'(T)=\sum_{j\ge0}p^j T^{p^{2j+1}-1}$ has integral coefficients, `DivDeriv` bounds the second term by $p^{-1}$ in every bidegree; when $d=\sigma(c)$ (so $d=-c$ for $c=[\bar\alpha]$ at $p=5$), the first term vanishes identically! We also see explicitly what cured the degree-$p^4$ pole of [§8.4.16](#8416-the-biadditive-supply-restbeta-from-beprop-to-the-frobenius-fixed-class-of-gser) Example 2: at $p=5$ and $(X_0,X_1)$-bidegree $(500,125)$, the $j=0$ corner $\frac{\sigma(c)}5 F(X_0^5,X_1^5)^5$ has coefficient $\frac{\sigma(c)}5(-456{,}399{,}286{,}548{,}026{,}668{,}640{,}494{,}178{,}126)$ of $5$-adic valuation $-1$, and the $j=1$ term $\frac{c}{25}X_0^{125}X_1$ ($i=0,j=1$ of $c\,\mathrm{Aser}'$) supplies $+\frac{\sigma(c)}{25}\binom{125}{25}$ in $\Psi^\sigma(X^5)$, summing in $\sigma(c)\,\mathrm{cob}_F(g_0)(X_0^5,X_1^5)$ to the exact integer $-91{,}274{,}655{,}115{,}943{,}794{,}520{,}400{,}599{,}125\,\sigma(c)$ of valuation $v_5=3\ge0$ (`example-check.log`), before $+d\,[F]_{500,125}$ brings the total valuation above $1$.
   - *Exact all-orders cancellation on the $X_2^{p^2}$-block.* In $G_2=c\,\mathrm{Aser}'-d\,\mathrm{Aser}$, the $X_1^{p^2}$-slice comes from $i=1$, $j\ge1$ of $c\,\mathrm{Aser}'$:
     $$[G_2]_{X_1^{p^2}}=c\sum_{j\ge1}p^{-(j+2)}X_0^{p^{2j+1}}=\frac cp\Bigl(g_0(X_0)-\frac1p X_0^p\Bigr),$$
     whose leading monomial ($i=j=1$) is $+\frac{c}{p^3}X_0^{p^3}X_1^{p^2}$ (denominator $p^3$, not $p^2$). Pairing the Frobenius image of $[\Psi]_{X_2^p}$ against $-p\,[\Psi]_{X_2^{p^2}}$ gives
     $$\bigl[\mathcal D_{p,\sigma}(\Psi)\bigr]_{X_2^{p^2}}=-\frac{\sigma(d)}p\bigl(F(X_0^p,X_1^p)-X_0^p-X_1^p\bigr)-c\,\mathrm{cob}_F(g_0)(X_0,X_1)+\frac cp\bigl(F(X_0,X_1)^p-X_0^p-X_1^p\bigr).$$
     Now apply the `StepII_of` coboundary identity (`hδ`, Step 4 of Theorem 8.17b below): writing $\ell(T)=T+p\,h_1(T)$ with $h_1(T):=\sum_{i\ge1}p^{-(i+1)}T^{p^{2i}}$, we have
     $$\mathrm{cob}_F(g_0)(X_0,X_1)=\frac1p\Bigl(\ell\bigl(F(X_0,X_1)^p\bigr)-\ell\bigl(F(X_0^p,X_1^p)\bigr)\Bigr)=\frac1p\bigl(F(X_0,X_1)^p-F(X_0^p,X_1^p)\bigr)-\Bigl(h_1\bigl(F(X_0^p,X_1^p)\bigr)-h_1\bigl(F(X_0,X_1)^p\bigr)\Bigr).$$
     Substituting this into $[\mathcal D_{p,\sigma}(\Psi)]_{X_2^{p^2}}$ cancels $\frac cp F(X_0,X_1)^p$ identically and yields, across *all* $(X_0,X_1)$-bidegrees:
     $$\bigl[\mathcal D_{p,\sigma}(\Psi)\bigr]_{X_2^{p^2}}=\frac{c-\sigma(d)}p\bigl(F(X_0^p,X_1^p)-X_0^p-X_1^p\bigr)+c\Bigl(h_1\bigl(F(X_0^p,X_1^p)\bigr)-h_1\bigl(F(X_0,X_1)^p\bigr)\Bigr).$$
     Because $h_1'(T)=\sum_{i\ge1}p^{i-1}T^{p^{2i}-1}\in\mathbb Z[[T]]$ has integral coefficients, `DivDeriv` bounds the second term by $p^{-1}$ everywhere! For the legal twisted choice $d=\sigma(c)$ with $\sigma^2(c)=c$ (at $p=5$, $c=[\bar\alpha]$: $d=-c$ and $\sigma(d)=\sigma(-c)=c$), the numerator $c-\sigma(d)=c-\sigma^2(c)$ vanishes identically, so the entire infinite $X_2^{p^2}$-block has norm $\le p^{-1}$. At $p=5$ and $X_0^{100}X_1^{25}X_2^{25}$, for instance, $-\frac{\sigma(d)}5(F(X_0^5,X_1^5)-X_0^5-X_1^5)$ contributes $+\frac{10626}5\sigma(d)$ ($v_5=-1$) and the $(i,j)=(1,1)$ monomial $+\frac{c}{125}X_0^{125}X_1^{25}$ contributes $-\frac{\binom{125}{25}}{25}c=-\frac{26{,}010{,}968{,}307{,}696{,}038{,}491{,}182{,}501}5 c$ ($v_5=-1$); at $\sigma(d)=c$ their sum is $-5{,}202{,}193{,}661{,}539{,}207{,}698{,}234{,}375\,c$, an integer of $5$-adic valuation $v_5=6\ge1$ (`example-check.log`). Conversely, if $c=[\bar\gamma]$ with $\bar\gamma\in\mathbb F_{p^3}\setminus\mathbb F_p$ and $d=\sigma(c)$, then the *entire* infinite $X_2^p$-block still passes ($d-\sigma(c)=0$), whereas $\lVert c-\sigma^2(c)\rVert=1$ gives $[\mathcal D_{p,\sigma}(\Psi)]_{X_2^{p^2}}$ norm $p>1$ (valuation $-1$) at $X_0^{p^2(p-1)}X_1^{p^2}X_2^{p^2}$, showing directly why $X_2^{p^2}$ enforces $\sigma^2(c)=c$. Finally, running `BetaIsG_of` on $B(c,\sigma c)$ recovers `StepI` scalars $c$ on $B$ and $c'=-\sigma(c)$ on $\mathrm{swap2}\,B$ ($=+c$ for $c=[\bar\alpha]$ at $p=5$), `StepIII` relations $c+\sigma(c')=0$ and $c'+\sigma(c)=0$, and $\mathrm{Hser}_{p,\sigma}(B,\sigma c,-c)=0$.

2. **Deleting one classification antecedent (dropping second-variable biadditivity `Simeq (d1 F (swap2 be)) 0`): disjoint supports on $X_2^p$ and $X_2^{p^2}$ and non-existence of $c$.** Fix $c_0\in W^\times$ ($\lVert c_0\rVert=1$) and set
   $$be_{\mathrm{one}}:=\frac{c_0}p\,\ell(X_0)\,X_1^p=\sum_{i\ge0}\frac{c_0}{p^{i+1}}X_0^{p^{2i}}X_1^p.$$
   - *Every other antecedent of `BetaIsG` holds across all degrees.* Each nonzero coefficient sits at $(n_0,n_1)=(p^{2i},p)$ with $n_0,n_1\ge1$ and $n_0\equiv1\equiv p^2=p n_1\pmod{p^2-1}$, so `SuppOK p be_one` and `DivAB be_one` hold. For $\zeta\in K_0$ with $\zeta^{p^2-1}=1$, $\ell(\zeta X_0)=\zeta\,\ell(X_0)$ and $(\zeta^p X_1)^p=\zeta^{p^2}X_1^p=\zeta X_1^p$, so $be_{\mathrm{one}}(\zeta X_0,X_1)=be_{\mathrm{one}}(X_0,\zeta^p X_1)$ identically (`conj` holds). And by Lemma 8.17c(1) (`partial_coboundary_product`),
     $$\mathrm{d1}\,F\,be_{\mathrm{one}}=\frac{c_0}p\,\mathrm{in3}\bigl(\mathrm{cob}_F(\ell)\bigr)\,X_2^p=0$$
     identically because $\mathrm{cob}_F(\ell)=0$, so $\exp(\mathrm{d1}\,F\,be_{\mathrm{one}})=1$ is integral (`Simeq (d1 F be_one) 0` holds without truncation). Only the third conjunct `Simeq (d1 F (swap2 be_one)) 0` of `BetaHyp` has been deleted.
   - *Zero cancellation on $X_2^p$ and $X_2^{p^2}$ in the deleted variable, and where `StepH` breaks.* Here $\mathrm{swap2}\,be_{\mathrm{one}}=\frac{c_0}p X_0^p\,\ell(X_1)$, so
     $$\Psi_{\mathrm{one}}:=\mathrm{d1}\,F\,(\mathrm{swap2}\,be_{\mathrm{one}})=\frac{c_0}p\bigl(F(X_0,X_1)^p-X_0^p-X_1^p\bigr)\,\ell(X_2)=\sum_{i\ge0}\frac{c_0}{p^{i+1}}\bigl(F^p-X_0^p-X_1^p\bigr)\,X_2^{p^{2i}}.$$
     In $\mathcal D_{p,\sigma}(\Psi_{\mathrm{one}})=\Psi_{\mathrm{one}}^\sigma(X^p)-p\Psi_{\mathrm{one}}(X)$, the first term $\Psi_{\mathrm{one}}^\sigma(X^p)$ is supported exclusively on odd powers $X_2^{p^{2i+1}}$ while $-p\Psi_{\mathrm{one}}(X)$ is supported exclusively on even powers $X_2^{p^{2i}}$. Their supports are *disjoint*, so neither $X_2^p$ nor $X_2^{p^2}$ receives a cancelling partner:
     - at $X_2^p$ ($i=0$ of $\Psi_{\mathrm{one}}^\sigma(X^p)$), $[\mathcal D_{p,\sigma}(\Psi_{\mathrm{one}})]_{X_2^p}=\frac{\sigma(c_0)}p\bigl(F(X_0^p,X_1^p)^p-X_0^{p^2}-X_1^{p^2}\bigr)$ has coefficient $\sigma(c_0)$ of norm $1>p^{-1}$ at $X_0^{p(p-1)}X_1^p$ (since $\binom p1/p=1$) and norm $p>1$ (valuation $-1$) at $X_0^{p^3(p-1)}X_1^{p^3}$;
     - at $X_2^{p^2}$ ($i=1$ of $-p\Psi_{\mathrm{one}}(X)$), $[\mathcal D_{p,\sigma}(\Psi_{\mathrm{one}})]_{X_2^{p^2}}=-\frac{c_0}p\bigl(F(X_0,X_1)^p-X_0^p-X_1^p\bigr)$ has coefficient $-c_0$ of norm $1>p^{-1}$ at $X_0^{p-1}X_1$ and norm $p>1$ (valuation $-1$) at $X_0^{p^2(p-1)}X_1^{p^2}$.
     Inside the classification chain, $\mathrm{DeS}_{p,\sigma}(be_{\mathrm{one}})=\sigma(c_0)\,g_0(X_0)X_1^{p^2}-\frac{c_0}p\ell(X_0)X_1^p$, so for any bounded $\gamma,\gamma'\in K_0$ with $\lVert\gamma'\rVert\le1$, $\mathrm{Hser}_{p,\sigma}(be_{\mathrm{one}},\gamma,\gamma')$ has coefficient $-\frac{c_0+\gamma'}p$ at $(1,p)$ and $-\frac{\gamma'}{p^2}$ at $(1,p^3)$: bounding the first by $1$ forces $\lVert c_0+\gamma'\rVert\le p^{-1}$, hence $\lVert\gamma'\rVert=\lVert c_0\rVert=1$, which gives the $(1,p^3)$-coefficient norm $p^2>1$, so `StepH` fails.
   - *Failure of the conclusion of `BetaIsG` for every $c$ (proved without truncation or `DworkMv`).* Suppose $c\in K_0$ satisfies $\lVert c\rVert\le1$, $\sigma^2(c)=c$, and `Integral (mvExp Δ)` for $\Delta:=be_{\mathrm{one}}-\mathrm{Gser}(p,c,\sigma c)$. Every nonzero monomial of $\Delta$ has $X_1$-exponent at least $1$, so in $\exp(\Delta)=\sum_{k\ge0}\Delta^k/k!$ any monomial with $X_1$-exponent $1$ receives a nonzero contribution only from $k=1$. At every bidegree $(p^{2j+1},1)$ ($j\ge0$), $be_{\mathrm{one}}$ has coefficient $0$ (its $X_1$-exponent is $p>1$), so $\mathrm{coeff}_{(p^{2j+1},1)}(\exp\Delta)=\mathrm{coeff}_{(p^{2j+1},1)}(-\mathrm{Gser}(p,c,\sigma c))=\sigma(c)\,p^{-(j+1)}$. Integrality at all $j\ge0$ gives $\lVert\sigma(c)\,p^{-(j+1)}\rVert\le1$ for every $j\ge0$, hence $\sigma(c)=0$ (`eq_zero_of_div`, Proposition 8.17e(1)) and therefore $c=\sigma^2(c)=0$. Substituting $c=0$ leaves $\Delta=be_{\mathrm{one}}$, and since every monomial of $be_{\mathrm{one}}$ has total degree $\ge p+1$, the $(1,p)$-coefficient of $\exp(be_{\mathrm{one}})$ comes solely from $k=1$ and equals $c_0/p$, of norm $p>1$. Thus no $c$ exists, and `BetaIsG` is sharp with respect to second-variable biadditivity (and, by applying $\mathrm{swap2}$, with respect to first-variable biadditivity as well).

**Definitions and exact declaration check [Lean, read].** Throughout this subsection $K$ is a field (or ultrametric normed field of characteristic zero) in namespace `Formalism.InvariantFactorPaths.G7`. Note the conjugation convention: $\sigma:K\to K$ is a ring endomorphism satisfying the Frobenius-lift congruence $\lVert\sigma(a)-a^p\rVert\le p^{-1}$ on the closed unit ball (`UnrOK`), instantiated in `restBeta` at $K_0=\mathrm{Frac}\,W(\overline{\mathbb F}_p)$ by the arithmetic Witt Frobenius $\sigma_K$ ($\sigma_W([x])=[x^p]$); on the $\sigma^2$-fixed quadratic subextension, $\sigma$ is the nontrivial Galois involution playing the local $p$-adic role of quadratic conjugation, never archimedean complex conjugation.

1. *Auxiliary series and operators (`OddLogRelation.lean:13–36`; `FirstDeriv.lean:17–36`; `LocalComponentGL.lean:22`).*
   - `at1 x f = PowerSeries.subst (X x) f` embeds a one-variable power series $f\in K[[T]]$ in variable $X_x$; `frobVar p f = MvPowerSeries.subst (fun i => X i ^ p) f` substitutes $X_i\mapsto X_i^p$ without twisting coefficients.
   - `lgF K p` is $\ell(T)=\sum_{j\ge0}p^{-j}T^{p^{2j}}$ and `g0F K p` is $g_0(T)=\sum_{j\ge0}p^{-(j+1)}T^{p^{2j+1}}$; `Aser K p` is $\sum_{0\le i\le j}p^{-(i+j+1)}X_0^{p^{2i}}X_1^{p^{2j+1}}$, `Aser' K p` swaps the two exponents, and `Gser p c c' = C c * Aser K p - C c' * Aser' K p`.
   - `SuppOK p G`: for every $n\in\mathbb N^2$ with $\mathrm{coeff}_n(G)\neq0$, $1\le n_0$, $1\le n_1$, and $n_0\equiv p n_1\pmod{p^2-1}$.
   - `fLin G`: the one-variable series $\sum_{j\ge0}\mathrm{coeff}_{(1,j)}(G)\,T^j$.
   - `DeS p σ G = C p⁻¹ * (frobVar p (map σ G) - C p * G)` and
     $$\mathrm{Hser}_{p,\sigma}(G,\gamma,\gamma')=\mathrm{DeS}_{p,\sigma}(G)-\gamma\,g_0(X_0)\ell(X_1)-\gamma'\,\ell(X_0)g_0(X_1)$$
     (`Hser p σ G γ γ'`, `:28–31`, written with `at1 0` and `at1 1`).
   - `DerivIs p G c`: `Integral (pderiv 0 G - C c * (at1 0 (derivative (lgF K p)) * at1 1 (g0F K p)))`, i.e. $\partial_0 G-c\,\ell'(X_0)g_0(X_1)$ has all coefficients of norm $\le1$. `Bd c f` means $\forall n,\ \lVert\mathrm{coeff}_n(f)\rVert\le c$ (`Integral f` is `Bd 1 f`).
2. *Named upstream hypotheses retained at `[Lean]` (`CyclicPowerClassOfExpEquiv.lean:13–33`; `IsLawOfLog.lean:50–87`; `FirstDeriv.lean:39–86`).*
   - `DworkMv`: for finite $\iota$, $p$ prime, $\lVert p\rVert=p^{-1}$, $\lVert\sigma(a)-a^p\rVert\le p^{-1}$ on $\lVert a\rVert\le1$, and $\Psi\in K[[X_\iota]]$ with $\Psi(0)=0$, `Integral (mvExp Ψ)` holds iff `Bd p⁻¹ (frobVar p (map σ Ψ) - C p * Ψ)`.
   - `DivDeriv`: for finite $\iota$, $p$ prime, $\lVert p\rVert=p^{-1}$, slot $x\in\iota$, $\Phi\in K[[X_\iota]]$ with `Integral (pderiv x Φ)`, zero-constant-term integral series $\varphi_i,Y\in K[[X_\kappa]]$, updating $\varphi_x$ to $\varphi_x+p Y$ satisfies `Bd p⁻¹ (subst (update φ x (φ x + C p * Y)) Φ - subst φ Φ)`.
   - `DeIntegral`: under the same norm and Frobenius-lift hypotheses on $(K,p,\sigma)$, `IsLawOfLog p F` implies `Integral (cob F (g0F K p))`.
   - `LawSymm`: for $p$ prime, $\lVert p\rVert=p^{-1}$, and `IsLawOfLog p F`, (i) `map σ F = F` for *every* ring endomorphism $\sigma:K\to K$, (ii) $F(\zeta X_0,\zeta X_1)=\zeta F(X_0,X_1)$ for $\zeta^{p^2-1}=1$, (iii) linear coefficients of $F$ equal $1$, and (iv) $F(X_0,0)=X_0$.
   - `LemmaTwo` (built from `LemmaOne`): over a complete ultrametric field $K$ of characteristic zero with `UnrOK K p σ` and `IsLawOfLog p F`, if `DivAB H`, `Integral (d1 F H)`, and `Integral (d1 F (swap2 H))`, then $H=\beta\,\ell(X_0)\ell(X_1)+R$ for some $\beta\in K$ and integral $R$.
   - `StepZero`, `StepI`, `SimeqRules`: `StepZero` averages $be$ over $(X_0,X_1)\mapsto(\zeta^k X_0,\zeta^{-pk}X_1)$ ($0\le k<p^2-1$) to produce $G$ with `SuppOK p G`, `Simeq G be`, `Simeq (d1 F G) 0`, and `Simeq (d1 F (swap2 G)) 0`; `StepI` extracts $c\in K$ with $\lVert c\rVert\le1$ and `DerivIs p G c` from `SuppOK p G` and the two `Simeq` conditions; `SimeqRules` states reflexivity, symmetry, transitivity, additivity, and integral substitution invariance of `G7.Simeq`.
3. *Load-bearing propositions proved here (`[Lean, read]`).* `OddLogRelation`, `IdentityB`, `FrobExprG` (`OddLogRelation.lean:37–56`), `SwapRules` (`FirstDeriv.lean:114–120`), `StepII` (`:88–95`), `StepH` (`:97–106`), `StepIII` (`:108–112`), `StepIV` (`:121–125`), and `BetaIsG` (`IsLawOfLog.lean:98–103`), wired in `Top.betaIsG := BetaIsG_of zeroCondition stepI stepII stepH stepIII stepIV swapRules simeqRules` (`FinalS.lean:61–62`). Three interface facts stand out in the source: (a) `[CompleteSpace K]` is absent from `StepII`, `StepIII`, and `StepIV`, entering `BetaIsG_of` solely through `StepI` and `StepH` (where `LemmaOne`/`LemmaTwo` take limits in $K$); (b) `StepH_of` accepts `(_hL : LawSymm)` at `ConstantCoeffFirstTwoOfThree.lean:277` and never uses it, and `StepII_of` similarly discards `DivAB G` at `PartialCoboundaryLinear.lean:226` while `StepIII` discards $\lVert c\rVert\le1,\lVert c'\rVert\le1$ at `ConstantCoeffFirstTwoOfThree.lean:339`; (c) every proof body expanded in this subsection weakens $2<p$ from `UnrOK` immediately to $2\le p$ or `p.Prime`.

**Lemma 8.17a (Frobenius identities of `lgF`, `g0F`, `Gser`, `swap2`, and integral series) [Lean, read].**

1. *(`g_zero_relation_holds : OddLogRelation`, `TopsChoicePartA.lean:250–306`; substituted forms `subst_g_zero_eq_log`, `subst_pow_g_zero`, `PartialCoboundaryLinear.lean:106–125`) For $2\le p$ and $(p:K)\neq0$, $g_0(T)=p^{-1}\ell(T^p)$ and $g_0(T^p)=\ell(T)-T$; hence for every $a\in K[[X_\iota]]$ with $a(0)=0$, $g_0(a)=p^{-1}\ell(a^p)$ and $g_0(a^p)=\ell(a)-a$.*
2. *(`identity_b : IdentityB` and `frobenius_expression_g : FrobExprG`, `TopsChoicePartA.lean:307–370`) For $2\le p$, $(p:K)\neq0$, and $c,c'\in K$,*
   $$\begin{aligned}
   \mathrm{frobVar}_p(\mathrm{Aser})&=p\bigl(g_0(X_0)\ell(X_1)-\mathrm{Aser}'\bigr), &
   \mathrm{frobVar}_p(\mathrm{Aser}')&=p\bigl(\ell(X_0)g_0(X_1)-\mathrm{Aser}\bigr),\\
   \mathrm{frobVar}_p\bigl(\mathrm{Gser}(p,c',c)\bigr)-p\,\mathrm{Gser}(p,c,c')&=p\bigl(c'\,g_0(X_0)\ell(X_1)-c\,\ell(X_0)g_0(X_1)\bigr).
   \end{aligned}$$
3. *(`swap_rules : SwapRules`, `ScalingSwapLemmas.lean:276–313`) For $2\le p$, $\mathrm{swap2}$ is an involution, preserves `SuppOK p`, `DivAB`, and `Integral`, commutes with $\mathrm{DeS}_{p,\sigma}$, and satisfies $\mathrm{Hser}_{p,\sigma}(\mathrm{swap2}\,G,\gamma',\gamma)=\mathrm{swap2}\bigl(\mathrm{Hser}_{p,\sigma}(G,\gamma,\gamma')\bigr)$.*
4. *(`frob_congr`, `LocalComponentGL.lean:186–260`, conditional on the binomial identity `add_pow_prime_eq` and `Low` degree-truncation lemmas `[Lean]`) For finite $\iota$, $p$ prime, $\lVert p\rVert=p^{-1}$, $\lVert\sigma(a)-a^p\rVert\le p^{-1}$ on $\lVert a\rVert\le1$, and any integral $f\in K[[X_\iota]]$, `Bd p⁻¹ (f ^ p - frobVar p (map σ f))`.*

*Proof.* (1) Rewrite $T\mapsto T^p$ as `PowerSeries.expand p` (`:253`). At $n=p(p^2)^j$, $\mathrm{coeff}_n(g_0)=p^{-(j+1)}=p^{-1}\mathrm{coeff}_{(p^2)^j}(\ell)$ by uniqueness of exponents (`powq_inj`, `ppowq_inj`, `:109–169,257–260`), and off that set both sides vanish (`:261–273`). For the second identity (`:274–305`), at $n=(p^2)^0=1$ we have $p\nmid 1$, so $\mathrm{coeff}_1(g_0(T^p))=0=1-1=\mathrm{coeff}_1(\ell-T)$; at $n=(p^2)^{k+1}=p\cdot p(p^2)^k$, $\mathrm{coeff}_n(g_0(T^p))=\mathrm{coeff}_{p(p^2)^k}(g_0)=p^{-(k+1)}=\mathrm{coeff}_n(\ell-T)$; elsewhere both vanish. Substituting $a$ (`subst_comp_subst_apply` with `HasSubst.X_pow`, `PartialCoboundaryLinear.lean:110–124`) gives the multivariable forms.

(2) Fix $x\neq y$ in $\mathrm{Fin}\,2$ (`frobVar_AA_eq`, `TopsChoicePartA.lean:307–354`). A bidegree $n$ can appear on either side of $\mathrm{frobVar}_p(\mathrm{AA}_{x,y})=p\bigl(g_0(X_x)\ell(X_y)-\mathrm{AA}_{y,x}\bigr)$ only when $(n_x,n_y)=\bigl(p(p^2)^a,(p^2)^b\bigr)$ (`:313,340–353`). At such $n$, $\mathrm{coeff}_n(g_0(X_x)\ell(X_y))=p^{-(a+1)}p^{-b}=p^{-(a+b+1)}$ (`coeff_product_single_variables`, `:60–89,315`). If $b\le a$ (`:316–328`), then $\mathrm{frobVar}_p(\mathrm{AA}_{x,y})$ vanishes at $n$ (its $n_y$-exponents have the shape $(p^2)^{j+1}$ with $a\le j$, forcing $b=j+1>a$), while $\mathrm{coeff}_n(\mathrm{AA}_{y,x})=p^{-(b+a+1)}$ cancels $g_0(X_x)\ell(X_y)$ to $0$. If $b>a$ (`:329–339`), write $b=b'+1$ with $a\le b'$; then $\mathrm{AA}_{y,x}$ vanishes at $n$, while $\mathrm{coeff}_n(\mathrm{frobVar}_p\,\mathrm{AA}_{x,y})=p^{-(a+b'+1)}=p\cdot p^{-(a+b+1)}$. Taking $(x,y)=(0,1)$ and $(1,0)$ gives `IdentityB` (`:355–360`), and expanding $\mathrm{Gser}(p,c',c)=c'\,\mathrm{Aser}-c\,\mathrm{Aser}'$ by linearity of `expand p` gives `FrobExprG` (`:362–370`).

(3) Viewing $\mathrm{swap2}$ as `MvPowerSeries.rename (Equiv.swap 0 1)` (`ScalingSwapLemmas.lean:28–48`) gives $\mathrm{coeff}_n(\mathrm{swap2}\,G)=\mathrm{coeff}_{(n_1,n_0)}(G)$, from which involution, `DivAB`, and `Integral` are immediate (`:280–286,301–308`). For `SuppOK` (`:287–300`), if $n_1\equiv p n_0\pmod{p^2-1}$, then using $p^2=1+(p^2-1)\equiv1\pmod{p^2-1}$ gives $n_0\equiv p^2 n_0=p(p n_0)\equiv p n_1\pmod{p^2-1}$. Finally, $\mathrm{swap2}$ commutes with `map σ` and `frobVar p` (`:59–85`), hence with $\mathrm{DeS}_{p,\sigma}$, and swaps $g_0(X_0)\ell(X_1)$ with $\ell(X_0)g_0(X_1)$ (`swap_two_single_mul`, `:75–80`), giving $\mathrm{Hser}_{p,\sigma}(\mathrm{swap2}\,G,\gamma',\gamma)=\mathrm{swap2}(\mathrm{Hser}_{p,\sigma}(G,\gamma,\gamma'))$ (`:309–312`).

(4) Write `PhiH hp σ f := frobVar p (map σ f)` (`LocalComponentGL.lean:159–166`), a ring homomorphism. For a single integral monomial $c X^a$ ($\lVert c\rVert\le1$), $(c X^a)^p-\mathrm{PhiH}(c X^a)=(c^p-\sigma(c))X^{p a}$ has `Bd p⁻¹` by the Frobenius-lift hypothesis (`frob_monomial`, `:186–199`). If $x,y$ are integral and satisfy the bound, $(x+y)^p-\mathrm{PhiH}(x+y)=(x^p-\mathrm{PhiH}\,x)+(y^p-\mathrm{PhiH}\,y)+p\,x y\sum_{0<k<p}(\binom pk/p)x^{k-1}y^{p-k-1}$ also has `Bd p⁻¹` by the ultrametric maximum inequality and $\lVert p\rVert=p^{-1}$ (`frob_add`, `:201–215`), so finite sums of integral monomials satisfy `Bd p⁻¹` (`frob_finset`, `:217–238`). For an arbitrary integral series $f$ and multi-index $n$, truncate $f$ to total degree $<\deg(n)+1$ (`truncD (n.degree + 1) f`, `:86–102`): both $f^p-(\mathrm{truncD}\,f)^p$ (divisible by $f-\mathrm{truncD}\,f$) and $\mathrm{PhiH}(f-\mathrm{truncD}\,f)$ vanish at $n$, reducing $\mathrm{coeff}_n(f^p-\mathrm{PhiH}\,f)$ to the finite polynomial $\mathrm{truncD}\,f$ (`:239–260`). $\square$

**Theorem 8.17b (from partial-derivative remainder to partial-coboundary remainder: `StepII_of`) [Lean, read].** *Assume `DworkMv`, `DivDeriv`, `DeIntegral`, and `LawSymm`. Let $K$ be an ultrametric normed field of characteristic zero with `UnrOK K p σ`, let $F\in K[[X_0,X_1]]$ satisfy `IsLawOfLog p F`, let $G\in K[[X_0,X_1]]$ satisfy `DivAB G` and `G7.Simeq (d1 F G) 0`, and let $c\in K$ satisfy $\lVert c\rVert\le1$ and `DerivIs p G c`. Then*
$$\mathrm{Integral}\Bigl(\mathrm{d1}\,F\,\bigl(\mathrm{DeS}_{p,\sigma}(G)\bigr)-\sigma(c)\,\mathrm{in3}\bigl(\mathrm{cob}_F(g_0)\bigr)\,\ell(X_2)\Bigr).$$
`src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/PartialCoboundaryLinear.lean:225–415`.

*Proof.* Unpack `UnrOK` (`:227`) to get $p$ prime, $\lVert p\rVert=p^{-1}$, and $\lVert\sigma(a)-a^p\rVert\le p^{-1}$ for $\lVert a\rVert\le1$ (the `DivAB G` hypothesis is introduced as `_` at `:226` and not used). Since $\lVert p\rVert=p^{-1}>0$, $(p:K)\neq0$ and $\lVert p^{-1}\rVert=p$, so multiplying any series satisfying `Bd p⁻¹` by $p^{-1}$ produces an integral series (`hscale`, `:234–245`).

1. *Frobenius invariance of $F$ and the integral perturbation $r$* (`:228–294`). By `LawSymm`, $\mathrm{map}\,\sigma\,F=F$ (`hσF`, `:228`), and by `DeIntegral`, $\mathrm{cob}_F(g_0)$ is integral (`hδi`, `:229`). Set $A:=\mathrm{in3}\,F=F(X_0,X_1)\in K[[X_0,X_1,X_2]]$. Because $X_0,X_1$ are integral with zero constant term and $F(0)=0$, $F$ integral (`IsLawOfLog`), $A$ has zero constant term (`hA0`, `:266–267`), is integral (`hAi`, `:268`, via `LogarithmEquivalence.integral_subst'`, `LogarithmEquivalence.lean:55–68`), and satisfies $\mathrm{map}\,\sigma\,A=A$ (`hσA`, `:270–272`), while $\mathrm{in3}(\mathrm{cob}_F(g_0))$ is also integral (`hδ3i`, `:269`). Define
   $$r:=p^{-1}\bigl(\mathrm{frobVar}_p(A)-A^p\bigr)\in K[[X_0,X_1,X_2]],\qquad\text{so }\mathrm{frobVar}_p(A)=A^p+p\,r$$
   (`hr`, `hFr`, `:279–286`). Applying Lemma 8.17a(4) (`frob_congr`) to $A$ and rewriting $\mathrm{PhiH}\,A=\mathrm{frobVar}_p(\mathrm{map}\,\sigma\,A)=\mathrm{frobVar}_p(A)$ gives `Bd p⁻¹ (frobVar p A - A^p)`, so $r$ is integral by `hscale` (`hri`, `:287–291`) and $r(0)=0$ (`hr0`, `:292–293`).
2. *Comparing the two three-variable Frobenius expressions* (`:295–330`). Write $G_s:=\mathrm{map}\,\sigma\,G$ (`:303`). Composing the three legal substitutions $[A,X_2],[X_0,X_2],[X_1,X_2]$ of `d1 F` with `frobVar p` in both orders (`pair_frobVar`, `:86–95`, and `map_pair` with `frobVar_pair` and $\mathrm{map}\,\sigma\,A=A$, `:76–85,96–104`) yields (`hd1P`, `hd1s`, `:304–323`):
   $$\begin{aligned}
   \mathrm{d1}\,F\,(\mathrm{frobVar}_p\,G_s)&=G_s(A^p,X_2^p)-G_s(X_0^p,X_2^p)-G_s(X_1^p,X_2^p),\\
   \mathrm{frobVar}_p\bigl(\mathrm{map}\,\sigma\,(\mathrm{d1}\,F\,G)\bigr)&=G_s(\mathrm{frobVar}_p\,A,X_2^p)-G_s(X_0^p,X_2^p)-G_s(X_1^p,X_2^p).
   \end{aligned}$$
   The second and third terms match identically! Meanwhile, applying the forward direction of `DworkMv` to `Simeq (d1 F G) 0` gives `hE2 : Bd p⁻¹ (frobVar p (map σ (d1 F G)) - C p * d1 F G)` (`:325–330`).
3. *Compensating $\partial_0 G_s$ and applying `DivDeriv`* (`:331–369`). Define
   $$\Phi:=G_s-\sigma(c)\,\ell(X_0)g_0(X_1)\in K[[X_0,X_1]]$$
   (`:331–332`). Since $\sigma$ fixes the rational coefficients of $\ell$ and $g_0$ (`map_lgF`, `map_g0F`, `:126–132`) and commutes with `at1`, `derivative`, and `pderiv` (`:134–150`), and since $\partial_0\bigl(\sigma(c)\,\ell(X_0)g_0(X_1)\bigr)=\sigma(c)\,\ell'(X_0)g_0(X_1)$ by the Leibniz rule and one-variable chain rule (`pderiv_prod`, `:151–176`, invoking `Formalism.G.LogCR.pderiv_psubst`, `ChainRule.lean:115–120`), we have
   $$\partial_0\Phi=\mathrm{map}\,\sigma\,\bigl(\partial_0 G-c\,\ell'(X_0)g_0(X_1)\bigr)$$
   (`:334–339`). Because $\lVert\sigma(a)\rVert\le\max(\lVert\sigma(a)-a^p\rVert,\lVert a^p\rVert)\le1$ whenever $\lVert a\rVert\le1$ (`norm_sigma_le`, `:206–212`), `DerivIs p G c` implies `Integral (pderiv 0 Φ)` (`hΦi`, `:333–342`). Now apply `DivDeriv` in variable $0\in\mathrm{Fin}\,2$ to $\Phi$ at base substitution $\varphi=[A^p,X_2^p]$ (zero constant terms and integral by Step 1) and perturbation $Y=r$: since updating slot $0$ of $[A^p,X_2^p]$ by $+p\,r$ produces $[\mathrm{frobVar}_p\,A,X_2^p]$ (`hupd`, `:353–361`), we obtain
   $$h_{E_1}:\ \mathrm{Bd}\bigl(p^{-1},\ \Phi(\mathrm{frobVar}_p\,A,X_2^p)-\Phi(A^p,X_2^p)\bigr)$$
   (`:343–361`). Moreover, for any legal pair $[u,v]$, $\Phi(u,v)=G_s(u,v)-\sigma(c)\,\ell(u)g_0(v)$ (`hSΦ`, `:362–369`).
4. *Rewriting $\mathrm{in3}(\mathrm{cob}_F(g_0))$ and $g_0(X_2^p)$* (`:371–397`). From $\mathrm{cob}_F(\ell)=0$, applying $\mathrm{in3}$ gives $\ell(A)=\ell(X_0)+\ell(X_1)$ (`hlogA`, `:371–380`). By Lemma 8.17a(1) ($g_0(u)=p^{-1}\ell(u^p)$), $g_0(X_i)=p^{-1}\mathrm{frobVar}_p(\ell(X_i))$ (`hat`, `:381–384`), so
   $$\begin{aligned}
   \mathrm{in3}\bigl(\mathrm{cob}_F(g_0)\bigr)&=g_0(A)-g_0(X_0)-g_0(X_1)=p^{-1}\Bigl(\ell(A^p)-\mathrm{frobVar}_p\bigl(\ell(X_0)+\ell(X_1)\bigr)\Bigr)\\
   &=p^{-1}\bigl(\ell(A^p)-\ell(\mathrm{frobVar}_p\,A)\bigr)
   \end{aligned}$$
   (`hδ`, `:385–395`). And by the second identity of Lemma 8.17a(1) at $a=X_2$, $g_0(X_2^p)=\ell(X_2)-X_2$ (`hgb`, `:396–397`).
5. *The master identity `key` and norm bound* (`:399–414`). Since $F(0)=0$, $\mathrm{d1}\,F$ is linear (`partial_coboundary_linear`, `:178–199`), giving $\mathrm{d1}\,F\,(\mathrm{DeS}_{p,\sigma}\,G)=p^{-1}\bigl(\mathrm{d1}\,F\,(\mathrm{frobVar}_p\,G_s)-p\,\mathrm{d1}\,F\,G\bigr)$. Using Step 2 to replace $\mathrm{d1}\,F\,(\mathrm{frobVar}_p\,G_s)$ by $\mathrm{frobVar}_p(\mathrm{map}\,\sigma\,(\mathrm{d1}\,F\,G))-\bigl(G_s(\mathrm{frobVar}_p\,A,X_2^p)-G_s(A^p,X_2^p)\bigr)$, rewriting both $G_s(\cdot,X_2^p)$ terms through $\Phi(\cdot,X_2^p)+\sigma(c)\,\ell(\cdot)g_0(X_2^p)$, and substituting $g_0(X_2^p)=\ell(X_2)-X_2$ and $p^{-1}(\ell(A^p)-\ell(\mathrm{frobVar}_p\,A))=\mathrm{in3}(\mathrm{cob}_F(g_0))$ from Step 4 cancels $-\sigma(c)\,\mathrm{in3}(\mathrm{cob}_F(g_0))\,\ell(X_2)$ identically and yields (`key`, `:399–411`):
   $$\begin{aligned}
   &\mathrm{d1}\,F\,\bigl(\mathrm{DeS}_{p,\sigma}(G)\bigr)-\sigma(c)\,\mathrm{in3}\bigl(\mathrm{cob}_F(g_0)\bigr)\,\ell(X_2)\\
   &\quad=p^{-1}\Bigl[\bigl(\mathrm{frobVar}_p(\mathrm{map}\,\sigma\,(\mathrm{d1}\,F\,G))-p\,\mathrm{d1}\,F\,G\bigr)-\bigl(\Phi(\mathrm{frobVar}_p\,A,X_2^p)-\Phi(A^p,X_2^p)\bigr)\Bigr]\\
   &\qquad-\sigma(c)\,\mathrm{in3}\bigl(\mathrm{cob}_F(g_0)\bigr)\,X_2.
   \end{aligned}$$
   Inside the bracket, `bd_sub hE2 hE1` has `Bd p⁻¹`, so multiplying by $p^{-1}$ is integral (`hscale`); on the right, $\lVert\sigma(c)\rVert\le1$ (`norm_sigma_le`), $\mathrm{in3}(\mathrm{cob}_F(g_0))$ is integral (`hδ3i`), and $X_2$ is integral (`integral_X`), so their product is integral and the difference is integral (`:412–414`). $\square$

**Lemma 8.17c (constant-coefficient three-variable embedding, coboundary of `Hser`, and congruence disjointness: `CoboundarySeries`) [Lean, read].** *Let $K$ be a field and $F\in K[[X_0,X_1]]$ with $F(0)=0$.*

1. *(`constantCoeff_first_two_of_three`, `partial_coboundary_product`, `partial_coboundary_h_series`, `ConstantCoeffFirstTwoOfThree.lean:24–110`) $(\mathrm{in3}\,F)(0)=0$; hence $[(\mathrm{in3}\,F),X_2]$ is a legal substitution, $\mathrm{d1}\,F$ is $K$-linear, $\mathrm{d1}\,F\,(f(X_0)g(X_1))=\mathrm{in3}(\mathrm{cob}_F(f))\,g(X_2)$ for all $f,g\in K[[T]]$, and whenever $\mathrm{cob}_F(\ell)=0$,*
   $$\mathrm{d1}\,F\,\bigl(\mathrm{Hser}_{p,\sigma}(G,\gamma,\gamma')\bigr)=\mathrm{d1}\,F\,\bigl(\mathrm{DeS}_{p,\sigma}(G)\bigr)-\gamma\,\mathrm{in3}\bigl(\mathrm{cob}_F(g_0)\bigr)\,\ell(X_2).$$
2. *(`suppOK_Hser`, `:121–197`) If $2\le p$ and `SuppOK p G`, then `SuppOK p (Hser p σ G γ γ')` for all $\gamma,\gamma'\in K$.*
3. *(`coeff_lg_lg_eq_zero`, `:198–214`) If $2\le p$ and $n\in\mathbb N^2$ satisfies $n_0\equiv p n_1\pmod{p^2-1}$, then $\mathrm{coeff}_n\bigl(\ell(X_0)\ell(X_1)\bigr)=0$.*

*Proof.* (1) Expanding `constantCoeff_subst` for $\mathrm{in3}\,F=F(X_0,X_1)$ over $d\in\mathbb N^2$ (`:27–40`), the $d=0$ summand is $F(0)=0$, and any $d\neq0$ has $d_s\neq0$ for some $s\in\{0,1\}$, where $(\mathrm{constantCoeff}\,X_s)^{d_s}=0^{d_s}=0$. Thus `has_subst_coboundary_first` (`:41–42`) makes $[(\mathrm{in3}\,F),X_2]$ legal, giving subtraction and scalar linearity of $\mathrm{d1}\,F$ (`:46–60`). On a pure tensor $f(X_0)g(X_1)$ (`:88–97`), each of the three substitutions of $\mathrm{d1}\,F$ factors $g(X_2)$ out on the right and leaves $f(\mathrm{in3}\,F)-f(X_0)-f(X_1)=\mathrm{in3}(\mathrm{cob}_F(f))$ (`include_three_coboundary`, `:71–86`). Applying this to $\mathrm{Hser}_{p,\sigma}(G,\gamma,\gamma')$ (`:103–110`) turns $-\gamma\,g_0(X_0)\ell(X_1)$ into $-\gamma\,\mathrm{in3}(\mathrm{cob}_F(g_0))\,\ell(X_2)$ and $-\gamma'\,\ell(X_0)g_0(X_1)$ into $-\gamma'\,\mathrm{in3}(\mathrm{cob}_F(\ell))\,g_0(X_2)=0$.

(2) `SuppOK p` is closed under subtraction and scalar multiplication (`:121–136`), and under `frobVar p (map σ ·)` (`:138–146`: a nonzero coefficient at $n$ forces $n=p m$ with $\mathrm{coeff}_m(G)\neq0$, so $1\le m_k\implies 1\le p m_k$ and $m_0\equiv p m_1\implies p m_0\equiv p(p m_1)\pmod{p^2-1}$). Using $(p^2)^x\equiv1\pmod{p^2-1}$ (`powq_modEq_one`, `:117–120`), any nonzero coefficient of $g_0(X_0)\ell(X_1)$ sits at $(p(p^2)^j,(p^2)^i)$, where $p(p^2)^j\equiv p\equiv p(p^2)^i\pmod{p^2-1}$ (`support_ok_g_zero_log`, `:164–176`), and any nonzero coefficient of $\ell(X_0)g_0(X_1)$ sits at $((p^2)^i,p(p^2)^j)$, where $(p^2)^i\equiv1\equiv(p^2)^{j+1}=p\cdot p(p^2)^j\pmod{p^2-1}$ (`support_ok_log_g_zero`, `:177–191`). Combining these gives `suppOK_Hser` (`:192–197`).

(3) By `coeff_product_single_variables`, $\mathrm{coeff}_n(\ell(X_0)\ell(X_1))=\mathrm{coeff}_{n_0}(\ell)\,\mathrm{coeff}_{n_1}(\ell)$ (`:201`). If this were nonzero, then $n_0=(p^2)^i$ and $n_1=(p^2)^j$ for some $i,j\in\mathbb N$ (`:156–162,203–204`), so $n_0\equiv p n_1\pmod{p^2-1}$ would give $1\equiv p\pmod{p^2-1}$ (`:206–207`). For $2\le p$, $p^2\ge2p$ implies $1<p<p^2-1$ (`:208–211`), so reducing both sides modulo $p^2-1$ gives the contradiction $1=p$ (`:212–213`). $\square$

**Theorem 8.17d (integrality of the compensated Dwork series: `StepH_of`) [Lean, read].** *Assume `LemmaTwo`. Let $K$ be a complete ultrametric normed field of characteristic zero with `UnrOK K p σ`, let $F$ satisfy `IsLawOfLog p F`, let $G\in K[[X_0,X_1]]$ satisfy `SuppOK p G`, and let $\gamma,\gamma'\in K$. If both $\mathrm{d1}\,F\,(\mathrm{DeS}_{p,\sigma}\,G)-\gamma\,\mathrm{in3}(\mathrm{cob}_F(g_0))\,\ell(X_2)$ and $\mathrm{d1}\,F\,(\mathrm{DeS}_{p,\sigma}(\mathrm{swap2}\,G))-\gamma'\,\mathrm{in3}(\mathrm{cob}_F(g_0))\,\ell(X_2)$ are integral, then `Integral (Hser p σ G γ γ')`.*
`src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/ConstantCoeffFirstTwoOfThree.lean:277–301`.

*Proof.* From $2<p$ in `UnrOK`, $2\le p$ (`:279`; the `LawSymm` parameter `_hL` of `StepH_of` is unused, and `SwapRules` is proved unconditionally in Lemma 8.17a(3)). Set $H:=\mathrm{Hser}_{p,\sigma}(G,\gamma,\gamma')$. By Lemma 8.17c(2), `SuppOK p H` holds (`:281`), which implies `DivAB H` (`:282–286`, since $n_0\ge1$ and $n_1\ge1$ whenever $\mathrm{coeff}_n(H)\neq0$). By Lemma 8.17c(1), $\mathrm{d1}\,F\,H=\mathrm{d1}\,F\,(\mathrm{DeS}_{p,\sigma}\,G)-\gamma\,\mathrm{in3}(\mathrm{cob}_F(g_0))\,\ell(X_2)$, which is integral by the first hypothesis (`hd1`, `:287–289`). By Lemma 8.17a(3), $\mathrm{swap2}\,H=\mathrm{Hser}_{p,\sigma}(\mathrm{swap2}\,G,\gamma',\gamma)$, so Lemma 8.17c(1) applied to $(\mathrm{swap2}\,G,\gamma',\gamma)$ identifies $\mathrm{d1}\,F\,(\mathrm{swap2}\,H)$ with $\mathrm{d1}\,F\,(\mathrm{DeS}_{p,\sigma}(\mathrm{swap2}\,G))-\gamma'\,\mathrm{in3}(\mathrm{cob}_F(g_0))\,\ell(X_2)$, which is integral by the second hypothesis (`hd2`, `:290–292`). Therefore `LemmaTwo` applies to $H$ (`:293`) and yields $\beta\in K$ and an integral series $R\in K[[X_0,X_1]]$ with
$$H=\beta\,\ell(X_0)\ell(X_1)+R.$$
Fix $n\in\mathbb N^2$ (`:294`). If $\mathrm{coeff}_n(H)=0$, then $\lVert\mathrm{coeff}_n(H)\rVert=0\le1$ (`:295–297`). Otherwise `SuppOK p H` gives $n_0\equiv p n_1\pmod{p^2-1}$, so Lemma 8.17c(3) gives $\mathrm{coeff}_n(\ell(X_0)\ell(X_1))=0$; hence $\mathrm{coeff}_n(H)=\beta\cdot0+\mathrm{coeff}_n(R)=\mathrm{coeff}_n(R)$, which has norm $\le1$ because $R$ is integral (`:298–301`). $\square$

**Proposition 8.17e (locking $c+\sigma(c')=0$ and closing `G7.Simeq`: `c_add_sigma_c_eq_zero` and `StepIV_of`) [Lean, read].** *Let $K$ be an ultrametric normed field of characteristic zero with `UnrOK K p σ`.*

1. *(`c_add_sigma_c_eq_zero : StepIII`, `ConstantCoeffFirstTwoOfThree.lean:338–388`) If $G\in K[[X_0,X_1]]$ and $c,c'\in K$ ($\lVert c\rVert\le1,\lVert c'\rVert\le1$) satisfy `DerivIs p G c` and `Integral (Hser p σ G (σ c) (σ c'))`, then $c+\sigma(c')=0$.*
2. *(`StepIV_of`, `:389–418`, assuming `DworkMv`) Assume `DworkMv`. If `DivAB G`, $\sigma(\sigma(c))=c$, and `Integral (Hser p σ G (σ c) (-c))`, then `G7.Simeq G (Gser p c (σ c))`.*

*Proof.* (1) First note `eq_zero_of_div` (`:223–237`): if $x\in K$ satisfies $\lVert x\cdot(p^{i+1})^{-1}\rVert\le1$ for all $i\in\mathbb N$, then $\lVert x\rVert\le(p^{-1})^{i+1}$ for all $i\in\mathbb N$ because $\lVert p\rVert=p^{-1}$, forcing $x=0$ since $0\le p^{-1}<1$ (`exists_pow_lt_of_lt_one`). Fix $i\in\mathbb N$, and set $m:=p(p^2)^i$ and $n:=(1,m)\in\mathbb N^2$ (`:352–355`). Direct inspection of the defining sums gives $\mathrm{coeff}_1(\ell)=1$, $\mathrm{coeff}_1(g_0)=0$, and $\mathrm{coeff}_m(g_0)=(p^{i+1})^{-1}$ (`:302–336,349–354`).
- At bidegree $(0,m)$, $\partial_0 G$ has coefficient $1\cdot\mathrm{coeff}_{(1,m)}(G)=\mathrm{coeff}_n(G)$ and $\ell'(X_0)g_0(X_1)$ has coefficient $\mathrm{coeff}_0(\ell')\,\mathrm{coeff}_m(g_0)=1\cdot(p^{i+1})^{-1}$, so `DerivIs p G c` gives (`hcoefD`, `hA`, `:357–365,377–379`)
  $$\bigl\lVert\mathrm{coeff}_n(G)-c\,(p^{i+1})^{-1}\bigr\rVert\le1.$$
- At bidegree $n=(1,m)$, since $2\le p$ implies $p\nmid 1$, $\mathrm{coeff}_n\bigl(\mathrm{frobVar}_p(\mathrm{map}\,\sigma\,G)\bigr)=0$ (`coeff_frobVar_of_not_dvd`, `:344–346,370–371`), so $\mathrm{DeS}_{p,\sigma}(G)$ has coefficient $p^{-1}(0-p\,\mathrm{coeff}_n(G))=-\mathrm{coeff}_n(G)$. Meanwhile $\mathrm{coeff}_n\bigl(g_0(X_0)\ell(X_1)\bigr)=\mathrm{coeff}_1(g_0)\,\mathrm{coeff}_m(\ell)=0$ and $\mathrm{coeff}_n\bigl(\ell(X_0)g_0(X_1)\bigr)=\mathrm{coeff}_1(\ell)\,\mathrm{coeff}_m(g_0)=(p^{i+1})^{-1}$, so integrality of $\mathrm{Hser}_{p,\sigma}(G,\sigma c,\sigma c')$ gives (`hcoefH`, `hB`, `:366–376,380–382`)
  $$\bigl\lVert-\mathrm{coeff}_n(G)-\sigma(c')\,(p^{i+1})^{-1}\bigr\rVert\le1.$$
Since $(c+\sigma(c'))(p^{i+1})^{-1}=-\bigl[(\mathrm{coeff}_n(G)-c(p^{i+1})^{-1})+(-\mathrm{coeff}_n(G)-\sigma(c')(p^{i+1})^{-1})\bigr]$ (`key`, `:383–385`), the ultrametric inequality (`norm_add_le_one`, `:221`) gives $\lVert(c+\sigma(c'))(p^{i+1})^{-1}\rVert\le1$ for all $i\in\mathbb N$, hence $c+\sigma(c')=0$ (`:351,386–387`).

(2) Both $G$ (by `DivAB G` at $n=0$) and $\mathrm{Gser}(p,c,\sigma c)$ (`constantCoeff_Gser`, `:259–270`) have zero constant coefficient, giving the constant-term half of `G7.Simeq` (`hcc`, `:395–397`). Because $\sigma$ fixes the rational coefficients of $\mathrm{Aser}$ and $\mathrm{Aser}'$ (`map_Gser`, `:244–258`) and $\sigma(\sigma(c))=c$, we have $\mathrm{map}\,\sigma\,\bigl(\mathrm{Gser}(p,c,\sigma c)\bigr)=\mathrm{Gser}(p,\sigma c,c)$ (`hmapG`, `:403`). Subtracting Lemma 8.17a(2) (`FrobExprG` at $(c,\sigma c)$) from $\mathrm{frobVar}_p(\mathrm{map}\,\sigma\,G)-pG=p\,\mathrm{DeS}_{p,\sigma}(G)$ (`hDeS`, `:405–408`) yields (`key`, `:409–414`):
$$\mathrm{frobVar}_p\Bigl(\mathrm{map}\,\sigma\,\bigl(G-\mathrm{Gser}(p,c,\sigma c)\bigr)\Bigr)-p\bigl(G-\mathrm{Gser}(p,c,\sigma c)\bigr)=p\,\mathrm{Hser}_{p,\sigma}(G,\sigma c,-c).$$
Since $\mathrm{Hser}_{p,\sigma}(G,\sigma c,-c)$ is integral and $\lVert p\rVert=p^{-1}$, every coefficient on the right has norm $\le p^{-1}\cdot1=p^{-1}$ (`:415–417`), so the reverse direction of `DworkMv` gives `Integral (mvExp (G - Gser p c (σ c)))` (`:398–400`). $\square$

**Theorem 8.17f (conditional classification `BetaIsG_of` and consumer return to `restBeta`) [Lean, read].** *Assume the named interfaces `StepZero`, `StepI`, `LemmaTwo`, `DworkMv`, `DivDeriv`, `DeIntegral`, `LawSymm`, and `SimeqRules`. Then `BetaIsG` holds: for every complete ultrametric normed field $K$ of characteristic zero, prime $p$, and ring endomorphism $\sigma:K\to K$ satisfying `UnrOK K p σ`, if $K$ has a primitive $(p^2-1)$-th root of unity, `IsLawOfLog p F`, and `BetaHyp p F be`, there exists $c\in K$ with*
$$\lVert c\rVert\le1,\qquad\sigma(\sigma(c))=c,\qquad\text{and}\qquad\texttt{G7.Simeq}\;\;be\;\;\bigl(\mathrm{Gser}(p,c,\sigma c)\bigr).$$
*In the archive, `Top.betaIsG` (`FinalS.lean:61–62`) instantiates `BetaIsG_of` (`NormLiftLeOne.lean:32–56`) with the theorems above and supplies Theorem 8.16i (`restBeta`, `BiadditiveSecondVariable.lean:143–153`) at $K=K_0=\mathrm{Frac}\,W(\overline{\mathbb F}_p)$.*

*Proof.* Fix $(K,p,\sigma,F,be)$ satisfying the hypotheses (`NormLiftLeOne.lean:34`), and record $2\le p$ from `UnrOK` (`:36`) and the six conjuncts of Lemma 8.17a(3) (`SwapRules`, `:37`).

1. *Support projection* (`:35,40`). `StepZero` produces $G\in K[[X_0,X_1]]$ with `SuppOK p G`, `Simeq G be` (`hGbe`), `Simeq (d1 F G) 0` (`hG1`), and `Simeq (d1 F (swap2 G)) 0` (`hG2`). From `SuppOK p G`, $n_0,n_1\ge1$ on the support gives `DivAB G` (`divAB_of_suppOK`, `:13–18,40`), and `SwapRules` gives `SuppOK p (swap2 G)`, `DivAB (swap2 G)`, and $\mathrm{swap2}(\mathrm{swap2}\,G)=G$.
2. *First-derivative scalars in both orientations* (`:38–39`). `StepI` applied to $G$ yields $c\in K$ with $\lVert c\rVert\le1$ (`hc`) and `DerivIs p G c` (`hcG`). Applying `StepI` to $\mathrm{swap2}\,G$ — whose first- and second-variable `Simeq` hypotheses are `hG2` and `hG1` after rewriting $\mathrm{swap2}(\mathrm{swap2}\,G)=G$ — yields $c'\in K$ with $\lVert c'\rVert\le1$ (`hc'`) and `DerivIs p (swap2 G) c'` (`hcG'`).
3. *Partial-coboundary remainders* (`:41–42`). Theorem 8.17b (`StepII_of`) applied to $(G,c)$ gives `hI1 : Integral (d1 F (DeS p σ G) - C (σ c) * (in3 (cob F g0F) * at1 2 lgF))`, and applied to $(\mathrm{swap2}\,G,c')$ gives `hI2 : Integral (d1 F (DeS p σ (swap2 G)) - C (σ c') * (in3 (cob F g0F) * at1 2 lgF))`.
4. *Integrality of `Hser` in both orientations* (`:43,45–47`). Theorem 8.17d (`StepH_of`) at $\gamma=\sigma(c),\gamma'=\sigma(c')$ combines `hI1` and `hI2` into `hHs : Integral (Hser p σ G (σ c) (σ c'))` (`:43`). By Lemma 8.17a(3), $\mathrm{Hser}_{p,\sigma}(\mathrm{swap2}\,G,\sigma c',\sigma c)=\mathrm{swap2}\bigl(\mathrm{Hser}_{p,\sigma}(G,\sigma c,\sigma c')\bigr)$ (`:46`), and `swap2` preserves `Integral` (`:47`), giving `hHs' : Integral (Hser p σ (swap2 G) (σ c') (σ c))`.
5. *Assembling the Frobenius-fixed scalar $\sigma(\sigma(c))=c$* (`:44,48–53`). Proposition 8.17e(1) (`c_add_sigma_c_eq_zero`) applied to $(G,c,c',\mathrm{hcG},\mathrm{hHs})$ gives $e_1:c+\sigma(c')=0$ (`:44`), and applied to $(\mathrm{swap2}\,G,c',c,\mathrm{hcG'},\mathrm{hHs'})$ gives $e_2:c'+\sigma(c)=0$ (`:48`). From $e_1$, $\sigma(c')=-c$ (`hA`, `:49`); from $e_2$, $c'=-\sigma(c)$, so applying the ring homomorphism $\sigma$ gives $\sigma(c')=-\sigma(\sigma(c))$ (`hB`, `:50–51`). Subtracting `hA` from `hB` yields $\sigma(\sigma(c))=c$ (`hσσ`, `:52`), and rewriting $\sigma(c')=-c$ in `hHs` gives `Integral (Hser p σ G (σ c) (-c))` (`:53`).
6. *Closing `G7.Simeq` and returning to `restBeta`* (`:54–56`; `BiadditiveSecondVariable.lean:143–153`). Proposition 8.17e(2) (`StepIV_of`) turns `hσσ` and `hHs` into `hSimG : Simeq G (Gser p c (σ c))` (`:54`). Symmetry of `Simeq` (`SimeqRules`) turns `Simeq G be` into `Simeq be G`, and transitivity with `hSimG` gives `Simeq be (Gser p c (σ c))` (`:55–56`). In Theorem 8.16i (`restBeta`), `Top.betaIsG` is invoked at $K_0=\mathrm{Frac}\,W(\overline{\mathbb F}_p)$, $\sigma=\sigma_K$, and $be'=\mathrm{inParam}_p\,be$ (`:143–144`); $\lVert c\rVert\le1$ pulls $c$ back to $w\in W$ with $\sigma_W^2(w)=w$ (`:145–152`), `integralExp_of_equiv` converts `G7.Simeq` into `E0 p (inParam p be - Gser p (wK w) (wK (σ_W w)))` (`:153`), and `ea_restSExpV_of` (`EaRestSExpVOf.lean:262–267`, §8.4.14 and Corollary 8.16j) hands $(w,\sigma_W^2 w=w)$ to `th_restGcV_of` (§8.4.15, whose $\pi^{p+1}/p$ normalization is cited without re-auditing here) and the `E0` witness to the $Y$-factor of `ea_reduce`. $\square$

**Remarks [Expository].**

1. *Why the sign flips between $c'$ in `BetaIsG_of` and the second argument of `Gser`.* In `BetaIsG_of`, $c'$ is the `StepI` scalar of $\mathrm{swap2}\,G$, which measures the singular part of $\partial_0(\mathrm{swap2}\,G)$ along $\ell'(X_0)g_0(X_1)$. Since $\mathrm{swap2}\,\mathrm{Gser}(p,c,d)=c\,\mathrm{Aser}'-d\,\mathrm{Aser}=(-d)\,\mathrm{Aser}-(-c)\,\mathrm{Aser}'$, the first-variable scalar of $\mathrm{swap2}\,\mathrm{Gser}(p,c,d)$ is $-d$. Thus $c'+\sigma(c)=0$ says $-d+\sigma(c)=0$, i.e. $d=+\sigma(c)$, while $-\sigma(c')\,\ell(X_0)g_0(X_1)$ inside $\mathrm{Hser}_{p,\sigma}(G,\sigma c,\sigma c')$ becomes $+c\,\ell(X_0)g_0(X_1)$, matching the $-p c\,\ell(X_0)g_0(X_1)$ term on the right-hand side of `FrobExprG` (`StepIV_of`, `:410–414`).
2. *Where `[CompleteSpace K]`, $2<p$, and the discrete value group are used — and where they are not.* None of `StepII_of`, `StepH_of`, `c_add_sigma_c_eq_zero`, or `StepIV_of` projects the discrete-valuation clause $\forall a\neq0,\ \exists k\in\mathbb Z,\ \lVert a\rVert=p^k$ of `UnrOK`, and each of them relaxes $2<p$ immediately to $2\le p$ or `p.Prime`. Likewise `[CompleteSpace K]` is absent from the type signatures of `StepII`, `StepIII`, and `StepIV`; it enters `BetaIsG_of` only at `StepI` and `StepH`, because `LemmaOne` and `LemmaTwo` construct their integral remainders $R$ by convergent $p$-adic approximation in $K$ (whereas `LemmaOne_of` in `NotDvdChoosePowMul.lean:531` also discards $2<p$ and discrete valuation, passing $\sigma$ only to `DeIntegral`; see [§8.4.19](#8419-classifying-slice-coboundaries-and-the-lemmaone-supply)). Alongside `BetaIsG_of`, `NormLiftLeOne.lean:58–72` also proves `ThmSFull_of` (using `norm_lift_le_one`, `:20–30`), which feeds `Top.thmSFull` (`FinalS.lean:63`); on the main path to `Conclusion₂`, Chapter 8 routes instead through `restBeta` and `ea_restSExpV_of` (§§8.4.14–8.4.16).
3. *Classical context for `DworkMv` and the formal-group coboundaries.* In Serre's February 1960 Bourbaki exposition of Dwork's rationality proof (`[Serre1960]`, §3, Lemma, p. 419), integrality of a two-variable formal series $F(t,Y)\in\mathbb Q[[t,Y]]$ from $F(t^p,Y^p)/F(t,Y)^p\in1+p\mathbb Z_p[[t,Y]]$ is cited directly to Dwork's local norm-residue paper (`[Dwork1958]`, Lemma 1), with Serre noting the equivalent proof via the Artin–Hasse exponential (`[Dieudonne1957]` treats the Witt-vector Frobenius-lift criterion; `[Dwork1962]`, §4(a), pp. 55–57 constructs one-variable splitting functions from the Artin–Hasse series). The archive's named `DworkMv` (`CyclicPowerClassOfExpEquiv.lean:13–20`) is the additive-exponent, multivariable ultrametric version $\mathrm{Integral}(\exp\Psi)\iff\mathrm{Bd}(p^{-1},\mathrm{frobVar}_p(\mathrm{map}\,\sigma\,\Psi)-p\Psi)$. On the formal-group side, the integrality of $\mathrm{cob}_F(g_0)$ (`DeIntegral`) and the coboundary classifications `LemmaOne` and `LemmaTwo` belong to the functional-equation circle of Honda and Hazewinkel (`[Honda1970]`, `[Hazewinkel1978]`) specialized to the height-two logarithm $\ell(T)=\sum_{j\ge0}p^{-j}T^{p^{2j}}$.
4. *What remains named in this subsection.* [§8.4.18](#8418-projection-and-first-derivatives-for-betaisg) reads the production proofs for StepZero and StepI. Within `Top.betaIsG`, we retain as `[Lean]` inputs: `DworkMv` (`Top.dworkMv := dwork_multivariable`), `DivDeriv` (`Top.divDeriv := divided_derivative`), `DeIntegral` (`Top.deIntegral := DeIntegral_of divDeriv lawSymm`), `LawSymm` (`Top.lawSymm := formal_law_symmetric`), `LemmaOne` and `LemmaTwo` (`Top.lemmaOne`, `Top.lemmaTwo`), `StepZero` (`Top.zeroCondition := StepZero_of lamModule simeqRules lawSymm`), `StepI` (`Top.stepI := StepI_of lemmaOne firstDeriv cobLin`), `LamModule` (`Top.lamModule`), `DerivA` (`Top.derivA := derivative_a`; proved directly by exponent arithmetic in Example 1 for expository use, while `IntegralPderivLgF.lean` remains `[Lean]`), `SimeqRules` (`Top.simeqRules := equivalence_rules`), and the polynomial/degree helpers `add_pow_prime_eq`, `sub_dvd_pow_sub_pow`, `Low` (`TopsChoicePartB.lean`, `SolveVAux`) used in Lemma 8.17a(4). Upstream of `restBeta` and elsewhere in Chapter 8, `Top.lawExists`, `witt_teichmuller_root`, the `WModel` norm proofs, the Witt suppliers of §8.4.15, the Gauss bounds, `ea_brScale`, `ea_brNum`, `eb_brJet`, `ea_brClass`, `nm_restNorm_of_place`, and `admitted` retain their status from §§8.4.5–8.4.16.

**Reading boundary and sources.** This subsection adds local R3 `[Lean, read]` for the complete files `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/NormLiftLeOne.lean:1–73` (`divAB_of_suppOK`, `norm_lift_le_one`, `BetaIsG_of`, `ThmSFull_of`), `PartialCoboundaryLinear.lean:1–416` (`FrobeniusSubstitution` lemmas and `StepII_of`), and `ConstantCoeffFirstTwoOfThree.lean:1–419` (`CoboundarySeries` lemmas, `StepH_of`, `c_add_sigma_c_eq_zero`, `StepIV_of`), together with `FinalS.lean:43–63`, `TopsChoicePartA.lean:14–89,109–370` (`frobVar` and product-coefficient helpers, `g_zero_relation_holds`, `frobVar_AA_eq`, `identity_b`, `frobenius_expression_g`), `ScalingSwapLemmas.lean:22–85,276–313` (`swap_rules` and two-variable swap lemmas), `LocalComponentGL.lean:18–118,155–261` (`Bd` rules, `truncD`, `PhiH`, `frob_congr`), `LogarithmEquivalence.lean:18–68` (`ballRing`, `integral_iff_lift`, `integral_subst'`), and `src/Formalism/FormalGroupLog/FormalGroupLogProofs/ChainRule.lean:1–122` (`pderiv_psubst`); it inherits the coordinate bridge and consumer wiring of `BiadditiveSecondVariable.lean:137–153` (§8.4.16) and `EaRestSExpVOf.lean:260–272` (§8.4.14), and reads as statements `IsLawOfLog.lean:13–104`, `FirstDeriv.lean:13–132`, `OddLogRelation.lean:13–57`, and `CyclicPowerClassOfExpEquiv.lean:13–34`. Pinned Mathlib declarations (`0df444a360eaa60ab8c11dca51a86af692955474`, raw source checked on 2026-11-25): `MvPowerSeries.pderiv`, `coeff_pderiv`, `pderiv_X_self`, `pderiv_X_of_ne` (`RingTheory/MvPowerSeries/Derivative.lean`, author Justus Springer); `MvPowerSeries.expand`, `expand_C`, `expand_subst`, `coeff_expand_smul`, `constantCoeff_expand`, `coeff_expand_of_not_dvd` (`RingTheory/MvPowerSeries/Expand.lean`, author Wenrong Zou); `PowerSeries.derivative`, `coeff_derivative` (`RingTheory/PowerSeries/Derivative.lean`, authors Richard M. Hill and Ralf Stephan); `MvPowerSeries.coe_substAlgHom`, `subst_smul`, `constantCoeff_subst`, `constantCoeff_subst_eq_zero` (`RingTheory/MvPowerSeries/Substitution.lean`, authors Antoine Chambert-Loir and María Inés de Frutos Fernández); `IsUltrametricDist.norm_add_le_max` (`Analysis/Normed/Group/Ultra.lean`, authors Yakov Pechersky and David Loeffler). Classical references: `[Serre1960]` (§3, p. 419, read in primary Numdam scan), `[Dwork1962]` (§4(a), pp. 55–57, read in primary Numdam scan), `[Dwork1958]`, `[Dieudonne1957]`, `[Honda1970]`, `[Hazewinkel1978]`. All formal proofs belong to Levent Alpöge with Claude in archive A2 (`9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`); the exposition and the two all-orders worked calculations are ours. Source reading and the book build are not Lean kernel verification.

| Role | Declaration | Source |
|---|---|---|
| Classification assembly and consumer | `Top.betaIsG`, `BetaIsG_of`, `divAB_of_suppOK`, `norm_lift_le_one`, `ThmSFull_of`; consumer `restBeta` (`:143–153`), `ea_restSExpV_of` (`:262–267`) | `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FinalS.lean:61`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/NormLiftLeOne.lean:32,13,20,58`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/BiadditiveSecondVariable.lean:137`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaRestSExpVOf.lean:260` |
| Partial-coboundary remainder (`StepII`, new proof body) | `StepII_of`; `frobVar_pair`, `pair_frobVar`, `map_pair`, `subst_g_zero_eq_log`, `subst_pow_g_zero`, `map_lgF`, `map_g0F`, `pderiv_prod`, `partial_coboundary_linear`, `norm_sigma_le`, `integral_X` | `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/PartialCoboundaryLinear.lean:225,76,86,96,106,115,126,130,167,178,206,214` |
| Two-variable test, scalar coupling, and `StepIV` (new proof body) | `constantCoeff_first_two_of_three`, `partial_coboundary_product`, `partial_coboundary_h_series`, `suppOK_Hser`, `coeff_lg_lg_eq_zero`, `eq_zero_of_div`, `map_Gser`, `constantCoeff_Gser`, `StepH_of`, `c_add_sigma_c_eq_zero`, `StepIV_of` | `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/ConstantCoeffFirstTwoOfThree.lean:24,88,103,192,198,223,244,259,277,338,389` |
| Algebraic Frobenius, swap, and congruence helpers (new proof body) | `frobVar_eq_expand`, `coeff_frobVar_of_not_dvd`, `coeff_frobVar_ne_zero`, `coeff_product_single_variables`, `g_zero_relation_holds`, `frobVar_AA_eq`, `identity_b`, `frobenius_expression_g`; `swap_rules`; `Bd`, `frob_congr`; `integral_subst'`; `pderiv_psubst` | `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/TopsChoicePartA.lean:14,23,28,60,250,307,355,362`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/ScalingSwapLemmas.lean:276`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/LocalComponentGL.lean:22,239`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/LogarithmEquivalence.lean:55`; `src/Formalism/FormalGroupLog/FormalGroupLogProofs/ChainRule.lean:115` |
| Definitions and `Prop` interfaces read | `SuppOK`, `fLin`, `DeS`, `Hser`, `DerivIs`, `StepII`, `StepH`, `StepIII`, `SwapRules`, `StepIV`; `OddLogRelation`, `IdentityB`, `FrobExprG`; `BetaIsG` | `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FirstDeriv.lean:17,21,24,28,33,88,97,108,114,121`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/OddLogRelation.lean:37,44,51`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/IsLawOfLog.lean:98` |
| Named hypotheses retained `[Lean]` | `DworkMv`, `SimeqRules`; `DivDeriv`, `DeIntegral`, `DerivA`, `LemmaOne`, `LemmaTwo`; `LawSymm`, `LamModule`, `StepZero`, `FirstDeriv`, `CobLin`, `StepI`; `Top.dworkMv`, `Top.divDeriv`, `Top.deIntegral`, `Top.lawSymm`, `Top.lemmaTwo`, `Top.zeroCondition`, `Top.stepI`, `Top.simeqRules` | `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/CyclicPowerClassOfExpEquiv.lean:13,25`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/IsLawOfLog.lean:50,61,66,73,81`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FirstDeriv.lean:39,51,58,66,74,81`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FinalS.lean:33–59` |
| Mathlib cited `[Lean]` | `MvPowerSeries.pderiv`, `coeff_pderiv`, `pderiv_X_self`, `pderiv_X_of_ne`; `MvPowerSeries.expand`, `expand_C`, `expand_subst`, `coeff_expand_smul`, `constantCoeff_expand`, `coeff_expand_of_not_dvd`; `PowerSeries.derivative`, `coeff_derivative`; `MvPowerSeries.coe_substAlgHom`, `subst_smul`, `constantCoeff_subst`, `constantCoeff_subst_eq_zero`; `IsUltrametricDist.norm_add_le_max` | Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`: `Mathlib/RingTheory/MvPowerSeries/Derivative.lean`, `Mathlib/RingTheory/MvPowerSeries/Expand.lean`, `Mathlib/RingTheory/PowerSeries/Derivative.lean`, `Mathlib/RingTheory/MvPowerSeries/Substitution.lean`, `Mathlib/Analysis/Normed/Group/Ultra.lean` |
| Upstream / sibling inputs unchanged `[Lean]` / `[Open]` | `Top.lawExists`, `witt_teichmuller_root`, `WModel` norm proofs (§8.4.16); `restGc` Witt supply (§8.4.15); `kernel_a_one_generic`, `kernel_a_two_generic`, `kernel_b_generic`, `ea_brScale`, `ea_brNum`, `eb_brJet`, `ea_brClass`, `nm_restNorm_of_place`; `admitted` | as in Sections 8.4.5.1–8.4.16 |


### 8.4.18 Projection and first derivatives for BetaIsG

**Motivation [Expository].** The first two inputs to *BetaIsG_of* select a representative and isolate the singular parts of its two first derivatives. Projection preserves the two additivity defects up to integral exponential. Differentiation on two different coordinate faces turns those hypotheses into ordinary coefficient integrality, which is the input needed in §8.4.17.

**Worked examples [Expository].** Work at $p=5$ over $K_0$ with coefficient ring $W$. Write $\ell$ for the logarithm, $g=g_0$ for its odd partner and $\lambda$ for the compositional inverse of $\ell$. For each scalar $s$ below, take
$$
B_s(x,y)=\sum_{0\le i\le j}
\frac{s x^{25^i}y^{5\cdot25^j}-\sigma(s)x^{5\cdot25^j}y^{25^i}}{5^{i+j+1}},
\qquad \mathrm{be}_s(x,y)=B_s(\lambda(x),\lambda(y)).
$$
Fix a law $F$ as in §8.4.16 and write $d_1$ for its partial additivity defect, defined below. The original coordinate change sends $\mathrm{be}_s$ to $B_s$ exactly. Both triangles have positive exponents, with residues $(1,5)$ and $(5,1)$ modulo $24$, so the projection fixes every coefficient. In positive bidegrees of total degree at most six, congruence gives exactly $(1,5)$ and $(5,1)$: for $b=1,2,3,4,5$ the least positive representative of $5b$ modulo $24$ is respectively $5,10,15,20,1$.

1. **The lowest nonzero block.** For $s=1$ the leading pair is $(xy^5-x^5y)/5$ in both coordinate systems since $\lambda(T)=T+O(T^{25})$. The slice $[x]B_1$ is $g(y)$, with coefficients $1/5$ and $1/25$ at $5$ and $125$. The swapped series is $-B_1$ and its slice is $-g$. The two slice coboundaries are $\delta$ and $-\delta$, where $\delta=\mathrm{cob}_F(g)$ is integral by *DeIntegral*. In particular $[x^4y]\delta=\binom51/5=1$ from the linear part of $F$. After subtracting $\ell'(x)g(y)$ from $\partial_x B_1$, the omitted $i>j$ triangle has coefficients $-5^{i-j-1}$ and the switched $i\le j$ triangle has coefficients $-5^{j-i}$ at their respective differentiated bidegrees. Both exponents are nonnegative. The swapped remainder is the negative. Thus the two derivative scalars are $1,-1$.
2. **A Frobenius twist.** For $s=[\bar a]$ with $\bar a^2=2$ in $\mathbb F_{25}$, $\bar a^5=4\bar a=-\bar a$, so $\sigma(s)=-s$ and $\sigma^2(s)=s$. The leading pair is $s(xy^5+x^5y)/5$ and the swap fixes the series. Both slices are $s g$ with coefficients $s/5$ and $s/25$ at $5$ and $125$. Both coboundaries are $s\delta$, with $[x^4y]s\delta=s$. Subtracting $s\ell'(x)g(y)$ leaves coefficients $-s5^{i-j-1}$ and $s5^{j-i}$ on the respective differentiated triangles. Both derivative scalars are $s$, and $s+\sigma(s)=0$.

For **each** geometric input the four original *BeProp* fields are checked as follows.

- **ab.** Every summand contains both variables, and $\lambda$ has zero constant coefficient.
- **add1 and add2.** In logarithmic variables the defects are $d_1 C$ for $C=B_u$ with $u=s$ and $u=-\sigma(s)$, respectively, up to the cyclic variable permutation for *add2* in Theorem 8.16d. In the two examples these pairs are $(1,-1)$ and $(s,s)$. The all-orders estimate in §8.4.17, Example 1, applies in both orientations since $u\in W$ and $\sigma^2(u)=u$. To record the inputs explicitly, for $\Psi=d_1 C$ the cited identity gives its Dwork difference as
  $$
  5\sigma(u)\delta(x,y)z+\Phi(P,z^5)-\Phi(Q,z^5),
  \qquad \Phi=C^\sigma-\sigma(u)\ell(x)g(y),
  $$
  with $P=F(x^5,y^5)$ and $Q=F(x,y)^5$. Here $P-Q$ is zero-constant and lies in $5W[[x,y]]$. The two triangles of $\partial_x\Phi$ have factors $5^{i-j-1}$ for $i>j$ and $5^{j-i}$ for $i\le j$. The inherited estimate using *DivDeriv* and *DeIntegral* puts the entire difference in $5W[[x,y,z]]$. By *DworkMv* the two exponentials are integral. The geometric defects have zero constant coefficient, and their substituted exponentials minus $1$ give the two Witt witnesses.
- **conj.** The quantifier is over all $\sigma^2$-fixed Witt scalars. Put $U_a(T)=\lambda(a\ell(T))$. If $t$ is a nonzero Teichmüller digit in $W(\mathbb F_{25})$, then $t^{24}=1$ and $U_t=tT$ by the support of $\ell$. Also $U_0=0$. Since $U_{a+b}=F(U_a,U_b)$, finite sums of digits have integral $U_a$. For general $a$ fixed by $\sigma^2$, its Witt digits are in $\mathbb F_{25}$ and $a=\lim_m\sum_{r<m}5^r[t_r]$. For each degree the coefficient of $U_a$ is polynomial in $a$, so the limit remains integral. For any digit $t$, support gives $B_s(tx,y)=B_s(x,t^5y)$ (also for $t=0$). The equivalence
  $$
  B_s(U_a(x),y)\sim B_s(x,U_{\sigma(a)}(y))
  $$
  is closed under addition of scalars: expand both sides for $a+b$ using the two additivity defects and substitute the integral zero-constant $U_a,U_b$ or $U_{\sigma(a)},U_{\sigma(b)}$ into the appropriate defect. Use the equivalence for the two summands and add. Iteration gives the equivalence for each finite digit sum, with $5^r[t_r]$ represented by repeated addition. Each coefficient of the exponential of the difference is a continuous function of $a,\sigma(a)$ by the finite composition formula. The integral bound passes to the limit. This is exactly the geometric *conj* field after $\mathrm{inParam}$; the difference has zero constant coefficient and the exponential minus $1$ is the Witt witness.

In each case the classification returns the scalar $s$ with $\sigma^2(s)=s$ and $\mathrm{inParam}(\mathrm{be}_s)=\mathrm{Gser}(5,s,\sigma s)$. At $5\le p$, the full exponential correction required by the archive is $1$, so the zero series is the witness in the $1+W[[x,y]]$ convention of *RestBeta*.

**Definitions.** Over a characteristic-zero ultrametric normed field $K$, let $\mathcal O=\{a:\lVert a\rVert\le1\}$. Write $H\sim J$ for *G7.Simeq*, meaning $H-J$ has zero constant coefficient and $\exp(H-J)$ has coefficients in $\mathcal O$. Put $N=p^2-1$, $\ell(T)=\sum_{i\ge0}T^{p^{2i}}/p^i$, $g(T)=\sum_{j\ge0}T^{p^{2j+1}}/p^{j+1}$, $G^\tau(x,y)=G(y,x)$ and $f_G(y)=[x]G(x,y)$. Write
$$
d_1G(x,y,z)=G(F(x,y),z)-G(x,z)-G(y,z),
\qquad \mathrm{cob}_F f(x,y)=f(F(x,y))-f(x)-f(y).
$$
*DivAB* requires the coefficients on either axis to vanish. *SuppOK* additionally requires $a\equiv pb\pmod N$ at every nonzero coefficient of $x^ay^b$. *DerivIs* at $c$ means that $\partial_xG-c\ell'(x)g(y)$ is integral.

In *UnrOK*, $p>2$ is prime, $\lVert p\rVert=p^{-1}$, nonzero norms are integer powers of $p$, and the ring endomorphism $\sigma$ satisfies $\lVert\sigma(a)-a^p\rVert\le p^{-1}$ on $\mathcal O$. *IsLawOfLog* specifies an integral $F$ with $F(0,0)=0$ and $\ell(F(x,y))=\ell(x)+\ell(y)$. *BetaHyp* consists of *DivAB*, both defects equivalent to zero, and $B(ux,y)\sim B(x,u^py)$ for all $u^N=1$.

**Lemma 8.18a (StepZero_of) [Lean, read].** Assume *UnrOK* for $K,p,\sigma$, a primitive $N$th root $\zeta\in K$, *IsLawOfLog* for $F$, and the named *LawSymm*, *SimeqRules* and *LamModule*. If $B$ satisfies *BetaHyp*, then there is $G$ with *SuppOK*, $G\sim B$, $d_1G\sim0$ and $d_1(G^\tau)\sim0$. The named *DworkMv* supplies *LamModule*.

*Proof.* Zero constant coefficient of $F$ survives the inclusion into three variables. All three evaluations defining $d_1$ are thus substitution homomorphisms and their difference is $K$-linear. For $u^N=1$, *LawSymm* gives $F(ux,uy)=uF(x,y)$. Comparing the three substituted pairs gives
$$
d_1(H(ux,vy))(x,y,z)=(d_1H)(ux,uy,vz).
$$
Swapping after scaling exchanges $u,v$. For roots of unity the scaling entries are integral because the norm of each root is one, and their constant coefficients vanish.

Finite sums preserve $\sim0$ by *SimeqRules*. The division in this average is permitted by *LamModule_of*. Indeed $p\nmid N$, $\lVert N^{-1}\rVert=1$ and $\sigma(N^{-1})=N^{-1}$. The Dwork difference for $H/N$ is the difference for $H$ divided by $N$, preserving the bound in *DworkMv* and the zero constant coefficient. Take
$$
G(x,y)=N^{-1}\sum_{k=0}^{N-1} B(\zeta^kx,\zeta^{-pk}y).
$$
At $(a,b)$ the multiplier is $N^{-1}\sum_{k=0}^{N-1}(\zeta^{a-pb})^k$. It is $1$ on the congruence class and zero otherwise by the geometric sum. *DivAB* supplies vanishing on the axes. The rotation conjunct of *BetaHyp* at $\zeta^k$, followed by the integral substitution $y\mapsto\zeta^{-pk}y$, makes each summand equivalent to $B$. Average their differences to obtain $G\sim B$. By linearity and covariance the first coboundary is the average of $d_1B$ evaluated at $(\zeta^kx,\zeta^ky,\zeta^{-pk}z)$. The coboundary of the swap is the average of $d_1(B^\tau)$ evaluated at $(\zeta^{-pk}x,\zeta^{-pk}y,\zeta^kz)$. The two original defect hypotheses pass through these integral substitutions and through the average. $\square$

**Lemma 8.18b (FirstDeriv_of and CobLin_of) [Lean, read].** Let $p$ be prime with $\lVert p\rVert=p^{-1}$, and assume *IsLawOfLog*, *LawSymm* and *DivAB* for $G$. If $d_1G\sim0$, then $\partial_xG-\ell'(x)f_G(y)$ is integral. If $d_1(G^\tau)\sim0$, then $\mathrm{cob}_F f_G$ is integral.

*Proof.* The chain rule used here follows from the polynomial product rule. In the source, continuity of the shifted coefficient formula for the derivative and of substitution extends the identity by polynomial density. For zero-constant entries, this extension can be read coefficientwise since each target degree uses only a finite truncation. The auxiliary lemma *integral_lin* starts with $D\sim0$ and an integral zero-constant substitution $b$ with $D(b)=0$. Differentiate to get $\partial_e\exp D=(\exp D)\partial_eD$. On substitution by $b$, the exponential factor is $1$, hence $(\partial_eD)(b)=(\partial_e\exp D)(b)$. Derivatives preserve integrality since their coefficient multipliers are natural integers. Integral zero-constant substitution preserves integrality by the finite coefficient formula.

For $D=d_1G$, take $b=(x,0,z)$. *LawSymm* gives $F(x,0)=x$, and $G(0,z)=0$ by *DivAB*, so $D(b)=0$. Differentiate before restricting:
$$
(\partial_y D)(x,0,z)=(\partial_xG)(x,z)\phi(x)-f_G(z),\qquad
\phi(x)=(\partial_yF)(x,0).
$$
Differentiating the logarithm identity of the law in $y$ and setting $y=0$ gives $\ell'(x)\phi(x)=\ell'(0)=1$. The derivative $\ell'(T)=\sum_{i\ge0}p^i T^{p^{2i}-1}$ is integral. Multiplying the restricted derivative by $\ell'(x)$ proves the first claim.

For $D=d_1(G^\tau)$ take $b=(x,y,0)$. Its terms $G(z,F(x,y)),G(z,x),G(z,y)$ vanish there by *DivAB*. Differentiation in $z$ followed by restriction gives $f_G(F(x,y))-f_G(x)-f_G(y)$, which is integral by the same lemma. All composed pairs have zero constant entries, including the embedded law. The formal proof of *CobLin_of* leaves its *LawSymm* parameter unused. $\square$

**Theorem 8.18c (StepI_of and its two uses in BetaIsG_of) [Lean, read].** Under the assumptions of Lemma 8.18a, also assume completeness of $K$, the named *LemmaOne*, and *SwapRules* of Lemma 8.17a. The projected $G$ admits $c,c'\in\mathcal O$ with *DerivIs* for $(G,c)$ and $(G^\tau,c')$. With the remaining hypotheses of Theorem 8.17f, these same witnesses give $c'=-\sigma(c)$, $\sigma^2(c)=c$ and $B\sim\mathrm{Gser}(p,c,\sigma c)$.

*Proof.* More generally take any $G$ with *SuppOK* and both defects equivalent to zero. *SuppOK* implies *DivAB*. In particular $f_G(0)=0$, and Lemma 8.18b gives the integrality of $\mathrm{cob}_F f_G$. The named *LemmaOne* now writes $f_G=cg+\beta\ell+R$ with $\lVert c\rVert\le1$ and $R$ integral. This call uses completeness. The support of $f_G$ satisfies $1\equiv pj\pmod N$, or $j\equiv p\pmod N$ since $p^2\equiv1$. All exponents of $g$ lie in that class, whereas all exponents of $\ell$ are $1$ modulo $N$. On the class the coefficients of $f_G-cg$ are those of $R$, and off the class the coefficients of $f_G-cg$ are zero. Thus $f_G-cg$ is integral. The identity
$$
\partial_xG-c\ell'(x)g(y)
=\bigl(\partial_xG-\ell'(x)f_G(y)\bigr)+\ell'(x)(f_G(y)-cg(y))
$$
proves *DerivIs*. This is *StepI_of*.

The swap preserves *SuppOK* by $p^2\equiv1\pmod N$ and exchanges the defects since its square is the identity. Apply *StepI_of* again to obtain $c'$. The pair just constructed is passed into the already established *StepII*, *StepH*, *StepIII* and *StepIV* in Theorem 8.17f. Its conclusion for $G$, together with $G\sim B$ and symmetry and transitivity, gives the asserted conclusion for $B$. $\square$

**Remarks.**

1. **Deleting the second direction.** At $p=5$ take $B=\ell(x)y^5/5$ at the *BetaHyp* interface. It has *DivAB*, *SuppOK* and exact rotation symmetry because $25^i\equiv5\cdot5\pmod{24}$. The first defect vanishes. The projection is $B$ but $f_B=y^5/5$. If *DerivIs* held at $c$, its $x^0y^{5\cdot25^j}$ coefficients for every $j\ge1$ would force $c=0$, and its $x^0y^5$ coefficient would then be $1/5$. The failure is already at *StepI*. In the omitted defect $\mathrm{cob}_F(T^5/5)(x,y)\ell(z)$, the first factor has coefficient $1$ at $x^4y$. Hence its Dwork difference at $x^{20}y^5z^5$ has coefficient $1$, as the unexpanded defect has only $z$-exponents $25^i$. *DworkMv* rules out the omitted equivalence. The classification fails directly: in $\exp(B-\mathrm{Gser}(5,c,\sigma c))$ the coefficient of $x^{5\cdot25^j}y$ is $\sigma(c)/5^{j+1}$ since every term in the exponent contains $y$. Integrality for all $j$ forces $c=0$; then the coefficient of $xy^5$ is $1/5$ since every term contains $x$.
2. **Reading boundary.** The new local proof reading covers *LamModule_of*, *StepZero_of*, *FirstDeriv_of*, *CobLin_of* and *StepI_of*. *DworkMv*, *SimeqRules*, *LawSymm*, *LemmaOne* (whose producer `LemmaOne_of` is read in [§8.4.19](#8419-classifying-slice-coboundaries-and-the-lemmaone-supply)), *DivDeriv*, *DeIntegral* and *LemmaTwo* are named inputs. The two examples use §8.4.17's all-degree estimate. See the A2 reading table for the declarations and proof ranges. [A2 source and reading record](../sources/SOURCES.md#chapter-8-8418--projection-and-first-derivatives-for-betaisg)
3. **Classical context.** Serre uses a two-variable Frobenius quotient in §3, p. 419, citing Dwork's 1958 Lemma 1 and noting the Artin–Hasse alternative. Dwork's 1962 paper §4(a), pp. 55–57, uses that exponential to construct splitting functions. The projection and derivative proofs here follow the pinned A2 archive of Levent Alpöge with Claude. The exposition and worked inputs are the book's contribution. [Serre1960](https://www.numdam.org/item/SB_1958-1960__5__415_0/) [Dwork1962](https://www.numdam.org/item/PMIHES_1962__12__5_0/)


### 8.4.19 Classifying slice coboundaries and the LemmaOne supply

**Motivation [Expository].** In [§8.4.18](#8418-projection-and-first-derivatives-for-betaisg), unit-root projection (`StepZero_of`, Lemma 8.18a, cited here without re-proving) replaced an arbitrary `BetaHyp` input $B$ by a series $G$ supported on the congruence locus $n_0\equiv p n_1\pmod{p^2-1}$ (`SuppOK p G`), and zero-face differentiation (`FirstDeriv_of` and `CobLin_of`, Lemma 8.18b, likewise cited without re-proving) extracted from the two exponential-integrality defects $d_1 G\sim 0$ and $d_1(G^\tau)\sim 0$ two ordinary coefficient bounds on the linear slice $f_G(T):=\sum_{j\ge 0}[X_0^1 X_1^j]G\cdot T^j$:
$$\mathrm{Integral}\bigl(\partial_0 G-\ell'(X_0)f_G(X_1)\bigr)\qquad\text{and}\qquad\mathrm{Integral}\bigl(\mathrm{cob}_F(f_G)\bigr).$$
To convert the first bound into `DerivIs p G c` ($\partial_0 G-c\,\ell'(X_0)g_0(X_1)$ integral with $\lVert c\rVert\le 1$), Theorem 8.18c (`StepI_of`) invoked a single named classification theorem on one-variable formal power series, `Top.lemmaOne : LemmaOne := LemmaOne_of deIntegral lawSymm` (`src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FinalS.lean:48` — the `UniformThetaSubstitution` assembly file, distinct from the unrelated `FinalS.lean` wrappers in `CompanionTheory/AutomorphicTheory/CompactTopologicalForms/FinalS.lean` and `DenseThresholdCases/FinalS.lean` and from the `HermitianCurvatureProofs` Fourier-decay files). This subsection opens `LemmaOne_of` and reads in full its 540-line proof body in `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/NotDvdChoosePowMul.lean:1–540` together with its ultrametric integer-norm suppliers, while keeping `DeIntegral`, `LawSymm`, `LemmaTwo`, `DworkMv`, and `DivDeriv` as named `[Lean]` hypotheses.

Why must any zero-constant series $f\in K[[T]]$ whose formal-group coboundary $\mathrm{cob}_F(f)(X_0,X_1)=f(F(X_0,X_1))-f(X_0)-f(X_1)$ has integral coefficients decompose as
$$f=\alpha\,g_0+\beta\,\ell+R\qquad\bigl(\lVert\alpha\rVert\le 1,\ R\text{ integral}\bigr),$$
where $\ell(T)=\sum_{j\ge 0}p^{-j}T^{p^{2j}}$ and $g_0(T)=\sum_{j\ge 0}p^{-(j+1)}T^{p^{2j+1}}$, and why do the scalar bound $\lVert\alpha\rVert\le 1$, the *absence* of any norm bound on $\beta$, completeness of $K$, and $f(0)=0$ enter in the exact places they do? Because $F(X_0,X_1)=X_0+X_1+O(\deg 2)$ is integral, once all coefficients $h_d$ of a remainder $h$ below degree $n\ge 2$ are integral, the top-degree contribution of $h_n T^n$ to $[X_0^i X_1^{n-i}]\mathrm{cob}_F(h)$ ($0<i<n$) is $\binom{n}{i}h_n$ modulo integral lower-degree terms. By Lazard's classical binomial dichotomy (`[Lazard1955]`, §II–III, pp. 256–262), two cases occur:

1. *Non-prime-power degrees ($n\neq p^k$): automatic integrality (`low_up`).* Writing $n=p^k m$ with $p\nmid m$ and $m\ge 2$, Lucas's congruence gives $p\nmid\binom{p^k m}{p^k}$, so $\bigl\lVert\binom{n}{p^k}\bigr\rVert=1$ and $\lVert h_n\rVert\le 1$ immediately. No denominator can ever first appear strictly between consecutive powers of $p$.
2. *Prime-power degrees ($n=p^{k+1}$): alternating $g_0$/$\ell$ cancellation (`correct`, `good_succ`, `exists_limit`).* At $n=p^{k+1}$ every interior binomial coefficient is divisible by $p$, while $v_p\bigl(\binom{p^{k+1}}{p^k}\bigr)=1$ gives $\lVert p\,h_{p^{k+1}}\rVert\le 1$ (at worst a single factor of $p^{-1}$). At odd prime powers $p^{2j+1}$ ($k=2j$), $g_0$ has coefficient $p^{-(j+1)}$, so subtracting $(\mu_j p^j)g_0$ with $\mu_j:=p\,h_{p^{2j+1}}$ ($\lVert\mu_j\rVert\le 1$) kills $T^{p^{2j+1}}$ while preserving `Integral (cob F ·)` via `DeIntegral` because $\lVert a_j\rVert\le 1$; at even prime powers $p^{2j+2}$ ($k=2j+1$), $\ell$ has coefficient $p^{-(j+1)}$, so subtracting $(\nu_j p^j)\ell$ with $\nu_j:=p\,h'_{p^{2j+2}}$ ($\lVert\nu_j\rVert\le 1$) kills $T^{p^{2j+2}}$ while preserving `Integral (cob F ·)` unconditionally because $\mathrm{cob}_F(\ell)=0$. Each subtraction alters higher prime-power coefficients, so $(a_j,b_j)$ must be driven to $j\to\infty$; completeness of $K$ turns $\lVert a_{j+1}-a_j\rVert,\lVert b_{j+1}-b_j\rVert\le p^{-j}$ into limits $(\alpha,\beta)$ with $\lVert\alpha\rVert\le 1$ (whereas $b_0=[T^1]f$ starts unrestricted, leaving $\beta$ unbounded), and in `StepI_of` congruence support modulo $p^2-1$ deletes $\beta\,\ell$ without ever needing a bound on $\beta$.

**Worked examples [Expository].** Fix $p=5$ ($N=p^2-1=24$), work over $K_0=\mathrm{Frac}\,W(\overline{\mathbb F}_5)$ with Frobenius $\sigma=\sigma_K$ (or $\mathbb Q_5$ in Example 3(a)), and fix $F$ satisfying `IsLawOfLog 5 F`. Both calculations below run the actual two-step recurrence $(a_j,b_j)$ of `LemOne.exists_limit` (`NotDvdChoosePowMul.lean:403–524`) across *all* stages $j\ge 0$ without finite truncation.

1. **A nonzero Frobenius-twisted scalar at $p=5$: non-terminating odd-power approximation and return to `StepI_of`.** Choose $\bar\alpha\in\mathbb F_{25}\setminus\mathbb F_5$ with $\bar\alpha^2=2$ and set $s:=[\bar\alpha]\in W(\mathbb F_{25})^\times$, so $\lVert s\rVert=1$, $\sigma(s)=[\bar\alpha^5]=[4\bar\alpha]=-s\neq s$, and $\sigma^2(s)=s$. Consider the two-variable series
   $$G_{\mathrm{tw}}(X_0,X_1):=\mathrm{Gser}(5,s,-s)+H_{\mathrm{int}}(X_0,X_1),\qquad H_{\mathrm{int}}(X_0,X_1):=5s\sum_{m=0}^\infty X_0 X_1^{5^{2m+1}}.$$
   - *All-orders check of the `StepI` hypotheses.* Every monomial of $H_{\mathrm{int}}$ has bidegree $(1,5^{2m+1})$ with $1\ge 1$, $5^{2m+1}\ge 1$, and $1\equiv 25^{m+1}=5\cdot 5^{2m+1}\pmod{24}$; combined with $\mathrm{Gser}(5,s,-s)$ ([§8.4.17](#8417-assembling-betaisg-partial-coboundary-remainders-the-two-variable-support-test-and-the-frobenius-fixed-scalar), Example 1), `SuppOK 5 G_tw` holds identically. Because $F\in W[[X_0,X_1]]$ has $F(0,0)=0$ and $H_{\mathrm{int}}\in 5W[[X_0,X_1]]$ has $H_{\mathrm{int}}(0,0)=0$, both $d_1 F\,H_{\mathrm{int}}$ and $d_1 F\,(H_{\mathrm{int}}^\tau)$ lie in $5W[[X_0,X_1,X_2]]$ with zero constant term; for every $k\ge 1$, $v_5(5^k/k!)=k-v_5(k!)>k-k/4>0$ (equivalently by `ExpIntegral` or `DworkMv`), so $\exp(d_1 F\,H_{\mathrm{int}})$ and $\exp(d_1 F\,(H_{\mathrm{int}}^\tau))$ are $W$-integral across all bidegrees, and `SimeqRules` adds them to $d_1 F\,\mathrm{Gser}(5,s,-s)\sim 0$ and $d_1 F\,(\mathrm{Gser}(5,s,-s)^\tau)\sim 0$ to establish $d_1 F\,G_{\mathrm{tw}}\sim 0$ and $d_1 F\,(G_{\mathrm{tw}}^\tau)\sim 0$.
   - *Closed-form run of `LemOne` across all $j\ge 0$.* The slice $f_{\mathrm{tw}}(T):=[X_0^1]G_{\mathrm{tw}}=s\,g_0(T)+5s\sum_{m=0}^\infty T^{5^{2m+1}}$ satisfies $f_{\mathrm{tw}}(0)=0$, and Lemma 8.18b (`CobLin_of`) supplies `Integral (cob F f_tw)` (directly, $\mathrm{cob}_F(f_{\mathrm{tw}})=s\,\mathrm{cob}_F(g_0)+5s\sum_{m\ge 0}(F^{5^{2m+1}}-X_0^{5^{2m+1}}-X_1^{5^{2m+1}})$ is integral by `DeIntegral` and `Integral F`). At $j=0$, `good_zero` sets $(a_0,b_0)=(0,[T^1]f_{\mathrm{tw}})=(0,0)$. At $j=0\to 1$, $[T^5]\mathrm{rem}_5(f_{\mathrm{tw}},0,0)=s\bigl(\frac15+5\bigr)=\frac{26}{5}s$, so `good_succ` forms
     $$\mu_0=5\cdot\frac{26}{5}s=26s=(1+5^2)s\quad(\lVert\mu_0\rVert=1),\qquad a_1=26s,\qquad \nu_0=0,\qquad b_1=0.$$
     Notice why the process does not terminate at $j=1$: stage $0$ absorbs the integral $5s T^5$ piece into $a_1$, overshooting $s$ by $+25s$ and creating new denominators $-25s\cdot 5^{-(m+1)}$ in $r_1(T)$ for $m\ge 2$ (starting with $+\frac{24}{5}s\,T^{3125}$ at $m=2$). By induction on $j\ge 1$, the `good_succ` state is
     $$a_j=\bigl(1+5^{j+1}\bigr)s,\qquad b_j=0,\qquad r_j(T):=\mathrm{rem}_5(f_{\mathrm{tw}},a_j,0)=\sum_{m=0}^\infty s\bigl(5-5^{j-m}\bigr)T^{5^{2m+1}}.$$
     Indeed, for $m<j$ ($d=5^{2m+1}<5^{2j+1}$), $j-m\ge 1$ puts $s(5-5^{j-m})\in 5W$ of norm $\le 5^{-1}\le 1$ (`Good` holds); at $m=j$ ($d=5^{2j+1}$), $[T^{5^{2j+1}}]r_j=s(5-5^0)=4s$ (while $m=j+1$ still carries the non-integral pole $\frac{24}{5}s$), giving $\mu_j=5\cdot(4s)=20s$ ($\lVert\mu_j\rVert=5^{-1}\le 1$), $a_{j+1}=\bigl(1+5^{j+1}\bigr)s+20s\cdot 5^j=\bigl(1+5^{j+2}\bigr)s$ with $\lVert a_{j+1}-a_j\rVert=5^{-(j+1)}\le 5^{-j}$, and $\nu_j=0$, $b_{j+1}=0$ since $r_j^{(1)}$ vanishes on all even powers $T^{5^{2m}}$. Passing to the $5$-adic limit in $K_0$ gives $\alpha=\lim_{j\to\infty}(1+5^{j+1})s=s\in W(\mathbb F_{25})^\times$ ($\sigma(\alpha)=-\alpha\neq\alpha$), $\beta=0$, and the integral remainder $R_{\mathrm{tw}}(T)=5s\sum_{m=0}^\infty T^{5^{2m+1}}\in 5W[[T]]$.
   - *Return to `StepI_of` and `BetaIsG_of`.* `StepI_of` (`ConstantCoeffLawFirstTwoOfThree.lean:426–474`) multiplies $f_{\mathrm{tw}}(X_1)-s\,g_0(X_1)=R_{\mathrm{tw}}(X_1)$ by the integral series $\ell'(X_0)$ and adds it to the integral series $\partial_0 G_{\mathrm{tw}}-\ell'(X_0)f_{\mathrm{tw}}(X_1)=\bigl(\partial_0\mathrm{Gser}(5,s,-s)-s\ell'(X_0)g_0(X_1)\bigr)+\bigl(1-\ell'(X_0)\bigr)R_{\mathrm{tw}}(X_1)$ (supplied by `FirstDeriv_of`); cancelling $-\ell'(X_0)R_{\mathrm{tw}}(X_1)$ leaves $\bigl(\partial_0\mathrm{Gser}(5,s,-s)-s\ell'(X_0)g_0(X_1)\bigr)+R_{\mathrm{tw}}(X_1)\in W[[X_0,X_1]]$, certifying `DerivIs 5 G_tw s`. On the swapped series $G_{\mathrm{tw}}^\tau=\mathrm{Gser}(5,s,-s)+5s\sum_{m\ge 0}X_0^{5^{2m+1}}X_1$, every summand $X_0^{5^{2m+1}}X_1$ has $X_0$-degree $5^{2m+1}\ge 5>1$, so $[X_0^1](G_{\mathrm{tw}}^\tau)=s\,g_0(T)$ (`StepI_of` yields $c'=s=-\sigma(s)$), and `BetaIsG_of` locks $s+\sigma(s)=0$ and $G_{\mathrm{tw}}\sim\mathrm{Gser}(5,s,\sigma s)$.

2. **Coexisting integral remainder $R$ and unbounded $\beta\,\ell$ across all orders ($p=5$).** Consider the one-variable series
   $$f_{\mathrm{mix}}(T):=g_0(T)+\frac{1}{5}\,\ell(T)+R_0(T),\qquad R_0(T):=T^2+T^6+\sum_{m=1}^\infty T^{5^{2m}}\in\mathbb Z[[T]].$$
   - *All-orders check of $f_{\mathrm{mix}}(0)=0$ and `Integral (cob F f_mix)`, plus degree-$25$ cancellation.* Clearly $f_{\mathrm{mix}}(0)=0$. Since $F(0,0)=0$ and $\mathrm{cob}_F(\ell)=0$, linearity of $\mathrm{cob}_F$ (`cob_comb`, `:362–373`) gives
     $$\mathrm{cob}_F(f_{\mathrm{mix}})=\mathrm{cob}_F(g_0)+\frac{1}{5}\underbrace{\mathrm{cob}_F(\ell)}_{=\,0}+\mathrm{cob}_F(R_0)=\mathrm{cob}_F(g_0)+\bigl(F^2-X_0^2-X_1^2\bigr)+\bigl(F^6-X_0^6-X_1^6\bigr)+\sum_{m=1}^\infty\bigl(F^{5^{2m}}-X_0^{5^{2m}}-X_1^{5^{2m}}\bigr).$$
     Here $\mathrm{cob}_F(g_0)$ is integral by `DeIntegral`, and because $F$ is integral with $F(0,0)=0$, each summand $F^d-X_0^d-X_1^d$ is integral of order $\ge d$, so the infinite sum converges coefficientwise to an integral series (`coeff_subst`). It is instructive to watch why $\frac15\ell(T)$ — which has coefficient $\frac1{25}$ at $T^{25}$ and norm $\lVert\frac15\rVert=5>1$ at $T^1$ — creates no $5$-adic pole in $\mathrm{cob}_F(f_{\mathrm{mix}})$: from $\ell(T)=T+\frac15 T^{25}+O(T^{625})$ and $\ell(F)=\ell(X_0)+\ell(X_1)$, the law expands as $F(X_0,X_1)=X_0+X_1-\frac15\bigl((X_0+X_1)^{25}-X_0^{25}-X_1^{25}\bigr)+O(\deg 49)$. At bidegree $(5,20)$, $[X_0^5 X_1^{20}]F=-\frac15\binom{25}{5}=-\frac{53130}{5}=-10626\in\mathbb Z$, so in $\mathrm{cob}_F(\frac15\ell)$ the $d=1$ term $\frac15\cdot(-10626)=-\frac{10626}{5}$ cancels the $d=25$ term $\frac1{25}\binom{25}{5}=+\frac{10626}{5}$ to $0$, leaving $[X_0^5 X_1^{20}]\mathrm{cob}_F(f_{\mathrm{mix}})=[X_0^5 X_1^{20}]\mathrm{cob}_F(g_0)+\binom{25}{5}\in W$.
   - *Binomial witnesses and closed-form run of `LemOne` across all $j\ge 0$.* At $j=0$, `good_zero` sets $a_0=0$ and $b_0=[T^1]f_{\mathrm{mix}}=\frac15$ (so $\lVert b_0\rVert=5>1$, permitted because `Good` bounds only $\lVert a_j\rVert\le 1$), leaving $r_0(T)=g_0(T)+R_0(T)$ with $[T^0]r_0=[T^1]r_0=0$. Between prime powers, `exists_not_dvd_choose` tests non-prime-power degrees via unit binomial coefficients: at $d=2=5^0\cdot 2$ ($i=1$, $\binom{2}{1}=2$, $\lVert 2\rVert=1$) we read $[X_0 X_1]\mathrm{cob}_F(r_0)=2[T^2]r_0=2$; after subtracting $a_1 g_0$ with $\mu_0=5\cdot[T^5]r_0=1$ ($a_1=1$), `low_up` on $5<d<25$ tests $d=6=5^0\cdot 6$ ($i=1$, $\binom{6}{1}=6\equiv 1\pmod 5$) and $d=10=5^1\cdot 2$ ($i=5$, where Lucas's congruence gives $\binom{10}{5}=252\equiv\binom{2}{1}=2\not\equiv 0\pmod 5$, $\lVert 252\rVert=1$). At the even prime power $d=25=5^2$, $r_0^{(1)}(T)=R_0(T)$ has $[T^{25}]r_0^{(1)}=1$, so `good_succ` computes $\nu_0=5\cdot 1=5$ ($\lVert\nu_0\rVert=5^{-1}\le 1$) and $b_1=\frac15+5=\frac{26}{5}$, absorbing $T^{25}$ into $\ell$ at the cost of shifting every higher $T^{5^{2m}}$ ($m\ge 1$) by $-5\cdot 5^{-m}$. By induction on $j\ge 1$,
     $$a_j=1,\qquad b_j=\frac{1}{5}+5^j,\qquad r_j(T)=\mathrm{rem}_5(f_{\mathrm{mix}},a_j,b_j)=-5^j T+T^2+T^6+\sum_{m=1}^\infty\bigl(1-5^{j-m}\bigr)T^{5^{2m}}.$$
     Indeed, $r_j$ vanishes on all odd prime powers $T^{5^{2m+1}}$ (so $\mu_j=0$ and $a_{j+1}=1$), satisfies $\lVert 1-5^{j-m}\rVert\le 1$ for $1\le m\le j$ (`Good` holds up to $5^{2j+1}$), and at $m=j+1$ ($d=5^{2j+2}$) has $[T^{5^{2j+2}}]r_j=1-5^{-1}=\frac45$, yielding $\nu_j=5\cdot\frac45=4$ ($\lVert\nu_j\rVert=1$) and $b_{j+1}=\bigl(\frac15+5^j\bigr)+4\cdot 5^j=\frac15+5^{j+1}$ with $\lVert b_{j+1}-b_j\rVert=5^{-j}$. In the $5$-adic limit, $5^j\to 0$ gives
     $$\alpha=1\quad(\lVert\alpha\rVert=1),\qquad \beta=\lim_{j\to\infty}\Bigl(\frac{1}{5}+5^j\Bigr)=\frac{1}{5}\quad(\lVert\beta\rVert=5>1),\qquad R(T)=R_0(T)\in\mathbb Z[[T]],$$
     exhibiting an all-orders decomposition in which $\alpha g_0$, a non-integral $\beta\,\ell$, and a full integral remainder $R$ with both non-prime-power ($T^2,T^6$) and prime-power ($T^{5^{2m}}$) terms all coexist.

3. **Deleting an antecedent: actual failure without `[CompleteSpace K]` in `LemmaOne` and without `SuppOK` in `StepI_of`.**
   - *(a) Dropping completeness `[CompleteSpace K]` in `LemmaOne` ($p=5$, $K=(\mathbb Q,\lVert\cdot\rVert_5)$, $\sigma=\mathrm{id}_{\mathbb Q}$).* Equip $K=\mathbb Q$ with the $5$-adic absolute value $\lVert\cdot\rVert_5$ ($\lVert 5\rVert_5=5^{-1}$). Every conjunct of `UnrOK ℚ 5 id` holds unconditionally: $5>2$ is prime, $\lVert 5\rVert_5=5^{-1}$, $\lVert q\rVert_5\in 5^{\mathbb Z}$ for $q\in\mathbb Q^\times$, and for $a\in\mathbb Q$ with $\lVert a\rVert_5\le 1$ ($a\in\mathbb Z_{(5)}$), Fermat's little theorem gives $a^5\equiv a\pmod{5\mathbb Z_{(5)}}$, i.e. $\lVert\mathrm{id}(a)-a^5\rVert_5\le 5^{-1}$. Since $\ell(T)=T+\sum_{j\ge 1}5^{-j}T^{25^j}\in\mathbb Q[[T]]$ has formal compositional inverse $\lambda(T)\in\mathbb Q[[T]]$, the rational series $F(X_0,X_1):=\lambda(\ell(X_0)+\ell(X_1))\in\mathbb Q[[X_0,X_1]]$ satisfies $F(0,0)=0$ and $\mathrm{cob}_F(\ell)=0$; under the isometric embedding $(\mathbb Q,\lVert\cdot\rVert_5)\hookrightarrow\mathbb Q_5$, the uniqueness clause of the named `LawExists` (`IsLawOfLog.lean:47–49`) identifies $F$ with the integral law over $\mathbb Q_5$, so `IsLawOfLog 5 F` holds over $(\mathbb Q,\lVert\cdot\rVert_5)$ as well. Now let $w\in\mathbb Z_5\setminus\mathbb Q$ be the $5$-adic square root of $-1$ congruent to $2\pmod 5$ ($w^2=-1$, so $w\notin\mathbb Q$; its rational Hensel partial sums $s_0=2,s_1=7,s_2=57,s_3=182,\dots\in\mathbb Z$ satisfy $s_j^2\equiv -1\pmod{5^{j+1}}$ and $\lVert s_j-w\rVert_5\le 5^{-(j+1)}$), and define
     $$f_{\mathbb Q}(T):=\sum_{j=0}^\infty\frac{s_j}{5^{j+1}}T^{5^{2j+1}}\in\mathbb Q[[T]].$$
     Then $f_{\mathbb Q}(0)=0$, and over $\mathbb Q_5$ we have $f_{\mathbb Q}-w\,g_0=\sum_{j\ge 0}\frac{s_j-w}{5^{j+1}}T^{5^{2j+1}}=:R_w\in\mathbb Z_5[[T]]$ with $R_w(0)=0$. Hence in $\mathbb Q_5[[X_0,X_1]]$ (and therefore in $(\mathbb Q,\lVert\cdot\rVert_5)$ by isometry), $\mathrm{cob}_F(f_{\mathbb Q})=w\,\mathrm{cob}_F(g_0)+\mathrm{cob}_F(R_w)$ is $5$-adically integral by the named `DeIntegral` over $\mathbb Q_5$ and `Integral F`. Yet **no** $(\alpha,\beta,R)\in\mathbb Q\times\mathbb Q\times\mathbb Q[[T]]$ with $\forall n,\ \lVert[T^n]R\rVert_5\le 1$ satisfies $f_{\mathbb Q}=\alpha g_0+\beta\ell+R$: reading $[T^{5^{2j+1}}]$ (where $\ell$ vanishes) yields $\lVert(s_j-\alpha)/5^{j+1}\rVert_5\le 1$, so $\lVert\alpha-s_j\rVert_5\le 5^{-(j+1)}$ and $\lVert\alpha-w\rVert_5\le\max(\lVert\alpha-s_j\rVert_5,\lVert s_j-w\rVert_5)\le 5^{-(j+1)}$ for all $j\ge 0$, forcing $\alpha=w\notin\mathbb Q$.
   - *(b) Dropping `SuppOK p G` in `StepI_of` ($G_{\mathrm{bad}}(X_0,X_1):=\ell(X_0)\ell(X_1)$, unconditional).* At $p=5$ over any complete $(K,\sigma)$ with `UnrOK K 5 σ` and `IsLawOfLog 5 F`, $G_{\mathrm{bad}}=\ell(X_0)\ell(X_1)$ satisfies `DivAB G_bad`, $G_{\mathrm{bad}}^\tau=G_{\mathrm{bad}}$, and $d_1 F\,G_{\mathrm{bad}}=\mathrm{in3}(\mathrm{cob}_F(\ell))\,\ell(X_2)=0$ identically, so both $d_1 F\,G_{\mathrm{bad}}\sim 0$ and $d_1 F\,(G_{\mathrm{bad}}^\tau)\sim 0$ hold without calling `DworkMv`; only `SuppOK 5 G_bad` fails (at $(1,1)$, $1\not\equiv 5\pmod{24}$). Its slice $f_{G_{\mathrm{bad}}}(T)=\ell(T)$ satisfies `LemmaOne` with $(\alpha,\beta,R)=(0,1,0)$, leaving $\beta=1\neq 0$ unkilled, and for *every* $c\in K$ the series $\partial_0 G_{\mathrm{bad}}-c\,\ell'(X_0)g_0(X_1)=\ell'(X_0)\bigl(\ell(X_1)-c\,g_0(X_1)\bigr)$ has $(0,5^{2j})$-coefficient $5^{-j}$ of norm $5^j\to\infty$ ($j\ge 1$), so `DerivIs 5 G_bad c` fails.

**Definitions and exact declaration check [Lean, read].** Work in namespace `Formalism.InvariantFactorPaths.G7`. Recall from `IsLawOfLog.lean:13–42` and `OddLogRelation.lean:13–33` that $\ell=\mathtt{lgF}\;K\;p$, $g_0=\mathtt{g0F}\;K\;p$, $\mathrm{cob}_F(f)=f(F(X_0,X_1))-f(X_0)-f(X_1)$, `IsLawOfLog p F` means $F(0,0)=0$, `Integral F`, and $\mathrm{cob}_F(\ell)=0$, and `UnrOK K p σ` packages `p.Prime`, $2<p$, $\lVert(p:K)\rVert=p^{-1}$, discrete $p^{\mathbb Z}$ norms on $K^\times$, and $\lVert\sigma(a)-a^p\rVert\le p^{-1}$ on $\lVert a\rVert\le 1$.

1. *The classification interface `LemmaOne` (`IsLawOfLog.lean:73–80`) and wrapper `Top.lemmaOne` (`FinalS.lean:48`).* `LemmaOne` states that for every complete ultrametric characteristic-zero normed field $K$, $(p,\sigma)$ with `UnrOK K p σ`, $F$ with `IsLawOfLog p F`, and $f\in K[[T]]$ with $f(0)=0$ (`PowerSeries.constantCoeff f = 0`) and `Integral (cob F f)`, there exist $\alpha,\beta\in K$ and $R\in K[[T]]$ such that
   $$\lVert\alpha\rVert\le 1,\qquad\forall n\in\mathbb N,\ \bigl\lVert[T^n]R\bigr\rVert\le 1,\qquad\text{and}\qquad f=\alpha\,g_0+\beta\,\ell+R.$$
   In `FinalS.lean:48`, `Top.lemmaOne : LemmaOne := LemmaOne_of deIntegral lawSymm` supplies this interface to `Top.stepI := StepI_of lemmaOne firstDeriv cobLin` (`:54`) and `Top.lemmaTwo := LemmaTwo_of lemmaOne lawSymm` (`:49`, retained at `[Lean]`).
2. *Remainder series and two-step inductive invariant (`NotDvdChoosePowMul.lean:380–402`).* For $f\in K[[T]]$ and $a,b\in K$, `LemOne` defines
   $$\mathrm{rem}_p(f,a,b):=f-a\,g_0-b\,\ell\in K[[T]],$$
   and for $j\in\mathbb N$, `LemOne.Good p f j a b` holds iff $\lVert a\rVert\le 1$ and $\bigl\lVert[T^d]\mathrm{rem}_p(f,a,b)\bigr\rVert\le 1$ for all $d<p^{2j+1}$. Note that in `LemmaOne_of` (`:529–539`), `obtain ⟨hp, -, hnp, -, hσ⟩ := hU` discards *both* $2<p$ and the discrete-valuation clause of `UnrOK`, passes $(\sigma,h_\sigma)$ solely to `hDe : DeIntegral` to obtain `hde : Integral (cob F (g0F K p))` (`:532`), projects only the linear-term clause `hF1 : ∀ n, n.degree = 1 → coeff n F = 1` from `hL : LawSymm` (`:533`), and runs `LemOne.exists_limit` for any prime $p$.

**Lemma 8.19a (Lazard's binomial dichotomy, ultrametric integer norms, and top-degree coefficients of $F^n$) [Lean, read].**

1. *(`LemOne.not_dvd_choose_pow_mul`, `exists_not_dvd_choose`, `padicValNat_choose_pow`, `NotDvdChoosePowMul.lean:16–57`) Let $p$ be prime. If $p\nmid m$, then $p\nmid\binom{p^k m}{p^k}$ for every $k\in\mathbb N$; consequently, if $n\ge 2$ satisfies $\forall k,\ n\neq p^k$, there exists $i$ with $0<i<n$ and $p\nmid\binom{n}{i}$. At prime powers, $v_p\bigl(\binom{p^{k+1}}{p^k}\bigr)=1$ for every $k\in\mathbb N$.*
2. *(`norm_natCast_eq_one_of_not_dvd`, `NormNatCastEqOneOfNotDvd.lean:7–28` and `NormNatCastEqPowPadicValNat.lean:17–20`; `norm_natCast_eq_pow_padicValNat`, `:21–29`) Over an ultrametric normed field $K$, if $p$ is prime and $\lVert(p:K)\rVert<1$, then $p\nmid m$ implies $\lVert(m:K)\rVert=1$, and $n\neq 0$ implies $\lVert(n:K)\rVert=\lVert(p:K)\rVert^{v_p(n)}$.*
3. *(`LemOne.integral_mul`, `integral_pow`, `order_sub_lin`, `order_pow_sub_lin`, `coeff_lin_pow`, `coeff_pow_top`, `NotDvdChoosePowMul.lean:62–184`) Over an ultrametric normed field $K$, `Integral` is closed under multiplication and natural powers. Over any field $K$, if $F\in K[[X_0,X_1]]$ satisfies $F(0,0)=0$ and $[X^d]F=1$ whenever $\deg(d)=1$, then $\mathrm{ord}\bigl(F-(X_0+X_1)\bigr)\ge 2$, $\mathrm{ord}\bigl(F^n-(X_0+X_1)^n\bigr)\ge n+1$ for all $n\in\mathbb N$, and $[X_0^i X_1^{n-i}](F^n)=\binom{n}{i}$ for $0\le i\le n$.*

*Proof.* (1) Induct on $k$ (`:19–36`). For $k=0$, $\binom{m}{1}=m$ is not divisible by $p$. For $k+1$, Lucas's theorem (`Choose.choose_modEq_choose_mod_mul_choose_div_nat`) gives $\binom{p^{k+1}m}{p^{k+1}}\equiv\binom{0}{0}\binom{p^k m}{p^k}=\binom{p^k m}{p^k}\pmod p$ since $p\mid p^{k+1}m$ and $p\mid p^{k+1}$, carrying non-divisibility from $k$ to $k+1$. If $n\ge 2$ is not a power of $p$ (`:37–46`), factor $n=p^k m$ with $p\nmid m$ (`Nat.exists_eq_pow_mul_and_not_dvd`); then $m\neq 0$ (else $p\mid 0$) and $m\neq 1$ (else $n=p^k$), so $m\ge 2$, giving $0<p^k<p^k m=n$ and $p\nmid\binom{n}{p^k}$. For $n=p^{k+1}$ (`:47–57`), `Nat.Prime.emultiplicity_choose_prime_pow_add_emultiplicity` at $p^k\le p^{k+1}$ gives $v_p\binom{p^{k+1}}{p^k}+v_p(p^k)=k+1$, and $v_p(p^k)=k$ (`padicValNat.prime_pow`) leaves $v_p\binom{p^{k+1}}{p^k}=1$.

(2) By the ultrametric triangle inequality, $\lVert(m:K)\rVert\le 1$ (`norm_natCast_le_one`, `NormNatCastEqOneOfNotDvd.lean:10`). If $\lVert(m:K)\rVert<1$, coprimality of $p$ and $m$ (`:13–14`) supplies $a,b\in\mathbb Z$ with $ap+bm=1$; casting into $K$ and using $\lVert(c:K)\rVert\le 1$ for $c\in\mathbb Z$ (`:18–24`) gives $1=\lVert ap+bm\rVert\le\max(\lVert a\rVert\lVert p\rVert,\lVert b\rVert\lVert m\rVert)<1$, a contradiction (`:25–27`). For $n\neq 0$ (`NormNatCastEqPowPadicValNat.lean:21–29`), factoring $n=p^{v_p(n)}m$ with $p\nmid m$ (`ordProj_mul_ordCompl_eq_self`, `not_dvd_ordCompl`) and taking norms yields $\lVert(n:K)\rVert=\lVert(p:K)\rVert^{v_p(n)}\cdot 1$.

(3) In $[X^n](f g)=\sum_{u+v=n}f_u g_v$, ultrametric subadditivity and $\lVert f_u\rVert\lVert g_v\rVert\le 1$ give `integral_mul` (`:62–70`), and induction on $d$ gives `integral_pow` (`:71–80`). Next, $F-(X_0+X_1)$ vanishes at $d=0$ by $F(0,0)=0$ and at $d=(1,0),(0,1)$ because $[X^d]F=1=[X^d](X_0+X_1)$, so `nat_le_order` gives $\mathrm{ord}(F-L)\ge 2$ for $L:=X_0+X_1$ (`:87–126`). Inducting on $n$ via $F^{n+1}-L^{n+1}=F(F^n-L^n)+(F-L)L^n$ (`:133–136`), $\mathrm{ord}(F)\ge 1$ and $\mathrm{ord}(F^n-L^n)\ge n+1$ bound the first product below by $n+2$, while $\mathrm{ord}(F-L)\ge 2$ and $\mathrm{ord}(L^n)\ge n$ bound the second below by $n+2$, so `min_order_le_add` gives $\mathrm{ord}(F^{n+1}-L^{n+1})\ge n+2$ (`:138–149`). Since $(i,n-i)$ has total degree $n<n+1$, $[X_0^i X_1^{n-i}](F^n-L^n)=0$ (`coeff_of_lt_order`, `:178–183`), and the binomial expansion of $L^n$ isolates $\binom{n}{i}$ (`:154–173`). $\square$

**Lemma 8.19b (Coboundary bootstrap `low_up` and model-series cancellation `correct`) [Lean, read].** *Let $K$ be a characteristic-zero ultrametric normed field, $p$ a prime with $\lVert(p:K)\rVert=p^{-1}$, and $F\in K[[X_0,X_1]]$ an integral zero-constant series with $[X^d]F=1$ for $\deg(d)=1$.*

1. *(`norm_coeff_mul_choose`, `norm_coeff_of_not_pow`, `norm_coeff_of_pow`, `low_up`, `NotDvdChoosePowMul.lean:195–296`) Let $h\in K[[T]]$ satisfy `Integral (cob F h)`. If $\lVert h_d\rVert\le 1$ for all $d<n$, then $\bigl\lVert h_n\binom{n}{i}\bigr\rVert\le 1$ for every $0<i<n$. Consequently:*
   - *if $n\ge 2$ is not a power of $p$ and $\lVert h_d\rVert\le 1$ for all $d<n$, then $\lVert h_n\rVert\le 1$; hence $\forall d\le p^k,\ \lVert h_d\rVert\le 1$ implies $\forall d<p^{k+1},\ \lVert h_d\rVert\le 1$ (`low_up`);*
   - *if $\lVert h_d\rVert\le 1$ for all $d<p^{k+1}$, then $\bigl\lVert p\,h_{p^{k+1}}\bigr\rVert\le 1$ (`norm_coeff_of_pow`).*
2. *(`correct`, `g_zero_low_coeff_norm`, `lg_low`, `cob_comb`, `:297–373`) Suppose $h,\psi,h'\in K[[T]]$ satisfy `Integral (cob F h)`, $\lVert h_d\rVert\le 1$ for $d<p^{k+1}$, $\lVert p^j\psi_d\rVert\le 1$ for $d<p^{k+1}$, $\psi_{p^{k+1}}=p^{-(j+1)}$, $h'=h-(p\,h_{p^{k+1}}p^j)\psi$, and `Integral (cob F h')`. Then $\lVert p\,h_{p^{k+1}}\rVert\le 1$ and $\lVert h'_d\rVert\le 1$ for all $d<p^{k+2}$. Moreover, $\psi=g_0$ satisfies the template hypotheses at $(k,j)=(2j,j)$ ($p^{k+1}=p^{2j+1}$), $\psi=\ell$ satisfies them at $(k,j)=(2j+1,j)$ ($p^{k+1}=p^{2j+2}$), and $\mathrm{cob}_F(f-a g_0-b\ell)=\mathrm{cob}_F(f)-a\,\mathrm{cob}_F(g_0)-b\,\mathrm{cob}_F(\ell)$.*

*Proof.* (1) Fix $0<i<n$ and put $e:=(i,n-i)\in\mathbb N^2$ of degree $n$ (`:202–206`). Because $e_0=i>0$ and $e_1=n-i>0$, the single-variable embeddings $h(X_0)$ and $h(X_1)$ vanish at $e$ (`coeff_single_variable_series`, `TopsChoicePartA.lean:43–59`; `NotDvdChoosePowMul.lean:207–218`). Since $F(0,0)=0$, $\mathrm{ord}(F^d)\ge d$, so $[X^e](F^d)=0$ whenever $d>n$, truncating `PowerSeries.coeff_subst` to $0\le d\le n$ (`:219–231`). Splitting off $d=n$ via $[X^e](F^n)=\binom{n}{i}$ (Lemma 8.19a(3), `:232–236`) gives
$$[X^e]\mathrm{cob}_F(h)=\sum_{d=0}^{n-1}h_d\,[X^e](F^d)+h_n\binom{n}{i}.$$
By `integral_pow` and $\lVert h_d\rVert\le 1$ ($d<n$), the sum over $d<n$ has norm $\le 1$ (`:237–240`); subtracting it from $[X^e]\mathrm{cob}_F(h)$ (norm $\le 1$) gives $\bigl\lVert h_n\binom{n}{i}\bigr\rVert\le 1$ (`norm_sub_le_max`, `:191–194,241–246`). When $n\ge 2$ is not a power of $p$, Lemma 8.19a(1)–(2) supplies $0<i<n$ with $\bigl\lVert\binom{n}{i}\bigr\rVert=1$, giving $\lVert h_n\rVert\le 1$ (`:258–262`); strong induction on $d<p^{k+1}$ then gives `low_up` because no $p^m$ can satisfy $p^k<p^m<p^{k+1}$ (`:283–296`). At $n=p^{k+1}$, taking $i=p^k<p^{k+1}$ gives $\bigl\lVert\binom{p^{k+1}}{p^k}\bigr\rVert=\lVert p\rVert^1=\lVert p\rVert$ by Lemma 8.19a(1)–(2), whence $\lVert p\,h_{p^{k+1}}\rVert\le 1$ (`:271–274`).

(2) Set $\mu:=p\,h_{p^{k+1}}$, so $\lVert\mu\rVert\le 1$ by (1) (`:309`). To prove $\lVert h'_d\rVert\le 1$ for $d<p^{k+2}$, `low_up` applied to $h'$ at $k+1$ reduces the goal to $d\le p^{k+1}$ (`:314`). For $d<p^{k+1}$, $h'_d=h_d-\mu\,(p^j\psi_d)$ has norm $\le\max(\lVert h_d\rVert,\lVert\mu\rVert\lVert p^j\psi_d\rVert)\le 1$ (`:316–319`). For $d=p^{k+1}$, $\psi_{p^{k+1}}=p^{-(j+1)}$ and $(p:K)\neq 0$ give $h'_{p^{k+1}}=h_{p^{k+1}}-p\,h_{p^{k+1}}p^j p^{-(j+1)}=0$, of norm $0\le 1$ (`:320–326`). Next, any nonzero coefficient of $g_0$ below $p^{2j+1}$ sits at $d=p^{2i+1}$ with $2i+1<2j+1$ (`coeff_g0F_ne_zero`, `coeff_g0F_of`, `TopsChoicePartA.lean:163–180`), so $i+1\le j$ and $p^j(g_0)_d=p^{j-i-1}$ has norm $\le 1$ (`g_zero_low_coeff_norm`, `:328–344`); likewise any nonzero coefficient of $\ell$ below $p^{2j+2}$ sits at $d=p^{2i}$ with $2i<2j+2$ (`coeff_lgF_ne_zero`, `coeff_lgF_pow`, `TopsChoicePartA.lean:145–162`), so $i\le j$ and $p^j\ell_d=p^{j-i}$ has norm $\le 1$ (`lg_low`, `:345–361`). Finally, $F(0,0)=0$ makes substitution by $F$, $X_0$, and $X_1$ $K$-linear (`PowerSeries.subst_sub`, `subst_mul`, `subst_C`), giving `cob_comb` (`:362–373`). $\square$

**Theorem 8.19c (Alternating approximation `LemmaOne_of` and congruence elimination of $\beta\,\ell$ in `StepI_of`) [Lean, read].** *Assume the named interfaces `DeIntegral` and `LawSymm`. Then `LemmaOne` holds (`NotDvdChoosePowMul.lean:529–539`; wrapped as `Top.lemmaOne` at `FinalS.lean:48`): for every complete ultrametric characteristic-zero normed field $K$, $(p,\sigma)$ satisfying `UnrOK K p σ`, $F\in K[[X_0,X_1]]$ satisfying `IsLawOfLog p F`, and $f\in K[[T]]$ satisfying $f(0)=0$ and `Integral (cob F f)`, there exist $\alpha,\beta\in K$ and $R\in K[[T]]$ with $\lVert\alpha\rVert\le 1$, $\forall n,\ \lVert[T^n]R\rVert\le 1$, and $f=\alpha\,g_0+\beta\,\ell+R$. Combined with `FirstDeriv_of` and `CobLin_of` (Lemma 8.18b), `StepI_of` (`ConstantCoeffLawFirstTwoOfThree.lean:411–474`; wrapped as `Top.stepI` at `FinalS.lean:54`) eliminates $\beta\,\ell$ on `SuppOK p G` by congruence modulo $p^2-1$ and returns $\alpha$ with $\lVert\alpha\rVert\le 1$ and `DerivIs p G α`.*

*Proof.* Unpack `hU : UnrOK K p σ` (`NotDvdChoosePowMul.lean:531`) to retain $p$ prime (`hp`), $\lVert(p:K)\rVert=p^{-1}$ (`hnp`), and $\lVert\sigma(a)-a^p\rVert\le p^{-1}$ on $\lVert a\rVert\le 1$ (`hσ`), obtain `hde : Integral (cob F (g0F K p))` from `DeIntegral` (`:532`) and `hF1` from `LawSymm` (`:533`), and unpack `IsLawOfLog p F` into $F(0,0)=0$ (`hF0`), `Integral F` (`hFi`), and $\mathrm{cob}_F(\ell)=0$ (`hFl`, `:534`). Note first `cob_rem_integral` (`:389–399`): for *any* $a,b\in K$ with $\lVert a\rVert\le 1$ (and *no* condition on $b$), Lemma 8.19b(2) (`cob_comb`) and $\mathrm{cob}_F(\ell)=0$ give $\mathrm{cob}_F(\mathrm{rem}_p(f,a,b))=\mathrm{cob}_F(f)-a\,\mathrm{cob}_F(g_0)$, which is integral because `hcob` and `hde` are integral and $\lVert a\rVert\le 1$.

1. *Base step $j=0$ (`good_zero`, `:403–427`).* Set $a_0:=0$ ($\lVert a_0\rVert=0\le 1$) and $b_0:=[T^1]f$. By `cob_rem_integral`, $\mathrm{cob}_F(\mathrm{rem}_p(f,0,b_0))$ is integral. At $d=0$, $\ell_0=0$ (`coeff_lgF_ne_zero` since $(p^2)^i\ge 1$) and $f_0=0$ (`hf0`), so $[T^0]\mathrm{rem}_p(f,0,b_0)=0$; at $d=1$, $\ell_1=1$ (`coeff_lgF_pow` at $0$), so $[T^1]\mathrm{rem}_p(f,0,b_0)=f_1-f_1\cdot 1=0$ (`:415–426`). Applying `low_up` at $k=0$ extends integrality from $d\le p^0=1$ to all $d<p^1$, proving `Good p f 0 0 ([T^1]f)`.
2. *Two-substep inductive step $j\to j+1$ (`good_succ`, `:428–485`).* Assume `Good p f j a b`, so $\lVert a\rVert\le 1$ and $r:=\mathrm{rem}_p(f,a,b)$ satisfies $\lVert r_d\rVert\le 1$ for all $d<p^{2j+1}$.
   - *Odd-power substep ($p^{2j+1}$ via $g_0$, `:440–461`).* Define $\mu:=p\,[T^{p^{2j+1}}]r$ and $a':=a+\mu\,p^j$. Applying `norm_coeff_of_pow` (Lemma 8.19b(1) at $k=2j$, using `cob_rem_integral` at $(a,b)$) gives $\lVert\mu\rVert\le 1$ (`:442–444`). Since $\lVert p^j\rVert=p^{-j}\le 1$, ultrametric subadditivity gives $\lVert a'\rVert\le\max(\lVert a\rVert,\lVert\mu\rVert\lVert p^j\rVert)\le 1$ (`:445–448`), so `cob_rem_integral` also makes $\mathrm{cob}_F(\mathrm{rem}_p(f,a',b))$ integral! Rewriting $r^{(1)}:=\mathrm{rem}_p(f,a',b)=r-(\mu\,p^j)g_0$ (`:449–455`) and noting $[T^{p^{2j+1}}]g_0=p^{-(j+1)}$ (`:456–459`), `correct` at $(2j,j)$ with `g_zero_low_coeff_norm` upgrades integrality of $r^{(1)}$ to all $d<p^{2j+2}$ (`:460–461`), while $\lVert a'-a\rVert=\lVert\mu\rVert p^{-j}\le p^{-j}$ (`:481–482`).
   - *Even-power substep ($p^{2j+2}$ via $\ell$, `:463–484`).* Define $\nu:=p\,[T^{p^{2j+2}}]r^{(1)}$ and $b':=b+\nu\,p^j$. Rewriting $\mathrm{rem}_p(f,a',b')=r^{(1)}-(\nu\,p^j)\ell$ (`:465–472`), noting $[T^{p^{2j+2}}]\ell=p^{-(j+1)}$ (`:473–476`), and using `cob_rem_integral` at $(a',b')$ (which still needs only $\lVert a'\rVert\le 1$!), `correct` at $(2j+1,j)$ with `lg_low` yields both $\lVert\nu\rVert\le 1$ and $\lVert[T^d]\mathrm{rem}_p(f,a',b')\rVert\le 1$ for all $d<p^{2j+3}=p^{2(j+1)+1}$ (`:477–480`), i.e. `Good p f (j+1) a' b'`, together with $\lVert b'-b\rVert=\lVert\nu\rVert p^{-j}\le p^{-j}$ (`:483–484`).
3. *Geometric Cauchy convergence in complete $K$ (`exists_limit`, `LemmaOne_of`, `:486–539`).* Selecting step functions $(fa,fb)$ from `good_succ` (`choose!`, `:494`) and iterating from $s_0=(0,[T^1]f)$ defines $s_j=(a_j,b_j)$ satisfying `Good p f j a_j b_j`, $\lVert a_{j+1}-a_j\rVert\le(p^{-1})^j$, and $\lVert b_{j+1}-b_j\rVert\le(p^{-1})^j$ for all $j\in\mathbb N$ (`:495–512`). Because $p^{-1}<1$ and `[CompleteSpace K]` holds, `cauchySeq_of_le_geometric` and `cauchySeq_tendsto_of_complete` produce limits $a_j\to\alpha\in K$ and $b_j\to\beta\in K$ (`:504–514`). Closedness of $[0,1]$ under limits (`le_of_tendsto`) gives $\lVert\alpha\rVert\le 1$ from $\lVert a_j\rVert\le 1$ (`:515`). For each fixed $n\in\mathbb N$, $2j+1<p^{2j+1}$ (`Nat.lt_pow_self`) implies $n<p^{2j+1}$ for all $j\ge n$ (`:521–523`), so $\lVert[T^n]\mathrm{rem}_p(f,a_j,b_j)\rVert\le 1$ holds for all $j\ge n$; since $[T^n]\mathrm{rem}_p(f,a_j,b_j)=f_n-a_j(g_0)_n-b_j\ell_n$ converges to $[T^n]\mathrm{rem}_p(f,\alpha,\beta)$, `le_of_tendsto` gives $\lVert[T^n]R\rVert\le 1$ for $R:=\mathrm{rem}_p(f,\alpha,\beta)$, and $f=\alpha\,g_0+\beta\,\ell+R$ (`:517–523,536–539`).
4. *Eliminating $\beta\,\ell$ by congruence support in `StepI_of` (`ConstantCoeffLawFirstTwoOfThree.lean:393–474`).* Given $G\in K[[X_0,X_1]]$ with `SuppOK p G`, $d_1 F\,G\sim 0$, and $d_1 F\,(G^\tau)\sim 0$, `SuppOK p G` gives `DivAB G` (`:416–420`), hence $f(0)=G_{(1,0)}=0$ for $f:=\mathrm{fLin}\,G$ (`:423–425`), while `FirstDeriv` and `CobLin` (Lemma 8.18b) supply `hFD : Integral (∂_0 G - ℓ'(X_0) f(X_1))` and `hCL : Integral (cob F f)` (`:421–422`). Applying `LemmaOne` to $f$ yields $(\alpha,\beta,R)$ with $\lVert\alpha\rVert\le 1$, $R$ integral, and $f=\alpha\,g_0+\beta\,\ell+R$ (`:426`). Fix $j\in\mathbb N$ (`:428`) and test $j\equiv p\pmod{p^2-1}$:
   - If $j\equiv p\pmod{p^2-1}$ (`:429–440`), then $[T^j]\ell=0$: any nonzero coefficient of $\ell$ sits at $j=(p^2)^i\equiv 1\pmod{p^2-1}$ (`powq_modEq_one`, `:396–397`), whereas $1\not\equiv p\pmod{p^2-1}$ for $p\ge 2$ because $0<p-1<p^2-1$ prevents $(p^2-1)\mid(p-1)$ (`not_one_modEq`, `:399–406`). Thus $[T^j](f-\alpha g_0)=[T^j]R$, of norm $\le 1$.
   - If $j\not\equiv p\pmod{p^2-1}$ (`:441–460`), then $[T^j]f=0$ (for $[T^j]f=G_{(1,j)}\neq 0$ implies $1\equiv p j\pmod{p^2-1}$ by `SuppOK p G`, and multiplying by $p$ with $p^2\equiv 1\pmod{p^2-1}$ gives $p\equiv p^2 j\equiv j\pmod{p^2-1}$, `:449–453`) and $[T^j]g_0=0$ (since $p(p^2)^i\equiv p\pmod{p^2-1}$, `:454–458`), so $[T^j](f-\alpha g_0)=0$ of norm $0\le 1$.
   Hence `key : Integral (f - C α * g_0)` holds (`:427`). Writing $\partial_0 G-\alpha\ell'(X_0)g_0(X_1)=\bigl(\partial_0 G-\ell'(X_0)f(X_1)\bigr)+\ell'(X_0)\bigl(f(X_1)-\alpha g_0(X_1)\bigr)$ coefficientwise (`coeff_product_single_variables`, `:463–470`) and bounding $\ell'(X_0)$ by `norm_coeff_dlgF` (`:472–474`) gives `DerivIs p G α` with $\lVert\alpha\rVert\le 1$. $\square$

**Remarks [Expository].**

1. *Why `LemmaOne` leaves $\beta$ unbounded, and why `StepI_of` never has to prove $\beta=0$.* In `Good p f j a b`, $\lVert a_j\rVert\le 1$ is maintained inductively because subtracting $a_j g_0$ changes $\mathrm{cob}_F$ by $-a_j\mathrm{cob}_F(g_0)$, which stays integral via `DeIntegral` only when $\lVert a_j\rVert\le 1$. By contrast, $\mathrm{cob}_F(\ell)=0$ identically, so `cob_rem_integral` accepts *any* $b_j\in K$, and at $j=0$ `good_zero` must set $b_0=[T^1]f$ to clear the linear term — which has norm $>1$ whenever $[T^1]f$ is non-integral, as in Worked Example 2 ($b_0=\beta=\frac15$, $\lVert\beta\rVert=5$). On a `SuppOK` slice $f=\mathrm{fLin}\,G$, one *could* deduce $\beta=0$ post hoc by evaluating $0=[T^{p^{2i}}]f=\beta p^{-i}+[T^{p^{2i}}]R$ for all $i\ge 0$ (`eq_zero_of_div` of §8.4.17), because $p^{2i}\equiv 1\not\equiv p\pmod{p^2-1}$; `StepI_of` avoids even that limit argument by observing directly that $f-\alpha g_0$ equals $R$ on $j\equiv p\pmod{p^2-1}$ and $0-0=0$ off that residue class.
2. *Role of $f(0)=0$, unused `UnrOK` clauses, and connection to `LemmaTwo`.* At degree $0$, $g_0(0)=\ell(0)=0$ forces $[T^0]R=f(0)$. In fact, $[X^0]\mathrm{cob}_F(f)=f(F(0,0))-2f(0)=-f(0)$ already forces $\lVert f(0)\rVert\le 1$ whenever `Integral (cob F f)` holds; `LemmaOne` nevertheless takes $f(0)=0$ explicitly so `good_zero` (`:420`) can rewrite $[T^0]\mathrm{rem}_p(f,0,f_1)=0$ directly, and `StepI_of` supplies $f_G(0)=G_{(1,0)}=0$ from `DivAB G`. As noted in the declaration check above, `NotDvdChoosePowMul.lean:531` discards both $2<p$ and the discrete-valuation hypothesis of `UnrOK` (working for every prime $p$, including $p=2$), and uses $(\sigma,h_\sigma)$ only once to invoke `DeIntegral`. Downstream in `FinalS.lean:49`, `LemmaTwo_of lemmaOne lawSymm` (`LemmaTwoOf.lean`, retained at `[Lean]`) applies `LemmaOne` slice-by-slice to construct the two-variable classification consumed by `StepH_of` in §8.4.17.
3. *Classical context.* The binomial gcd dichotomy underlying Lemma 8.19a(1) — that $\gcd_{0<i<n}\binom{n}{i}$ equals $p$ if $n=p^r$ ($r\ge 1$) and $1$ otherwise, with explicit non-prime-power witness $i=p^k$ for $n=p^k m$ ($p\nmid m$) and prime-power reduction $(X_0+X_1)^{p^{k+1}}\equiv(X_0^{p^k}+X_1^{p^k})^p\pmod{p^2}$ — was introduced into formal-group cohomology by Lazard (`[Lazard1955]`, §II, Proposition 3 / Lemme 4, pp. 257–259, and §III, Démonstration du lemme 3, pp. 261–262) to classify symmetric $2$-cocycles and one-variable coordinate perturbations modulo degree $n+1$; its $p$-typical logarithm / functional-equation specialization appears in `[Honda1970]` and `[Hazewinkel1978]` (§2 and §6).
4. *Reading boundary and sources.* This subsection adds local R3 `[Lean, read]` for `FinalS.lean:48` (`Top.lemmaOne`) and the complete file `NotDvdChoosePowMul.lean:1–540` (`LemOne.*` and `LemmaOne_of`), together with the ultrametric integer-cast norm proofs `NormNatCastEqOneOfNotDvd.lean:1–29` (`norm_natCast_eq_one_of_not_dvd`) and `NormNatCastEqPowPadicValNat.lean:13–30` (`norm_natCast_eq_pow_padicValNat`), while inheriting `TopsChoicePartA.lean:43–59,109–180` (§8.4.17) and `ScalingSwapLemmas.lean:314–447`, `ConstantCoeffLawFirstTwoOfThree.lean:190–474` (`StepZero_of`, `FirstDeriv_of`, `CobLin_of`, `StepI_of`, §8.4.18). Retained as named `[Lean]` inputs: `DeIntegral` (`FinalS.lean:46`), `LawSymm` (`:44`), `LawExists` (`:43`, used only in Example 3(a)), `DivDeriv` (`:45`), `LemmaTwo` (`:49`), `DworkMv` (`:33`), and `SimeqRules` (`:34`). Pinned Mathlib declarations (`0df444a360eaa60ab8c11dca51a86af692955474`, verified against raw source on 2026-11-25): `Choose.choose_modEq_choose_mod_mul_choose_div_nat` (`Data/Nat/Choose/Lucas.lean:69`, author Gareth Ma); `Nat.Prime.emultiplicity_choose_prime_pow_add_emultiplicity` (`Data/Nat/Multiplicity.lean:229`, author Chris Hughes); `padicValNat.prime_pow` (`NumberTheory/Padics/PadicVal/Basic.lean:401`, authors Robert Y. Lewis and Matthew Robert Ballard); `MvPowerSeries.nat_le_order`, `min_order_le_add`, `le_order_mul` (`RingTheory/MvPowerSeries/Order.lean:425,460,471`, authors Antoine Chambert-Loir and María Inés de Frutos-Fernández); `PowerSeries.coeff_subst` (`RingTheory/PowerSeries/Substitution.lean:236`, same authors); `cauchySeq_of_le_geometric` (`Analysis/SpecificLimits/Basic.lean:528`, authors Sébastien Gouëzel, Johannes Hölzl, Yury Kudryashov, and Patrick Massot); `cauchySeq_tendsto_of_complete` (`Topology/UniformSpace/Cauchy.lean:433`, authors Johannes Hölzl and Mario Carneiro). Classical primary source read in Numdam scan: `[Lazard1955]` (pp. 256–262). All formal proofs in archive A2 (`9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`) belong to Levent Alpöge with Claude; the textbook exposition, all-orders worked calculations, and antecedent-deletion counterexamples are ours. Source reading and the book build do not constitute Lean kernel verification. [A2 source and reading record](../sources/SOURCES.md#chapter-8-8419--classifying-slice-coboundaries-and-the-lemmaone-supply)

| Role | Declaration | Source |
|---|---|---|
| Newly read at local R3 `[Lean, read]` | `Top.lemmaOne`; `LemmaOne_of`, `LemOne.not_dvd_choose_pow_mul`, `exists_not_dvd_choose`, `padicValNat_choose_pow`, `integral_mul`, `integral_pow`, `order_sub_lin`, `order_pow_sub_lin`, `coeff_lin_pow`, `coeff_pow_top`, `norm_coeff_mul_choose`, `norm_coeff_of_not_pow`, `norm_coeff_of_pow`, `low_up`, `correct`, `g_zero_low_coeff_norm`, `lg_low`, `cob_comb`, `rem`, `cob_rem_integral`, `Good`, `good_zero`, `good_succ`, `exists_limit`; `norm_natCast_eq_one_of_not_dvd`, `norm_natCast_eq_pow_padicValNat` | `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FinalS.lean:48`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/NotDvdChoosePowMul.lean:16–539`; `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormNatCastEqOneOfNotDvd.lean:7–28`; `src/Formalism/GaussJetBounds/GaussJetProofs/NormNatCastEqPowPadicValNat.lean:17–29` |
| Inherited `[Lean, read]` (cited, not re-proved) | `coeff_single_variable_series`, `coeff_lgF_pow`, `coeff_lgF_ne_zero`, `coeff_g0F_of`, `coeff_g0F_ne_zero` (§8.4.17); `StepZero_of`, `FirstDeriv_of`, `CobLin_of`, `sq_modEq_one`, `powq_modEq_one`, `not_one_modEq`, `StepI_of` (§8.4.18); `BetaIsG_of` (§8.4.17) | `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/TopsChoicePartA.lean:43–59,109–180`; `ScalingSwapLemmas.lean:340–447`; `ConstantCoeffLawFirstTwoOfThree.lean:190–474`; `NormLiftLeOne.lean:32–56` |
| Unread / named inputs retained `[Lean]` | `DeIntegral` (`Top.deIntegral`), `LawSymm` (`Top.lawSymm`), `LawExists` (`Top.lawExists`), `DivDeriv` (`Top.divDeriv`), `LemmaTwo` (`Top.lemmaTwo`), `DworkMv` (`Top.dworkMv`), `SimeqRules` (`Top.simeqRules`) | `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/IsLawOfLog.lean:43–65,81–87`; `FirstDeriv.lean:39–49`; `CyclicPowerClassOfExpEquiv.lean:13–34`; `FinalS.lean:33–34,43–46,49` |

### 8.4.20 Two-variable coboundaries and the LemmaTwo supply

A series can have integral additivity defects in two variables and still have poles in its coefficients. The product of two formal logarithms is invisible to both defects. The production proof below shows that this product accounts for the entire ambiguity, and [the support test in §8.4.17](#8417-assembling-betaisg-partial-coboundary-remainders-the-two-variable-support-test-and-the-frobenius-fixed-scalar) then gives integrality for the particular series used by `StepH`.

**Example (the ambiguity).** At $p=5$ the height-two logarithm starts with $T+T^{25}/5$. Its product in two variables has coefficient $1/5$ at $(25,1)$. Substituting the formal addition law into either variable gives zero additivity defect, by the equation defining the law. Thus both tests must allow this product until a separate support condition is imposed.

**Definitions.** Let $K$ be a complete ultrametric normed field of characteristic zero with valuation ring $O=\lbrace a:\lVert a\rVert\le1\rbrace $. A series is integral if every coefficient belongs to $O$. The archive assumes `UnrOK`: $p$ is prime, $2<p$, $\lVert p\rVert=p^{-1}$, all nonzero norms are integer powers of $p$, and a ring endomorphism $\sigma$ satisfies $\lVert \sigma(a)-a^p\rVert\le p^{-1}$ for $a\in O$. Put $E_j=(p^2)^j$, $J_j=pE_j$ and define
$$\ell(T)=\sum_{j\ge0}p^{-j}T^{E_j},\qquad g(T)=\sum_{j\ge0}p^{-j-1}T^{J_j}.$$
These are `lgF` and `g0F`. Their supports are disjoint because $E_j$ and $J_j$ have respectively even and odd exponents as powers of $p$. The condition `IsLawOfLog` on $F(U,V)$ says that $F(0,0)=0$, $F$ is integral and $\ell(F(U,V))=\ell(U)+\ell(V)$. Here the variables are already in the formal-law coordinates. For $f(T)$ and $H(X,Y)$ set
$$\begin{aligned}
C_F f(U,V)&= f(F(U,V))-f(U)-f(V),\cr
D_1 H(U,V,Z)&= H(F(U,V),Z)-H(U,Z)-H(V,Z),\cr
H^{\rm sw}(X,Y)&=H(Y,X),\qquad D_2 H=D_1(H^{\rm sw}).
\end{aligned}$$
`DivAB` requires $H$ to vanish on both coordinate axes, equivalently $H\in XYK[[X,Y]]$. `SuppOK` adds $i\equiv p m\bmod (p^2-1)$ at every nonzero coefficient $[X^iY^m]H$. We use [§8.4.19](#8419-classifying-slice-coboundaries-and-the-lemmaone-supply) for the single-variable theorem `LemmaOne`: under the field and law hypotheses above, $f(0)=0$ and $C_F f$ integral give $f=a g+b\ell+r$ with $a\in O$, $b\in K$ and $r$ integral.

**Lemma 8.20a (coefficient of a partial coboundary) [Lean, read].** For $H=\sum_{i,m}h_{im}X^iY^m$ put $f_m(T)=\sum_i h_{im}T^i$. Then
$$[U^u V^v Z^m]D_1 H=[U^uV^v]C_F f_m.$$

*Proof.* In the substitution $H(F(U,V),Z)$, the monomial indexed by $(i,j)$ contributes $h_{ij}F(U,V)^i Z^j$. Renaming embeds $F$ into three variables with exponent zero in $Z$. Multiplication by $Z^j$ therefore contributes at the prescribed $Z$-exponent exactly when $j=m$. Since $F(0,0)=0$, each factor in $F^i$ contributes positive total degree, so $[U^uV^v]F^i=0$ for $i>u+v$. The coefficient is consequently the finite sum $\sum_{i=0}^{u+v}h_{im}[U^uV^v]F^i$. For $H(U,Z)$ and $H(V,Z)$ the same argument uses $U$ and $V$ in place of $F$. Subtracting the three finite sums gives the assertion for arbitrary $u,v,m$. This is the coefficient support calculation in `LemmaTwoOf.lean:54–84,102–163`, including the substitution-degree bound `coeff_pow_high` at lines 102–105. In the pinned Mathlib proof, the product-order bound follows by checking each term of the coefficient convolution: a nonzero product requires each factor index to reach its respective order. Induction then gives the power-order bound, and vanishing constant term supplies order at least one. The swap is a permutation of coordinates and sends $h_{im}$ to $h_{mi}$ (`coeff_swap2`, lines 204–220). $\square$

**Theorem 8.20b (two-variable integrality modulo the logarithm product) [Lean, read].** Under the field and law hypotheses above, assume `LemmaOne` and retain the named `LawSymm` input of the archive wrapper. For every $H\in XYK[[X,Y]]$, the following conditions are equivalent:

1. $D_1H$ and $D_2H$ are integral.
2. There is a unique $b\in K$ such that $H-b\ell(X)\ell(Y)$ is integral.

If $H$ also satisfies `SuppOK`, these conditions are equivalent to integrality of $H$. The forward implication from condition 1 to the existence statement in 2 is `LemmaTwo_of`.

*Proof.* Write $L_i=[T^i]\ell$ and $Q_i=[T^i]g$. Because the axes vanish, each $f_m$ and each slice of $H^{\rm sw}$ has constant coefficient zero. Lemma 8.20a gives an integral one-variable coboundary for every such slice from condition 1. Apply `LemmaOne` separately to each slice to obtain
$$h_{im}=a_mQ_i+b_mL_i+r_{im}
       =a_i^{\prime}Q_m+b_i^{\prime}L_m+r_{im}^{\prime},$$
where $a_m,a_i^{\prime},r_{im},r_{im}^{\prime}$ lie in $O$. Thus the two singular expressions differ by an element of $O$ at every $(i,m)$. Write $x\equiv y\bmod O$ for this additive congruence in $K$. Multiplication by $p^{-j}$ takes $O$ into elements of norm at most $p^j$, and $\lVert x p^{-N}\rVert$ can stay bounded for unbounded $N$ only if $x=0$. We use this fact four times.

1. Fix $k$ and take $(i,m)=(J_k,E_N)$. Then $a_{E_N}p^{-k-1}\equiv b_{J_k}^{\prime}p^{-N}\bmod O$. The left side has norm at most $p^{k+1}$. The ultrametric inequality gives that same bound on the right for every $N$, so $b_{J_k}^{\prime}=0$.
2. Fix $m$ and take $i=J_N$. The preceding vanishing yields $a_mp^{-N-1}\equiv a_{J_N}^{\prime}Q_m\bmod O$. Its norm is bounded by $\max(1,\lVert Q_m\rVert)$ independently of $N$, so $a_m=0$.
3. Fix $m$ outside the $E$-support and take $i=E_N$. Now $b_mp^{-N}\equiv a_{E_N}^{\prime}Q_m\bmod O$. The same uniform bound gives $b_m=0$.
4. For $m=E_l$, use the coefficients at $(E_N,E_l)$ and $(E_N,1)$. The errors $b_{E_l}p^{-N}-b_{E_N}^{\prime}p^{-l}$ and $b_1p^{-N}-b_{E_N}^{\prime}$ both lie in $O$. Subtract $p^{-l}$ times the second from the first. The result $(b_{E_l}-p^{-l}b_1)p^{-N}$ has norm at most $p^l$ for every $N$. Therefore $b_{E_l}=p^{-l}b_1$.

These steps are `hA` through `hD` (`LemmaTwoOf.lean:392–450`). They give $b_m=b_1 L_m$ for every $m$, including $m=0$. At every bidegree the remainder $H-b_1\ell(X)\ell(Y)$ has coefficient $r_{im}$ (`LemmaTwoOf.lean:451–475`). If two scalars worked, their difference times $p^{-N}$ at $(E_N,1)$ would be integral for all $N$, so the scalars agree.

For the converse, the logarithm product has zero defects. For an integral remainder, the substitutions into $F(U,V)$, $U$ or $V$ with $Z$ fixed have integral coefficients by the finite sums in Lemma 8.20a and integrality of $F$. Consequently both defects are integral. Finally the support of $\ell(X)\ell(Y)$ has $(i,m)\equiv(1,1)\bmod(p^2-1)$, which fails $i\equiv p m$ because $0<p-1<p^2-1$. At each nonzero coefficient of a supported $H$, the logarithm product contributes zero, so that coefficient belongs to $O$. This proves the integrality assertion. $\square$

**The consumer.** Write $\Phi_\sigma G=G^\sigma(X^p,Y^p)$, where $\sigma$ acts coefficientwise. The production definitions are
$$\operatorname{DeS}(G)=p^{-1}\Phi_\sigma G-G,\qquad
H=\operatorname{Hser}(G,\gamma,\gamma^{\prime})=\operatorname{DeS}(G)-\gamma g(X)\ell(Y)-\gamma^{\prime}\ell(X)g(Y).$$
Multiplying both exponents by $p$ preserves the support congruence. The two correction products have support in residue pairs $(p,1)$ and $(1,p)$, so `SuppOK` of $G$ gives `SuppOK` and `DivAB` of $H$. The two hypotheses of `StepH` are exactly $D_1H$ and $D_2H$ integral. Indeed, factoring out the spectator coordinate gives
$$D_1H=D_1\operatorname{DeS}(G)-\gamma(C_Fg)(U,V)\ell(Z).$$
The swapped identity exchanges $\gamma,\gamma^{\prime}$ and replaces $G$ by $G^{\rm sw}$ because $\Phi_\sigma$ commutes with the swap. `StepH_of` calls `LemmaTwo` at line 293 of `ConstantCoeffFirstTwoOfThree.lean` and uses support to conclude. In the actual `BetaIsG_of` call, the remainders come from two invocations of `StepII` and the arguments are $\gamma=\sigma(c),\gamma^{\prime}=\sigma(c^{\prime})$ (`NormLiftLeOne.lean:38–44`). This section establishes that integrality output.

**Worked inputs at $p=5$ [Expository].** In both calculations use $K=\operatorname{Frac}W(\mathbb F_{25})$, its normalized norm, and Witt Frobenius. Take the integral law $F=\ell^{-1}(\ell(U)+\ell(V))$ supplied by `LawExists`. The inverse exists formally since $[T]\ell=1$. This is the law coordinate used in the defects. Denote $a_{uv}=[U^uV^v]F$. For $n>0$ set
$$B_n(u,v)=\sum_{\substack{(u_1,v_1)+\cdots+(u_n,v_n)=(u,v)\cr u_j+v_j>0}}\prod_{j=1}^n a_{u_jv_j}-\mathbf1_{(u,v)=(n,0)}-\mathbf1_{(u,v)=(0,n)}.$$
This finite formula gives every coefficient of $C_F(T^n)$, with $B_n(u,v)\in O$. It is used below with $n=1,5,25$. The $a_{uv}$ themselves can be found in order of increasing $u+v$ from
$$F=\ell(U)+\ell(V)-\sum_{j\ge1}5^{-j}F^{E_j}.$$
At positive degree $d$ this coefficient uses only $E_j\le d$ and coefficients of $F$ of degrees at most $d-E_j+1<d$. Thus the formulas specify each defect coefficient using finite coefficient sums and field operations in $K$. For a numerical check by hand, the first mixed coefficient of $F$ at $(1,24)$ is $-\binom{25}{1}/5=-5$, so $B_1(1,24)=-5$. The first mixed coefficients at $(1,4)$ for $B_5$ and $(1,24)$ for $B_{25}$ are $5$ and $25$, respectively.

*Example 1 (a nonzero coefficient twist and nonzero compensation).* Choose $s$ the Teichmüller lift of a root of $x^2=2$ in $\mathbb F_{25}$. In the residue field $s^5=-s$, hence $\sigma(s)=-s$ by multiplicativity of the lift. Let $A=\sum_{i\le j}5^{-i-j-1}X^{E_i}Y^{J_j}$ and use $G=s(A+A^{\rm sw})+5sXY^5$, $\gamma=\gamma^{\prime}=-s$. These are legal support data. For the $s(A+A^{\rm sw})$ part, $\operatorname{DeS}$ has coefficients $-s5^{-a-b-1}$ at $(J_a,E_b)$ with $a\ge b$, from the untwisted subtraction. For $a<b$ that coefficient comes from $(E_a,J_{b-1})$ via $\Phi_\sigma/5$ and equals $-s5^{-a-b-1}$. The transpose has the same coefficients, and all other coefficients vanish. Thus compensation cancels every such coefficient. The polynomial part gives
$$H=-5sXY^5-sX^5Y^{25}.$$
Its two defects have coefficients at $(u,v,m)$ respectively
$$-5s B_1(u,v)\mathbf1_{m=5}-s B_5(u,v)\mathbf1_{m=25},\qquad
-5s B_5(u,v)\mathbf1_{m=1}-s B_{25}(u,v)\mathbf1_{m=5}.$$
They are integral at every index. These are also the two compensated remainders specified by `StepH`. For the slice proof the only nonzero columns are $f_5=-5sT$, $f_{25}=-sT^5$. The only nonzero swapped slices are $-5sT^5$ and $-sT^{25}$ at indices $1$ and $5$. On both sides take $a=b=0$ and the slices themselves as remainders. The unique scalar in the conclusion is zero and the two displayed monomials give every nonzero coefficient of the integral remainder.

*Example 2 (equality at the norm threshold).* Use $G=5XY^5$, $\gamma=\gamma^{\prime}=0$. The input has one coefficient of norm $1/5$. Its expanded term after division by $5$ has coefficient $1$, giving $H=X^5Y^{25}-5XY^5$. In particular the integrality bound is an equality at $(5,25)$. For each $(u,v,m)$ the first defect has coefficient $B_5(u,v)\mathbf1_{m=25}-5 B_1(u,v)\mathbf1_{m=5}$ and the second has coefficient $B_{25}(u,v)\mathbf1_{m=5}-5B_5(u,v)\mathbf1_{m=1}$. All coefficients are integral. The slices in the two directions are $-5T,T^5$ at $5,25$ and $-5T^5,T^{25}$ at $1,5$. Again these are the remainders, with both singular scalars zero in every slice. Together with the vanishing coefficients off the two monomials, this computes the full conclusion. The threshold is exact in this family: for input $tXY^5$, the two output coefficients are $-t,\sigma(t)/5$, and the Witt Frobenius is isometric, so integrality is equivalent to $\lVert t\rVert\le 1/5$.

**Deleting the second defect hypothesis [Expository].** Over the same field and law let $H_0=\ell(X)g(Y)$. Its coefficients are $5^{-i-j-1}$ at $(E_i,J_j)$ and zero elsewhere. It satisfies `SuppOK`, and $D_1H_0=0$. At $(1,5)$ its coefficient is $1/5$, while the logarithm product vanishes there, so no scalar in Theorem 8.20b can work. For an explicit witness in the missing defect, $F$ has linear term $U+V$ and no degrees $2$ through $24$: in those degrees $\ell(F)$ agrees with $F$. The degree-five part of $C_Fg$ is $((U+V)^5-U^5-V^5)/5$, with coefficient $1$ at $(1,4)$. Thus $D_2H_0=(C_Fg)(U,V)\ell(Z)$ has coefficient $1/5$ at $(1,4,25)$.

This failure occurs at the actual `Hser` interface. Set $P=5^{-1}\Phi_\sigma$ and $G=-\sum_{k\ge0}P^k H_0$. At any bidegree only finitely many $k$ contribute, since each application of $P$ multiplies both positive exponents by $5$. In detail the coefficient of $G$ at $(a,b)$ is the negative sum of $5^{-k-i-j-1}$ over $k,i,j\ge0$ with $a=5^k E_i$, $b=5^k J_j$. Every such index satisfies the support congruence. Subtracting the shifted finite sums gives $(P-1)G=H_0$, so $\operatorname{Hser}(G,0,0)=H_0$. The first compensated remainder is zero, the second has the coefficient just computed, and the `StepH` conclusion fails with precisely its second remainder premise deleted.

**Scope and classical context.** The production proof extracts primality to obtain $p\ge2$, uses that bound in the support and inverse-power arguments, and uses the norm normalization in all four uniform bounds. The stricter inequality $2<p$, discrete norms and the Frobenius congruence pass through the signature to `LemmaOne`. Its read proof uses primality, the normalized norm and completeness for the slice construction, and sends the Frobenius datum to `DeIntegral`. The outer comparison constructs its coefficients in $K$ by finite operations and invokes no metric completeness argument of its own. The supplied `LawSymm` argument to `LemmaTwo_of` is unused in its body. The coordinate substitutions in the comparison are $F$, the variables, and the swap. Frobenius enters the consumer through $\Phi_\sigma$ and through the earlier `StepII` remainders. The functional-equation context for the height-two law is Hazewinkel's *Formal Groups and Applications*, §2, pp. 8–16 and (4.1.2), p. 20. The double comparison here follows the Alpöge archive. [CWI author copy](https://ir.cwi.nl/pub/10033/10033D.pdf)

The reading is local R3 for `LemmaTwoOf.lean:1–477` and the immediate wiring in `FinalS.lean:48–49,57,61–62`, on archive A2. The earlier slice proof and the `StepH` identities are inherited within their stated scopes. See [§8.4.21](#8421-frobenius-congruence-and-the-integral-odd-logarithm-coboundary) for `DeIntegral` and [§8.4.22](#8422-the-multivariable-dwork-criterion-and-exponential-equivalence) for `DworkMv` and `SimeqRules`. The full `DivDeriv`, `LawSymm`, `LawExists` and `DerivA` producers remain named inputs. [Source record](../sources/SOURCES.md#ch08-hser-module-sources)

### 8.4.21 Frobenius congruence and the integral odd-logarithm coboundary

**Motivation [Expository].** The correction in the compensated series `Hser` uses the odd part of a height-two logarithm. Its coefficients have unbounded denominators, but taking its coboundary along the logarithm's formal law makes the result integral. The production call is `Top.deIntegral := DeIntegral_of divDeriv lawSymm` (A2, `FinalS.lean:43–49`). The proof spends one factor of $p$ to compare two arguments of the logarithm and recovers that factor from its integral derivative. The output is an estimate on every coefficient of a single formal series.

#### Worked examples at five

1. **A nontrivial Witt twist.** Take $K=\operatorname{Frac}W(\mathbb F_{25})$ and let $s$ be the Teichmüller lift of a generator of $\mathbb F_{25}^{\times}$ raised to its third power. Then $s$ has order eight, $s^4=-1$, and Witt Frobenius sends $s$ to $s^5=-s$. For $U=sX+Y$ the correctly twisted expansion is $\Phi_\sigma U=-sX^5+Y^5$. Its difference from $U^5$ divided by five is exactly $-sX Y^4-2s^2X^2Y^3-2s^3X^3Y^2-s^4X^4Y$. Write this polynomial as $R$, and set $A=U^5$. The comparison $Q=(\ell(A)-\ell(A+5R))/5$ is an all-order example of the single-variable supply below. For each $j\ge0$, its homogeneous block of degree $5\cdot25^j$ is $-\sum_{k=1}^{25^j}5^{k-j-1}\binom{25^j}{k}A^{25^j-k}R^k$. Each scalar is integral: its valuation is at least $j+k-1-v_5(k)\ge0$. Every other block vanishes. The first block is $-R$.

   This comparison also gives an actual formal-law calculation. Let $F=\ell^{-1}(\ell(X)+\ell(Y))$, integral by the inherited `LawExists`. Its linear term is $X+Y$, and degrees two through 24 vanish by the log identity. Set $A_F=F^5$ and $B_F=F(X^5,Y^5)$. These have degree at least five, and the degree-five terms of $(A_F-B_F)/5$ are $XY^4+2X^2Y^3+2X^3Y^2+X^4Y$. At $X=sT$, $Y=T$, the actual coboundary therefore starts with $(s+2s^2+2s^3+s^4)T^5$. This coefficient is nonzero modulo five: using $s^4=-1$, the residue is $(1+2s^2)s+(2s^2-1)$. When $s^2=2$ in the residue field it equals $3$, and when $s^2=-2$ it equals $2s$. The theorem below gives integrality at every degree, and specialization preserves it because each total-degree block has finitely many terms. The formal law itself is coefficientwise fixed by $\sigma$.

   If the scalar congruence requirement is dropped and the identity is used in place of Witt Frobenius on $U$, the first failure of the perturbation quotient is $\lbrack X^5\rbrack ((U(X^5,Y^5)-U^5)/5)=2s/5$. The logarithmic comparison with the same untwisted argument has coefficient $-2s/5$ at $X^5$, and all lower total degrees vanish. This deletion tests the Frobenius supply for general integral inputs. For the actual log law, the congruence of $B_F$ and $A_F$ also follows from rational descent, as explained below.

2. **A sharp integrality threshold.** Over $\mathbb Q_5$ put $A=T$ and $B=(1+b)T$ with $b\in\mathbb Z_5$. The coefficient of $(\ell(B)-\ell(A))/5$ at $25^j$ is $((1+b)^{25^j}-1)/5^{j+1}$, and all other coefficients are zero. If $b\in5\mathbb Z_5$, the $k$th binomial term in that coefficient has valuation at least $j+k-1-v_5(k)\ge0$, so all degrees are integral. Conversely the coefficient at degree one is $b/5$. At $b=5$ it is a unit and the next supported coefficient is $(6^{25}-1)/25$. The first binomial term after division is $5$ and all terms with $k\ge2$ are divisible by $25$, so the valuation is one. At $b=1$ the first failure is $1/5$ in degree one. For the actual formal law over $\mathbb Q_5$, the coefficient $[XY^4]\operatorname{cob}_F(g)=1$ likewise shows that the theorem's integral bound cannot be improved to divisibility by five.

#### Definitions and coefficient lemmas

Let $K$ be a characteristic-zero ultrametric normed field, $p$ a prime, and $\lVert p\rVert=p^{-1}$. Put $\mathcal O=\lbrace a\in K:\lVert a\rVert\le1\rbrace $. Write $\ell(T)=\sum_{j\ge0}p^{-j}T^{p^{2j}}$ and $g(T)=p^{-1}\ell(T^p)$. These are `lgF` and `g0F`; their coefficient description and relation are supplied by `TopsChoicePartA.lean:145–158,250–279`. Let $V_p$ replace each variable by its $p$th power and let $\Phi_\sigma=V_p\circ\sigma$ with $\sigma$ acting on coefficients. Here $\sigma:K\to K$ is a unital ring endomorphism. The scalar Frobenius hypothesis is $\forall a\in\mathcal O,\ \sigma(a)-a^p\in p\mathcal O$. In a finite tuple of variables, $p\mathcal O[[X]]$ means the series whose every coefficient has norm at most $p^{-1}$. Multiplication by $1/p$ identifies this set with integral series, coefficient by coefficient.

**Lemma 8.21a (coefficient Frobenius) [Lean, read].** Under the scalar Frobenius hypothesis, for every integral series $U$ in finitely many variables, $\Phi_\sigma U-U^p\in p\mathcal O[[X]]$.

*Proof.* For a coefficient at a multi-index $n$, retain the polynomial $P$ consisting of all terms of total degree at most $|n|$. Any product using an omitted term has degree greater than $|n|$. An omitted term in $\Phi_\sigma U$ also has degree greater than $|n|$ since expansion multiplies degrees by $p$. Hence the coefficient is that of $\Phi_\sigma P-P^p$. In $(\mathcal O/p\mathcal O)[X]$ taking the $p$th power distributes over polynomial sums by prime binomial divisibility. On a monomial $aX^m$ this power is $a^pX^{pm}$, congruent to $\sigma(a)X^{pm}$. Thus the coefficient is in $p\mathcal O$. The argument holds for every $n$, with its own truncation. This matches the monomial, finite-sum and degree-truncation steps in `LocalComponentGL.lean:157–260`. $\square$

**Lemma 8.21b (one-variable increment) [Lean, read].** Let $f(T)=\sum_{m\ge0}c_mT^m$ with $mc_m\in\mathcal O$ for every $m\ge1$. For any integral series $A,R$ of zero constant term in finitely many variables, $f(A+pR)-f(A)\in p\mathcal O[[X]]$.

*Proof.* Fix a target multi-index $n$. Because the two substituted series have zero constant term, the term with index $m$ contributes only if $m\le |n|$. The constant term of $f$ cancels. For $1\le k\le m$, the binomial increment has scalar $c_m\binom{m}{k}p^k=(mc_m)\binom{m-1}{k-1}p^k/k$. If $k=p^eu$ with $p\nmid u$, then $\lVert u\rVert=1$. Indeed $\lVert u\rVert\le1$ by the ultrametric inequality on integers, and Bézout's identity with $p$ forces equality because $\lVert p\rVert<1$. Also $e\le k-1$ since $e<p^e\le k$. Thus $p^k/k\in p\mathcal O$. The remaining powers $A^{m-k}R^k$ have integral coefficients by finite convolution, including when either exponent is zero. Each contribution is therefore in $p\mathcal O$, as is the finite sum. Choosing $n$ arbitrarily proves the estimate. In the archive `divided_derivative` updates one source variable and leaves the other factors integral. With source index type `Unit`, those factors form the empty product. Its coefficient-substitution step is at `IntegralPderivLgF.lean:101–158`, and the binomial bound is at lines 24–93. $\square$

#### The coboundary theorem

**Theorem 8.21c (`DeIntegral_of`) [Lean, read].** Assume the field, prime, normalization and scalar Frobenius hypothesis above for the ring endomorphism $\sigma:K\to K$, and assume the named archive input `LawSymm` (in particular, coefficient invariance of the law). For every $F\in\mathcal O[[X,Y]]$ satisfying $F(0,0)=0$ and $\ell(F)=\ell(X)+\ell(Y)$, all coefficients of $\operatorname{cob}_F(g)=g(F)-g(X)-g(Y)$ lie in $\mathcal O$.

*Proof.* The coefficient-invariance clause of the inherited `LawSymm` gives $\sigma(F)=F$. Define $A=F^p$, $B=V_pF=\Phi_\sigma F$ and $r=(B-A)/p$. Lemma 8.21a gives $r\in\mathcal O[[X,Y]]$. Both $A$ and $B$ have zero constant term, so $r$ does as well. Write $c_m=[T^m]\ell$. At $m=p^{2j}$ we have $mc_m=p^j$ and at all other positive indices $mc_m=0$. Thus the derivative condition is satisfied over the whole sequence. Lemma 8.21b applied to $B=A+pr$ gives $\ell(B)-\ell(A)\in p\mathcal O[[X,Y]]$.

The relation for $g$ gives $g(F)=\ell(A)/p$. Substitute $X^p,Y^p$ into the logarithm identity to obtain $\ell(B)=\ell(X^p)+\ell(Y^p)$. The substitutions commute here because at any target degree both sides are sums of the same finitely many products, with the variable exponents multiplied by $p$. Hence
$\operatorname{cob}_F(g)=(\ell(A)-\ell(B))/p$.
Dividing the bound by $p$ now gives integrality for every target multi-index. The archive establishes the substitution identity in `key`, `key2`, and `hsum` (lines 206–233), the integral perturbation in `hri`, `hr0` (251–261), and the sign and rescaling in the final call (262–277). No analytic convergence or completeness is needed. $\square$

#### Remarks and consumers

**What the deletion shows.** Lemma 8.21a for arbitrary integral series requires the scalar congruence: taking a single monomial retrieves it. Lemma 8.21b pays precisely one factor of $p$, as the critical example shows. The theorem's particular $F$ admits a second justification for the Frobenius comparison. Since $\ell$ has rational coefficients and linear term $T$, its compositional inverse is recursively defined over $\mathbb Q$. Thus $F=\ell^{-1}(\ell(X)+\ell(Y))$ has rational coefficients, and their assumed integrality and the integer norm calculation above put them in $\mathbb Z_{(p)}$. Reduction of these coefficients modulo $p$ lands in $\mathbb F_p$, where $a^p=a$. The polynomial truncation argument now gives $V_p F-F^p\in p\mathcal O[[X,Y]]$ independently of the chosen endomorphism. The untwisted Witt failure concerns the general coefficient lemma, and the sharp increment failure concerns the general substitution estimate. The production proof uses the stated scalar congruence and `LawSymm`.

**Where the integral series is used.** Use the following notation for the two series and the spectator variable.

$$
C=\operatorname{cob} _{F}(g),\qquad D=\Phi _{\sigma}G/p-G,\qquad Z=X _2.
$$
 With $\gamma=\sigma(c)$ and $\gamma^{\prime}=\sigma(c^{\prime})$, the inherited remainder is $H=D-\gamma g(X)\ell(Y)-\gamma^{\prime}\ell(X)g(Y)$. Its first partial coboundary is $d_1(F,D)-\gamma C(X,Y)\ell(Z)$ by `partial_coboundary_h_series`. In `StepII_of`, `hδi` is exactly Theorem 8.21c, and `hδ3i` views $C$ in three variables by adjoining a zero exponent in $Z$. The last term of the production identity is $-\gamma C(X,Y)Z$, integral since $\lVert\gamma\rVert\le1$ and the coefficient at $(i,j,k)$ is zero for $k\ne1$ and $-\gamma[X^iY^j]C$ for $k=1$. The other term is the difference of two bounds of radius $p^{-1}$ divided by $p$, using the forward direction of [`DworkMv` in §8.4.22](#8422-the-multivariable-dwork-criterion-and-exponential-equivalence) and the inherited two-source-variable `DivDeriv` application. Running this interface on $G$ and on the swapped $G$ supplies both integral edges for `StepH_of`. There `LemmaTwo` gives an integral remainder modulo the log product, and support disjointness gives the integral `Hser` itself. See [§8.4.17](#8417-assembling-betaisg-partial-coboundary-remainders-the-two-variable-support-test-and-the-frobenius-fixed-scalar) and [§8.4.20](#8420-two-variable-coboundaries-and-the-lemmatwo-supply). The second route runs through `LemmaOne_of`, which receives $C$ as its integral correction and supplies `LemmaTwo_of` as described in [§8.4.19](#8419-classifying-slice-coboundaries-and-the-lemmaone-supply).

**Sources and scope.** A2 is pinned by joined SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. The source record lists the precise production and consumer locations. Hazewinkel's *Formal Groups and Applications*, §2, gives the classical functional-equation approach to integrality, and §4 (4.1.2) records the binomial gcd calculation. The specialized odd-logarithm identity and its use here follow the archive. This local R3 reading has an independent review of five load-bearing claims. The upstream law and symmetry and the full multivariable divided derivative are read in [§§8.4.24–25](#8424-existence-uniqueness-and-all-orders-integrality-of-the-formal-group-logarithm-law). DerivA is a separate named input [Lean]. [Hazewinkel primary text](https://ir.cwi.nl/pub/10033)

### 8.4.22 The multivariable Dwork criterion and exponential equivalence

**Motivation.** The theta factor is an exponential of a formal phase. The factorials in the exponential can introduce poles even when the phase is integral, and a phase with poles can have an integral exponential. The Frobenius difference detects the cancellations in the latter case. The relevant modulus is $p$ times the unit ball, which in a ramified field can be smaller than its maximal ideal.

**Example 1 (Artin–Hasse at $5$).** In $\mathbb Q_5$ with its usual norm and identity coefficient lift, set $A(T)=\sum_{j\ge0}T^{5^j}/5^j$. The phase has coefficient $1/5$ at $T^5$, while its exponential has coefficient $1/5+1/120=5/24$. This cancellation persists in all degrees by the criterion below: shifting the sum gives $A(T^5)=5(A(T)-T)$, so the entire difference is $-5T$. The equivalent quotient $\exp(A(T^5))/(\exp A(T))^5$ is $\exp(-5T)$, whose positive-degree coefficients $(-5)^n/n!$ have valuation at least one since $v_5(n!)\le n-1$. This is the Artin–Hasse series used in Dwork's §4(a), equations (4.3)–(4.4). [Dwork1962](https://www.numdam.org/item/PMIHES_1962__12__5_0/)

**Example 2 (two rays with a coefficient twist).** Let $K=\mathbb Q_5(s)$ with $s^2=2$, and give $a+bs$ the maximum of the usual norms of $a,b$. Indeed, rescaling two nonzero factors by powers of $5$ to norm one gives nonzero reductions whose product is nonzero in $\mathbb F_5[s]/(s^2-2)$. This proves multiplicativity, and the triangle inequality follows componentwise. The unit ball is $O=\mathbb Z_5+\mathbb Z_5s$. The automorphism $\sigma(s)=-s$, fixing $\mathbb Q_5$, induces fifth power modulo $5O$ because $s^5=4s\equiv-s\pmod{5O}$ and the scalar residues are fixed.

Take $\Psi=\sum_{j\ge0}(-1)^js(XY)^{5^j}/5^j+A(X^2Y)$. On the ray $(5^j,5^j)$, shifting and applying $\sigma$ gives $(-1)^js/5^{j-1}$ for every $j\ge1$, exactly the coefficient from $5\Psi$. On the distinct ray $(2\cdot5^j,5^j)$, the same shift gives $1/5^{j-1}$ for $j\ge1$. The full difference is therefore $-5sXY-5X^2Y$. The criterion proves integrality of $\exp\Psi$ at every multi-index. At $(5,5)$ the second ray cannot contribute because all its terms have strictly larger $X$ exponent than $Y$ exponent. The first-ray contributions are $-s/5$ and $s^5/120$, with sum $-s/6$. At $(2,1)$ the coefficient is $1$, and at $(3,2)$ it is $s$, from the product of $sXY$ with $X^2Y$.

**Definitions and convergence.** For finite $I$ write $R=K[[X_i:i\in I]]$, $f_a=[X^a]f$ and $|a|=\sum_i a_i$. Let $L_d$ consist of series vanishing in degrees less than $d$. Convolution at $a$ ranges over $b+c=a$, with $\prod_i(a_i+1)$ choices for $b$. Consequently $L_dL_e\subset L_{d+e}$. Write $O=\lbrace x\in K:\lVert x\rVert\le1\rbrace $. This is a subring by multiplicativity and the ultrametric inequality. An integral series has coefficients in $O$. When $\lVert p\rVert=p^{-1}$, division by $p$ identifies $\lbrace x:\lVert x\rVert\le p^{-1}\rbrace $ with $pO$ in the sense that $x$ is in this ball exactly when $x/p\in O$.

For $U\in L_1$ define $\exp U=\sum_{k\ge0}U^k/k!$. At $a$ the sum stops at $k=|a|$ and each power uses finite convolution. The binomial expansion of $(U+V)^k/k!$ for $U,V\in L_1$ gives terms $U^rV^s/(r!s!)$ with $r+s=k$. At $a$ only $r+s\le|a|$ matters, so $\exp(U+V)=\exp U\exp V$. Its constant coefficient is one. If $U\in L_d$, $d\ge1$, then $\exp U-1-U\in L_{d+1}$ because the remaining powers are in $L_{2d}$.

For a unital ring endomorphism $\sigma:K\to K$ put $\Phi_\sigma f=\sum_a \sigma(f_a)X^{pa}$, the coefficient map followed by $X_i\mapsto X_i^p$. Convolution proves multiplicativity, and total degrees show $\Phi_\sigma L_d\subset L_{pd}$. Since $\sigma$ fixes rational constants in characteristic zero, the finite formula for each coefficient gives $\Phi_\sigma\exp U=\exp(\Phi_\sigma U)$. The degree filtration is complete because any compatible sequence of truncations determines each coefficient by its eventual value. All these sums converge by eventual stabilization at each index. Completeness of the norm on $K$ is unnecessary.

**Lemma 8.22a (Frobenius congruence and cancellation) [Lean, read].** Let $K$ be an ultrametric normed field of characteristic zero, $p$ prime with $\lVert p\rVert=p^{-1}$, and $\sigma$ a unital ring endomorphism with $\sigma(x)-x^p\in pO$ for every $x\in O$. Then $\Phi_\sigma P-P^p\in pO[[X_i:i\in I]]$ for every integral $P$. If $Q$ is integral and $Q(0)=1$, then $QW$ has coefficients in $pO$ exactly when $W$ does.

*Proof.* Use the coefficient Frobenius congruence already proved in [Lemma 8.21a](#8421-frobenius-congruence-and-the-integral-odd-logarithm-coboundary), with $P$ in place of $U$.

For cancellation, multiply by $Q$ to get one implication. Conversely the constant coefficient of $W$ equals that of $QW$. At degree $d>0$ put $P=W_{<d}$, the terms of degree less than $d$. At $|a|=d$ we have $W_a=\lbrack X^a\rbrack (QW-QP)$ because $(Q-1)(W-P)\in L_{d+1}$. Strong induction puts $P$ in $pO[[X_i:i\in I]]$ and hence puts $W_a$ in $pO$. This is the degree recursion in **bd_of_mul**. Equivalently $Q^{-1}=\sum_{k\ge0}(1-Q)^k$ is integral by the degree bound. $\square$

**Lemma 8.22b (small exponentials) [Lean, read].** Under the field, primality and norm hypotheses of Lemma 8.22a, for $D\in L_1$, the coefficients of $D$ belong to $pO$ exactly when the coefficients of $\exp D-1$ do.

*Proof.* Integers have norm at most one. If $m$ is prime to $p$ and has norm less than one, Bézout's identity $um+vp=1$ contradicts the ultrametric inequality. Thus $\lVert m\rVert=1$ and $\lVert k!\rVert=p^{-v_p(k!)}$. The factorial valuation counts multiples of successive powers of $p$: $v_p(k!)=\sum_{j\ge1}\lfloor k/p^j\rfloor$. For $k\ge1$ this sum is bounded by a finite geometric sum strictly below $k$, even at $p=2$. Thus $p^k/k!\in pO$. If $D$ has coefficients in $pO$, every term $D^k/k!$ for $k\ge1$ does too.

Conversely, induct on $d=|a|$, starting at $D_0=0$. Put $P=D_{<d}$ and $T=D-P\in L_d$ for $d\ge1$. By induction $P$ is small, so $\exp P-1$ is small by the forward direction. From $\exp D=\exp P\exp T$, $\exp P-1\in L_1$, and $\exp T-1-T\in L_{d+1}$, obtain $\lbrack X^a\rbrack (\exp D-\exp P)=D_a$. The difference is in $pO[[X_i:i\in I]]$, proving the claim. This is **small_of_exp**. $\square$

**Theorem 8.22c (the production DworkMv) [Lean, read].** For every finite $I$, every ultrametric normed field $K$ of characteristic zero, every prime $p$ with $\lVert p\rVert=p^{-1}$, every unital ring endomorphism $\sigma$ with $\lVert \sigma(x)-x^p\rVert\le p^{-1}$ for all $\lVert x\rVert\le1$, and every $\Psi\in L_1$, set $D=\Phi_\sigma\Psi-p\Psi$. Then
$\exp\Psi\in O[[X_i:i\in I]]\ \Longleftrightarrow\ D\in pO[[X_i:i\in I]]$.

*Proof.* Put $U=\exp\Psi$ and $V=\exp D$. Since $D(0)=0$, both have constant coefficient one. The exponential identities give $\Phi_\sigma U=U^pV$.

If $U$ is integral, Lemma 8.22a gives $\Phi_\sigma U-U^p=(V-1)U^p\in pO[[X_i:i\in I]]$. Cancel the integral constant-one factor $U^p$ by the same lemma. Lemma 8.22b now gives the bound on $D$.

Conversely suppose $D$ has coefficients in $pO$, so $V-1$ does too. Induct on $d=|a|$. The constant is $U_0=1$. For $d\ge1$ write $P=U_{<d}$ and $T=U-P$. By induction $P$ is integral and $P(0)=1$. Modulo $L_{d+1}$, the term $\Phi_\sigma T$ vanishes since $pd\ge d+1$. In $(P+T)^p$, the terms with at least two copies of $T$ also vanish, as $2d\ge d+1$. Because $P^{p-1}(0)=V(0)=1$, we have $U^pV\equiv P^pV+pT$ modulo $L_{d+1}$. At $|a|=d$ the multiplicative identity gives
$pU_a=\lbrack X^a\rbrack (\Phi_\sigma P-P^p)-\lbrack X^a\rbrack ((V-1)P^p)$.
Both terms belong to $pO$, the first by Lemma 8.22a and the second by convolution with integral $P^p$. Divide by $p$. This is **int_of_frob** with the binomial remainders expressed through the degree filtration. Strong induction proves the bound for every $a$. $\square$

**The companion SimeqRules [Lean, read].** Write $f\sim g$ if $(f-g)(0)=0$ and $\exp(f-g)$ is integral. Reflexivity uses $\exp0=1$. Symmetry uses $\exp(g-f)\exp(f-g)=1$ and the integral geometric-series inverse of the constant-one second factor. For transitivity use $f-h=(f-g)+(g-h)$ and multiplicativity of the exponential. The same argument on $(f-g)+(f'-g')$ gives compatibility with addition. These four statements hold on any variable set with finitely supported multi-indices, since each convolution splits a fixed index only within its finite support. They need neither a prime nor a lift.

For substitution take finitely many source variables indexed by $I$ and any target set $J$. Suppose the images $\phi_i\in O[[Y_j:j\in J]]$ all have zero constant. At target index $a$ an outer monomial $X^b$ can contribute only for $|b|\le|a|$, since $\prod_i\phi_i^{b_i}\in L_{|b|}$. There are finitely many such $b$ and each contribution is a finite convolution. Expansion of these finite sums shows that substitution is additive and multiplicative and preserves the constant coefficient. The same bound permits substitution through the exponential coefficient formula. Thus the integral series $\exp(f-g)$ becomes the integral $\exp(f(\phi)-g(\phi))$, with zero-constant difference. The archive implements this by lifting the series and substitution to the unit-ball subring and mapping back to $K$. It uses the constant-coefficient unit criterion over that subring for symmetry.

**The consumer contract in BetaIsG.** Under Theorem 8.22c's field, prime, lift and finite-variable hypotheses, $f\sim g$ holds exactly when $(f-g)(0)=0$ and $(\Phi_\sigma(f-g)-p(f-g))/p$ is integral. The forward direction consumes both fields of Simeq and gives the bound on the same difference. The reverse takes the separate zero-constant witness and the bound for that difference and produces Simeq.

In `StepII_of` the forward direction is used in three variables, with $\Psi=d_1(F,G)$ and witness $d_1(F,G)\sim0$. This gives the raw difference bound denoted `hE2`. Its combination with the divided-derivative estimate and the integral odd-logarithm coboundary is Theorem 8.17b and [§8.4.21](#8421-frobenius-congruence-and-the-integral-odd-logarithm-coboundary). The two applications feed [`StepH_of` in §8.4.20](#8420-two-variable-coboundaries-and-the-lemmatwo-supply), and the inherited scalar equations of StepIII give $\sigma^2(c)=c$ and $\sigma(c^{\prime})=-c$.

Put $C=\mathrm{Gser}(p,c,\sigma(c))$. For the normalized phase $G$ from StepZero, DivAB and the zero constant of $C$ give $(G-C)(0)=0$. The inherited Step IV identity is
$\Phi_\sigma(G-C)-p(G-C)=p\thinspace \mathrm{Hser}_{p,\sigma}(G,\sigma(c),-c)$.
The right side has coefficients in $pO$. Applying the reverse direction to $G-C$ gives $G\sim C$. The witness from normalization is $G\sim be$. At `NormLiftLeOne.lean:55–56` the actual proof uses symmetry to get $be\sim G$ and transitivity to get $be\sim C$. At the level of normalized Frobenius differences, the one for $be-C$ is the sum of those for $be-G$ and $G-C$, by additivity. The first is integral by the forward direction and the second by the Step IV identity. This gives the two-way contract on the exact phase $be-\mathrm{Gser}(p,c,\sigma(c))$. At the call from `restBeta`, the $be$ here is the phase already transformed by `inParam`, as in §8.4.16.

`UnrOK` supplies primality, the norm of $p$ and the scalar congruence. Its $2<p$ and discrete value group, completeness in BetaIsG, and the primitive-root and formal-law hypotheses belong to the surrounding classification. In the Witt instance, sx_unrOK uses sx_norm_p and sx_sig_frob. The unit-ball comparison sx_norm_le_one_iff, WModel.complete, WModel.abv_value, WModel.sig_coe and witt_teichmuller_root retain their upstream roles.

**First failure when a hypothesis is dropped.** Keep the phase of Example 2 and replace its coefficient lift by the identity. Its exponential is still integral by the genuine lift. The untwisted difference has coefficients divisible by $5$ below total degree ten, then coefficient $s-5(-s/5)=2s$ at $(5,5)$. This is a unit and violates the forward implication. For the reverse implication with the same incorrect lift take $U=\sum_{j\ge0}s(XY)^{5^j}/5^j$. The untwisted difference is $-5sXY$, but $[X^5Y^5]\exp U=s/5+s^5/120=7s/30$ has valuation $-1$. The only positive-degree coefficients below that term are $s^n/n!$ at $(n,n)$ for $1\le n<5$, all integral. The zero-constant condition has its own boundary: for $\Psi=1$, the coefficient at index zero would require the infinite sum $\sum_{k\ge0}1/k!$. The terms fail to tend to zero over $\mathbb Q_5$, and the finite-coefficient formal construction fails at that very index.

**Remarks on the classical form and products.** Serre's Bourbaki exposition, §3, p. 419, applies Dwork's criterion to a rational two-variable series $F(t,Y)$ of constant coefficient one when $F(t^p,Y^p)/F(t,Y)^p=1+pZ'$ for integral $Z'$. Embed the rational coefficients in $\mathbb Q_p$, use its normalized norm and the identity lift, and take a two-element index set. The scalar congruence follows from the residue field $\mathbb F_p$. Take $\Psi=\log F=\sum_{k\ge1}(-1)^{k+1}(F-1)^k/k$, a finite sum at each coefficient. The formal identity $\exp(\log(1+T))=1+T$ follows by differentiation and the constant term, because the derivative of the left side is itself divided by $1+T$. Substitution of $F-1$ gives $\exp\Psi=F$. The quotient is then $\exp(\Phi_\sigma\Psi-p\Psi)$, and Lemma 8.22b identifies the right-hand conditions. This matches the classical application assumption by assumption. The production formulation allows the displayed coefficient lifts and arbitrary finite variable sets, includes $p=2$, and uses congruence modulo $pO$. Serre cites Dwork's 1958 Lemma 1 and notes the Artin–Hasse alternative. [Serre1960](https://www.numdam.org/item/SB_1958-1960__5__415_0/)

For Example 1 there is also an Euler product
$\exp A(T)=\prod_{m\ge1,\thinspace 5\nmid m}(1-T^m)^{-\mu(m)/m}$,
where $\mu$ is the Möbius function. Each factor is integral: $\binom{-\mu(m)/m}{k}$ is a limit of integer binomial coefficients, obtained by approximating the upper argument by nonnegative residue representatives modulo $5^j$ and using continuity of the binomial polynomial. The limit belongs to the closed $5$-adic unit ball. By formal differentiation and comparison of constants, the logarithm of the factor is $(\mu(m)/m)\sum_{k\ge1}T^{mk}/k$. The coefficient of $T^n$ in the logarithm of the product is $n^{-1}\sum_{m\mid n,\thinspace 5\nmid m}\mu(m)$, which is $1/n$ for powers of $5$, including $1$, and zero otherwise by the product of $1-1$ over the other prime divisors of $n$. Only $m\le n$ contributes to the coefficient at $n$. In several variables a family of constant-one factors likewise converges in the degree filtration when for every degree bound only finitely many factors differ from one below that bound. At each multi-index the resulting product is a finite convolution and the coefficient is eventually constant. The production proof instead obtains the all-order statement by strong induction.

**Source scope.** Local R3 covers dwork_multivariable in FrobeniusLiftNorms/LocalComponentGL.lean:448–479 and its degree and norm supplies at :18–441, and equivalence_rules through LogarithmEquivalence.lean:18–143,477, under src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/. FinalS.lean:33–34 exports the bodies against CyclicPowerClassOfExpEquiv.lean:13–33. The [source ledger](../sources/SOURCES.md#ch08-hser-module-sources) records the pins. The Lean proofs are by Levent Alpöge with Claude. The exposition, worked examples and boundary calculations are the book's. This author-level reading has a same-source initial review. Independent review and Lean kernel replay are separate.

**From the Dwork criterion to its inputs.** The [Witt model](#8423-the-witt-vector-norm-and-frobenius-model-supply) supplies the norm and scalar Frobenius used by the two Chapter 8 wrappers. The [logarithm law](#8424-existence-uniqueness-and-all-orders-integrality-of-the-formal-group-logarithm-law) supplies the integral substitution, and [law symmetry and the divided derivative](#8425-symmetry-of-the-logarithm-law-and-the-multivariable-divided-derivative) give the three-variable comparison above. The last section uses the same functional-equation method for a different logarithm and works out the exact polynomial division-level norm.

### 8.4.23 The Witt-vector norm and Frobenius model supply

**Motivation [Expository].** The Witt Frobenius congruence and the arguments of [§8.4.16](#8416-the-biadditive-supply-restbeta-from-beprop-to-the-frobenius-fixed-class-of-gser) and [§8.4.22](#8422-the-multivariable-dwork-criterion-and-exponential-equivalence) use a single concrete field package without opening its construction: the fraction field $K _ 0 = \mathrm{Frac}\thinspace W _ p(\overline{\mathbb F} _ p)$ equipped with a real-valued norm $\lVert\cdot\rVert$ and a Frobenius endomorphism $\sigma$ such that the closed unit ball is the Witt ring $W = W _ p(\overline{\mathbb F} _ p)$, the prime $p$ has norm $p^{-1}$, every nonzero norm is an integer power of $p$, $\lVert\sigma(a)-a^p\rVert \le p^{-1}$ on the unit ball, and $(K _ 0, \lVert\cdot\rVert)$ is metrically complete. In `PositivityConditionHolds.lean` these properties convert coefficientwise Witt integrality (`IntS`) and $p$-divisibility into the metric hypotheses of `dwork_multivariable` (§8.4.22) to prove `DworkLemma p`. In `BiadditiveSecondVariable.lean` they discharge `UnrOK` and `CompleteSpace` for `Top.betaIsG`, pull the output scalar $c \in K _ 0$ with $\lVert c\rVert \le 1$ back to $W$, and identify $\sigma$ on $W$ with Witt Frobenius (§8.4.16). In `FrobeniusCongruenceWitt.lean` the underlying Witt congruence supplies the system’s mod-$p$ Frobenius step, and at the bottom of `WModel.lean` the same model proves `ModelExists`, certifying that the field hypotheses of `BetaIsG` are non-vacuous for every odd prime.

Opening `FrobeniusLiftNorms/WModel.lean` (`:1–223`) and its pinned Mathlib supplies reveals a clean separation of concerns. First, the norm argument in `WModel` builds $(K, \lVert\cdot\rVert, \sigma)$ conditionally from five structural properties of a domain $A$ with fraction field $K$: discrete valuation ring structure with irreducible uniformizer $(p : A) \ne 0$, base normalization $b = p > 1$, injectivity of a ring endomorphism $\sigma _ A : A \to A$, the congruence $\sigma _ A(w) - w^p \in pA$, and $(p)$-adic precompleteness of $A$. Second, Mathlib's Witt-vector library verifies those five properties for $A = W _ p(k)$ whenever $k$ is a perfect field of characteristic $p$, specialized here to $k = \overline{\mathbb F} _ p$. Keeping the conditional norm model distinct from the concrete Witt supply makes the exact scope of each hypothesis visible: every theorem inside `namespace WModel` (`:14–199`) and every lemma in `PositivityConditionHolds.lean` (`:17–116`) holds for all primes $p \ge 2$, including $p = 2$, whereas $2 < p$ enters only when assembling the five-field record `UnrOK`.

**Worked examples [Expository].** A $p$-typical Witt vector over a commutative ring $R$ is an infinite tuple $x = (x _ 0, x _ 1, x _ 2, \dots) \in R^{\mathbb N}$ whose ring operations are given by universal integer polynomials $S _ n, P _ n \in \mathbb Z[X _ 0,\dots,X _ n,Y _ 0,\dots,Y _ n]$ uniquely determined by requiring the ghost polynomials

$$
W _ n(X _ 0,\dots,X _ n) = \sum _ {i=0}^n p^i X _ i^{p^{n-i}}
$$

to turn $S _ n$ and $P _ n$ into componentwise addition and multiplication: $W _ n(S _ 0,\dots,S _ n) = W _ n(X) + W _ n(Y)$ and $W _ n(P _ 0,\dots,P _ n) = W _ n(X) W _ n(Y)$. Inverting $W _ 0 = X _ 0$, $W _ 1 = X _ 0^p + p X _ 1$, and $W _ 2 = X _ 0^{p^2} + p X _ 1^p + p^2 X _ 2$ over $\mathbb Q[W _ 0, W _ 1, W _ 2]$ gives $S _ 0 = X _ 0 + Y _ 0$, $S _ 1 = X _ 1 + Y _ 1 - \sum _ {k=1}^{p-1}\frac{1}{p}\binom{p}{k} X _ 0^k Y _ 0^{p-k}$, $P _ 0 = X _ 0 Y _ 0$, and $P _ 1 = X _ 0^p Y _ 1 + Y _ 0^p X _ 1 + p X _ 1 Y _ 1$. Similarly, $W _ n(p \cdot _ W X) = p W _ n(X)$ and $W _ n(\mathbf f _ p(X)) = W _ {n+1}(X)$ reduce modulo $p$ to $(p \cdot _ W x) _ 0 = 0$, $(p \cdot _ W x) _ {n+1} = x _ n^p$, and $(\sigma _ W(x)) _ n = x _ n^p$ over any ring of characteristic $p$, while expanding $W _ 1(X^p) = (X _ 0^p + p X _ 1)^p \equiv X _ 0^{p^2} \pmod{p^2}$ and $W _ 2(X^p) = (X _ 0^{p^2} + p X _ 1^p + p^2 X _ 2)^p \equiv X _ 0^{p^3} + p^2 X _ 0^{p^2(p-1)} X _ 1^p \pmod{p^3}$ shows that the $p$-th power polynomials $M _ n(X) = (X^p) _ n$ satisfy $M _ 0(X) = X _ 0^p$, $M _ 1(X) \equiv 0 \pmod p$ for all $p \ge 2$, and $M _ 2(X) \equiv X _ 0^{p^2(p-1)} X _ 1^p \pmod p$ for all odd $p$. Both examples below work over nontrivial quadratic extensions inside $\overline{\mathbb F} _ p$ so that Frobenius is genuinely non-identity, and strictly separate Witt coordinates from ghost coordinates.

1. **Carry arithmetic, unit inversion, unit-ball lifting, and Frobenius defect at $p = 3$.** Let $\mathbb F _ 9 = \mathbb F _ 3(\alpha) \subset \overline{\mathbb F} _ 3$ with $\alpha^2 + 1 = 0$, so $\alpha^2 = 2$, $\alpha^3 = 2\alpha \ne \alpha$, and $\alpha^9 = \alpha$, and let $\mathcal O _ 1 = \mathbb Z[\hat\alpha]/(\hat\alpha^2+1)$ be its characteristic-zero lift. Take $\hat u = (1, \hat\alpha, 0, 0)$ and $\hat v = (1, 1, \hat\alpha, 0)$ in $W _ 3(\mathcal O _ 1)$, reducing to $u = (1, \alpha, 0, 0)$ and $v = (1, 1, \alpha, 0)$ in $W _ 3(\mathbb F _ 9)$.
   - *Witt coordinates versus ghost coordinates.* In characteristic zero ($\mathcal O _ 1$), $3$ is a non-zero-divisor and the ghost map $w(x) = (x _ 0,\ x _ 0^3 + 3x _ 1,\ x _ 0^9 + 3x _ 1^3 + 9x _ 2)$ is injective: $w(\hat u) = (1,\ 1 + 3\hat\alpha,\ 1 - 3\hat\alpha)$ and $w(\hat v) = (1,\ 4,\ 4 + 9\hat\alpha)$. Their ghost sum $(2,\ 5 + 3\hat\alpha,\ 5 + 6\hat\alpha)$ inverts uniquely to $s _ 0 = 2$, $s _ 1 = \bigl((5 + 3\hat\alpha) - 8\bigr)/3 = -1 + \hat\alpha$, and $s _ 2 = \bigl((5 + 6\hat\alpha) - 512 - 3(2 + 2\hat\alpha)\bigr)/9 = -57$, whose reduction modulo $3$ gives the Witt sum $u + _ W v = (2,\ 2 + \alpha,\ 0)$ in $W _ 3(\mathbb F _ 9)$; similarly $u \cdot _ W v = (1,\ 1 + \alpha,\ 1 + 2\alpha)$. Over $\mathbb F _ 9$ itself, however, $3 = 0$, so the ghost map $w : W _ 3(\mathbb F _ 9) \to \mathbb F _ 9^{\mathbb N}$ collapses to $w _ n(x) = x _ 0^{3^n}$: it sends $u$, $v$, and $[1]$ alike to $(1, 1, 1, \dots)$ and sends the uniformizer $3 = (0, 1, 0, 0, \dots)$ to $(0, 0, 0, \dots)$. All higher-coordinate information in characteristic $p$ lives in the Witt coordinates, whose carries come from dividing by $3^n$ in universal integer polynomials before reducing modulo $3$.
   - *Unit inversion, uniformizer factorization, and unit-ball test.* Since $u _ 0 = 1 \ne 0$, solving $u \cdot _ W y = (1, 0, 0, 0)$ recursively gives $y _ 0 = 1$, $y _ 1 = -\alpha = 2\alpha$ from $P _ 1(u,y) = y _ 1 + \alpha = 0$, $y _ 2 = 2$ from $(1 - 3\hat\alpha)(1 + 3\hat\alpha + 9\hat y _ 2) \equiv 1 + 9(1 + \hat y _ 2) \equiv 1 \pmod{27}$, and $y _ 3 = \alpha$, so $u^{-1} = (1, 2\alpha, 2, \alpha, \dots) \in W _ 3(\mathbb F _ 9)^\times$. Next consider $a = (0, \alpha, 1, 0, \dots) \in W _ 3(\mathbb F _ 9)$. Because $a _ 0 = 0$ and $\sigma _ {\mathbb F _ 9}(z) = z^3$ is an involution on $\mathbb F _ 9$, inverting Frobenius on the shifted vector $(\alpha, 1, 0, \dots)$ produces the unit $b = (\alpha^3, 1^3, 0, \dots) = (2\alpha, 1, 0, \dots) \in W _ 3(\mathbb F _ 9)^\times$ with $3 \cdot _ W b = (0, (2\alpha)^3, 1^3, 0, \dots) = a$. In $K _ 0(3)$:
     - $x _ + = \iota(a)/\iota(3 \cdot _ W u) = 3^{1-1}\iota(b \cdot _ W u^{-1})$ has $\lVert x _ +\rVert = 1 \le 1$ and lifts (`abv_le_one_iff`) to the explicit Witt unit $w _ + = b \cdot _ W u^{-1} = (2\alpha,\ 2,\ 1 + 2\alpha,\ 2, \dots)$;
     - $x _ - = \iota(a)/\iota(9 \cdot _ W u) = 3^{-1}\iota(w _ +)$ has norm $\lVert x _ -\rVert = (3^{-1})^{-1}\cdot 1 = 3 \in 3^{\mathbb Z}$ (`abv_value`), so $\lVert x _ -\rVert > 1$ certifies $x _ - \notin \iota(W)$, while $9 x _ - = 3\iota(w _ +)$ satisfies $\lVert 9 x _ -\rVert = 3^{-1}$ (`abv_le_pow_iff` at $N=1$).
   - *Frobenius congruence.* Applying $\sigma _ W$ coordinatewise gives $\sigma _ W(u) = (1, 2\alpha, 0, 0)$, whereas $M _ 0, M _ 1, M _ 2, M _ 3 \bmod 3$ give $u^3 = (1,\ 0,\ 1^{18}\alpha^3,\ \alpha^{27} + 1^{27}\alpha^{18}) = (1,\ 0,\ 2\alpha,\ 2 + 2\alpha)$. Witt subtraction yields $\sigma _ W(u) - _ W u^3 = (0,\ 2\alpha,\ \alpha,\ 1 + \alpha) = 3 \cdot _ W y$ with $y = (\alpha,\ 2\alpha,\ 1 + 2\alpha, \dots) \in W _ 3(\mathbb F _ 9)^\times$ (`frob_sub_pow`). Pushing to $K _ 0(3)$ via `sig_coe`, $\lVert\sigma(\iota(u)) - \iota(u)^3\rVert = \lVert 3\iota(y)\rVert = 3^{-1}$, attaining the upper bound of `abv_sig` and `sx_sig_frob` with equality.

2. **Teichmüller locus, polar Cauchy sequences, and the shifted diagonal limit at $p = 5$.** Let $\mathbb F _ {25} = \mathbb F _ 5(\beta) \subset \overline{\mathbb F} _ 5$ with $\beta^2 = 2$ (irreducible since squares modulo $5$ are $0, 1, 4$), so $\beta^4 = 4 = -1$, $\beta^5 = 4\beta = -\beta$, and $\beta^{25} = \beta$, matching the quadratic residue twist of §8.4.22 Example 2; let $\mathcal O _ 2 = \mathbb Z[\hat\beta]/(\hat\beta^2-2)$ be its characteristic-zero lift.
   - *Teichmüller versus perturbed Witt coordinates.* In $W _ 5(\mathbb F _ {25})$, compare $[\beta] = (\beta, 0, 0, \dots)$ with $v = (\beta, 1, 0, \dots)$. Their lifted ghost vectors in $\mathcal O _ 2^3$ are distinct, $w([\hat\beta]) = (\hat\beta, 4\hat\beta, 4096\hat\beta)$ versus $w(\hat v) = (\hat\beta,\ 5 + 4\hat\beta,\ 5 + 4096\hat\beta)$, whereas their mod-$5$ ghost vectors in $\mathbb F _ {25}^3$ both collapse to $(\beta, 4\beta, \beta)$. On $[\beta]$, $\sigma _ W([\beta]) = (4\beta, 0, 0, \dots) = [\beta]^5$ gives $\sigma _ W([\beta]) - _ W [\beta]^5 = 0$ and $\sigma _ W^2([\beta]) = [\beta]$. On $v$, $\sigma _ W(v) = (4\beta, 1, 0)$ while $M _ 0, M _ 1, M _ 2 \bmod 5$ give $v^5 = (\beta^5,\ 0,\ \beta^{100}\cdot 1^5) = (4\beta, 0, 4)$ since $\beta^{24} = 1$ and $\beta^4 = 4$. Because $w(4\hat\beta, 0, 4) + w(0, 1, 1) \equiv w(4\hat\beta, 1, 0) \pmod{125}$ in coordinates $\le 2$, Witt subtraction gives $\sigma _ W(v) - _ W v^5 = (0, 1, 1, \dots) = 5 \cdot _ W (1, 1, \dots)$ and $\lVert\sigma(\iota(v)) - \iota(v)^5\rVert = 5^{-1}$.
   - *Executing `WModel.complete` on a sequence with a pole.* Put $g _ 1 = (\beta, 1, 0, \dots)$, $g _ 2 = (1, \beta, 0, \dots)$, $g _ j = [1]$ ($j \ge 3$), and define $u _ n = 5^{-1}\iota([\beta]) + \sum _ {j=1}^n 5^j \iota(g _ j) \in K _ 0(5)$. Every $u _ n$ has $\lVert u _ n\rVert = 5 > 1$ and lies outside $\iota(W)$, which is why `WModel.complete` (`:167–172`) subtracts $u _ 0 = 5^{-1}\iota([\beta])$ before applying `abv_le_one_iff`. For $N \le m < n$, $\lVert u _ n - u _ m\rVert = 5^{-(m+1)} < 5^{-N}$. The shifted Witt lifts $w _ n \in W _ 5(\mathbb F _ {25})$ satisfying $\iota(w _ n) = u _ n - u _ 0$ have first three Witt coordinates $w _ 0 = (0, 0, 0)$, $w _ 1 = 5 \cdot _ W g _ 1 = (0, 4\beta, 1)$, and $w _ 2 = w _ 1 + _ W 25 \cdot _ W g _ 2 = (0, 4\beta, 1) + _ W (0, 0, 1) = (0, 4\beta, 2) = w _ 3$, converging to $u _ 0 + \iota(L)$ with $L = (0, 4\beta, 2, \dots)$ at rate $\lVert u _ n - (u _ 0 + \iota(L))\rVert \le 5^{-(n+1)}$.
   - *Why `Complete.lean:128` shifts the diagonal index by one.* `IsPrecomplete.prec'` receives only the non-strict congruence $z _ m \equiv z _ n \pmod{5^m}$ for $m \le n$, which fixes coordinates $i < m$ but leaves coordinate $m$ free at step $m$. On $z _ n = \sum _ {j=0}^{n-1} 5^j \cdot _ W [\beta] + 5^n \cdot _ W [1]$, the first three Witt coordinates are $z _ 0 = (1, 0, 0)$, $z _ 1 = (\beta, 1, 0)$, $z _ 2 = (\beta, 4\beta, 1)$, and $z _ 3 = (\beta, 4\beta, \beta)$, satisfying $z _ m - _ W z _ n \in (5^m)$ for all $m \le n$. The unshifted diagonal $L^{\circ} _ k = (z _ k) _ k = (1, 1, 1)$ fails already at $n = 1$: $(z _ 1 - _ W L^{\circ}) _ 0 = \beta - 1 \ne 0$, so $z _ 1 - _ W L^{\circ} \notin (5)$. Taking $L _ k = (z _ {k+1}) _ k = (\beta, 4\beta, \beta)$ (`(x (n + 1)).coeff n` in `Complete.lean:128`) stabilizes coordinate $k$ at step $k+1$ and gives $z _ n - _ W L \in (5^n)$ for every $n$. (`witt-norm-certificate.json`, `examples-check.log`.)

**Definitions [Lean, read].** We separate the production definitions in `FrobeniusLiftNorms/WModel.lean` and its pinned Mathlib supplies from the consumer wrappers in `MultisetValuation/`.

1. *Production Witt field and norm in `WModel.lean` (`:14–27,121–128,150–155`).* For a prime $p$ (`[Fact p.Prime]`), `WW p := WittVector p (AlgebraicClosure (ZMod p))` (`:16`) and `KK p := FractionRing (WW p)` (`:18`), with canonical localization map $\iota = \mathrm{algebraMap} _ {W,K _ 0} : W \to K _ 0$. Since $p$ is prime, `one_lt_b` (`:20`) records $(1 : \mathbb R _ {\ge 0}) < p$. Because $W$ is a discrete valuation ring (`WittVector.isDiscreteValuationRing`, `DiscreteValuationRing.lean:149`), its unique nonzero prime ideal $\mathfrak m _ W = \mathrm{IsDiscreteValuationRing.maximalIdeal}(W)$ belongs to $\mathrm{HeightOneSpectrum}(W)$ (`IsDiscreteValuationRing.lean:41`). Write $h _ p$ for the witness of $1<p$. The production absolute value is

   $$
   \mathrm{abv}(p) := \mathfrak m _ W.\mathrm{adicAbv}(h _ p) : \mathrm{AbsoluteValue}\thinspace K _ 0\thinspace \mathbb R \qquad (\texttt{WModel.lean:22–23}).
   $$

   Unfolding `AdicValuation.lean:82–341,1021–1068` and `Data/Int/WithZero.lean:45–68`, $\mathfrak m _ W.\mathrm{intValuation}$ sends $0 \mapsto 0$ and $0 \ne r \in W$ to $\mathrm{exp}(-\mathrm{ord} _ {\mathfrak m _ W}(r)) \in \mathbb Z^{\mathrm{m}0}$, extends multiplicatively to $K _ 0 = \mathrm{Frac}\thinspace W$ by $v _ {\mathfrak m _ W}(\iota(a)/\iota(b)) = v _ {\mathfrak m _ W}(a)/v _ {\mathfrak m _ W}(b)$, and maps into $\mathbb R _ {\ge 0} \subset \mathbb R$ via `WithZeroMulInt.toNNReal` at base $b = p > 1$, sending $\mathrm{exp}(n) \mapsto p^n$ (`toNNReal_exp`, `WModel.lean:35–40`), hence $\mathrm{exp}(-\mathrm{ord} _ {\mathfrak m _ W}(x)) \mapsto p^{-\mathrm{ord} _ {\mathfrak m _ W}(x)}$. `nf p := (abv p).toNormedField` (`:150`) defines the production `NormedField (KK p)` structure with $\lVert x\rVert = \mathrm{abv}(p)(x)$ (`norm_def`, `:154`).
2. *Production Frobenius localization lift (`:121–128`).* `WittVector.frobenius : W \to+* W` (`Frobenius.lean:221`) is denoted $\sigma _ W$. Because $\sigma _ W$ is injective on the domain $W$, `frob_nzd` (`:121–124`) shows $W \setminus \lbrace 0\rbrace  \subseteq \sigma _ W^{-1}(W \setminus \lbrace 0\rbrace )$, and `sig p : KK p →+* KK p` (`:126–127`) is defined as the localization lift `IsLocalization.map (KK p) WittVector.frobenius (frob_nzd p)`.
3. *Model-existence predicates (`StatementW.lean:10–21`).* `ModelExists` asserts that for every prime $p > 2$ there exist an ultrametric complete characteristic-zero normed field $K$, an endomorphism $\sigma : K \xrightarrow{\mathrm{ring}}  K$ satisfying `UnrOK K p σ` (§8.4.16), and a primitive $(p^2-1)$-th root of unity $\zeta \in K$. `BetaNonVacuous` adds formal series $F, \mathrm{be} \in K[[X _ 0, X _ 1]]$ satisfying `IsLawOfLog p F`, `BetaHyp p F be`, and $\neg\thinspace \mathrm{G7.Simeq}\thinspace \mathrm{be}\thinspace 0$.
4. *System-layer consumers and wrappers (`FormalGroupSystem.lean:109–133`, `PositivityConditionHolds.lean:13–60`).* In `FormalGroupSystem.lean`, `kb p = AlgebraicClosure (ZMod p)`, `WW p`, and `K0 p` are definitionally identical to `WModel.WW p` and `WModel.KK p`; `sigW p = WittVector.frobenius`; and `sigK p : K0 p ≃+* K0 p` (`:117–118`) is defined via `IsFractionRing.ringEquivOfRingEquiv (WittVector.frobeniusEquiv p (kb p))` rather than `IsLocalization.map`. `PositivityConditionHolds.lean:13` activates `WModel.nf` as a local instance on `K0 p` (as do `BiadditiveFirstVariable.lean:11`, `BiadditiveSecondVariable.lean:11`, and `IntegralExpParamOfEquivZero.lean:13`), so `sx_norm_le_one_iff` (`:21`), `sx_norm_le_inv_iff` (`:25`), `sx_norm_p` (`:32`), `sx_ultra` (`:36`), and `sx_sig_frob` (`:45`) are thin rewrites over `norm_def` (and `sx_sigK_eq` `:40`) into the `WModel` production theorems below.

**Lemma 8.23a (conditional DVR norm calibration, integral unit ball, and discrete value group: `maxIdeal_eq`, `abv_p`, `abv_le_one_iff`, `exists_pow_unit`, `abv_value`, `abv_le_pow_iff`) [Lean, read].** *Let $p$ be any prime, let $A$ be a discrete valuation ring with fraction field $K = \mathrm{Frac}\thinspace A$ and canonical injection $\iota : A \to K$, and assume $(p : A) \ne 0$ is irreducible in $A$. Equip $K$ with the $\mathfrak m _ A$-adic absolute value $\lVert\cdot\rVert = \mathfrak m _ A.\mathrm{adicAbv}(1 < p)$ at base $b = p$. Then:*

1. *(`maxIdeal_eq`, `:25–27`; `abv_nonarch`, `:29–30`; `ultra`, `:156–157`) $\mathfrak m _ A = (p)$, and $(K, \lVert\cdot\rVert)$ is an ultrametric normed field: $\lVert x + y\rVert \le \max(\lVert x\rVert, \lVert y\rVert)$ for all $x, y \in K$.*
2. *(`abv_p`, `:42–50`; `p_ne_zero`, `:66–73`; `abv_unit`, `:61–64`) $\lVert (p : K)\rVert = p^{-1}$, $(p : K) \ne 0$ and $\mathrm{char}(K) = 0$, and $\lVert\iota(u)\rVert = 1$ for every $u \in A^\times$.*
3. *(`abv_le_one_iff`, `:51–60`; `abv_le_pow_iff`, `:102–120`) For every $x \in K$, $\lVert x\rVert \le 1$ if and only if $x \in \iota(A)$; more generally, for every $N \in \mathbb N$, $\lVert x\rVert \le p^{-N}$ if and only if $\exists w \in A,\ x = (p : K)^N \iota(w)$.*
4. *(`exists_pow_unit`, `:75–96`; `abv_value`, `:97–101`) Every $x \in K \setminus \lbrace 0\rbrace $ admits a decomposition $x = (p : K)^n \iota(u)$ with $n \in \mathbb Z$ and $u \in A^\times$, and satisfies $\lVert x\rVert = p^k$ for $k = -n \in \mathbb Z$.*

*Proof.* (1) In a discrete valuation ring every irreducible element generates the unique maximal ideal (`Irreducible.maximalIdeal_eq`, `DiscreteValuationRing/Basic.lean:98`), giving $\mathfrak m _ A = (p)$ (`:25–27`). On $K$, $v _ {\mathfrak m _ A}(x+y) \le \max(v _ {\mathfrak m _ A}(x), v _ {\mathfrak m _ A}(y))$ holds in $\mathbb Z^{\mathrm{m}0}$, and because $1 < p$, `WithZeroMulInt.toNNReal` is strictly monotone (`toNNReal_strictMono`, `Data/Int/WithZero.lean:80`), giving `isNonarchimedean_adicAbv` (`:29–30`) and `IsUltrametricDist` (`:156–157`).

(2) Since $(p : K) = \iota(p)$, $(p : A) \ne 0$, and $\mathfrak m _ A = (p)$, `intValuation_singleton` (`AdicValuation.lean:304`) evaluates $v _ {\mathfrak m _ A}(p) = \mathrm{exp}(-1)$. Applying `toNNReal_exp` at base $p$ gives $\lVert (p : K)\rVert = p^{-1}$ (`:42–50`). Since $p^{-1} > 0$ and $\lVert 0\rVert = 0$, $(p : K) \ne 0$ (`:66–73`). If the characteristic were a prime $\ell\ne p$, a Bézout identity would make $p$ a unit, contrary to $\mathfrak m _ A=(p)$. Characteristic $p$ is excluded by $p\ne 0$. For $u \in A^\times$, $u \notin \mathfrak m _ A$, so `adicAbv_coe_eq_one_iff` (`AdicValuation.lean:1096`) gives $\lVert\iota(u)\rVert = 1$ (`:61–64`).

(3) Every $w \in A$ has $v _ {\mathfrak m _ A}(w) \le 1$, hence $\lVert\iota(w)\rVert \le 1$ (`adicAbv_coe_le_one`, `:32–33`). Conversely, if $\lVert x\rVert \le 1$, strict monotonicity of `toNNReal` at $1 < p$ (`toNNReal_le_one_iff`, `Data/Int/WithZero.lean:101`) implies $v _ {\mathfrak m _ A}(x) \le 1$ in $\mathbb Z^{\mathrm{m}0}$ (`:55–57`). By `IsDiscreteValuationRing.exists_lift_of_le_one` (`IsDiscreteValuationRing.lean:66`), writing $x = \iota(a)/\iota(b)$ with $a = u\pi^r$, $b = v\pi^s$ ($u, v \in A^\times$ and uniformizer $\pi$ of $A$) forces $s \le r$, so $w = u\pi^{r-s}v^{-1} \in A$ satisfies $\iota(w) = x$ (`:54`). For general $N \in \mathbb N$, $(p : K)^N \ne 0$ and $\lVert (p : K)^N\rVert = p^{-N} > 0$, so $\lVert x\rVert \le p^{-N}$ is equivalent to $\lVert x / (p : K)^N\rVert \le 1$, which by the $N = 0$ case holds iff $x / (p : K)^N = \iota(w)$ for some $w \in A$, i.e. $x = (p : K)^N \iota(w)$ (`:109–120`).

(4) For $x \ne 0$, `IsFractionRing.div_surjective` writes $x = \iota(a)/\iota(b)$ with $a \in A \setminus \lbrace 0\rbrace $ and $b \in A \setminus \lbrace 0\rbrace $ (`:77–81`). Factoring $a = p^m a'$ and $b = p^n b'$ with $m, n \in \mathbb N$ and $a', b' \in A^\times$ (`:82–83`), $\iota(b')\iota(b'^{-1}) = 1$ identifies $\iota(b'^{-1}) = \iota(b')^{-1}$ (`:86–92`), and $(p : K) \ne 0$ yields $x = (p : K)^{m-n} \iota(a' b'^{-1})$ (`:84–95`). Multiplicativity of $\lVert\cdot\rVert$, $\lVert (p : K)\rVert = p^{-1}$, and $\lVert\iota(a' b'^{-1})\rVert = 1$ then give $\lVert x\rVert = (p^{-1})^{m-n} = p^{n-m}$ (`:97–101`). $\square$

**Lemma 8.23b (conditional Frobenius localization lift and mod-$p$ compatibility: `frob_nzd`, `sig_coe`, `frob_sub_pow`, `abv_sig`) [Lean, read].** *Under the hypotheses of Lemma 8.23a, let $\sigma _ A : A \xrightarrow{\mathrm{ring}}  A$ be an injective ring endomorphism such that $\forall w \in A,\ \exists y \in A,\ \sigma _ A(w) - w^p = (p : A) y$. Then:*

1. *(`frob_nzd`, `:121–124`; `sig`, `:126–127`; `sig_coe`, `:129–131`) $\sigma _ A$ maps $A \setminus \lbrace 0\rbrace $ into $A \setminus \lbrace 0\rbrace $ and extends uniquely to a ring endomorphism $\sigma : K \xrightarrow{\mathrm{ring}}  K$ satisfying $\sigma(\iota(w)) = \iota(\sigma _ A(w))$ for all $w \in A$.*
2. *(`abv_sig`, `:142–148`) For every $a \in K$ with $\lVert a\rVert \le 1$, $\lVert\sigma(a) - a^p\rVert \le p^{-1}$.*

*Proof.* (1) Because $A$ is a domain (`NoZeroDivisors A`), the submonoid `nonZeroDivisors A` consists of $A \setminus \lbrace 0\rbrace $; injectivity of $\sigma _ A$ implies $\sigma _ A(w) \ne 0$ whenever $w \ne 0$ (`nonZeroDivisors_le_comap_nonZeroDivisors_of_injective`, `NonZeroDivisors.lean:283`; `:121–124`). The universal property of localization (`IsLocalization.map` and `IsLocalization.map_eq`, `Localization/Defs.lean`; `:126–131`) produces the unique ring endomorphism $\sigma : K \xrightarrow{\mathrm{ring}}  K$ with $\sigma(\iota(w)/\iota(s)) = \iota(\sigma _ A(w))/\iota(\sigma _ A(s))$ and $\sigma(\iota(w)) = \iota(\sigma _ A(w))$.

(2) Given $a \in K$ with $\lVert a\rVert \le 1$, Lemma 8.23a(3) supplies $w \in A$ with $a = \iota(w)$ (`:143`). Choosing $y \in A$ with $\sigma _ A(w) - w^p = (p : A) y$ (`:144`) and applying $\iota$ via (1) gives

$$
\sigma(\iota(w)) - \iota(w)^p = \iota(\sigma _ A(w) - w^p) = (p : K)\iota(y) \qquad (\texttt{:146–147}).
$$

Lemma 8.23a(3) at $N = 1$ concludes $\lVert\sigma(a) - a^p\rVert \le p^{-1}$ (`:145–148`). $\square$

**Theorem 8.23c (metric completeness from $(p)$-adic precompleteness: `complete`) [Lean, read].** *Under the hypotheses of Lemma 8.23a, if $A$ is $(p)$-adically precomplete (`IsPrecomplete (Ideal.span {(p : A)}) A`), then $(K, \lVert\cdot\rVert)$ is a complete metric space (`WModel.lean:159–198`).*

*Proof.* Since $p \ge 2$, we have $0 < p^{-1} < 1$, so $B(n) := (p^{-1})^n > 0$ (`:160–163`). By `Metric.complete_of_convergent_controlled_sequences` (`MetricSpace/Cauchy.lean:41`; `:164–165`), a metric space is complete as soon as every sequence $(u _ n) _ {n \ge 0}$ satisfying $\mathrm{dist}(u _ i, u _ j) < B(N)$ for all $i, j \ge N$ converges (every Cauchy sequence admits a subsequence with this geometric control, and convergence of the subsequence implies convergence of the Cauchy sequence). Fix such a sequence $(u _ n)$ in $K$ (`:166`).

1. *Shifting into the unit ball (`:167–172`).* Applying the control condition at $N = 0$, $i = n$, $j = 0$ gives $\lVert u _ n - u _ 0\rVert < B(0) = 1$, hence $\lVert u _ n - u _ 0\rVert \le 1$. Lemma 8.23a(3) lifts each difference to an element $w _ n \in A$ with $\iota(w _ n) = u _ n - u _ 0$.
2. *Extracting $(p^m)$-adic Cauchy compatibility in $A$ (`:173–184`).* For $m \le n$, the control condition at $N = m$, $i = m$, $j = n$ gives $\lVert u _ m - u _ n\rVert \le (p^{-1})^m$. Lemma 8.23a(3) supplies $y _ {m,n} \in A$ with $u _ m - u _ n = (p : K)^m \iota(y _ {m,n})$. Since $\iota(w _ m - w _ n) = (u _ m - u _ 0) - (u _ n - u _ 0) = u _ m - u _ n = \iota(p^m y _ {m,n})$ and $\iota : A \to K$ is injective on the domain $A$ (`IsFractionRing.injective`, `:182`), we obtain $w _ m - w _ n = p^m y _ {m,n} \in (p)^m$, i.e. $w _ m \equiv w _ n \pmod{(p)^m}$.
3. *Passing to the $(p)$-adic limit and returning to $K$ (`:185–198`).* By `IsPrecomplete.prec'` (`AdicCompletion/Basic.lean:51`) for $I = (p)$, there exists $L \in A$ such that $w _ n - L \in (p)^n$ for every $n \in \mathbb N$, say $w _ n - L = p^n r _ n$ with $r _ n \in A$. Set $\ell := u _ 0 + \iota(L) \in K$. For every $n$,

   $$
   u _ n - \ell = (u _ n - u _ 0) - \iota(L) = \iota(w _ n - L) = (p : K)^n \iota(r _ n),
   $$

   so Lemma 8.23a(3) gives $0 \le \lVert u _ n - \ell\rVert \le (p^{-1})^n$. Because $0 < p^{-1} < 1$, $(p^{-1})^n \to 0$ as $n \to \infty$, and the squeeze theorem (`squeeze_zero`, `:188–189`) proves $u _ n \to \ell$ in $K$. $\square$

**Proposition 8.23d (the Witt-vector supply over a perfect characteristic-$p$ field) [Lean, read].** *Let $p$ be any prime and let $k$ be a perfect field of characteristic $p$ (`[Field k] [CharP k p] [PerfectRing k p]`), specialized in `WModel` to $k = \overline{\mathbb F} _ p = \texttt{AlgebraicClosure (ZMod p)}$. Accepting from Mathlib's universal Witt-polynomial layer that $W = W _ p(k)$ is a commutative ring whose operations reduce universal $\mathbb Z$-polynomials modulo $p$, $W$ satisfies all hypotheses of Lemmas 8.23a–8.23b and Theorem 8.23c:*

1. *(`WittVector.instIsDomain`, `Domain.lean:85–117`) $W$ is an integral domain.*
2. *(`mkUnit`, `isUnit_of_coeff_zero_ne_zero`, `irreducible`, `exists_eq_pow_p_mul'`, `isDiscreteValuationRing`, `DiscreteValuationRing.lean:61–150`; `p_nonzero`, `Identities.lean:88`) $x \in W^\times \iff x _ 0 \ne 0$; $(p : W) = (0, 1, 0, \dots) \ne 0$ is irreducible; every $a \in W \setminus \lbrace 0\rbrace $ factors as $a = p^m b$ with $m \in \mathbb N$ and $b \in W^\times$; and $W$ is a discrete valuation ring.*
3. *(`frobenius_bijective`, `Frobenius.lean:297`; `mem_span_p_iff_coeff_zero_eq_zero`, `Complete.lean:63–75`; `WModel.frob_sub_pow`, `WModel.lean:133–140`) $\sigma _ W : W \xrightarrow{\mathrm{ring}}  W$ acts coordinatewise by $(\sigma _ W(x)) _ n = x _ n^p$, is bijective, and satisfies $x \in (p) \iff x _ 0 = 0$; consequently $\sigma _ W(w) - w^p \in (p)$ for every $w \in W$.*
4. *(`mem_span_p_pow_iff_le_coeff_eq_zero`, `isAdicCompleteIdealSpanP`, `Complete.lean:80–134`) For every $m \in \mathbb N$, $x \in (p)^m \iff \forall i < m,\ x _ i = 0$, and $W$ is $(p)$-adically complete (both Hausdorff and precomplete).*

*Proof.* (1) Define the Verschiebung operator $V(z _ 0, z _ 1, \dots) = (0, z _ 0, z _ 1, \dots)$ and shift $(z.\mathrm{shift}\thinspace 1) _ n = z _ {n+1}$. Every nonzero $x \in W$ has a least index $i$ with $x _ i \ne 0$, writing $x = V^i \hat x$ with $\hat x _ 0 \ne 0$ (`verschiebung_nonzero`, `Domain.lean:85`). For $x = V^i \hat x$ and $y = V^j \hat y$ with $\hat x _ 0, \hat y _ 0 \ne 0$, `iterate_verschiebung_mul_coeff` (`Identities.lean:208`) gives $(x y) _ {i+j} = \hat x _ 0^{p^j} \hat y _ 0^{p^i}$ in characteristic $p$. Because $k$ has no zero-divisors, $\hat x _ 0^{p^j} \hat y _ 0^{p^i} \ne 0$, so $x y \ne 0$ (`:107–117`).

(2) The projection $\mathrm{constantCoeff}(x) = x _ 0 : W \xrightarrow{\mathrm{ring}}  k$ is a ring homomorphism (`Basic.lean:343`), so any unit has $x _ 0 \in k^\times$, i.e. $x _ 0 \ne 0$. Conversely, if $x _ 0 \ne 0$, `mkUnit` (`DiscreteValuationRing.lean:61–89`) constructs $y$ recursively with $y _ 0 = x _ 0^{-1}$ and $x _ 0^{p^n} y _ n + y _ 0^{p^n} x _ n + R _ n(x _ {<n}, y _ {<n}) = 0$ in $k$, so $x y = 1$. From $\sigma _ W(V(1)) = 1 \cdot p = p$ (`frobenius_verschiebung`, `Identities.lean:44`) and $(\sigma _ W(z)) _ n = z _ n^p$ in characteristic $p$ (`coeff_frobenius_charP`, `Frobenius.lean:258`), $V(1) = (0, 1, 0, \dots)$ gives $p = (0, 1, 0, \dots)$, hence $p _ 0 = 0$ and $p _ 1 = 1$ (`coeff_p`, `coeff_p_zero`, `coeff_p_one`, `Identities.lean:75–86`), so $(p : W) \ne 0$ (`p_nonzero`, `:88`) and $p \notin W^\times$. If $p = a b$ with neither $a$ nor $b$ a unit, then $a = V^m \hat a$ and $b = V^n \hat b$ with $m, n \ge 1$, so $m + n \ge 2$ forces $(a b) _ 1 = 0 \ne 1 = p _ 1$, proving `irreducible p` (`DiscreteValuationRing.lean:94–113`). Likewise $p z = V(\sigma _ W(z))$ (`verschiebung_frobenius`, `Identities.lean:138`), whence $p^m b = V^m(\sigma _ W^m(b))$. Because $k$ is perfect, $z \mapsto z^p$ on $k$ is bijective, making $\sigma _ W$ bijective (`frobenius_bijective`, `Frobenius.lean:297`). Writing any $a \ne 0$ as $a = V^m c$ with $c _ 0 \ne 0$ and setting $b = \sigma _ W^{-m}(c)$ gives $b _ 0^{p^m} = c _ 0 \ne 0$ ($b \in W^\times$) and $a = V^m(\sigma _ W^m(b)) = p^m b$ (`exists_eq_pow_p_mul'`, `DiscreteValuationRing.lean:140–147`). Unique-shape factorization into powers of a single irreducible times a unit (`ofHasUnitMulPowIrreducibleFactorization`) yields `isDiscreteValuationRing` (`:149–155`).

(3) If $x = p y = V(\sigma _ W(y))$, then $x _ 0 = 0$; conversely, if $x _ 0 = 0$, then $x = V(x.\mathrm{shift}\thinspace 1) = V(\sigma _ W(\sigma _ W^{-1}(x.\mathrm{shift}\thinspace 1))) = p \cdot \sigma _ W^{-1}(x.\mathrm{shift}\thinspace 1) \in (p)$, proving `mem_span_p_iff_coeff_zero_eq_zero` (`Complete.lean:63–75`). For any $w \in W$, $(\sigma _ W(w) - w^p) _ 0 = (\sigma _ W(w)) _ 0 - w _ 0^p = w _ 0^p - w _ 0^p = 0$ because $\mathrm{constantCoeff}$ is a ring homomorphism and $(\sigma _ W(w)) _ 0 = w _ 0^p$; hence $\sigma _ W(w) - w^p \in (p)$, which is `WModel.frob_sub_pow` (`WModel.lean:133–140`).

(4) Inducting on $m$ using $p z = V(\sigma _ W(z))$ and bijectivity of $\sigma _ W$ gives $x \in (p)^m \iff \forall i < m,\ x _ i = 0$ (`Complete.lean:80–113`). Consequently $\bigcap _ {m \ge 0} (p)^m = \lbrace 0\rbrace $ (`IsHausdorff`), and if $(w _ n) _ {n \ge 0}$ satisfies $w _ m - w _ n \in (p)^m$ for all $m \le n$, then $(w _ m - w _ n) _ i = 0$ — and hence $(w _ m) _ i = (w _ n) _ i$, since the $i$-th Witt subtraction polynomial depends only on coordinates $\le i$ — whenever $i < m \le n$. Defining $L \in W$ by the shifted diagonal $L _ i := (w _ {i+1}) _ i$ (`Complete.lean:128`), for any $n$ and any $i < n$ we have $i + 1 \le n$, so $(w _ n) _ i = (w _ {i+1}) _ i = L _ i$. Induction on $i < n$ gives $(w _ n - L) _ i = 0$ for all $i < n$, hence $w _ n - L \in (p)^n$, proving `IsPrecomplete` and `isAdicCompleteIdealSpanP` (`:116–134`). $\square$

**Corollary 8.23e (consumer reconnection and conditional non-vacuity: `PositivityConditionHolds`, `restBeta`, `frobenius_congruence_witt`, `modelExists_statement`, `BetaNonVacuous_of`) [Lean, read].** *Specializing Lemmas 8.23a–8.23b, Theorem 8.23c, and Proposition 8.23d to $W = W _ p(\overline{\mathbb F} _ p)$ and $K _ 0 = \mathrm{Frac}\thinspace W$ supplies the following Witt-norm and Frobenius inputs:*

1. *(`PositivityConditionHolds.lean:17–116`, valid for every prime $p \ge 2$) With `WModel.nf` registered as the norm on $K _ 0$, `sx_norm_le_one_iff` (`:21–23`), `sx_norm_le_inv_iff` (`:25–30`), `sx_norm_p` (`:32–34`), and `sx_ultra` (`:36–38`) unfold `norm_def` directly to Lemma 8.23a. Because `(sigK p).toRingHom` and `WModel.sig p` both restrict on $W$ to $\iota \circ \sigma _ W$, uniqueness of localization homomorphisms (`IsLocalization.ringHom_ext` on $W \setminus \lbrace 0\rbrace $) proves `sx_sigK_eq : (sigK p).toRingHom = WModel.sig p` (`:40–43`), turning `abv_sig` into `sx_sig_frob` (`:45–48`). Coefficientwise application of `sx_norm_le_one_iff` and `sx_norm_le_inv_iff` proves `sx_integral_iff : Integral f ↔ IntS p f` (`:50–58`) and `sx_div_p_iff` (`:93–106`), while `sx_expS_eq` (`:60–92`) identifies `expS p f = mvExp f` when $f(0) = 0$ because $f^d$ has order $\ge d$ (`MvPowerSeries.le_order_pow`), truncating the formal substitution at $d \le |n|$. Substituting these three equivalences into `dwork_multivariable` (§8.4.22, Theorem 8.22c) proves `sx_dwork : DworkLemma p` (`:107–114`) and `positivity_condition_holds : adm1 D` (`:115–116`).*
2. *(`BiadditiveSecondVariable.lean:134–153` and `FrobeniusCongruenceWitt.lean:80–82`) For $2 < p$, `sx_unrOK` (`:134–135`) packages `hp.out`, $2 < p$, `sx_norm_p`, `WModel.abv_value`, and `sx_sig_frob` into `UnrOK (K0 p) p (sigK p).toRingHom`; `restBeta` (`:137–153`, §8.4.16 Theorem 8.16i) adds `sx_ultra`, `WModel.complete`, `sx_norm_le_one_iff`, and `sx_sigK_eq` + `WModel.sig_coe` to pass between `Top.betaIsG` on $K _ 0$ and Witt vectors in $W$. Separately, `frobenius_congruence_witt` (`FrobeniusCongruenceWitt.lean:80–82`) rearranges `WModel.frob_sub_pow` into $\sigma _ W(a) = a^p + p y$.*
3. *(`modelExists_statement` and `BetaNonVacuous_of`, `WModel.lean:202–221`; `KernelFromKOneK.lean:12–14`) For every prime $p > 2$, combining `(KK p, nf p, ultra p, complete p, sig p)` with `witt_char_zero` (`WittTeichmullerRoot.lean:25–30`, pulling `Nat.cast` injectivity back along `zlToW : ℤ_[p] →+* WW p`) and the injective image of the Teichmüller primitive $(p^2-1)$-th root from `witt_teichmuller_root` (`:32–52`) proves `ModelExists` (`:202–210`). Given the three named classification hypotheses `LawExists`, `GcIsBeta`, and `GcUnique`, `BetaNonVacuous_of` (`:211–221`) evaluates `GcIsBeta` at $c = 1$ ($\lVert 1\rVert \le 1$, $\sigma^2(1) = 1$) to obtain `BetaHyp p F (Gser p 1 (σ 1))` and invokes `GcUnique` at $(1, 0)$ to rule out `G7.Simeq (Gser p 1 (σ 1)) 0` via $1 \ne 0$.*

*Proof.* Every step in (1)–(3) is verified directly by the cited lines: `PositivityConditionHolds.lean:17–116` for (1), `BiadditiveSecondVariable.lean:134–153` and `FrobeniusCongruenceWitt.lean:80–82` for (2), and `WModel.lean:202–221` together with `WittTeichmullerRoot.lean:25–52` for (3). $\square$

**The same model in the rescaling chain [Lean, read].** In the $p>2$ witness of ChainModel, WChain.lean:47–56 takes $K _ 0$, its norm, $\sigma$, $F$ and the nontrivial phase together from BetaNonVacuous_of. It then uses completeness of that same $K _ 0$ to put the spectral norm on an algebraic closure $K$ and gets the isometric map $j:K _ 0\to K$ and a root $\varpi^{p^2-1}=p$ (WChain.lean:12–33). Isometry gives $|j(p)|=|p|=p^{-1}$, the normalization for Top.logRescale. The resulting zero-constant $\mu$ satisfies $\mathrm{lamF} _ {p,\varpi}(\mu(T))=T$. The length-one OmOK witness is the constant-one choice (WChain.lean:35–45). StatementGK.lean:143–153 specifies the combined output. The rescaling input is treated in [§8.4.31](#8431-control-class-change-and-the-existence-and-uniqueness-of-the-rescaled-logarithm).

**Sharp failure boundaries when hypotheses are dropped [Expository].** Each condition in Lemmas 8.23a–8.23b and Proposition 8.23d guards an explicit failure mode (`HAND-CALCULATIONS.md`, `examples-check.log`):

1. *Dropping norm normalization ($1 < b$ or $b = p$).*
   - If $b = 1$ (dropping `one_lt_b`), $\mathrm{exp}(-k) \mapsto 1^{-k} = 1$ defines the trivial absolute value $\lVert x\rVert _ 1 = 1$ ($x \ne 0$) on $K _ 0(p)$. It remains ultrametric and complete, but $\lVert p\rVert _ 1 = 1 \ne p^{-1}$, the closed unit ball is all of $K _ 0(p) \supsetneq \iota(W)$ (`abv_le_one_iff` fails at $p^{-1}$), and `sx_integral_iff` fails because $\exp(T) = \sum _ {n \ge 0} T^n/n!$ is $\lVert\cdot\rVert _ 1$-bounded despite unbounded $p$-adic denominators.
   - Even if $1 < b \ne p$, say $b = \sqrt{3} > 1$ on $K _ 0(3)$ with $\lVert x\rVert _ {\sqrt{3}} = 3^{-\mathrm{ord} _ 3(x)/2}$, the closed unit ball $\lbrace x : \lVert x\rVert _ {\sqrt{3}} \le 1\rbrace  = \iota(W _ 3(\overline{\mathbb F} _ 3))$, ultrametricity, and completeness all remain intact, **yet** $\lVert 3\rVert _ {\sqrt{3}} = 3^{-1/2} > 3^{-1}$: `sx_norm_le_inv_iff` fails at $x = 3 \in 3\iota(W)$ ($\lbrace x : \lVert x\rVert _ {\sqrt{3}} \le 3^{-1}\rbrace  = 9\iota(W) \subsetneq 3\iota(W)$); `abv_sig` fails on $u = (1, \alpha, 0, \dots)$ from Example 1, where $\lVert u\rVert _ {\sqrt{3}} = 1$ but $\lVert\sigma(u) - u^3\rVert _ {\sqrt{3}} = \lVert 3\iota(y)\rVert _ {\sqrt{3}} = 3^{-1/2} > 3^{-1}$; and the forward direction of `DworkMv` fails on $\Psi(T) = \log(1+T)$ ($\exp\Psi = 1+T \in W[[T]]$), whose Frobenius difference $\Phi _ \sigma\Psi - 3\Psi$ has degree-$1$ coefficient $-3$ of unnormalized norm $3^{-1/2} > 3^{-1}$.
2. *Dropping torsion-freeness, `NoZeroDivisors`, or residue perfection.*
   - *Equal-characteristic $p$ ($p$-torsion in $A$).* The power-series ring $A = \mathbb F _ p[[t]]$ with $K = \mathbb F _ p((t))$, $\lVert f\rVert = p^{-\mathrm{ord} _ t(f)}$, and $\sigma(f(t)) = f(t^p)$ is a complete DVR with perfect residue field $\mathbb F _ p$, unit ball $A$, and $\sigma(a) - a^p = 0$. Yet $(p : A) = 0$: $(p) = (0) \ne (t) = \mathfrak m _ A$ (`maxIdeal_eq` fails), $\lVert p\rVert = 0 \ne p^{-1}$ (`abv_p` and `p_ne_zero` fail), division by $p^N$ in `abv_le_pow_iff` is undefined, and $1/p!$ in `expS` divides by zero.
   - *Residue zero-divisors and nilpotents.* Over $R = \mathbb F _ 3[\varepsilon]/(\varepsilon^2)$ ($\varepsilon \ne 0 = \varepsilon^2$), $[\varepsilon] = (\varepsilon, 0, \dots) \ne 0$ in $W _ 3(R)$ satisfies $[\varepsilon]^2 = 0$ (`NoZeroDivisors` fails) and $\sigma _ W([\varepsilon]) = (\varepsilon^3, 0, \dots) = 0$, so $\sigma _ W$ has non-trivial kernel (`frob_nzd` fails). Even over the reduced perfect ring $R = \mathbb F _ p \times \mathbb F _ p$, $W _ p(R) \cong \mathbb Z _ p \times \mathbb Z _ p$ has orthogonal idempotents $e _ 1 e _ 2 = 0$, so its total ring of fractions $\mathbb Q _ p \times \mathbb Q _ p$ admits no field `AbsoluteValue`.
   - *Imperfect residue field.* Over $k = \mathbb F _ 3(t)$, $W _ 3(k)$ is still a characteristic-zero integral domain with $(3 : W _ 3(k)) = (0, 1, 0, \dots) \ne 0$. However, $t \notin k^3 = \mathbb F _ 3(t^3)$, so $x = V([t]) = (0, t, 0, \dots)$ has $x _ 0 = 0$ while every multiple $3 \cdot _ W y = (0, y _ 0^3, y _ 1^3, \dots)$ has coordinate of index one in $\mathbb F _ 3(t^3)$; hence $x \notin (3)$, breaking `mem_span_p_iff_coeff_zero_eq_zero` and `maxIdeal_eq`. Coordinate one of a product of two elements of $\mathfrak m=V(W)$ vanishes, by the formula for $P _ 1$. Hence $\mathfrak m^2\subseteq V^2(W)$ and the cotangent space $\mathfrak m/\mathfrak m^2$ surjects onto $\mathfrak m/V^2(W)$. On this quotient the same formula gives the twisted $k$-action $a _ 0\cdot z _ 1=a _ 0^3z _ 1$ on the coordinate $z _ 1$ of $z=(0,z _ 1,\dots)$. Its $k$-dimension is $[k:k^3]=3$, with basis $\lbrace 1,t,t^2\rbrace $. The cotangent space therefore has dimension at least three. A principal maximal ideal would give a cotangent space generated by one element, so $W _ 3(\mathbb F _ 3(t))$ is not a discrete valuation ring.

**Remarks [Expository].**

1. *Classical background and formalization design.* Ernst Witt introduced $p$-typical Witt vectors and proved that $W _ p(k)$ over a perfect characteristic-$p$ field is a complete discrete valuation ring of characteristic zero with uniformizer $p$ and canonical Frobenius lift (`[Witt1937]`, attributed here via Michiel Hazewinkel's exposition `[Hazewinkel2009]`, §§5–6, and Jean-Pierre Serre's `[SerreLocalFields]`, Chapter II). In classical expositions one proves integrality of $S _ n, P _ n, \mathbf f _ p$ by reducing to universal $\mathbb Z$-polynomials where $p$ is not a zero-divisor. Johan Commelin and Robert Y. Lewis (`[CommelinLewis2021]`) formalized this universal reduction in Mathlib (`WittPolynomial.lean`, `StructurePolynomial.lean`, `Frobenius.lean`, `Identities.lean`) without assuming $p$ invertible in the target ring, Robert Y. Lewis, Heather Macbeth, and Johan Commelin formalized the domain and DVR theorems (`Domain.lean`, `DiscreteValuationRing.lean`), Jiedong Jiang formalized $(p)$-adic completeness via the shifted diagonal (`Complete.lean`), and María Inés de Frutos-Fernández and Filippo A. E. Nuccio formalized the Dedekind-domain adic absolute value (`AdicValuation.lean`, `IsDiscreteValuationRing.lean`, `Data/Int/WithZero.lean`).
2. *Why $p = 2$ works in `WModel` and `PositivityConditionHolds`, and where $2 < p$ enters.* Neither `one_lt_b`, `adicAbv`, `frob_sub_pow`, `complete`, nor `dwork_multivariable` (§8.4.22) excludes $p = 2$: at $p = 2$ we still have $1 < 2$, $\lVert 2\rVert = 2^{-1}$, $\sigma _ W(w) - w^2 \in 2W$, and $v _ 2(k!) < k$ for $k \ge 1$, so `PositivityConditionHolds.sx_dwork` holds at every prime $p \ge 2$. The restBeta contract retains $5\le p$. The condition $2 < p$ enters `WModel.lean` only at `:202,211` (`modelExists_statement`, `BetaNonVacuous_of`) and `BiadditiveSecondVariable.lean` at `:134` (`sx_unrOK`), because `UnrOK` (`IsLawOfLog.lean:13–15`) bundles $2 < p$ for the downstream odd-logarithm and $(p^2-1)$-th root classification behind `BetaIsG`.
3. *Ring homomorphism versus ring automorphism for $\sigma _ K$, and what remains named.* `WModel.sig` (`:126`) lifts $\sigma _ W$ as a ring endomorphism via `IsLocalization.map`, needing only injectivity (`frob_nzd`), whereas `FormalGroupSystem.sigK` (`:117`) lifts `frobeniusEquiv` as a ring automorphism via `IsFractionRing.ringEquivOfRingEquiv`; `sx_sigK_eq` (`:40`) reconciles the two. Surjectivity of $\sigma _ W$ is still essential inside `WModel`, not to define `sig`, but earlier in Proposition 8.23d(2)–(3) to factor $V^m c = p^m \sigma _ W^{-m}(c)$ and equate $\ker(\mathrm{constantCoeff})$ with $(p)$. Deeper constructions not opened at proof level here retain their named status: Mathlib's universal structure-polynomial integrality (`StructurePolynomial.lean`, `MulCoeff.lean`), Teichmüller polynomial lifts (`Teichmuller.lean`), and $p$-adic ring isomorphism (`WittVector.equiv` in `Padics/RingHoms.lean`, invoked by `witt_char_zero`); and in archive A2, `Top.lawExists`, `Top.gcIsBeta`, `Top.gcUnique`, `Top.logRescale`, `BetaIsG_of`, and the Witt trace-duality supply (`WittTraceDuality`). In particular, `BetaNonVacuous_of` (`:211–221`) is a conditional deduction from `ModelExists`, `LawExists`, `GcIsBeta`, and `GcUnique` (wired in `WChain.lean:49–50` and `KernelFromKOneK.lean:12–14`), not a standalone construction of the formal group law or the `Gser` classification. The next section supplies LawExists. GcIsBeta and GcUnique enter through KernelFromKOne.lean:13–14 and retain their named [Lean] roles here.

**Source scope.** Local R3 `[Lean, read]` covers `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/WModel.lean:1–223` in full, `StatementW.lean:1–22`, `FrobeniusLiftNorms/WChain.lean:1–58`, `KernelFromKOneK.lean:1–18`, `src/Formalism/FormalGroupWitt/FormalGroupWittProofs/WittTeichmullerRoot.lean:1–54`, and `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/PositivityConditionHolds.lean:1–117` (upgrading `:60–116` from statement level in §8.4.16 and grounding `:17–58` in the `WModel` production proofs), together with the direct Mathlib supply proofs in `RingTheory/WittVector/{DiscreteValuationRing,Domain,Complete,Frobenius,Identities}.lean`, `RingTheory/Valuation/Discrete/IsDiscreteValuationRing.lean`, `RingTheory/DedekindDomain/AdicValuation.lean`, `Data/Int/WithZero.lean`, and `Topology/MetricSpace/Cauchy.lean` at pinned commit `0df444a360eaa60ab8c11dca51a86af692955474`, and consumer call checks in `BiadditiveSecondVariable.lean:134–153` and `FrobeniusCongruenceWitt.lean:80–82`. Inherited without re-proof: `dwork_multivariable` and `equivalence_rules` (§8.4.22), `StepII`–`StepIV` (§8.4.17), and Teichmüller root conjugation and `restBeta` (§8.4.16). The [source ledger](../sources/SOURCES.md#chapter-8-8423--the-witt-vector-norm-and-frobenius-model-supply) records all pins and hashes. The archive formalization is by Levent Alpöge with Claude, the Mathlib supplies are by the cited Mathlib authors, and the conditional decomposition, $p=3$ and $p=5$ Witt/ghost calculations, and deleted-premise counterexamples are the book's. The independent review sustained the four core model claims and corrected the imperfect-residue cotangent calculation as shown above. The inherited exact examples and the publication build are separate checks. Lean kernel replay remains pending.

| Role | Declaration | Source |
|---|---|---|
| Production norm & value group | `WW`, `KK`, `one_lt_b`, `abv`, `maxIdeal_eq`, `abv_nonarch`, `abv_coe_le_one`, `toNNReal_exp`, `abv_p`, `abv_le_one_iff`, `abv_unit`, `p_ne_zero`, `exists_pow_unit`, `abv_value`, `abv_le_pow_iff`, `nf`, `norm_def`, `ultra` | `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/WModel.lean:16–120,150–157` |
| Production Frobenius & completeness | `frob_nzd`, `sig`, `sig_coe`, `frob_sub_pow`, `abv_sig`, `complete` | `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/WModel.lean:121–148,159–198` |
| Model existence & conditional non-vacuity | `ModelExists`, `BetaNonVacuous`; `modelExists_statement`, `BetaNonVacuous_of`; `witt_char_zero`, `witt_teichmuller_root`; `chainModel_statement`; `Top.modelExists`, `Top.betaNonVacuous` | `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/StatementW.lean:10–21`; `.../FrobeniusLiftNorms/WModel.lean:202–221`; `src/Formalism/FormalGroupWitt/FormalGroupWittProofs/WittTeichmullerRoot.lean:25–52`; `.../FrobeniusLiftNorms/WChain.lean:47–56`; `.../KernelFromKOneK.lean:12–14` |
| Direct Mathlib supplies (pinned R3) | `isDiscreteValuationRing`, `mkUnit`, `irreducible`, `exists_eq_pow_p_mul'`; `instIsDomain`; `mem_span_p_iff_coeff_zero_eq_zero`, `isAdicCompleteIdealSpanP`; `coeff_frobenius_charP`, `frobenius_bijective`; `p_nonzero`, `verschiebung_frobenius`; `adicAbv`, `intValuation_singleton`, `exists_lift_of_le_one`, `toNNReal_le_one_iff`; `complete_of_convergent_controlled_sequences` | Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`: `Mathlib/RingTheory/WittVector/{DiscreteValuationRing,Domain,Complete,Frobenius,Identities}.lean`; `Mathlib/RingTheory/DedekindDomain/AdicValuation.lean`; `Mathlib/RingTheory/Valuation/Discrete/IsDiscreteValuationRing.lean`; `Mathlib/Data/Int/WithZero.lean`; `Mathlib/Topology/MetricSpace/Cauchy.lean` |
| System wrappers & Dwork consumer | `sx_norm_le_one_iff`, `sx_norm_le_inv_iff`, `sx_norm_p`, `sx_ultra`, `sx_sigK_eq`, `sx_sig_frob`, `sx_integral_iff`, `sx_expS_eq`, `sx_div_p_iff`, `sx_dwork`, `positivity_condition_holds` | `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/PositivityConditionHolds.lean:21–116` |
| Other Chapter 8 consumers | `sx_unrOK`, `restBeta`; `frobenius_congruence_witt`; local `WModel.nf` instances | `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/BiadditiveSecondVariable.lean:11,134–153`; `.../FrobeniusCongruenceWitt.lean:80–82`; `.../BiadditiveFirstVariable.lean:11`; `.../IntegralExpParamOfEquivZero.lean:13` |
| Inherited / named unread | `dwork_multivariable`, `equivalence_rules` (§8.4.22); `StepII`–`StepIV` (§8.4.17); `sx_root`, `sx_conj` (§8.4.16); Named supplies in this proof: `StructurePolynomial.lean`, `MulCoeff.lean`, `Teichmuller.lean`, `WittVector.equiv`, `LawExists`, `GcIsBeta`, `GcUnique`, `BetaIsG_of`, `Top.logRescale`, `WittTraceDuality` | `FinalS.lean:33–34,43,50–62`; Mathlib `RingTheory/WittVector/{StructurePolynomial,MulCoeff,Teichmuller}.lean`, `NumberTheory/Padics/RingHoms.lean` |

### 8.4.24 Existence, uniqueness, and all-orders integrality of the formal-group logarithm law

**Motivation [Expository].** In [§8.4.16](#8416-the-biadditive-supply-restbeta-from-beprop-to-the-frobenius-fixed-class-of-gser) (`restBeta`), [§8.4.17](#8417-assembling-betaisg-partial-coboundary-remainders-the-two-variable-support-test-and-the-frobenius-fixed-scalar)–[§8.4.22](#8422-the-multivariable-dwork-criterion-and-exponential-equivalence) (`BetaIsG`), and [§8.4.23](#8423-the-witt-vector-norm-and-frobenius-model-supply) (`BetaNonVacuous_of`), every passage from multiplicative exponential relations in geometric coordinates to additive coboundaries in logarithmic coordinates begins by unpacking a single bivariate formal group law $F(X _ 0, X _ 1) \in K[[X _ 0, X _ 1]]$ from `Top.lawExists` (`src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FinalS.lean:43`), backed by `formal_law_exists` (`.../FrobeniusLiftNorms/CoeffSubstLgFOfDegreeOne.lean:306–310`). Relative to the height-two logarithm

$$
\ell _ p(T) := \mathrm{lgF}(K,p)(T) = \sum _ {j=0}^\infty p^{-j} T^{p^{2j}} = T + \frac{T^{p^2}}{p} + \frac{T^{p^4}}{p^2} + \cdots,
$$

this series must simultaneously satisfy $F(0,0) = 0$, the exact logarithm law $\ell _ p(F(X _ 0, X _ 1)) = \ell _ p(X _ 0) + \ell _ p(X _ 1)$ (`cob F (lgF K p) = 0`), and **all-orders integrality** $\lVert [X^n]F\rVert \le 1$ for every $n \in \mathbb N^2$ (`IsLawOfLog p F`, `IsLawOfLog.lean:40–41`).

Two distinct mechanisms meet inside `formal_law_exists`, and separating them explains both why the theorem requires no finite-truncation approximations and why its hypotheses on $K$ and $p$ are strictly weaker than those of `WModel` and `BetaIsG`:

1. *Why rational compositional inversion and $p$-adic integrality are completely different problems.* Over any characteristic-zero field $K$ (already over $\mathbb Q$), $\ell _ p(0) = 0$ and $[T^1]\ell _ p = 1 \in K^\times$. Compositional inversion $g = \ell _ p^{-1} \in K[[W]]$ (`PowerSeries.substInvOfIsUnit`, wrapped by `SolveExists_proof`) immediately constructs a bivariate series $F(X _ 0, X _ 1) = g(\ell _ p(X _ 0) + \ell _ p(X _ 1))$ with $F(0,0) = 0$ and $\ell _ p(F(X _ 0, X _ 1)) = \ell _ p(X _ 0) + \ell _ p(X _ 1)$, while universal divided-difference substitution injectivity (`hom_substInj` / `substInjective`) forces uniqueness, the unit laws $F(X,0) = X$ and $F(0,Y) = Y$, unit linear coefficients $[X _ 0]F = [X _ 1]F = 1$, commutativity, and associativity without a single norm estimate. Yet the univariate inverse $g(W)$ itself diverges $p$-adically: its coefficients acquire unbounded poles $v _ p(g _ {p^{2k}}) = -\frac{p^{2k}-1}{p^2-1} \to -\infty$ ($v _ 5(g _ {25}) = -1$, $v _ 5(g _ {625}) = -26$). All-orders integrality of $F(X _ 0, X _ 1)$ holds only because at every total degree $N \ge 1$, the $p$-adic poles coming from $g(W)$ cancel identically against the nonlinear $p$-adic poles inside $W = \ell _ p(X _ 0) + \ell _ p(X _ 1)$.
2. *How `formal_law_exists` achieves full generality without completeness, without a Frobenius lift on $K$, and including $p = 2$.* Unlike `WModel` ([§8.4.23](#8423-the-witt-vector-norm-and-frobenius-model-supply)) or `UnrOK`, `LawExists` (`IsLawOfLog.lean:43–48`) assumes on $(K, \lVert\cdot\rVert)$ only `[NormedField K] [IsUltrametricDist K] [CharZero K]`, `p.Prime` ($p \ge 2$), and $\lVert (p : K)\rVert = (p : \mathbb R)^{-1}$ — **no** `[CompleteSpace K]`, **no** Frobenius endomorphism $\sigma : K \xrightarrow{\mathrm{ring}}  K$, and **no** oddness restriction $2 < p$. The archive accomplishes this in two stages: first it builds Hazewinkel's general functional-equation integrality engine `funEqGroup` over an arbitrary ultrametric normed field $(L, \sigma)$ carrying a $q$-Frobenius lift $\lVert \sigma(a) - a^q\rVert \le \lVert (p : L)\rVert$ (`InvInt.lean`, `SigmaNormLeOne.lean`, `MemSpanOfNormLe.lean`, `NormSigmaLeOne.lean`, `MapSubtypeInjective.lean`), and specializes $(L, q, \sigma) = (\mathbb Q _ p, p^2, \mathrm{id} _ {\mathbb Q _ p})$, where Fermat's little theorem gives $a^{p^2} \equiv a \pmod{p\mathbb Z _ p}$ (`frobenius_lift_padic_square`, `FrobSqV.lean:22–33`) and $\ell _ p(T) - p^{-1}\ell _ p(T^{p^2}) = T$ (`lgF_funEq`). Second, uniqueness over $\mathbb Q _ p$ identifies that $\mathbb Z _ p$-integral series with the cast of the rational solution $F _ {\mathbb Q} \in \mathbb Q[[X _ 0, X _ 1]]$, proving $p \nmid ([X^n]F _ {\mathbb Q}).\mathrm{den}$ (`not_dvd_den`), after which Bézout's identity and ultrametricity (`norm_ratCast_le_one`) push $F _ {\mathbb Q}$ into $(K, \lVert\cdot\rVert)$ with norm $\le 1$ in every bidegree.

Because `formal_law_exists` (`CoeffSubstLgFOfDegreeOne.lean:306–310`) neither invokes `formal_law_symmetric : LawSymm` (`:312–373`) nor touches `DivDeriv` (`IsLawOfLog.lean:50–59`), these are separate sibling inputs to BetaIsG. [§8.4.25](#8425-symmetry-of-the-logarithm-law-and-the-multivariable-divided-derivative) gives their proofs and the actual consumer calls.

**Worked examples [Expository].** Before stating the formal lemmas, we carry out two complete $p = 5$ hand calculations (`HAND-CALCULATIONS.md`, verified without floating-point operations by 2,482 exact rational and integer assertions in `verify_examples.py` against `law-existence-certificate.json`):

1. *Example 1 (`lgF` at $p = 5$: $5$-adic poles of $\ell _ 5^{-1}$ versus bivariate integrality across degrees $25$, $49$, $73$, and $625$, associativity failure under truncation, and Teichmüller specialization in $W _ 5(\mathbb F _ {25})$).* At $p = 5$ ($q = p^2 = 25$), the height-two logarithm is

   $$
   \ell _ 5(T) = \sum _ {j=0}^\infty \frac{T^{25^j}}{5^j} = T + \frac{T^{25}}{5} + \frac{T^{625}}{25} + \frac{T^{15625}}{125} + \cdots \in \mathbb Q[[T]], \qquad \ell _ 5(T) - \frac{1}{5}\ell _ 5(T^{25}) = T.
   $$

   - *Univariate compositional inverse poles (`substInvFun`).* Solving $\ell _ 5(g(W)) = W$ via Mathlib's recursion $g _ 0 = 0$, $g _ 1 = 1$, $g _ {n+1} = -[W^{n+1}]\thinspace \ell _ 5\bigl(\sum _ {i=1}^n g _ i W^i\bigr)$ (`Substitution.lean:445–449`) restricts support to $1 + 24m$: writing $g(W) = W H(W^{24}) = \sum _ {m \ge 0} h _ m W^{1+24m}$ with $H(U) + \frac{U}{5}H(U)^{25} + \frac{U^{26}}{25}H(U)^{625} + \cdots = 1$ gives

     $$
     g _ 1 = 1,\quad g _ {25} = -\frac{1}{5}\ (v _ 5 = -1),\quad g _ {49} = -\frac{1}{5}\binom{25}{1}\left(-\frac{1}{5}\right) = +1\ (v _ 5 = 0),
     $$


     $$
     g _ {73} = -\frac{1}{5}\left(\binom{25}{1}\cdot 1 + \binom{25}{2}\frac{1}{25}\right) = -\frac{37}{5}\ (v _ 5 = -1),\quad g _ {97} = +\frac{1617}{25}\ (v _ 5 = -2),\quad g _ {121} = -\frac{77531}{125}\ (v _ 5 = -3).
     $$

     Already at its first nonlinear term $g _ {25} = -1/5$, the rational compositional inverse is non-integral; the accidental cancellation $g _ {49} = +1$ is strictly temporary; and at the second logarithm pole $1 + 24 \cdot 26 = 625 = 5^4$ the reduced denominator reaches $5^{26} = 1{,}490{,}116{,}119{,}384{,}765{,}625$ ($v _ 5(g _ {625}) = -26$, $\lvert g _ {625}\rvert _ 5 = 5^{26}$).
   - *Bivariate pole cancellation and why finite truncation breaks associativity.* Put $S = X + Y$ and $P _ m = X^m + Y^m$, so $W = \ell _ 5(X) + \ell _ 5(Y) = S + \frac{1}{5}P _ {25} + \frac{1}{25}P _ {625} + \cdots$ and $F(X,Y) = g(W)$ has nonzero homogeneous blocks only in degrees $N = 1 + 24m$:
     - *First nonlinear block ($N = 25$)*: Only $g _ 1 W$ and $g _ {25} W^{25} = -\frac{1}{5}W^{25}$ contribute in degree $\le 25$, giving

       $$
       F _ {25}(X,Y) = \frac{1}{5}P _ {25} - \frac{1}{5}S^{25} = -\frac{(X+Y)^{25} - X^{25} - Y^{25}}{5} = -\sum _ {k=1}^{24}\frac{1}{5}\binom{25}{k}X^{25-k}Y^k \in \mathbb Z[X,Y].
       $$

       The pure poles $\pm\frac{1}{5}X^{25}$ and $\pm\frac{1}{5}Y^{25}$ cancel identically, while $v _ 5\binom{25}{k} = 2 - v _ 5(k) \ge 1$ for $1 \le k \le 24$, yielding $[X^{24}Y]F = -5$ and the $5$-adic unit $[X^{20}Y^5]F = -\frac{1}{5}\binom{25}{5} = -10{,}626 \equiv 4 \pmod 5$ ($\lvert -10626\rvert _ 5 = 1$). In Hazewinkel's inductive engine (`invIntegralOfClass`), $D _ {25} := \ell _ 5(F) - \ell _ 5(X+Y)$ vanishes below degree $25$, so $\mathrm{expand} _ {25}(D _ {25})$ vanishes below degree $625$, reading off $\lVert F _ {25}\rVert _ {\sup} \le 1$ directly from $D _ {25} - \frac{1}{5}\mathrm{expand} _ {25}(D _ {25}) \in \mathbb Z _ 5[[X,Y]]$ without dividing binomials by $5$.
     - *Second nonlinear block ($N = 49$) and exact associativity repair*: From $-\frac{1}{5}\binom{25}{1}S^{24}\bigl(\frac{1}{5}P _ {25}\bigr) + 1 \cdot S^{49}$ we obtain

       $$
       F _ {49}(X,Y) = S^{24}(S^{25} - P _ {25}) = -5(X+Y)^{24}F _ {25}(X,Y) \in 5\mathbb Z[X,Y],
       $$

       giving $[X^{48}Y]F = +25$, $[X^{44}Y^5]F = 1{,}864{,}380$, and $[X^{24}Y^{25}]F = 63{,}205{,}303{,}218{,}875$. Truncating $F$ at $F _ {\le 25} = X + Y + F _ {25}$ cannot substitute for `formal_law_exists`: in $F _ {\le 25}(F _ {\le 25}(X,Y), Z) - F _ {\le 25}(X, F _ {\le 25}(Y,Z))$, the degree-$49$ Taylor contribution $-5\bigl((X+Y+Z)^{24} - (X+Y)^{24}\bigr)F _ {25}(X,Y) + 5\bigl((X+Y+Z)^{24} - (Y+Z)^{24}\bigr)F _ {25}(Y,Z)$ has $X^{47}YZ$-coefficient $(-5)(24)(-5) + 0 = +600 \ne 0$, which is cancelled to $0$ only when $F _ {49}$ enters with $[X^{47}YZ]\bigl(F _ {49}(X+Y,Z) + F _ {49}(X,Y) - F _ {49}(X,Y+Z) - F _ {49}(Y,Z)\bigr) = 25\binom{48}{1} + 0 - 600 - 1200 = -600$.
     - *Third nonlinear block ($N = 73$, where $g _ {73} = -37/5$ has a pole) and degree $625$*: Combining $-\frac{1}{5}\binom{25}{2}S^{23}\frac{P _ {25}^2}{25} + \binom{49}{1}S^{48}\frac{P _ {25}}{5} - \frac{37}{5}S^{73} = \frac{S^{23}}{5}\bigl(-12(P _ {25}-S^{25})^2 + 25S^{25}(P _ {25}-S^{25})\bigr)$ cancels all three $5^{-1}$-poles simultaneously into

       $$
       F _ {73}(X,Y) = -60(X+Y)^{23}F _ {25}(X,Y)^2 + 25(X+Y)^{48}F _ {25}(X,Y) \in 5\mathbb Z[X,Y],
       $$

       giving $[X^{72}Y]F = -125$ and $[X^{68}Y^5]F = -94{,}450{,}650$. Across the second logarithm pole $N = 625$, differentiating $\ell _ 5(F(X,Y)) = \ell _ 5(X) + \ell _ 5(Y)$ at $Y = 0$ gives $\frac{\partial F}{\partial Y}(X,0) = \ell _ 5'(X)^{-1} = (1 + 5X^{24} + 25X^{624} + \cdots)^{-1} \in \mathbb Z[[X^{24}]]$, so $[X^{624}Y]F = 5^{26} - 25 = 1{,}490{,}116{,}119{,}384{,}765{,}600 \in 25\mathbb Z$ despite $v _ 5(g _ {625}) = -26$.
     - *Consumer substitution `sx_log_law` over $W _ 5(\mathbb F _ {25}) \subset K _ 0(5)$*: For $\mathbb F _ {25} = \mathbb F _ 5(\beta)$ with $\beta^2 = 2$, $\beta^4 = -1$ has order $8 \mid 24 = 5^2 - 1$; its Teichmüller lift $s = [\beta] \in W _ 5(\mathbb F _ {25})^\times$ satisfies $s^4 + 1 = 0$, $\sigma _ W(s) = s^5 = -s$, and $s^{25} = s$, embedding $\mathbb Z[s]/(s^4+1) \hookrightarrow W _ 5(\mathbb F _ {25})$. Evaluating $A(T) := F(sT, T) \in \mathbb Z[s]/(s^4+1)[[T]]$ gives $[T^1]A = 1+s$, $[T^{25}]A = -713{,}780 - 713{,}780\thinspace s + 1{,}749{,}216\thinspace s^2 - 1{,}749{,}216\thinspace s^3$, and $[T^{25}]A + \frac{1}{5}(1+s)^{25} = \frac{1+s}{5}$, confirming $\ell _ 5(F(sT,T)) = \ell _ 5(sT) + \ell _ 5(T) = (1+s)\ell _ 5(T)$ (`BiadditiveFirstVariable.lean:59–74`, `lgF_subst_C_mul`).

2. *Example 2 (`FunEqGroup`, `not_dvd_den`, and Bézout cast `norm_ratCast_le_one` at $p = 5$ with genuine $\mathbb Z _ {(5)} \setminus \mathbb Z$ denominators, plus the $p = 2$ prime boundary).* Because $\ell _ p \in \mathbb Z[1/p][[T]]$ has $[T^1]\ell _ p = 1 \in \mathbb Z[1/p]^\times$, its rational formal group law $F _ {\mathbb Q}$ lies in $\mathbb Z[1/p][[X,Y]] \cap \mathbb Z _ {(p)}[[X,Y]] = \mathbb Z[[X,Y]]$. To watch `not_dvd_den` (`CoeffSubstLgFOfDegreeOne.lean:218–236`) and the Bézout norm lift `norm_ratCast_le_one` (`:238–263`) do non-vacuous denominator work inside `funEqGroup ℚ_[5] 5 25 id`, set

   $$
   f(T) = \sum _ {j=0}^\infty \frac{1}{5^j}\left(T^{25^j} + \frac{1}{2}T^{2\cdot 25^j}\right) = T + \frac{1}{2}T^2 + \frac{1}{5}T^{25} + \frac{1}{10}T^{50} + \cdots \in \mathbb Q[[T]].
   $$

   Since $f(0) = 0$, $[T^1]f = 1$, and $f(T) - \frac{1}{5}f(T^{25}) = T + \frac{1}{2}T^2 \in \mathbb Z _ {(5)}[T] \subset \mathbb Z _ 5[[T]]$ ($\lvert 1/2\rvert _ 5 = 1$), $f$ satisfies `IsFunEqType 5 25 id f` on $\mathbb Q _ 5$.
   - Its univariate compositional inverse $g _ f(W) = W - \frac{1}{2}W^2 + \frac{1}{2}W^3 - \frac{5}{8}W^4 + \frac{7}{8}W^5 - \frac{21}{16}W^6 + \cdots + \frac{1{,}612{,}375{,}989{,}851}{20{,}971{,}520}W^{25} + \cdots$ acquires a $5$-adic pole at degree $25$ because $20{,}971{,}520 = 5 \cdot 2^{22}$ ($v _ 5 = -1$).
   - Yet in $F _ f(X,Y) = g _ f(f(X) + f(Y))$, the first nonlinear block is $F _ {f,2}(X,Y) = \frac{1}{2}(X^2+Y^2) - \frac{1}{2}(X+Y)^2 = -XY$; homogeneous degree $3$ gives $XY(X+Y)$; homogeneous degree $4$ produces the genuine $\mathbb Z _ {(5)} \setminus \mathbb Z$ coefficient

     $$
     F _ {f,4}(X,Y) = -X^3Y - \frac{5}{2}X^2Y^2 - XY^3, \qquad [X^2Y^2]F _ f = -\frac{5}{2} \in \mathbb Z _ {(5)} \setminus \mathbb Z\ \ (\mathrm{den} = 2,\ 5 \nmid 2);
     $$

     and at homogeneous degree $25$ the factor $5$ in $5 \cdot 2^{22}$ cancels against $+\frac{1}{5}(X^{25}+Y^{25})$ across all $24$ mixed monomials, yielding $[X^{24}Y]F _ f = -4$, $[X^{23}Y^2]F _ f = \frac{179}{2}$, and $[X^{20}Y^5]F _ f = \frac{19{,}401{,}305}{8} \in \mathbb Z _ {(5)} \setminus \mathbb Z$ ($\mathrm{den} = 8$, $5 \nmid 8$).
   - In any characteristic-zero ultrametric normed field $(K, \lVert\cdot\rVert)$ with $\lVert (5 : K)\rVert < 1$, Bézout's identities $2(-2) + 5(1) = 1$ and $8(2) + 5(-3) = 1$ force $1 = \lVert 1 _ K\rVert \le \max(\lVert (-2)\cdot 2\rVert, \lVert 5\rVert) = \lVert (2:K)\rVert \le 1$ and likewise $\lVert (8:K)\rVert = 1$, whence $\lVert (-5/2 : K)\rVert \le 1$ and $\lVert (19401305/8 : K)\rVert \le 1$ (`norm_ratCast_le_one`), whereas on $(\mathbb Q, \lvert\cdot\rvert _ 2)$ ($\lvert 5\rvert _ 2 = 1 \not< 1$) we get $\lvert -5/2\rvert _ 2 = 2 > 1$ and $\lvert 19401305/8\rvert _ 2 = 8 > 1$.
   - Finally, `LawExists` includes $p = 2$: $\ell _ 2(T) = T + \frac{1}{2}T^4 + \frac{1}{4}T^{16} + \cdots$ has $\ell _ 2^{-1}(W) = W - \frac{1}{2}W^4 + W^7 - \frac{13}{4}W^{10} + 13W^{13} - \frac{465}{8}W^{16} + \cdots$, while $F^{(2)}(X,Y) \in \mathbb Z[[X,Y]]$ has $F^{(2)} _ 4(X,Y) = -2X^3Y - 3X^2Y^2 - 2XY^3$. Because $(-1)^{2^2-1} = (-1)^3 = -1 \ne 1$, $-1$ is not a $(p^2-1)$-th root of unity at $p = 2$: $F^{(2)}(X,-X) = X^4 + O(X^7) \ne 0$, though its formal inverse $i(X) = -X - X^4 - 2X^7 + \cdots \in \mathbb Z[[X]]$ remains integral (`FormalGroup/Basic.lean:18–20`).

**Definitions [Lean, read].** Let $K$ be a normed field (`[NormedField K]`), let $p, q \in \mathbb N$, and let $\sigma : K \xrightarrow{\mathrm{ring}}  K$ be a ring endomorphism.

1. *Closed unit ball, formal integrality, height-two logarithm, and `LawExists`* (`FirstLemmaM.lean:5–15`, `OddLogRelation.lean:13–36`, `IsLawOfLog.lean:21–49`):
   - With `[IsUltrametricDist K]`, the closed unit ball subring is $\mathcal O _ K := \mathrm{unitBall}\thinspace K = \lbrace x \in K : \lVert x\rVert \le 1\rbrace $ (`FormalGroupLog/Statement.lean:45`, `FirstLemmaM.lean:9`). A series $\Phi \in K[[X _ i : i \in \iota]]$ satisfies `Integral Φ` (`IsLawOfLog.lean:11`, `IntegralMv` in `FormalGroupLog/Statement.lean:39`) if $\forall n : \iota \to _ 0 \mathbb N,\ \lVert \mathrm{coeff}\thinspace n\thinspace \Phi\rVert \le 1$.
   - Writing `at1 x f := f.subst (X x)` (`OddLogRelation.lean:18`), the height-two logarithm `lgF K p : PowerSeries K` (`OddLogRelation.lean:13–14`) is defined coefficientwise by $\lbrack T^n\rbrack (\mathrm{lgF}\thinspace K\thinspace p) = \sum _ {j \in \mathrm{range}(n+1)} (\text{if } n = (p^2)^j \text{ then } ((p : K)^j)^{-1} \text{ else } 0)$. For $p \ge 2$ and $(p : K) \ne 0$, this equals $\ell _ p(T) = \sum _ {j \ge 0} p^{-j} T^{p^{2j}}$ (`coeff_lgF_pow_sq_pow_eq_inv_pow`, `CoeffSubstLgFOfDegreeOne.lean:85–104`).
   - For $F \in K[[X _ 0, X _ 1]]$ and $f \in K[[T]]$, the $1$-coboundary is $\mathrm{cob}\thinspace F\thinspace f := f(F(X _ 0, X _ 1)) - f(X _ 0) - f(X _ 1)$ (`IsLawOfLog.lean:21–22`). The predicate `IsLawOfLog p F` (`:40–41`) asserts

     $$
     F(0,0) = 0 \thickspace \land\thickspace  \mathrm{Integral}\thinspace F \thickspace \land\thickspace  \mathrm{cob}\thinspace F\thinspace (\mathrm{lgF}\thinspace K\thinspace p) = 0,
     $$

     and `LawExists : Prop` (`:43–48`, exported as `Top.lawExists` at `FinalS.lean:43`) is the universally quantified conjunction

     $$
     \forall (K : \mathrm{Type})\thickspace [\mathrm{NormedField}\thinspace K]\thickspace [\mathrm{IsUltrametricDist}\thinspace K]\thickspace [\mathrm{CharZero}\thinspace K]\thickspace (p : \mathbb N),\thickspace p.\mathrm{Prime} \to \lVert (p : K)\rVert = (p : \mathbb R)^{-1} \to
     $$


     $$
     \bigl(\exists F : K[[X _ 0, X _ 1]],\ \mathrm{IsLawOfLog}\thinspace p\thinspace F\bigr) \thickspace \land\thickspace  \bigl(\forall F\thinspace F',\ F(0,0) = 0 \to F'(0,0) = 0 \to \mathrm{cob}\thinspace F\thinspace \ell _ p = 0 \to \mathrm{cob}\thinspace F'\thinspace \ell _ p = 0 \to F = F'\bigr).
     $$

     Notice that uniqueness in `LawExists` holds among **all** zero-constant formal solutions of $\mathrm{cob}\thinspace F\thinspace \ell _ p = 0$, without assuming `Integral F` or `Integral F'`. Its sibling interfaces `LawSymm` (`FirstDeriv.lean:39–49`, packaging $\sigma$-invariance $F^\sigma = F$, $\mu _ {p^2-1}$-homogeneity $F(\zeta X _ 0, \zeta X _ 1) = \zeta F$, linear coefficients $[X _ 0]F = [X _ 1]F = 1$, and $F(X _ 0, 0) = X _ 0$) and `DivDeriv` (`IsLawOfLog.lean:50–59`, multivariable divided-Taylor congruence modulo $p^{-1}$) serve downstream steps of `BetaIsG`.
2. *Hazewinkel functional-equation setting and classes* (`FormalGroupLog/Statement.lean:25–68`, `InvIntegralOfClass.lean:13–63`):
   - `IsFrobLift p q σ` holds when $\forall a \in K,\ \lVert a\rVert \le 1 \implies \lVert \sigma(a) - a^q\rVert \le \lVert (p : K)\rVert$ (directly comparing $\sigma(a)$ with the $q$-th power modulo $p$).
   - `FunctionalEquationSetting K p q σ` packages `Nat.Prime p`, `∃ e > 0, q = p ^ e`, `‖(p : K)‖ < 1`, and `IsFrobLift p q σ`.
   - Writing $f^\sigma := f.\mathrm{map}\thinspace \sigma$ and $(\mathrm{expand} _ q\thinspace g)(X) := g(X^q)$, `IsFunEqType p q σ f` asserts that $f(T) - (p : K)^{-1} f^\sigma(T^q)$ is integral in $K[[T]]$, and `IsFunEqTypeMv p q hq σ D` asserts that $D(X) - (p : K)^{-1}\mathrm{expand} _ q(D^\sigma)(X)$ is integral in $K[[X _ i : i \in \iota]]$.
3. *Formal group over the unit ball* (`Mathlib/RingTheory/FormalGroup/Basic.lean:56–75`; `MapSubtypeInjective.lean:174–257`): A `FormalGroup R` over a commutative ring $R$ consists of `toPowerSeries : MvPowerSeries (Fin 2) R` satisfying `zero_constantCoeff`, `lin_coeff_X`, `lin_coeff_Y`, and `assoc` (from which Mathlib derives $F(X,0) = X$ and $F(0,Y) = Y$ as `Xzero_eq_X` and `zeroX_eq_X`, `:245–306`); `FormalGroup.IsComm` adds `comm : F(X,Y) = F(Y,X)`. For `hF : IntegralMv F`, `lift F hF` (`MapSubtypeInjective.lean:174–186`) views $F$ as a series over `unitBall K` with `(lift F hF).map (unitBall K).subtype = F`.

**Lemma 8.24a (compositional inversion, divided-difference substitution injectivity, algebraic formal-group laws, and covariance: `SolveExists_proof`, `substInjective`, `law_exists`, `law_unique`, `map_law`, `lgF_subst_C_mul`) [Lean, read].** *Let $R$ be a commutative ring and $f \in R[[T]]$ satisfy $f(0) = 0$ and $[T^1]f \in R^\times$.*

1. *(`substInvOfIsUnit` and `SolveExists_proof`, Mathlib `Substitution.lean:445–596`; `SolveExistsProof.lean:11–23`) Defining $g = \mathrm{substInvOfIsUnit}\thinspace f\thinspace h _ 0\thinspace h _ 1 \in R[[W]]$ recursively by $g _ 0 = 0$, $g _ 1 = ([T^1]f)^{-1}$, and $g _ {n+1} = -([T^1]f)^{-1}[W^{n+1}]\thinspace f\bigl(\sum _ {i=1}^n g _ i W^i\bigr)$ ($n \ge 1$) yields $g(0) = 0$, $f(g(W)) = W$ (`subst_substInv_right`), and $g(f(T)) = T$ (`subst_substInv_left`). Consequently, when $[T^1]f = 1$, for every $G \in R[[X _ i : i \in \iota]]$ with $G(0) = 0$, $H := g(G)$ satisfies $H(0) = 0$ and $f(H) = G$.*
2. *(`hom_substInj` and `substInjective`, `HomPsSubstMvSubst.lean:28–104,165–176`; `lgF_subst_inj`, `CoeffSubstLgFOfDegreeOne.lean:47–50`) For any $a, b \in R[[X _ i : i \in \iota]]$ with $a(0) = b(0) = 0$, $f(a) = f(b) \implies a = b$.*
3. *(`law_exists`, `law_unique`, unit/linear/associative/commutative laws, `CoeffSubstLgFOfDegreeOne.lean:52–65,185–215`; `ConstantCoeffSubstOfZero.lean:338–358`; `MapSubtypeInjective.lean:123–175,201–235`) Taking $G(X _ 0, X _ 1) = f(X _ 0) + f(X _ 1)$ when $[T^1]f = 1$ produces a unique $F \in R[[X _ 0, X _ 1]]$ with $F(0,0) = 0$ and $f(F(X _ 0, X _ 1)) = f(X _ 0) + f(X _ 1)$, and $F$ automatically satisfies $F(X _ 0, 0) = X _ 0$, $F(0, X _ 1) = X _ 1$, $[X _ 0]F = [X _ 1]F = 1$, $F(X _ 0, X _ 1) = F(X _ 1, X _ 0)$, and $F(F(X _ 0, X _ 1), X _ 2) = F(X _ 0, F(X _ 1, X _ 2))$.*
4. *(Field-homomorphism and $\mu _ {p^2-1}$-rescaling covariance, `CoeffSubstLgFOfDegreeOne.lean:32–37,67–84,153–183`) For any field homomorphism $\varphi : K \xrightarrow{\mathrm{ring}}  L$ and $p \ge 2$, $(\mathrm{lgF}\thinspace K\thinspace p).\mathrm{map}\thinspace \varphi = \mathrm{lgF}\thinspace L\thinspace p$ (`map_lgF`), and if $F(0,0) = 0$ and $\mathrm{cob}\thinspace F\thinspace (\mathrm{lgF}\thinspace K\thinspace p) = 0$ then $(F.\mathrm{map}\thinspace \varphi)(0,0) = 0$ and $\mathrm{cob}\thinspace (F.\mathrm{map}\thinspace \varphi)\thinspace (\mathrm{lgF}\thinspace L\thinspace p) = 0$ (`map_law`). Moreover, if $\zeta \in K$ satisfies $\zeta^{p^2 - 1} = 1$ and $G(0) = 0$, then $\ell _ p(\zeta G) = \zeta\thinspace \ell _ p(G)$ (`lgF_subst_C_mul`).*

*Proof.* (1) Write $P _ n(W) = \sum _ {i=1}^n g _ i W^i$. Because $g _ 0 = 0$ and $f(0) = 0$, in $f(g(W)) - f(P _ n(W))$ every nonlinear power $g(W)^d - P _ n(W)^d$ ($d \ge 2$) is divisible by $(g - P _ n) W \in (W^{n+2})$, while the $d = 1$ term contributes $([T^1]f) g _ {n+1} W^{n+1}$ (`coeff_subst_sum_C_substInvFun_mul_X_pow_sub_X`, `Substitution.lean:459–507`). Thus $[W^{n+1}]\thinspace f(g(W)) = ([T^1]f)g _ {n+1} + [W^{n+1}]\thinspace f(P _ n(W)) = 0$ for all $n \ge 1$, while $[W^0]f(g) = 0$ and $[W^1]f(g) = 1$, proving $f(g(W)) = W$ (`:510–527`). Applying right inversion to $g$ produces $h$ with $g(h(T)) = T$, and substitution associativity (`subst_comp_subst_apply`) gives $h = (f \circ g) \circ h = f \circ (g \circ h) = f$, whence $g(f(T)) = T$ (`:542–596`). Setting $H := g(G)$ (`SolveExistsProof.lean:14`) then gives $H(0) = g(G(0)) = 0$ and $f(H) = (f \circ g)(G) = G$.

(2) Following `HomPsSubstMvSubst.lean:28–104`, define the universal divided difference $D(U _ 0, U _ 1) \in R[[U _ 0, U _ 1]]$ by $[U _ 0^i U _ 1^j]D := [T^{i+j+1}]f$. Since $(U _ 0 - U _ 1)\sum _ {i+j=d-1} U _ 0^i U _ 1^j = U _ 0^d - U _ 1^d$ for every $d \ge 1$ and $f(0) = 0$, comparing homogeneous components yields $(U _ 0 - U _ 1)D(U _ 0, U _ 1) = f(U _ 0) - f(U _ 1)$ in $R[[U _ 0, U _ 1]]$. Substituting $(U _ 0, U _ 1) \mapsto (a, b)$ (legal since $a(0) = b(0) = 0$) gives $(a - b)D(a,b) = f(a) - f(b) = 0$ in $R[[X]]$. Because $D(a,b)(0) = D(0,0) = [T^1]f \in R^\times$, $D(a,b)$ is a unit in $R[[X]]$ (`MvPowerSeries.isUnit_iff_constantCoeff`), so multiplying by $D(a,b)^{-1}$ gives $a = b$.

(3) Existence and uniqueness of $F$ follow from (1) and (2) (`law_exists`, `law_unique`, `CoeffSubstLgFOfDegreeOne.lean:52–65`). By `log_subst2` and `psubst_zero` (`MapSubtypeInjective.lean:123–140`), $f(F(X _ 0, 0)) = f(X _ 0) + f(0) = f(X _ 0)$, so (2) gives $F(X _ 0, 0) = X _ 0$ and symmetrically $F(0, X _ 1) = X _ 1$, whose degree-$1$ coefficients read $[X _ 0]F = [X _ 1]F = 1$ (`:201–216`; also proved directly via $f(T) = T + T^2 r(T)$ in `coeff_subst_lgF_of_degree_one`, `CoeffSubstLgFOfDegreeOne.lean:185–215`). Likewise $f(F(X _ 1, X _ 0)) = f(X _ 1) + f(X _ 0) = f(X _ 0) + f(X _ 1) = f(F(X _ 0, X _ 1))$ forces $F(X _ 1, X _ 0) = F(X _ 0, X _ 1)$ (`ConstantCoeffSubstOfZero.lean:338–358`), and in $R[[X _ 0, X _ 1, X _ 2]]$,

$$
f\bigl(F(F(X _ 0, X _ 1), X _ 2)\bigr) = f(F(X _ 0, X _ 1)) + f(X _ 2) = f(X _ 0) + f(X _ 1) + f(X _ 2) = f\bigl(F(X _ 0, F(X _ 1, X _ 2))\bigr),
$$

so (2) yields $F(F(X _ 0, X _ 1), X _ 2) = F(X _ 0, F(X _ 1, X _ 2))$ (`:223–235`).

(4) Since $\varphi : K \xrightarrow{\mathrm{ring}}  L$ preserves $0, 1, p$, powers, and inverses, $(\mathrm{lgF}\thinspace K\thinspace p).\mathrm{map}\thinspace \varphi = \mathrm{lgF}\thinspace L\thinspace p$ termwise (`map_lgF`, `:32–37`), and `PowerSeries.map_subst` commutes $\varphi$ with `cob` (`map_cob`, `map_law`, `:72–84`). Finally, if $\zeta^{p^2-1} = 1$, induction on $j$ using $p^2 = (p^2 - 1) + 1$ gives $\zeta^{(p^2)^{j+1}} = (\zeta^{(p^2)^j})^{p^2} = \zeta^{p^2-1}\zeta = \zeta$ (`zeta_pow`, `:153–159`), whence $\ell _ p(\zeta T) = \zeta\thinspace \ell _ p(T)$ (`rescale_lgF`, `:161–170`) and $\ell _ p(\zeta G) = \zeta\thinspace \ell _ p(G)$ by substitution associativity (`:172–183`). $\square$

**Lemma 8.24b (logarithm pole-order recursion, higher $p$-power binomial congruences, and mod-$p\mathcal O _ K$ Frobenius congruences: `CoeffBound_valid`, `PowCongr_valid`, `FrobCongr_valid`) [Lean, read].** *Assume `[NormedField K] [IsUltrametricDist K] [CharZero K]` and `FunctionalEquationSetting K p q σ` with $q = p^e$ ($e \ge 1$).*

1. *(`sigma_norm_le_one` and `CoeffBound_valid`, `SigmaNormLeOne.lean:17–96,236`) The map $\sigma$ preserves the unit ball ($\lVert a\rVert \le 1 \implies \lVert \sigma(a)\rVert \le 1$). If $f \in K[[T]]$ satisfies $f(0) = 0$ and `IsFunEqType p q σ f`, then for every $n \in \mathbb N$ there exists $k \in \mathbb N$ such that*

   $$
   q^k \mid n \quad\text{and}\quad \lVert [T^n]f\rVert \cdot \lVert (p : K)\rVert^k \le 1.
   $$

2. *(`PowCongr_valid`, `SigmaNormLeOne.lean:147–238`) If $A, B \in K[[X _ i : i \in \iota]]$ are integral and satisfy $\lVert \lbrack X^d\rbrack (A - B)\rVert \le \lVert (p : K)\rVert^r$ for all $d$ ($r \ge 1$), then for all $j, m \in \mathbb N$ and every $d$,*

   $$
   \lVert \lbrack X^d\rbrack (A^{p^j m} - B^{p^j m})\rVert \le \lVert (p : K)\rVert^{r + j}.
   $$

3. *(`FrobCongr_valid`, `MemSpanOfNormLe.lean:13–150`) For every integral $A \in K[[X _ i : i \in \iota]]$, $\lVert [X^d]\bigl(A^q - \mathrm{expand} _ q(A^\sigma)\bigr)\rVert \le \lVert (p : K)\rVert$ for all $d$.*

*Proof.* (1) If $\lVert a\rVert \le 1$, then $\lVert \sigma(a)\rVert = \lVert (\sigma(a) - a^q) + a^q\rVert \le \max(\lVert (p:K)\rVert, \lVert a\rVert^q) \le 1$ (`sigma_norm_le_one`, `:17–25`). Consequently, whenever $\lVert x\rVert \cdot \lVert (p:K)\rVert^k \le 1$, we have $\lVert x p^k\rVert \le 1$, so $1 \ge \lVert \sigma(x p^k)\rVert = \lVert \sigma(x)\rVert \cdot \lVert (p:K)\rVert^k$ (`hσb`, `:67–72`, avoiding any discreteness or surjectivity assumption on $\sigma$). Now induct strongly on $n$ (`:73–96`):
- For $n = 0$, $[T^0]f = f(0) = 0$, so $k = 0$ satisfies $q^0 \mid 0$ and $0 \cdot 1 \le 1$.
- For $n \ge 1$, set $g _ n := [T^n]\bigl(f - p^{-1} f^\sigma(T^q)\bigr)$, which satisfies $\lVert g _ n\rVert \le 1$. By `coeff_split` (`:27–33`), $[T^n]f = g _ n$ if $q \nmid n$ (where $k = 0$ works), whereas if $q \mid n$ then $n / q < n$ ($q \ge p \ge 2$) and $[T^n]f = g _ n + p^{-1}\sigma([T^{n/q}]f)$. Picking $k$ from the induction hypothesis at $n / q$ gives $q^{k+1} \mid q(n/q) = n$ and $\lVert \sigma([T^{n/q}]f)\rVert \cdot \lVert p\rVert^k \le 1$, whence ultrametricity gives $\lVert g _ n + p^{-1}\sigma([T^{n/q}]f)\rVert \cdot \lVert p\rVert^{k+1} \le \max\bigl(\lVert g _ n\rVert \lVert p\rVert^{k+1},\thinspace  \lVert \sigma([T^{n/q}]f)\rVert \lVert p\rVert^k\bigr) \le 1$ (`:36–52,85–92`).

(2) First let $j = 1$, $m = 1$ (`powp_step`, `:147–191`): expand $A^p - B^p = \sum _ {\ell=1}^p \binom{p}{\ell}(A - B)^\ell B^{p-\ell}$. By ultrametricity of Cauchy convolutions (`Bd.mul`, `Bd.pow`, `:107–128`), $(A - B)^\ell B^{p-\ell}$ has coefficients bounded by $\lVert p\rVert^{r\ell}$. For $1 \le \ell < p$, $p \mid \binom{p}{\ell}$ (`Nat.Prime.dvd_choose_self`), so $\lVert (\binom{p}{\ell} : K)\rVert \le \lVert p\rVert$ and $\lVert (\binom{p}{\ell} : K)\rVert \lVert p\rVert^{r\ell} \le \lVert p\rVert \cdot \lVert p\rVert^r = \lVert p\rVert^{r+1}$; for $\ell = p$, $r p \ge 2r \ge r + 1$ (since $p \ge 2$ and $r \ge 1$), so $\lVert p\rVert^{rp} \le \lVert p\rVert^{r+1}$. Iterating $j$ times gives `Bd (‖p‖^(r+j)) (A^(p^j) - B^(p^j))` (`powpj`, `:192–200`), and inducting on $m$ via $U^{m+1} - V^{m+1} = U^m(U - V) + (U^m - V^m)V$ preserves the bound for $(A^{p^j})^m - (B^{p^j})^m$ (`pow_sub_pow_bd`, `:201–233`).

(3) Following `MemSpanOfNormLe.lean:25–137`, $\sigma$ restricts to $\sigma _ {\mathcal O} : \mathcal O _ K \xrightarrow{\mathrm{ring}}  \mathcal O _ K$ (`sigmaO`), and $(p : \mathcal O _ K)$ is a nonunit because $\lVert (p : K)\rVert < 1$ (`natCast_nonunit`, `:58–74`), giving `CharP R p` on the quotient ring $R := \mathcal O _ K / (p)$ (`CharP.quotient`, `:92–93`). Moreover, $x \in (p) \iff \lVert (x : K)\rVert \le \lVert (p : K)\rVert$ (`norm_le_of_mem_span`, `mem_span_of_norm_le`, `:35–57`, using $(p : K) \ne 0$). Consequently `IsFrobLift p (p^e) σ` translates on $R$ to $\overline{\sigma _ {\mathcal O}(c)} = \bar c^{p^e} = \mathrm{iterateFrobenius} _ {R,p,e}(\bar c)$ for all $c \in \mathcal O _ K$ (`hkey`, `:96–107`). Lifting $A$ to $A _ 0 := \mathrm{liftO}\thinspace A\thinspace hA \in \mathcal O _ K[[X]]$ and projecting modulo $(p)$ (`:115–120`), Mathlib's `MvPowerSeries.map_iterateFrobenius_expand` (`Expand.lean:248–257`) yields

$$
\overline{A _ 0^{p^e} - \mathrm{expand} _ {p^e}(A _ 0^{\sigma _ {\mathcal O}})} = \bar A _ 0^{p^e} - \mathrm{expand} _ {p^e}\bigl(\mathrm{iterateFrobenius} _ {R,p,e}(\bar A _ 0)\bigr) = 0 \quad\text{in } R[[X]].
$$

Hence every coefficient of $A _ 0^{p^e} - \mathrm{expand} _ {p^e}(A _ 0^{\sigma _ {\mathcal O}})$ lies in $(p) \subset \mathcal O _ K$, and `norm_le_of_mem_span` gives $\lVert \lbrack X^d\rbrack (A^q - \mathrm{expand} _ q(A^\sigma))\rVert \le \lVert (p : K)\rVert$ (`:120–137`). $\square$

**Proposition 8.24c (Hazewinkel substitution stability, lowest-degree extraction, and all-orders inductive inversion: `FunEqSubst_of`, `funEqLowCoeff`, `invIntegralOfClass`, `funEqGroup`, `funEqFormalGroup`) [Lean, read].** *Assume `[NormedField K] [IsUltrametricDist K] [CharZero K]` and `FunctionalEquationSetting K p q σ` ($q = p^e$, $e \ge 1$).*

1. *(`FunEqSubst_of`, `NormSigmaLeOne.lean:43–138`; `funEqSubst`, `LubinTateExample.lean:17–18`) If $f \in K[[T]]$ satisfies $f(0) = 0$ and `IsFunEqType p q σ f`, then for every integral $\alpha \in K[[X _ i : i \in \iota]]$ with $\alpha(0) = 0$, the composite $f(\alpha)$ satisfies `IsFunEqTypeMv p q hq σ (f.subst α)`.*
2. *(`coeff_expand_low` and `funEqLowCoeff`, `InvInt.lean:102–130`) If $D \in K[[X _ i : i \in \iota]]$ satisfies `IsFunEqTypeMv p q hq σ D` and vanishes strictly below total degree $N \ge 1$ ($\forall d,\ \lvert d\rvert < N \implies [X^d]D = 0$), then $\lVert [X^d]D\rVert \le 1$ for every multi-index $d$ of total degree $\lvert d\rvert = N$.*
3. *(`invIntegralOfClass`, `funEqGroup`, and `funEqFormalGroup`, `InvInt.lean:135–255`; `MapSubtypeInjective.lean:66–93,198–268`; `LubinTateExample.lean:20–23`) If $f \in K[[T]]$ satisfies $f(0) = 0$, $[T^1]f = 1$, and `IsFunEqType p q σ f`, and if $h \in K[[X _ i : i \in \iota]]$ ($\iota$ finite) satisfies $h(0) = 0$ and `IsFunEqTypeMv p q hq σ (f.subst h)`, then `Integral h` holds to all orders. In particular, there exists a unique $F \in K[[X _ 0, X _ 1]]$ with $F(0,0) = 0$, `Integral F`, and $f(F(X _ 0, X _ 1)) = f(X _ 0) + f(X _ 1)$, and `lift F hFI` defines a commutative `FormalGroup (unitBall K)`.*

*Proof.* (1) Following `NormSigmaLeOne.lean:51–138`, set $g := f - p^{-1} f^\sigma(T^q) \in \mathcal O _ K[[T]]$ and $\beta := \mathrm{expand} _ q(\alpha^\sigma)$. Because $(f(\alpha))^\sigma = f^\sigma(\alpha^\sigma)$ and $\mathrm{expand} _ q(f^\sigma(\alpha^\sigma)) = f^\sigma(\beta)$, substituting $f = g + p^{-1} f^\sigma(T^q)$ into $\alpha$ gives the exact decomposition (`:67–80`)

$$
f(\alpha) - p^{-1}\mathrm{expand} _ q\bigl((f(\alpha))^\sigma\bigr) = g(\alpha) + p^{-1}\bigl(f^\sigma(\alpha^q) - f^\sigma(\beta)\bigr).
$$

Since $g$ and $\alpha$ are integral with $\alpha(0) = 0$, $g(\alpha)$ is integral by ultrametricity (`integralSubst`, `InvInt.lean:87–99`). By Lemma 8.24b(3), $\alpha^q - \beta$ has coefficients bounded by $\lVert p\rVert \le 1$, so $\beta$ is also integral (`:88–95`). For any multi-index $d$, the finite substitution sum (`PowerSeries.coeff_subst_finite`) gives

$$
[X^d]\bigl(f^\sigma(\alpha^q) - f^\sigma(\beta)\bigr) = \sum _ {n \ge 0}^{\mathrm{fin}} \sigma([T^n]f)\thinspace [X^d]\bigl((\alpha^q)^n - \beta^n\bigr).
$$

For each $n$, Lemma 8.24b(1) supplies $k \in \mathbb N$ with $n = q^k m = p^{ek} m$ and $\lVert [T^n]f\rVert \lVert p\rVert^k \le 1$, hence $\lVert \sigma([T^n]f)\rVert \lVert p\rVert^k \le 1$ (`:112–115`). Applying Lemma 8.24b(2) to $A = \alpha^q$, $B = \beta$ at $r = 1$ and $j = ek \ge k$ (since $e \ge 1$) gives $\lVert \lbrack X^d\rbrack ((\alpha^q)^n - \beta^n)\rVert \le \lVert p\rVert^{1 + ek} \le \lVert p\rVert^k \lVert p\rVert$ (`:108–121`). Multiplying the two bounds yields $\lVert \sigma([T^n]f)\rVert \cdot \lVert \lbrack X^d\rbrack ((\alpha^q)^n - \beta^n)\rVert \le \lVert p\rVert$ for every $n$ (`:122–127`), and multiplying the ultrametric sum bound by $\lVert p^{-1}\rVert = \lVert p\rVert^{-1}$ gives $\le 1$ (`:129–138`).

(2) Let $\lvert d\rvert = N \ge 1$ (`InvInt.lean:102–130`). If $q \nmid d _ i$ for some $i \in \iota$, $[X^d]\mathrm{expand} _ q(D^\sigma) = 0$ by `coeff_expand_of_not_dvd`. If $q \mid d _ i$ for all $i$, write $d = q \cdot m$; since $q \ge 2$ and $\lvert d\rvert = q \lvert m\rvert = N \ge 1$, we have $\lvert m\rvert < N$, so $[X^d]\mathrm{expand} _ q(D^\sigma) = \sigma([X^m]D) = \sigma(0) = 0$ by hypothesis (`coeff_expand_low`, `:109–120`). Hence $[X^d]D = [X^d]\bigl(D - p^{-1}\mathrm{expand} _ q(D^\sigma)\bigr)$ has norm $\le 1$.

(3) Write $f(T) = T + T^2 r(T)$ where $r = \mathrm{tail2}\thinspace f$ (`decomp`, `InvInt.lean:135–149`). Whenever $a, b \in K[[X]]$ satisfy $a(0) = b(0) = 0$ and agree strictly below total degree $N \ge 1$, the algebraic identity (`key`, `:160–178`)

$$
f(a) - f(b) - (a - b) = (a - b)(a + b)\thinspace r(a) + b^2\bigl(r(a) - r(b)\bigr)
$$

vanishes in all total degrees $< N + 1$, because $\mathrm{ord}(a - b) \ge N$, $\mathrm{ord}(a + b) \ge 1$, $\mathrm{ord}(b^2) \ge 2$, and $\mathrm{ord}(r(a) - r(b)) \ge N$ (`agree_psubst`). Now prove by induction on $M \ge 0$ that $\forall d,\ \lvert d\rvert < M \implies \lVert [X^d]h\rVert \le 1$ (`invIntegralOfClass`, `:192–235`): $M = 0$ is vacuous and $\lvert d\rvert = 0$ holds by $h(0) = 0$. For $M = N + 1$ with $N \ge 1$ and $\lvert d\rvert = N$, define the strict truncation $T(X) := \sum _ {\lvert e\rvert < N} ([X^e]h) X^e$ (`:208`). By the induction hypothesis, $T(0) = 0$ and `Integral T`, so (1) gives `IsFunEqTypeMv` for $f(T)$, and closure under subtraction (`funEqMv_sub`, `MapSubtypeInjective.lean:46–52`) gives `IsFunEqTypeMv` for $D := f(h) - f(T)$. Since $h$ and $T$ agree below degree $N$, $D$ vanishes below degree $N$, so (2) gives $\lVert [X^d]D\rVert \le 1$; meanwhile `key` at $\lvert d\rvert = N$ gives $[X^d]\bigl(D - (h - T)\bigr) = 0$ and $[X^d]T = 0$, so $[X^d]h = [X^d]D$ has norm $\le 1$ (`:225–232`).

Applying (1) to $X _ 0$ and $X _ 1$ shows `IsFunEqTypeMv` for $f(X _ 0) + f(X _ 1)$ (`funEqMv_add`, `MapSubtypeInjective.lean:86–88`), so combining Lemma 8.24a(1) with `invIntegralOfClass` gives `funEqGroup` (`:79–93`, `LubinTateExample.lean:20–21`). Lifting $F _ 0 := \mathrm{lift}\thinspace F\thinspace hFI \in (\mathrm{unitBall}\thinspace K)[[X _ 0, X _ 1]]$ and transferring $[X _ 0]F = [X _ 1]F = 1$, associativity, and commutativity from $K$ to `unitBall K` via `map_subtype_injective` (`MapSubtypeInjective.lean:187–257`) yields `funEqFormalGroup`. $\square$

**Theorem 8.24d (height-two functional equation, $\mathbb Q _ p$ identity lift, rational denominator descent, Bézout norm cast, and `formal_law_exists : LawExists`) [Lean, read].** *Let $(K, \lVert\cdot\rVert)$ be any characteristic-zero ultrametric normed field (`[NormedField K] [IsUltrametricDist K] [CharZero K]`), and let $p \in \mathbb N$ be any prime ($p \ge 2$) satisfying $\lVert (p : K)\rVert = (p : \mathbb R)^{-1}$.*

1. *(`lgF_funEq`, `frobenius_lift_padic_square`, and `funEqType_lgF`, `CoeffSubstLgFOfDegreeOne.lean:106–139,264–273`; `FrobSqV.lean:11–33`) Over any field $L$ with $p \ge 2$ and $(p : L) \ne 0$, $\ell _ p(T) - (p : L)^{-1}\ell _ p(T^{p^2}) = T$. On $L = \mathbb Q _ p$, $\sigma = \mathrm{id} _ {\mathbb Q _ p}$ satisfies `FunctionalEquationSetting ℚ_[p] p (p^2) id` and `IsFunEqType p (p^2) id (lgF ℚ_[p] p)`.*
2. *(`not_dvd_den` and `norm_ratCast_le_one`, `CoeffSubstLgFOfDegreeOne.lean:218–263`) For every $r \in \mathbb Q$, $\lVert (r : \mathbb Q _ p)\rVert \le 1 \implies p \nmid r.\mathrm{den}$; conversely, in any ultrametric normed field $K$ with $\lVert (p : K)\rVert < 1$, $p \nmid r.\mathrm{den} \implies \lVert (r : K)\rVert \le 1$.*
3. *(`law_integral`, `formal_law_exists : LawExists`, and `Top.lawExists`, `CoeffSubstLgFOfDegreeOne.lean:275–310`; `FinalS.lean:43`) There exists $F \in K[[X _ 0, X _ 1]]$ satisfying `IsLawOfLog p F` ($F(0,0) = 0$, $\forall n \in \mathbb N^2,\ \lVert [X^n]F\rVert \le 1$, and $\mathrm{cob}\thinspace F\thinspace (\mathrm{lgF}\thinspace K\thinspace p) = 0$), and $F$ is unique among all $F' \in K[[X _ 0, X _ 1]]$ satisfying $F'(0,0) = 0$ and $\mathrm{cob}\thinspace F'\thinspace (\mathrm{lgF}\thinspace K\thinspace p) = 0$. Moreover, $F$ lifts to a commutative `FormalGroup (unitBall K)` with $F(X _ 0, 0) = X _ 0$ and $F(0, X _ 1) = X _ 1$.*

*Proof.* (1) Comparing degree-$n$ coefficients in $\ell _ p(T) - p^{-1}\ell _ p(T^{p^2})$ (`lgF_funEq`, `:106–139`): if $n = (p^2)^0 = 1$, $p^2 \nmid 1$ ($p \ge 2$), giving $1 - 0 = 1 = [T^1]T$; if $n = (p^2)^{j+1}$, then $p^2 \mid n$ with $n / p^2 = (p^2)^j$ and $n \ne 1$, giving $(p^{j+1})^{-1} - p^{-1}(p^j)^{-1} = 0$ (using $(p : L) \ne 0$); if $n \notin \lbrace (p^2)^j\rbrace  _ {j \ge 0}$, then $n / p^2 \notin \lbrace (p^2)^j\rbrace  _ {j \ge 0}$ whenever $p^2 \mid n$, giving $0 - 0 = 0$. On $\mathbb Q _ p$ (`FrobSqV.lean:11–33`), $q = p^2$ has exponent $e = 2 > 0$ and $\lVert (p : \mathbb Q _ p)\rVert < 1$ (`Padic.norm_p_lt_one`). For any $a \in \mathbb Q _ p$ with $\lVert a\rVert \le 1$, write $y = \langle a, ha\rangle \in \mathbb Z _ p$; in $\mathbb Z / p\mathbb Z$, Fermat's little theorem (`ZMod.pow_card`) applied twice gives $z^{p^2} = (z^p)^p = z^p = z$, so `PadicInt.toZMod (y - y^(p^2)) = 0`. Hence $y - y^{p^2}$ lies in $\ker(\mathrm{toZMod}) = \mathfrak m _ {\mathbb Z _ p}$, is divisible by $p$ in $\mathbb Z _ p$ (`PadicInt.norm_lt_one_iff_dvd`), and satisfies $\lVert a - a^{p^2}\rVert \le \lVert (p : \mathbb Q _ p)\rVert$ (`padicInt_norm_le_p`, `:11–18`). Together with $[T^n]T \in \lbrace 0, 1\rbrace $, this gives `funEqType_lgF` (`:264–273`).

(2) Suppose $r \in \mathbb Q$ satisfies $\lVert (r : \mathbb Q _ p)\rVert = \mathrm{padicNorm}\thinspace p\thinspace r \le 1$, and assume for contradiction that $p \mid r.\mathrm{den}$ (`not_dvd_den`, `:218–236`). Then $\mathrm{padicNorm}\thinspace p\thinspace (r.\mathrm{den}) < 1$ (`padicNorm.int_lt_one_iff`), so $r.\mathrm{num} = r \cdot r.\mathrm{den}$ satisfies $\mathrm{padicNorm}\thinspace p\thinspace (r.\mathrm{num}) \le 1 \cdot \mathrm{padicNorm}\thinspace p\thinspace (r.\mathrm{den}) < 1$, whence $p \mid \lvert r.\mathrm{num}\rvert$. Thus $p \mid \gcd(\lvert r.\mathrm{num}\rvert, r.\mathrm{den}) = 1$ (`r.reduced`), contradicting $p > 1$.

Conversely, suppose `[IsUltrametricDist K]`, $\lVert (p : K)\rVert < 1$, and $p \nmid r.\mathrm{den}$ (`norm_ratCast_le_one`, `:238–263`). Since $p$ is prime, $\gcd(r.\mathrm{den}, p) = 1$, so Bézout's identity (`Nat.gcd_eq_gcd_ab`) supplies $u, v \in \mathbb Z$ with $(r.\mathrm{den}) u + p v = 1$. Casting to $K$ and applying ultrametricity together with $\lVert (m : K)\rVert \le 1$ for all $m \in \mathbb Z$ (`IsUltrametricDist.norm_intCast_le_one`) gives

$$
1 = \lVert 1 _ K\rVert \le \max\bigl(\lVert (r.\mathrm{den} : K)\rVert \lVert (u : K)\rVert,\thinspace  \lVert (p : K)\rVert \lVert (v : K)\rVert\bigr) \le \max\bigl(\lVert (r.\mathrm{den} : K)\rVert,\thinspace  \lVert (p : K)\rVert\bigr).
$$

Because $\lVert (p : K)\rVert < 1$, we must have $1 \le \lVert (r.\mathrm{den} : K)\rVert$, and therefore $\lVert (r : K)\rVert = \lVert (r.\mathrm{num} : K)\rVert / \lVert (r.\mathrm{den} : K)\rVert \le 1 / 1 = 1$.

(3) Let $F \in K[[X _ 0, X _ 1]]$ be any series satisfying $F(0,0) = 0$ and $\mathrm{cob}\thinspace F\thinspace (\mathrm{lgF}\thinspace K\thinspace p) = 0$ (whose existence and uniqueness are given by Lemma 8.24a(3)). To prove `Integral F` (`law_integral`, `:275–300`), choose the unique rational solution $F _ {\mathbb Q} \in \mathbb Q[[X _ 0, X _ 1]]$ (`law_exists (K := ℚ) p hp.two_le`), and apply Proposition 8.24c(3) (`funEqGroup`) on $\mathbb Q _ p$ using (1) to obtain $G \in \mathbb Q _ p[[X _ 0, X _ 1]]$ with $G(0,0) = 0$, `Integral G`, and $\mathrm{cob}\thinspace G\thinspace (\mathrm{lgF}\thinspace \mathbb Q _ p\thinspace p) = 0$. By Lemma 8.24a(3)–(4) (`map_law` + `law_unique`) along $\mathrm{Rat.castHom}\thinspace \mathbb Q _ p : \mathbb Q \xrightarrow{\mathrm{ring}}  \mathbb Q _ p$, we have $G = F _ {\mathbb Q}.\mathrm{map}(\mathrm{Rat.castHom}\thinspace \mathbb Q _ p)$, so $\lVert ([X^n]F _ {\mathbb Q} : \mathbb Q _ p)\rVert \le 1$ for every $n \in \mathbb N^2$ (`:285–291`). Similarly, along $\mathrm{Rat.castHom}\thinspace K : \mathbb Q \xrightarrow{\mathrm{ring}}  K$, `map_law` + `law_unique` identify $F = F _ {\mathbb Q}.\mathrm{map}(\mathrm{Rat.castHom}\thinspace K)$ (`:292–293`). Since $\lVert (p : K)\rVert = p^{-1} < 1$ ($p \ge 2$), (2) gives $p \nmid ([X^n]F _ {\mathbb Q}).\mathrm{den}$ and hence $\lVert [X^n]F\rVert = \lVert ([X^n]F _ {\mathbb Q} : K)\rVert \le 1$ for every $n \in \mathbb N^2$ (`:294–300`). Combining `law_exists`, `law_integral`, and `law_unique` yields `formal_law_exists : LawExists` (`:306–310`), while Lemma 8.24a(3) and `lift` give the commutative `FormalGroup (unitBall K)` structure. $\square$

**Corollary 8.24e (consumer contract: reconnection to `IsLawOfLog`, `restBeta`, `BetaIsG`, and `BetaNonVacuous_of`, and scope of `LawSymm` / `DivDeriv`) [Lean, read].** *Theorem 8.24d discharges `Top.lawExists` across Chapter 8 with the following field-by-field contract (citing [§8.4.16](#8416-the-biadditive-supply-restbeta-from-beprop-to-the-frobenius-fixed-class-of-gser)–[§8.4.23](#8423-the-witt-vector-norm-and-frobenius-model-supply) at their prior review levels without re-proof):*

1. *(`restBeta`, `BiadditiveSecondVariable.lean:100–153`, `BiadditiveFirstVariable.lean:59–139`, [§8.4.16](#8416-the-biadditive-supply-restbeta-from-beprop-to-the-frobenius-fixed-class-of-gser)) Over $K _ 0(p) = \mathrm{Frac}\thinspace W _ p(\overline{\mathbb F} _ p)$ equipped with `WModel.nf`, `sx_ultra`, `witt_char_zero`, and `sx_norm_p` ([§8.4.23](#8423-the-witt-vector-norm-and-frobenius-model-supply)), `restBeta` (`:141`) unpacks `obtain ⟨⟨F, hF⟩, _⟩ := Top.lawExists (K := K0 p) p hp.out sx_norm_p`:*
   - *`sx_law_const` (`BiadditiveFirstVariable.lean:59`) reads `hF.1` ($F(0,0) = 0$) so `param_substitution_pair` can substitute $F(X _ 0, X _ 1)$ into two-variable series;*
   - *`sx_log_law` (`:62`) reads `hF.2.2` ($\ell _ p(F(X _ 0, X _ 1)) = \ell _ p(X _ 0) + \ell _ p(X _ 1)$) so `biadditive_first_variable` (`:111`) and `biadditive_second_variable` (`BiadditiveSecondVariable.lean:37`) convert `BeProp.add1` and `BeProp.add2` into `Simeq (d1 F be) 0` and `Simeq (d1 F (swap2 be)) 0`, while `sx_conj` (`:100`) invokes Lemma 8.24a(4) (`lgF_subst_C_mul`) on Teichmüller $(p^2-1)$-th roots of unity to assemble `sx_betaHyp : BetaHyp p F (inParamK p be)` (`:130`);*
   - *the full triple `hF : IsLawOfLog p F` (including `hF.2.1 : Integral F`) is then handed to `Top.betaIsG sx_unrOK sx_root F hF _ sx_betaHyp` (`:145`).*
2. *(Where `hF.2.1 : Integral F` is spent inside `BetaIsG`, [§8.4.17](#8417-assembling-betaisg-partial-coboundary-remainders-the-two-variable-support-test-and-the-frobenius-fixed-scalar)–[§8.4.22](#8422-the-multivariable-dwork-criterion-and-exponential-equivalence)) Neither `biadditive_first_variable` nor `biadditive_second_variable` touches `hF.2.1`; instead `BetaIsG_of` (`NormLiftLeOne.lean:32–56`) passes `hF` into `StepZero` ([§8.4.18](#8418-projection-and-first-derivatives-for-betaisg)), `DeIntegral` ([§8.4.21](#8421-frobenius-congruence-and-the-integral-odd-logarithm-coboundary), where `Integral F` gives the mod-$p$ Frobenius congruence on $F^p$ so `DivDeriv` cancels $p^{-1}$ in $\mathrm{cob}\thinspace F\thinspace g _ 0$), `StepII_of` ([§8.4.17](#8417-assembling-betaisg-partial-coboundary-remainders-the-two-variable-support-test-and-the-frobenius-fixed-scalar), where `Integral F` allows integral pullback under `SimeqRules` and `DworkMv` of [§8.4.22](#8422-the-multivariable-dwork-criterion-and-exponential-equivalence)), and `StepI_of`/`StepH_of` via `LemmaOne` ([§8.4.19](#8419-classifying-slice-coboundaries-and-the-lemmaone-supply)) and `LemmaTwo` ([§8.4.20](#8420-two-variable-coboundaries-and-the-lemmatwo-supply)), where `Integral F` keeps $\mathrm{cob}\thinspace F\thinspace R$ and $\mathrm{d1}\thinspace F\thinspace R$ integral for integral remainders $R$.*
3. *(Non-vacuity chain, `WModel.lean:211–221`, `WChain.lean:47–56`, [§8.4.23](#8423-the-witt-vector-norm-and-frobenius-model-supply)) `BetaNonVacuous_of` applies the existence half of `LawExists` to the abstract witness $(K, \sigma)$ of `ModelExists` ($p > 2$) to obtain $F$ with `IsLawOfLog p F` and feeds `hF` into `GcIsBeta` at $c = 1$, wired to `formal_law_exists` in `WChain.lean:49`.*

*Proof.* Each consumer call is checked directly at the cited lines: `BiadditiveFirstVariable.lean:59–139` and `BiadditiveSecondVariable.lean:37–59,100–153` for (1), `NormLiftLeOne.lean:32–56` together with `IsLawOfLog.lean:61–103` and `FirstDeriv.lean:58–107` for (2), and `WModel.lean:211–221` with `WChain.lean:47–56` for (3). $\square$

**Sharp failure boundaries when hypotheses are dropped [Expository].** The functional-equation proof uses the following hypotheses in distinct ways (`HAND-CALCULATIONS.md`, `examples-check.log`):

1. *Dropping `IsFunEqType` on the logarithm ($p = 5$).*
   - *Over-deep pole at the right exponent*: Take $\ell^{\mathrm{pole}}(T) = T + \frac{1}{25}T^{25} \in \mathbb Q[T]$. Lemma 8.24a still produces a unique associative, commutative formal group law $F^{\mathrm{pole}} \in \mathbb Q[[X,Y]]$, yet $\ell^{\mathrm{pole}}(T) - \frac{1}{5}\ell^{\mathrm{pole}}(T^{25}) = T - \frac{4}{25}T^{25} \notin \mathbb Z _ 5[[T]]$, and $[X^{20}Y^5]F^{\mathrm{pole}} = -\frac{1}{25}\binom{25}{5} = -\frac{10626}{5} \notin \mathbb Z _ {(5)}$ ($\lvert -10626/5\rvert _ 5 = 5 > 1$).
   - *Unit-depth pole at a non-$p$-power exponent*: Take $\ell^{\mathrm{exp}}(T) = T + \frac{1}{5}T^2 \in \mathbb Q[T]$. Because $2$ is not a power of $5$, $(X+Y)^2 - X^2 - Y^2 = 2XY$ supplies no factor of $5$, so $F^{\mathrm{exp}}(X,Y) = X + Y - \frac{2}{5}XY + \cdots$ fails $5$-integrality immediately at $[XY]F^{\mathrm{exp}} = -\frac{2}{5}$ ($\lvert -2/5\rvert _ 5 = 5 > 1$).
2. *Dropping `IsFrobLift` in `funEqGroup` over $K _ 0(5) = \mathrm{Frac}\thinspace W _ 5(\overline{\mathbb F} _ 5)$ ($q = p = 5$).* Work in the Teichmüller subring $\mathcal O = \mathbb Z _ 5[s]/(s^4+1) \subset W _ 5(\mathbb F _ {25})$ ($s = [\beta]$, $\sigma _ W(s) = s^5 = -s \ne s$):
   - With the genuine Frobenius lift $\sigma _ W$, $h _ {\sigma _ W}(T) = \sum _ {j \ge 0} 5^{-j}\bigl(T^{5^j} + (-1)^j s T^{2\cdot 5^j}\bigr)$ satisfies $h _ {\sigma _ W}(T) - \frac{1}{5}h _ {\sigma _ W}^{\sigma _ W}(T^5) = T + sT^2 \in \mathcal O[T]$, so Proposition 8.24c makes $F _ {\sigma _ W}(X,Y) \in \mathcal O[[X,Y]]$ integral to all orders (at $(5,5)$, $[X^5Y^5]F _ {\sigma _ W} = -354{,}946\thinspace s \in \mathcal O$).
   - Replacing $\sigma _ W$ by $\mathrm{id}$ violates `IsFrobLift 5 5 id` because $\lVert \mathrm{id}(s) - s^5\rVert = \lVert 2s\rVert = 1 > 5^{-1}$. Even though $h _ {\mathrm{id}}(T) = \sum _ {j \ge 0} 5^{-j}\bigl(T^{5^j} + sT^{2\cdot 5^j}\bigr)$ still satisfies $h _ {\mathrm{id}}(T) - \frac{1}{5}h _ {\mathrm{id}}(T^5) = T + sT^2 \in \mathcal O[T]$, we have $h _ {\mathrm{id}}(Z) - h _ {\sigma _ W}(Z) = \frac{2s}{5}Z^{10} + O(Z^{25})$, forcing $F _ {\mathrm{id}}$ and $F _ {\sigma _ W}$ to agree below degree $10$ while

     $$
     F _ {\mathrm{id},10}(X,Y) - F _ {\sigma _ W,10}(X,Y) = \frac{2s}{5}\bigl(X^{10} + Y^{10} - (X+Y)^{10}\bigr).
     $$

     Since $\binom{10}{5} = 252 \not\equiv 0 \pmod 5$, $[X^5Y^5]F _ {\mathrm{id}} = \bigl(-354{,}946 - \frac{504}{5}\bigr)s = -\frac{1{,}775{,}234}{5}\thinspace s \notin W _ 5(\mathbb F _ {25})$ ($\lVert [X^5Y^5]F _ {\mathrm{id}}\rVert = 5 > 1$). This explains why $\sigma = \mathrm{id}$ works over $\mathbb Q _ p$ in `frobenius_lift_padic_square` (where $\mathbb Z _ p / p\mathbb Z _ p = \mathbb F _ p$ is fixed by $z \mapsto z^{p^2}$, and indeed by $z \mapsto z^p$) yet cannot be run directly over $K _ 0(p)$ at $q = p$, making the rational-descent bridge $\mathbb Q _ p \leftarrow \mathbb Q \to K$ indispensable when $K$ carries no $\sigma$.
3. *Dropping `IsUltrametricDist K`, `CharZero K`, or $\lVert (p : K)\rVert < 1$.*
   - *Dropping `IsUltrametricDist K`*: On $(\mathbb Q, \lvert\cdot\rvert _ \infty)$, integer casts are unbounded (`norm_intCast_le_one` fails), and already at $p = 5$, $\lvert [X^{24}Y]F _ {\mathbb Q}\rvert _ \infty = 5 > 1$ and $\lvert [X^{20}Y^5]F _ {\mathbb Q}\rvert _ \infty = 10{,}626 > 1$ violate `Integral F`.
   - *Dropping `CharZero K`*: Over $K = \mathbb F _ 5((t))$, $(5 : K) = 0$ makes Lean's total inverse evaluate $((5 : K)^j)^{-1} = 0$ for all $j \ge 1$, collapsing `lgF K 5` to $T$ and $F$ to $X + Y$, whereas the mod-$5$ reduction of $F _ {\mathbb Z}$ has $\lbrack X^{20}Y^5\rbrack (F _ {\mathbb Z} \bmod 5) = 4 \ne 0$; inside the proof, both `lgF_funEq` (`(p : K) ≠ 0`) and `Rat.castHom K` require `CharZero K`.
   - *Sharp boundary between $\lVert (p : K)\rVert < 1$ and $\lVert (p : K)\rVert = p^{-1}$*: In `FunEqGroup` (Example 2), $\lVert (5 : K)\rVert < 1$ is strictly necessary: on $(\mathbb Q, \lvert\cdot\rvert _ 2)$ ($\lvert 5\rvert _ 2 = 1 \not< 1$), Bézout's lift fails because $\lvert 5 v\rvert _ 2$ is not $< 1$, and $\lvert [X^2Y^2]F _ f\rvert _ 2 = \lvert -5/2\rvert _ 2 = 2 > 1$. For `lgF` specifically, $\ell _ p \in \mathbb Z[1/p][[T]]$ combines with `not_dvd_den` ($F _ {\mathbb Q} \in \mathbb Z _ {(p)}[[X,Y]]$) to place $F _ {\mathbb Q}$ in $\mathbb Z[1/p][[X,Y]] \cap \mathbb Z _ {(p)}[[X,Y]] = \mathbb Z[[X,Y]]$, whose integer coefficients have norm $\le 1$ in every ultrametric normed field; `LawExists` states the calibrated equality $\lVert (p : K)\rVert = p^{-1}$ (`CoeffSubstLgFOfDegreeOne.lean:294–296` uses only its consequence $\lVert (p : K)\rVert < 1$) to match the exact norm normalization required by its downstream consumers `DeIntegral`, `DivDeriv`, `DworkMv`, and `UnrOK` ([§8.4.23](#8423-the-witt-vector-norm-and-frobenius-model-supply)).

**Remarks [Expository].**

1. *Classical attribution: Lazard, Honda, and Hazewinkel's functional-equation lemma.* Uniqueness, unit laws, commutativity, and associativity of a formal group law determined over a $\mathbb Q$-algebra by its logarithm go back to Michel Lazard (`[Lazard1955]`, §I, pp. 252–254, and §II, Proposition 4, p. 261). The theorem that a functional equation $f(T) - p^{-1}\sigma _ \ast f(T^q) \in \mathcal O[[T]]$ forces $f^{-1}(f(X)+f(Y))$ to have integral coefficients to all orders is due to Taira Honda (`[Honda1970]`, attributed here via `[Hazewinkel1978]`, §2 and §7) and was systematized as the *functional equation lemma* by Michiel Hazewinkel (`[Hazewinkel1978]`, Chapter I, Lemma 2.2, pp. 9–12, with $\ell _ p(T) = \sum _ {j \ge 0} p^{-j} T^{p^{2j}}$ appearing as the height-$2$, $s _ 1 = 0, s _ 2 = 1$ special case of `(1.6.8)`, p. 7, and `(2.3.4)`, p. 11, for the Lubin–Tate formal group of uniformizer $p$ over the unramified quadratic extension of $\mathbb Q _ p$ corresponding to an inert prime $p$).
2. *Comparison of the archive's proof order with Hazewinkel `(2.4.10)`–`(2.4.13)`.* In `[Hazewinkel1978]` (§2.4, pp. 12–15), Hazewinkel proves Lemma 2.2(i), the integrality of $F _ g$, by induction on the degree: assuming the lower homogeneous parts integral, he substitutes $F _ g$ into the functional equation and applies the higher Frobenius congruences of `(2.4.2)` to reach `(2.4.10)`–`(2.4.13)`. He calls part (ii), the integrality of $f _ g^{-1}(f _ {\bar g}(X))$, practically identical, and proves part (iii), substitution stability (`FunEqSubst`), only afterwards. The archive cleanly decouples the two statements: Lemma 8.24b first establishes the all-degrees pole bound `CoeffBound_valid` and binomial lift `PowCongr_valid` once and for all, allowing Proposition 8.24c(1) (`FunEqSubst_of`) to close unconditionally before Proposition 8.24c(3) (`invIntegralOfClass`) runs a single total-degree induction using the quadratic remainder identity `InvIntP.key` and `funEqLowCoeff`. Moreover, by formulating `IsFrobLift p q σ` directly against $a^q$ (`‖σ a - a^q‖ ≤ ‖p‖`) rather than $a^p$, `frobenius_lift_padic_square` instantiates $(L, q, \sigma) = (\mathbb Q _ p, p^2, \mathrm{id} _ {\mathbb Q _ p})$ in twelve lines and hands off to rational descent (`not_dvd_den` + `norm_ratCast_le_one`), avoiding any completeness or Frobenius-lift hypothesis on the target field $K$.
3. *Why `LawSymm` and `DivDeriv` remain separate.* In `CoeffSubstLgFOfDegreeOne.lean:312–373`, right below `formal_law_exists`, `formal_law_symmetric : LawSymm` deduces $F^\sigma = F$, $F(\zeta X _ 0, \zeta X _ 1) = \zeta F(X _ 0, X _ 1)$ ($\zeta^{p^2-1} = 1$), $[X _ 0]F = [X _ 1]F = 1$, and $F(X _ 0, 0) = X _ 0$ from `map_law`, `lgF_subst_C_mul`, `coeff_subst_lgF_of_degree_one`, and `lgF_subst_inj` (note that for $p > 2$, $\zeta = -1$ satisfies $(-1)^{p^2-1} = 1$ and recovers oddness $F(-X _ 0, -X _ 1) = -F(X _ 0, X _ 1)$, whereas at $p = 2$, $(-1)^3 = -1 \ne 1$ as seen in Example 2). Because `formal_law_exists` (`:306–310`) uses neither `LawSymm` nor `DivDeriv`, they enter separately in the BetaIsG assembly and are proved in [§8.4.25](#8425-symmetry-of-the-logarithm-law-and-the-multivariable-divided-derivative).

**Source scope.** Local R3 `[Lean, read]` covers `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FinalS.lean:43`, `.../FrobeniusLiftNorms/CoeffSubstLgFOfDegreeOne.lean:1–311`, `.../IsLawOfLog.lean:21–49`, `.../OddLogRelation.lean:13–36`, `src/Formalism/TorsionNormIteration/InverseIntegralClasses/{SolveExistsProof.lean:1–23, SigmaNormLeOne.lean:1–238, MemSpanOfNormLe.lean:1–150, NormSigmaLeOne.lean:1–139, InvInt.lean:1–255, MapSubtypeInjective.lean:1–273}`, `src/Formalism/TorsionNormIteration/{LubinTateExample.lean:1–29, InvIntegralOfClass.lean:1–63}`, `src/Formalism/FormalGroupLog/{Statement.lean:12–109, LogDeterminesLaw.lean:1–97}`, `src/Formalism/FormalGroupLog/FormalGroupLogProofs/{HomPsSubstMvSubst.lean:1–177, ConstantCoeffSubstOfZero.lean:14–55,319–358}`, `src/Formalism/FormalGroupWitt/{SubstInjectiveV.lean:71–73, FormalGroupWittProofs/FrobSqV.lean:1–34}`, and `src/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CapelliComplements/FirstLemmaM.lean:1–16`, together with the direct Mathlib supplies in `RingTheory/PowerSeries/Substitution.lean:39–285,379–597`, `RingTheory/FormalGroup/Basic.lean:56–342`, `RingTheory/MvPowerSeries/Expand.lean:35–138,233–257`, and `NumberTheory/Padics/PadicNorm.lean:45–260` at pinned commit `0df444a360eaa60ab8c11dca51a86af692955474`, and consumer call-site checks in `BiadditiveFirstVariable.lean:59–139`, `BiadditiveSecondVariable.lean:37–59,100–155`, `NormLiftLeOne.lean:32–56`, `WModel.lean:211–221`, and `WChain.lean:47–56`. Inherited without re-proof: `WModel` and `PositivityConditionHolds` ([§8.4.23](#8423-the-witt-vector-norm-and-frobenius-model-supply)), `DworkMv` and `SimeqRules` ([§8.4.22](#8422-the-multivariable-dwork-criterion-and-exponential-equivalence)), `DeIntegral_of` ([§8.4.21](#8421-frobenius-congruence-and-the-integral-odd-logarithm-coboundary)), `LemmaOne_of` and `LemmaTwo_of` ([§8.4.19](#8419-classifying-slice-coboundaries-and-the-lemmaone-supply)–[§8.4.20](#8420-two-variable-coboundaries-and-the-lemmatwo-supply)), `BetaIsG_of` and `StepZero`–`StepIV` ([§8.4.17](#8417-assembling-betaisg-partial-coboundary-remainders-the-two-variable-support-test-and-the-frobenius-fixed-scalar)–[§8.4.18](#8418-projection-and-first-derivatives-for-betaisg)), and `restBeta` ([§8.4.16](#8416-the-biadditive-supply-restbeta-from-beprop-to-the-frobenius-fixed-class-of-gser)); `LawSymm` and `DivDeriv` enter through the separate proofs of §8.4.25. The [source ledger](../sources/SOURCES.md#chapter-8-8424--existence-uniqueness-and-all-orders-integrality-of-the-formal-group-logarithm-law) records all pins and hashes. The archive formalization is by Levent Alpöge with Claude, the Mathlib supplies are by the cited Mathlib authors, and the textbook proofs, $p = 5$ and $p = 2$ calculations, and deleted-premise counterexamples are the book's. The book records source reading, exact certificates and the publication build separately. The existence, uniqueness, integrality and consumer contract have independent review. Lean kernel replay remains pending.

| Role | Declaration | Source |
|---|---|---|
| Top interface & rational-descent law | `Top.lawExists`; `cob`, `IsLawOfLog`, `LawExists`; `lgF`, `at1`; `constantCoeff_lgF`, `coeff_one_lgF`, `map_lgF`, `lgF_subst_inj`, `law_exists`, `law_unique`, `map_law`, `lgF_funEq`, `zeta_pow`, `rescale_lgF`, `lgF_subst_C_mul`, `coeff_subst_lgF_of_degree_one`, `not_dvd_den`, `norm_ratCast_le_one`, `funEqType_lgF`, `law_integral`, `formal_law_exists` | `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FinalS.lean:43`; `.../IsLawOfLog.lean:21–49`; `.../OddLogRelation.lean:13–36`; `.../FrobeniusLiftNorms/CoeffSubstLgFOfDegreeOne.lean:23–310` |
| Compositional inversion & substitution injectivity | `SolveExists_proof`; `hom_substInj`, `substInjective`, `log_determines_law`; `psubst_injective`, `is_comm_of_rat` | `src/Formalism/TorsionNormIteration/InverseIntegralClasses/SolveExistsProof.lean:11–23`; `src/Formalism/FormalGroupLog/FormalGroupLogProofs/HomPsSubstMvSubst.lean:28–104,165–176`; `.../LogDeterminesLaw.lean:94`; `.../FormalGroupLogProofs/ConstantCoeffSubstOfZero.lean:338–358` |
| Hazewinkel functional-equation engine & formal group | `IsFrobLift`, `FunctionalEquationSetting`, `IsFunEqType`, `IsFunEqTypeMv`, `unitBall`; `CoeffBound_valid`, `PowCongr_valid`; `FrobCongr_valid`; `FunEqSubst_of`; `IntegralSubst_proof`, `FunEqLowCoeff_proof`, `InvIntegralOfClass_proof`; `FunEqGroup_of`, `lift`, `map_subtype_injective`, `FunEqFormalGroup_of`; `funEqSubst`, `funEqGroup`, `funEqFormalGroup` | `src/Formalism/FormalGroupLog/Statement.lean:25–109`; `src/Formalism/TorsionNormIteration/InverseIntegralClasses/{SigmaNormLeOne.lean:17–238, MemSpanOfNormLe.lean:13–150, NormSigmaLeOne.lean:43–138, InvInt.lean:18–255, MapSubtypeInjective.lean:18–273}`; `src/Formalism/TorsionNormIteration/LubinTateExample.lean:17–23` |
| $\mathbb Q _ p$ square Frobenius lift | `padicInt_norm_le_p`, `frobenius_lift_padic_square`; `FrobLiftPadicSq` | `src/Formalism/FormalGroupWitt/FormalGroupWittProofs/FrobSqV.lean:11–33`; `.../SubstInjectiveV.lean:71–73` |
| Direct Mathlib supplies (pinned R3) | `substInvFun`, `subst_substInv_right`, `subst_substInv_left`, `substInvOfIsUnit`; `FormalGroup`, `FormalGroup.IsComm`, `Xzero_eq_X`, `zeroX_eq_X`; `expand`, `map_iterateFrobenius_expand`; `padicNorm.int_lt_one_iff` | Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`: `Mathlib/RingTheory/PowerSeries/Substitution.lean:445–596`; `Mathlib/RingTheory/FormalGroup/Basic.lean:56–342`; `Mathlib/RingTheory/MvPowerSeries/Expand.lean:35–138,233–257`; `Mathlib/NumberTheory/Padics/PadicNorm.lean:45–260` |
| Chapter 8 consumers & named siblings | `sx_law_const`, `sx_log_law`, `biadditive_first_variable`; `sx_conj`, `sx_betaHyp`, `restBeta`; `BetaIsG_of`; `BetaNonVacuous_of`, `chainModel_statement`; separate supplies in §8.4.25: `LawSymm` (`formal_law_symmetric`), `DivDeriv` | `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/{BiadditiveFirstVariable.lean:59–139, BiadditiveSecondVariable.lean:37–59,100–153}`; `.../FrobeniusLiftNorms/{NormLiftLeOne.lean:32–56, WModel.lean:211–221, WChain.lean:47–56}`; `.../FirstDeriv.lean:39–49`; `.../CoeffSubstLgFOfDegreeOne.lean:312–373`; `.../IsLawOfLog.lean:50–59` |

### 8.4.25 Symmetry of the logarithm law and the multivariable divided derivative

The classification step in §8.4.17 compares two evaluations in three variables. One first argument is a power of the law, the other is its variable expansion by Frobenius. Their difference is divisible by $p$ in the coefficient ring. To transfer this information through a series that may have denominators, we need a bound on one partial derivative. A separate question is why the law has the same coefficients after applying the coefficient endomorphism and why it respects the root-of-unity action in the projection of §8.4.18. The answers use different properties of the logarithm.

**Two examples at $p=5$ [Expository].** Work over $\mathbb Q _ 5$, with $|5|=1/5$. In each example the change of variables mixes the target variables $s,t$, and the difference quotient has nonzero terms beyond its linear term in the increment. Both calculations are exact polynomial identities.

1. Take $\Phi(U,V)=U^5V/5$, so $\partial _ U\Phi=U^4V$. Set $A=s+t$, $B=s-t$, and change $(A,B)$ to $(A+5t,B)=(s+6t,s-t)$. The quotient is

   $$
   Q _ 1=\frac{\Phi(s+6t,s-t)-\Phi(s+t,s-t)}5
   =(s-t)(A^4t+10A^3t^2+50A^2t^3+125At^4+125t^5).
   $$

   In fact the coefficient of $s^{5-j}t^j$ inside the product for $1\le j\le5$ is $\binom5j(6^j-1)/25$, giving the list $1,14,86,259,311$. Multiplying by $s-t$ yields

   $$
   Q _ 1=s^5t+13s^4t^2+72s^3t^3+173s^2t^4+52st^5-311t^6.
   $$

   The coefficient of $s^5t$ is a unit, so the unscaled difference has a coefficient of norm exactly $1/5$. The term $125(s-t)t^5$ in the increment expansion involves division by the integer $5$ in the binomial argument below.

2. Take $\Phi(U,V)=U^{25}V/25$, so $\partial _ U\Phi=U^{24}V$. Set $A=s+t^2$, $B=st$, $Y=s^2+t$. The update sends $U$ to $s+t^2+5s^2+5t$, while $V$ stays $st$. In the polynomial ring one obtains the full quotient

   $$
   Q _ 2=st\sum _ {j=1}^{25} b _ j(s+t^2)^{25-j}(s^2+t)^j,
   \qquad b _ j=\binom{24}{j-1}5^{j-1}/j.
   $$

   This gives every coefficient directly: the term indexed by $(j,a,b)$ has coefficient $b _ j\binom{25-j}{a}\binom jb$ and monomial $s^{26-j-a+2b}t^{1+2a+j-b}$, for $0\le a\le25-j$ and $0\le b\le j$. Add contributions with coincident exponents. In particular $b _ 1=1$, $b _ 2=60$, $b _ 5=10626\cdot125$, and $b _ {25}=5^{22}$. At $(s^{25}t^2)$ only $(j,a,b)=(1,0,0)$ contributes. At $(s^{51}t)$ only $(25,0,25)$ contributes: $1+2a+j-b=1$ forces $a=0$, $b=j$, then $26+j=51$. Thus the first coefficient is $1$ and the last is $5^{22}$. The latter detects the order-$25$ increment after division by $5$ and the denominator $25$ in $\Phi$. All $b _ j$ are 5-integral since $v _ 5(j)\le j-1$.

**Setting.** Let $K$ be an ultrametric normed field of characteristic zero, $p$ a prime with $|p|=p^{-1}$, and $\mathcal O=\lbrace a\in K:|a|\le1\rbrace $. For any variable set $I$ we use finitely supported multi-indices $d:I\to\mathbb N$, write $|d|=\sum _ i d _ i$, and call a series integral when each coefficient belongs to $\mathcal O$. Put $q=p^2$ and $\ell(T)=\sum _ {r\ge0}p^{-r}T^{q^r}$. The hypothesis $\operatorname{IsLawOfLog}(p,F)$ means $F(0)=0$, $F$ integral, and $\ell(F(X _ 0,X _ 1))=\ell(X _ 0)+\ell(X _ 1)$. All substitutions below have inner entries with zero constant coefficient. The existence and all-orders integrality theorem of §8.4.24 supplies such an $F$, including over $\mathbb Q _ p$ and at $p=2$.

**Theorem 8.25a (the four fields of `LawSymm`) [Lean, read].** For every $K,p$ as in the setting and every $F$ satisfying $\operatorname{IsLawOfLog}(p,F)$, the following hold simultaneously.

1. For every unital ring endomorphism $\sigma:K\to K$, coefficientwise application gives $F^\sigma=F$.
2. For every $\zeta\in K$ with $\zeta^{p^2-1}=1$, $F(\zeta X _ 0,\zeta X _ 1)=\zeta F(X _ 0,X _ 1)$.
3. For every two-variable multi-index $d$ of total degree $1$, $[X^d]F=1$.
4. $F(X _ 0,0)=X _ 0$.

*Proof.* On series with zero constant term, application of $\ell$ is injective. Indeed $\ell(A)-\ell(B)=(A-B)H(A,B)$, where the divided difference of each power is the sum of its geometric factors, and the constant coefficient of $H$ is $1$. Each target coefficient involves finitely many summands by total degree, and $H$ has a formal inverse. Thus any two zero-constant candidates satisfying the same logarithm identity agree. This is the uniqueness argument inherited from §8.4.24.

Every unital endomorphism fixes the rational scalars and hence $\ell$. It preserves zero constant coefficients and commutes with these substitutions by coefficientwise finiteness. It therefore sends the defining identity for $F$ to the same identity for $F^\sigma$. Injectivity gives (1), with no isometry assumption on $\sigma$.

For (2), $q^r-1$ is a multiple of $q-1$ for every $r$, including $r=0$. Hence $\ell(\zeta A)=\zeta\ell(A)$ for any zero-constant $A$. Substituting the scaled variables into the defining identity gives $\ell(F(\zeta X _ 0,\zeta X _ 1))=\zeta(\ell(X _ 0)+\ell(X _ 1))=\ell(\zeta F)$, and both arguments have zero constant coefficient. Primitivity is needed for projection onto a full character of order $q-1$, a hypothesis supplied by that consumer. The identity itself holds for every root of order dividing $q-1$. Such roots have norm one. At $p=2$ the order bound is $3$ and $q=4$. Even over a field containing only the trivial third root, the other three fields still hold.

For (3), $\ell(T)=T$ in degrees at most one, so the defining identity gives $X _ 0+X _ 1$ as the linear part of $F$. The only two indices of total degree one are the two singletons. For (4), substitute $X _ 1=0$ to get $\ell(F(X _ 0,0))=\ell(X _ 0)$, then cancel $\ell$ as before. The archive projects all four results in this order. $\square$

**Lemma 8.25b (the scalar bound) [Lean, read].** For $k\ge1$, $1\le j\le k$, and $c\in K$ with $|kc|\le1$, the scalar $c\binom kj p^{j-1}$ belongs to $\mathcal O$.

*Proof.* For a positive integer $j=p^e u$ with $p\nmid u$, $|u|=1$. Every integer has norm at most one by the ultrametric inequality. Choose integers $a,b$ with $au+bp=1$. If $|u|<1$, both terms would have norm less than one. Thus $|j|=|p|^e$. Since $e<p^e\le j$, $|p^{j-1}/j|=|p|^{j-1-e}\le1$. In characteristic zero the binomial identity gives

$$
c\binom kj p^{j-1}=(kc)\binom{k-1}{j-1}\frac{p^{j-1}}j .
$$

The middle factor has norm at most one, and the other two factors have the same bound. The only integer unit inverted after stripping powers of $p$ is $u$. This proof works at $p=2$, where $j=2$ gives $p^{j-1}/j=1$. $\square$

**Theorem 8.25c (variable transport in `DivDeriv`) [Lean, read].** For every $K,p$ as above, every finite source set $I$ with decidable equality, every target variable set $J$, every $x\in I$, and every $\Phi\in K[[U _ i:i\in I]]$, assume $\partial _ x\Phi$ integral. For all tuples $\phi=(\phi _ i) _ {i\in I}$ and all $Y$ of integral, zero-constant series over $J$, form $\phi'$ by replacing only $\phi _ x$ by $\phi _ x+pY$. Then

$$
Q=\frac{\Phi(\phi')-\Phi(\phi)}{p}\in\mathcal O[[X _ j:j\in J]].
$$

Equivalently, every coefficient of the unscaled difference has norm at most $p^{-1}$. No finiteness of $J$ and no completeness of $K$ are required.

*Proof.* Write $c _ d=[U^d]\Phi$. For $k=d _ x\ge1$ the coefficient of index $d-e _ x$ in $\partial _ x\Phi$ is $kc _ d$. The map $d\mapsto d-e _ x$ on this set is injective, so there is no sum of derivative coefficients to disentangle. The monomials with $d _ x=0$ cancel exactly. For a remaining $d$, changing the $x$-factor and keeping the product outside $x$ gives the contribution

$$
\sum _ {j=1}^k c _ d\binom kj p^{j-1}Y^j\phi _ x^{k-j}\prod _ {i\ne x}\phi _ i^{d _ i}.
$$

Every scalar belongs to $\mathcal O$ by Lemma 8.25b. Products of integral series are integral because the decompositions of each target multi-index into two multi-indices are finite and the ultrametric inequality bounds the convolution. Fix a target index $n$. Vanishing constant coefficients imply that every displayed summand has total order at least $|d|$, so only $|d|\le |n|$ matters. There are finitely many such $d$ on the finite set $I$, regardless of $J$. A finite ultrametric sum now gives $|[X^n]Q|\le1$. Multiplying by $p$ proves the precise archived output. The archive first estimates the unscaled power increment and then multiplies by the integral product indexed by `d.erase x`. $\square$

**Chain rule and the inverse unit.** For zero-constant inner series, the formal rule in a target variable $v$ is

$$
\partial _ v(\Phi(\phi))=\sum _ {i\in I}(\partial _ i\Phi)(\phi)\partial _ v\phi _ i .
$$

For a fixed coefficient, the derivative reads one degree higher. Truncate the outer series through that higher degree. Differentiating each remaining finite product gives the displayed coefficient; the omitted monomials have order too high on both sides. In particular differentiating the law gives

$$
\ell'(F)\partial _ i F=\ell'(X _ i),\qquad i=0,1 .
$$

Here $\ell'(T)=1+\sum _ {r\ge1}p^r T^{q^r-1}$ is integral, and $\ell'(F)$ and $\ell'(X _ i)$ have constant coefficient one. The inverse of any $1+H$ with $H$ integral and zero constant coefficient is the coefficientwise finite geometric series $\sum _ {m\ge0}(-H)^m$. Thus we may divide by $\ell'(F)$ over $\mathcal O[[X _ 0,X _ 1]]$. In the first-derivative consumer one specializes $X _ 1=0$ and uses $F(X _ 0,0)=X _ 0$ to obtain $\partial_1F(X _ 0,0)=1/\ell'(X _ 0)$. The quotient in Theorem 8.25c instead divides the perturbation by the nonunit $p$ in $K$, and the coefficient bound is what puts it back over $\mathcal O$.

**Failure examples and boundaries.**

- Over $\mathbb Q _ 5$, in total degree $25$ the law has homogeneous term $(X _ 0^{25}+X _ 1^{25}-(X _ 0+X _ 1)^{25})/5$. This follows by taking degree $25$ in the defining identity and using the linear term. Thus the coefficient of $X _ 0^{24}X _ 1$ is $-5$. Scaling by the norm-one scalar $2$ gives a defect $-5(2^{25}-2)$ at this index, which is nonzero. A general norm-one scalar cannot replace the root-of-unity condition.
- Removing derivative integrality fails even for $I=J=\lbrace 0,1\rbrace $: take $\Phi(U,V)=UV/5$, $\phi=(s,t)$, $Y=t$ and update $U$. The unscaled increment is $t^2$, of coefficient norm one, and the quotient is $t^2/5$. The failed hypothesis is $\partial _ U\Phi=V/5$ integral.
- Invertibility of the *linear coefficient* is required for the separate cancellation and derivative-unit argument. Over $\mathbb Q _ 5$ the logarithm candidate $L(T)=T^2$ cannot linearize any zero-constant law with right side $L(X _ 0)+L(X _ 1)$. If the linear term of the candidate law is $aX _ 0+bX _ 1$, degree two requires $a^2=b^2=1$ and $2ab=0$, a contradiction. Injectivity also fails on zero-constant series because $L(T)=L(-T)$. Theorem 8.25c imposes no invertibility of $\partial _ x\Phi$, which in both examples has zero constant term.

**The actual calls [Lean, read].** In DeIntegral the source is Unit and the target is Fin 2. The outer series is $\ell$, the old entry is $F^p$, and the increment factor is $Y=(\operatorname{expand} _ p F-F^p)/p$. The law supplies zero constants and integrality, the first field of LawSymm gives $F^\sigma=F$, and the scalar Frobenius congruence makes $Y$ integral. The negative of the quotient is the integral coboundary in §8.4.21 (IntegralPderivLgF.lean:176–189,247–277).

For StepII the source is Fin 2 and the target is Fin 3. Put $A=F(X _ 0,X _ 1)$ in three variables and take $\Phi=G^\sigma-\sigma(c)\ell(U _ 0)g _ 0(U _ 1)$. DerivIs supplies the integral compensated derivative before applying the coefficient map. That map preserves the unit ball since $|\sigma(a)|\le\max(|a^p|,|\sigma(a)-a^p|)\le1$ there. The law supplies $\sigma(A)=A$ and zero constant coefficient. The tuple is $(A^p,X _ 2^p)$ and only coordinate zero changes, by $pY$ with $Y=(\operatorname{expand} _ p A-A^p)/p$ integral and zero-constant. The unscaled estimate is hE1, which is used before the Dwork comparison of §8.4.22 (PartialCoboundaryLinear.lean:266–289,334–360).

StepZero uses the second field on powers of the primitive root for the weight-one projection (ScalingSwapLemmas.lean:340–346). FirstDeriv uses the fourth field in the restricted derivative identity (ConstantCoeffLawFirstTwoOfThree.lean:265–267,317–334). LemmaOne uses the third field for the degree comparisons (NotDvdChoosePowMul.lean:529–535). The LawSymm arguments of CobLin, LemmaTwo and StepH have no direct field projection in those bodies. FinalS.lean:46–62 lists the assemblies. The resulting classification keeps its complete field, UnrOK, primitive root, formal law and BetaHyp inputs.

*Reading record.* The two proofs have a same-source initial review. Independent adjudication and Lean kernel replay are pending. The archive assembles the two theorems independently in `FinalS.lean:44–45`. The existence theorem of §8.4.24, the one-source-variable use in §8.4.21, and the downstream classification steps retain their separate reading records. Hazewinkel discusses formal-group logarithms and recovery of the law in [Hazewinkel1978, Chapter I, §1.6]. The coefficient estimate and the specific two Lean interfaces here are attributed to archive A2. See the [source record](../sources/SOURCES.md#chapter-8-8425--symmetry-of-the-logarithm-law-and-the-multivariable-divided-derivative).

### 8.4.26 Scalar endomorphisms and the norms of division points

A formal logarithm turns formal addition into ordinary addition. Its inverse transports scalar multiplication back to the original coordinate, but the resulting coefficients have to be shown integral. A second question concerns polynomial iteration on the open unit ball. There the linear term and the first unit coefficient compete, and this competition determines the norm of a point of exact division level.

**Two examples in the logarithm coordinate [Expository].** Put $f _ p(T)=\sum _ {j\ge0}T^{p^j}/p^j$ and solve $f _ p(u _ a)=af _ p(T)$ with $u _ a(0)=0$.

- At $p=2$, write $u _ a=aT+bT^2+cT^3+O(T^4)$, where the remainder has formal degree at least four. Substitution into $f _ 2=T+T^2/2+O(T^4)$ gives the quadratic and cubic coefficients $b+a^2/2$ and $c+ab$. Hence $b=(a-a^2)/2$ and $c=-ab$. At $a=2$ we obtain $2T-T^2+2T^3+O(T^4)$, reducing to $T^2$ through degree three. The self-composite has coefficients $4$, $2(-1)-2^2=-6$, and $2\cdot2-2\cdot2(-1)+2\cdot2^3=24$, which agree with the formulas at $a=4$.
- At $p=3$, write $u _ a=aT+bT^2+cT^3+dT^4+eT^5+O(T^6)$. Through degree five the logarithm is $T+T^3/3$. The composed coefficients in degrees two through five are $b$, $c+a^3/3$, $d+a^2b$, and $e+a^2c+ab^2$. Thus $b=d=0$, $c=(a-a^3)/3$, and $e=-a^2c$. At $a=3$ this gives $3T-8T^3+72T^5+O(T^6)$, reducing to $T^3$ through degree five. Its self-composite has coefficients $9$, $3(-8)-8\cdot3^3=-240$, and $3\cdot72-8\cdot3\cdot3^2(-8)+72\cdot3^5=19440$ in degrees one, three and five. The even coefficients are zero through degree five. This agrees with $a=9$.

**Coefficient congruence [Lean, read].** Let $K$ be an ultrametric normed field of characteristic zero and put $A=\lbrace z\in K:|z|\le1\rbrace $. Let $p$ be prime, $q=p^h$ with $h\ge1$, $\rho=|p|\in(0,1)$, and let the ring endomorphism $\sigma$ satisfy $|\sigma(z)-z^q|\le\rho$ for every $z\in A$. Suppose $f(0)=0$, $[T]f=1$, and $f-p^{-1}f^\sigma(T^q)\in A[[T]]$, where the superscript applies the map to coefficients. For all $\alpha,\beta\in TA[[T]]$ and all integers $r\ge1$,

$$
\alpha-\beta\in p^rA[[T]]
\quad\Longleftrightarrow\quad
f(\alpha)-f(\beta)\in p^rA[[T]].
$$

The bound defining membership is $\rho^r$ on each coefficient. For the forward implication, the inherited bounds of §8.4.24 express each outer index $n=q^km$ with $|f _ n|\rho^k\le1$. Each coefficient of $\alpha^{p^{hk}m}-\beta^{p^{hk}m}$ has norm at most $\rho^{r+hk}$. Thus every product with $f _ n$ has norm at most $\rho^r$, and only $n\le N$ contribute in degree $N$. The ultrametric bound on this finite sum proves the implication.

For the reverse implication induct on $N$, with degree zero immediate. Let $c=\lbrack T^N\rbrack (\alpha-\beta)$ and $\beta _ 1=\beta+cT^N$. The truncations of $\alpha,\beta _ 1$ through degree $N$ are integral and congruent, by induction below $N$ and by equality at $N$. The forward implication bounds the difference of their degree-$N$ outputs by $\rho^r$. Truncation leaves that coefficient unchanged. The update from $\beta$ to $\beta _ 1$ changes the coefficient of $f(\beta)$ by exactly $c$. The linear term contributes $c$, while powers of exponent at least two acquire extra positive degree from the remaining factors. Subtract the two output differences, each bounded by $\rho^r$, to bound $c$. Dropping normalization allows a counterexample with $f=pT$, $\alpha=T$, $\beta=0$ and $r=1$ over $\mathbb Q _ p$.

The source is A2 **Formalism/TorsionNormIteration/InverseIntegralClasses/CoeffSubstAddCMulXPow.lean:16–78,99–129,142–209**. **LubinTateExample.lean:28** packages the equivalence from CoeffBound_valid and PowCongr_valid.

**The logarithmic scalar construction [Lean, read for the prime scalar; Expository for the family].** For every prime $p$, take $K=\mathbb Q _ p$, $A=\mathbb Z _ p$, $q=p$, and $\sigma=\mathrm{id}$. The residue identity over $\mathbb F _ p$ verifies the Frobenius premise. The normalized $f _ p$ satisfies $f _ p(T)-p^{-1}f _ p(T^p)=T$ by shifting indices. The inherited formal-group constructor yields $F$ with logarithm $f _ p$. Its coefficient ring is identified with $\mathbb Z _ p$ by the ring equivalence from the unit ball. For every $a\in\mathbb Z _ p$, the series $af _ p$ has defect $aT$. The supplier FunEqHom_of solves $f _ p(u _ a)=af _ p$ by formal inversion with zero constant term and applies inherited inverse integrality to the solution. Cancellation of $f _ p$ gives uniqueness.

The linear coefficient is $a$ by comparing linear terms. Applying $f _ p$ to either $u _ a(F(X,Y))$ or $F(u _ a(X),u _ a(Y))$ gives $a(f _ p(X)+f _ p(Y))$. Cancel $f _ p$ and descend by the injective coefficient map. All inner arguments have zero constant terms. The same cancellation gives $u _ a\circ u _ b=u _ {ab}$ and $F(u _ a,u _ b)=u _ {a+b}$ because their logarithms are $abf _ p$ and $(a+b)f _ p$ respectively. The scalars $0,1$ give $0,T$, so a unit $a$ gives an automorphism with inverse $u _ {a^{-1}}$.

For $a=p$, the logarithmic difference between $u _ p$ and $T^p$ is $pf _ p(T)-f _ p(T^p)=pT$. The reverse congruence with $r=1$ proves $u _ p\equiv T^p\pmod p$ in every degree. For a difference coefficient $d$ in the field, the bound $|d|\le|p|$ places $d/p$ in the unit ball, giving divisibility in the integral coefficient ring. This is the endomorphism packaged with $F$, its logarithm, its linear coefficient, and its coefficientwise congruence by lubinTateExample. See A2 **Formalism/FormalGroupLog/Statement.lean:109–135**, **Formalism/TorsionNormIteration/LubinTateExample.lean:23–31**, and **InverseIntegralClasses/IsHomOfSubstEqSmul.lean:12–75,131–269** in the latter directory.

**Intertwining by degree [Lean, read for the auxiliary lemmas; Expository for their assembly].** In the separate LTSetting, let $K$ be an ultrametric normed field, $p$ prime and $q=p^h$ with $h>0$. Require $0<|\pi|<1$, $|p|\le|\pi|$, and $|a^q-a|\le|\pi|$ for all $a\in A$. Let $e,e'\in TA[[T]]$ both have linear term $\pi T$ and reduce to $T^q$ modulo $\pi A$. For every finite list $a _ 1,\ldots,a _ s\in A$ there is a unique zero-constant series $P$ with these linear coefficients satisfying

$$
e(P)=P(e'(X _ 1),\ldots,e'(X _ s)).
$$

The solution is integral, and uniqueness holds among series over $K$. This is the contract LTLemma in A2 **Formalism/TorsionNormIteration/LTLemma.lean:13–22**.

Set $D(P)=P(e'(X _ i))-e(P)$. For integral $P$ the two terms agree modulo $\pi$. Indeed $A/\pi A$ is nonzero since $|\pi|<1$, has characteristic $p$ since $|p|\le|\pi|$, and its $q$-power Frobenius fixes coefficients by the last hypothesis. Thus both terms reduce to $\bar P(X _ i^q)=\bar P^q$. This computation works at each finite total degree. A correction $H$ homogeneous of degree $d\ge2$ affects no lower degree and changes the degree-$d$ defect by $(\pi^d-\pi)H$. In the inner substitutions only the linear terms of $e'$ can contribute to that degree. In the outer substitution the linear term contributes $\pi H$ and every other difference term contains another positive-degree factor. Start with $\sum _ i a_iX _ i$, whose defect vanishes through degree one, and take $H=D(P) _ d/(\pi-\pi^d)$. Its coefficients are integral since the denominator has norm $|\pi|$, and the numerator is divisible by $\pi$. The resulting stabilized coefficients satisfy the equation since each target coefficient uses only finitely many degrees. The first differing homogeneous part of two solutions would be killed by $\pi^d-\pi\ne0$, proving uniqueness.

With $e'=e$, the binary solution with linear part $X+Y$ gives a law. Specializing to one variable, interchanging the variables, and composing the two ternary laws gives solutions with matching linear parts, so the identity, symmetry and associativity follow by uniqueness. The inverse is determined degree by degree from $F(X,I(X))=0$, since the new coefficient enters with multiplier one. Composing unary solutions multiplies their slopes, and evaluating the law on two unary solutions adds their slopes. Both operations preserve commutation with $e$. Likewise the two binary composites in the homomorphism equation commute with $e$ and have matching slopes, proving equality. The solution of slope $\pi$ is $e$. The specified file **InverseIntegralClasses/LTLemma.lean:153–190,304–395,451–611** supplies the defect calculation, integrality, stabilization, and uniqueness. The full proposition and the group consequences here are assembled on paper.

There is no completeness assumption in either formal construction. Discreteness and unramifiedness are unnecessary in LTSetting. Over a discretely valued field with finite residue field, using a uniformizer for $\pi$ and the actual residue cardinality for $q$ gives the required coefficient Frobenius, and the residue characteristic gives $|p|\le|\pi|$. This includes the case where $p$ has valuation greater than one. Dropping the Frobenius premise allows $K=\mathbb F _ 4((t))$, $\pi=t$, $p=q=2$, $e=e'=tT+T^2$, and $a\in\mathbb F _ 4\setminus\mathbb F _ 2$. A commuting series $aT+bT^2+\cdots$ would require $(t-t^2)b=a-a^2$, impossible for integral $b$.

**Exact division level and the norm [Expository; Lean, read for the bound and witness].** Let $K$ be an ultrametric normed field, $0<|\pi|<1$, and $q\ge2$ an integer. Let $E\in K[T]$ have $E _ 0=0$, $E _ 1=\pi$, $|E _ q|=1$, and $|E _ i|\le|\pi|$ for $i\ne1,q$. For all $n\ge1$ and $x\in K$ with $|x|<1$, $E^{\circ n}(x)=0$, and $E^{\circ(n-1)}(x)\ne0$,

$$
|x|^{q^{n-1}(q-1)}=|\pi|.
$$

A2 states this as TorsionNormIter at **Formalism/TorsionNormIteration/Statement.lean:60–65**. **InverseIntegralClasses/TorsionNormIterProof.lean:13–55** proves the preliminary bounds through norm_eval_le.

Write $t=|y|\in(0,1)$ and $s=|\pi|$. Every term other than the linear and $q$-th terms has norm strictly below $st$, since the constant vanishes and $t^i<t$ for $i\ge2$. When $t^{q-1}<s$ the linear term is uniquely dominant and $|E(y)|=st$. When $t^{q-1}>s$ the $q$-th term is uniquely dominant and $|E(y)|=t^q$. At equality $|E(y)|\le st$. Therefore the ball is invariant, also at zero. The last nonzero point must be at equality, or a unique dominant term would keep the output nonzero. An earlier point with $t^{q-1}\le s$ would send the orbit to zero prematurely or strictly below the threshold. Strictly below the threshold, each further output is nonzero and remains strictly below by linear dominance. Thus all preceding steps raise the norm to the $q$-th power. The last tie proves the formula. This uses finite polynomial evaluation, and neither completeness nor a field extension norm map is required.

The separate witness torsionExample uses $E=2T+T^2$ over $\mathbb Q _ 2$. Its four polynomial coefficient conditions hold, and $E(-2)=-4+4=0$ with $|-2|=1/2$ and $-2\ne0$. For an exact level-two calculation take $x=i-1$ in $\mathbb Q _ 2(i)$ with $i^2=-1$ and the extended absolute value. Then $x^2=-2i$ and $|i|=1$, so $|x|^2=1/2$. Direct substitution gives $E(x)=-2$ and $E(E(x))=0$. This level is empty over $\mathbb Q _ 2$ itself because its norm group is $2^{\mathbb Z}$ and the formula requires $|x|=2^{-1/2}$. The level-two example in $\mathbb Q _ 2(i)$ has this norm, so the extension is ramified. This is a consequence of the norm constraint, with no ramification premise in the iteration theorem. The exactness hypothesis matters. The point $-2$ is killed by the second iterate, but its squared norm is $1/4$. The polynomial's quadratic coefficient is $1$ while the logarithmic $u _ 2$ above has quadratic coefficient $-1$. The polynomial is the doubling map of the multiplicative law $X+Y+XY$, by $1+E(T)=(1+T)^2$. See A2 **LubinTateExample.lean:33–44** and **Statement.lean:67–71** in the torsion directory.

**Consumers and classical context.** The direct consumer of funEqCongr is lubinTateExample. The shared supplier funEqHom produces an integral change of coordinate in **Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HondaFunctionalEquationOneTermType.lean:140–183** and **ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/FgFinA.lean:145–179**. Both calls use $q=l^2$ and the squared Frobenius lift, with a normalized rescaled logarithm and the height-two model as the right-hand side. The first call uses Unr, the inverse log pair, and the scaled defect for $f _ t=\epsilon^{-1}f(\epsilon T)$, with $|\epsilon|=1$ and $\epsilon=c\sigma^2(\epsilon)$. The second uses FrobField, the normalized $\lambda$ and its inverse, the two norm-one scalars and the same twisting relation for $f _ 1=\epsilon^{-1}\lambda(\epsilon T)$, plus the caller’s CompleteSpace premise. Each receives an integral $h$ and undoes the rescaling by multiplying by $\epsilon$. The earlier formal_law_exists branch instead consumes funEqGroup at **Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/CoeffSubstLgFOfDegreeOne.lean:281**. The two example declarations have no further named callers in the pinned source.

Lubin and Tate's Lemma 1 uses homogeneous corrections over the integers of a complete discretely valued field with finite residue field. In that setting their prime element and actual residue cardinality give exactly the quotient properties used in the correction argument. Their formal module construction uses uniqueness for the operations, and the polynomial division-point calculation uses Eisenstein polynomials. The general analytic evaluation and reciprocity arguments belong to the separate local-fields development. [Lubin and Tate, *Formal Complex Multiplication in Local Fields*, pp. 380–384](https://doi.org/10.2307/1970622).

**Four scopes in this section.**

| Input | Field, series, and conclusion |
| --- | --- |
| Coefficient congruence | A characteristic-zero ultrametric field with the specified lift and functional equation. For every $r\ge1$ and two integral zero-constant arguments, congruence modulo $p^r$ is equivalent before and after applying the normalized log. |
| Specified logarithm | Over $\mathbb Q _ p$ with the identity lift and $q=p$, the integral endomorphisms of the law of $f _ p$ have the displayed scalar operations. The archive packages the prime scalar. The family is its paper extension via FunEqHom. Here $f _ p$ has exponents $p^j$, while §8.4.24 uses exponents $p^{2j}$. |
| Formal intertwining | The coefficient congruence modulo $\pi$ in LTSetting is on the same unit ball as the integral coefficients of $e,e'$. The degree recursion uses a finite variable set and yields a unique solution over the given field for each integral linear part. |
| Polynomial iteration | The coefficients, evaluation point and all its iterates use the same ultrametric field and absolute value. The formula quantifies over all exact levels $n\ge1$ in the open unit ball under IsLTPoly. Here $q$ is any integer at least two. The example verifies level one in $\mathbb Q _ 2$ and level two in $\mathbb Q _ 2(i)$. |

The proofs extend to the indicated $p=2$ instances. The analytic evaluation of infinite LT series, the general formal-module construction, torsion modules and towers, and reciprocity remain separate named inputs [Lean]. The expIntegral wrapper at LubinTateExample.lean:45 also lies outside this reading. General LTLemma assembly and the exact-level equality are paper proofs here [Expository]. The source-body reading and these proofs have a same-source initial review. Independent adjudication and Lean kernel replay are pending. [Source ledger](../sources/SOURCES.md#chapter-8-8426--scalar-endomorphisms-and-the-norms-of-division-points)

**From the factorial estimate to the cyclic control.** [§8.4.27](#8427-quasi-logarithmic-translation-and-the-factorial-supply-for-formal-exponentials) gives the translation and scalar estimates. [§8.4.28](#8428-weighted-formal-exponentials-and-uniform-substitution) uses the factorial bound to construct an integral exponential factor. [§8.4.29](#8429-from-the-exact-exponential-factor-to-the-g7-coefficient-class) uses that factor to build the class witnesses, and [§8.4.30](#8430-integral-substitution-preserves-the-controlling-class) transports them through integral substitution.

### 8.4.27 Quasi-logarithmic translation and the factorial supply for formal exponentials

**Motivation [Expository].** A logarithmic coordinate can have denominators even when its differential is integral. Differentiation multiplies the coefficient in degree $d$ by $d$, which can absorb a pole at $p$. To compare two coordinates separated by $pY$, we need control in every bidegree, including the terms with several powers of $Y$. The useful denominator is the exponent of $Y$ in each term of the binomial expansion. Once the whole translation defect is divisible by $p$, it lies within the coefficient bound for the formal exponential.

**Two worked examples [Expository].** In each example the field is $\mathbb Q _ p$ with its usual norm. Write $v _ p(0)=+\infty$ and $S=X+pY$. The logarithms here are formal, with zero constant term.

1. **At $p=2$.** Take $z(X)=\log(1+X)=\sum _ {d\ge1}(-1)^{d-1}X^d/d$. The derivative is $1/(1+X)$, with coefficients $(-1)^m$ in degree $m$. In degree $2^r$, $r\ge1$, the original coefficient has valuation $-r$. For every $m\ge0$ and $k\ge1$, the coefficient of $X^mY^k$ in the defect is
   $$
   (-1)^{m+k-1}\frac{2^k}{k}\binom{m+k-1}{k-1}.
   $$
   Its exact valuation is $k-v _ 2(k)+v _ 2\binom{m+k-1}{k-1}\ge1$. Equality occurs for all $m$ at $k=1$ and at $m=0,k=2$. Every coefficient at $k=0$ vanishes. The full exponential is
   $$
   \exp(z(S)-z(X))=\frac{1+X+2Y}{1+X}
   =1+\sum _ {m\ge0}2(-1)^mX^mY.
   $$
   Thus its coefficients at $k\ge2$ vanish even where the defect itself has nonzero coefficients.

2. **At the odd prime $p=3$.** Take $P(T)=1+T+T^2$ and $z(T)=\log P(T)=\log(1-T^3)-\log(1-T)$. The identity follows from $(1-T)P(T)=1-T^3$ and the formal logarithm identity for products. The coefficient in degree $d\ge1$ is $(1-3\mathbf 1 _ {3\mid d})/d$, so the derivative coefficients are $1$ or $-2$. Both are units and $v _ 3([T^{3^r}]z)=-r$. For every $m\ge0,k\ge1$ the defect coefficient is
   $$
   (1-3\mathbf 1 _ {3\mid m+k})\frac{3^k}{k}\binom{m+k-1}{k-1}.
   $$
   Its exact valuation is $k-v _ 3(k)+v _ 3\binom{m+k-1}{k-1}\ge1$. For $k=1$ this is exactly $1$, and for $k\ge2$ it is at least $2$ because $3^{k-1}>k$. At $k=0$ the defect is zero. The full exponential is
   $$
   \frac{P(X+3Y)}{P(X)}
   =1+\bigl(3(1+2X)Y+9Y^2\bigr)\frac{1-X}{1-X^3}.
   $$
   In degree $m$ in $X$, the $Y$ coefficient is $3,3,-6$ according to $m\bmod 3=0,1,2$. The $Y^2$ coefficient is $9,-9,0$ in the same order. All higher $Y$ coefficients vanish and the $Y^0$ part is $1$. Both exponential identities use the formal identities over a characteristic-zero field, where the logarithm and exponential are inverse under substitution on series of positive order and principal units. These identities follow over $\mathbb Q$ by formal differentiation and comparison of constant terms and may then be substituted into the two-variable ring.

**Definitions.** Let $K$ be an ultrametric normed field, $p$ a prime and $\rho=|p|<1$, with natural numbers interpreted by their images in $K$. Put $\mathcal O _ K={a:|a|\le1}$. Integrality of a series means membership of every coefficient in $\mathcal O _ K$. The assertion $\operatorname{DivByMv}(p,F)$ means $|[X^mY^k]F|\le\rho$ for all $m,k\ge0$. For $p\ne0$ in $K$ this says exactly $F\in p\mathcal O _ K[[X,Y]]$ by coefficientwise division. For $p=0$ in $K$ it says $F=0$. Here a quasi-logarithm is a formal $z(T)=\sum _ {d\ge1}a _ dT^d$ with $|d a _ d|\le1$ for every $d\ge1$. The hypothesis concerns the derivative and is compatible with the unbounded poles in both examples.

**Lemma (the scalar and homogeneous bounds) [Lean, read].** For every $d\ge1$, $0\le m<d$ and $c\in K$ with $|dc|\le1$, write $k=d-m$. Then
$$
\left|c p^k\binom d m\right|\le\rho.
$$
Consequently every coefficient of $a _ d((X+pY)^d-X^d)$ has norm at most $\rho$ for every $d\ge0$ whenever the derivative of $z$ is integral.

*Proof.* Each integer has norm at most $1$, by repeated addition and the strong triangle inequality. If $p\nmid u$, Bézout gives integers $a,b$ with $ap+bu=1$. The first summand has norm less than $1$, so $|bu|=1$ and $|u|=1$. Therefore for every positive integer $n$, including when $K$ has characteristic $p$, $|n|=\rho^{v _ p(n)}$ with $0^0=1$. If $\rho=0$ then $p^k=0$ and the coefficient in the scalar bound vanishes. Otherwise put $v=v _ p(k)$. The identity $k\binom d m=d\binom{d-1}{k-1}$ gives
$$
|c|\,\left|\binom d m\right|\rho^v
=|dc|\left|\binom{d-1}{k-1}\right|\le1 .
$$
Since $p^v\le k<p^k$, we have $v<k$. The remaining factor $\rho^{k-v}$ is at most $\rho$. This is the separation of the $p$-power used in `scalar_bound`, which works with nonnegative powers throughout.

For $d=0$ the difference of powers is zero. For $d>0$, its $m=d$ term cancels $X^d$. Each remaining summand is supported at the single bidegree $(m,d-m)$ and is bounded by the scalar estimate with $c=a _ d$. The derivative coefficient in degree $d-1$ provides $|d a _ d|\le1$. The strong triangle inequality on the finite sum proves the homogeneous bound, including the coefficients outside its support. These are the steps of `term_bound`; `term_eq` moves the scalar out of each monomial. $\square$

**Theorem (quasi-logarithmic translation) [Lean, read].** For every $K,p,z$ as above,
$$
\Delta=z(X+pY)-z(X)\in p\mathcal O _ K[[X,Y]],
\qquad \Delta(X,0)=0.
$$

*Proof.* Both substituted forms have zero constant term. In each bidegree $(m,k)$ the two coefficient sums are finite, since a degree $d$ term of either substituted series is homogeneous of degree $d$. Subtract them degree by degree. The degree $d=m+k$ homogeneous bound applies if $k>0$, and for $k=0$ the terms cancel. In the archive the generic substitution API expresses each coefficient as a finitely supported sum. `quasiLogShift` combines the two sums and applies `norm_finsum_le` with `term_bound`. The constant term of $z$ cancels even if retained. The archive states the result for $z(0)=0$. $\square$

**Lemma (the exact input type of the scalar factorial supply) [Lean, read].** In addition assume characteristic zero. For every $c\in K$ with $|c|^{p-1}\le\rho$ and every $n\ge0$,
$$
\left|\frac{c^n}{n!}\right|\le1.
$$

*Proof.* Use the natural-number norm just established and the factorial bound already used in §8.4.15. Counting multiples of $p^j$ among $1,\dots,n$ gives $\nu=v _ p(n!)=\sum _ {j\ge1}\lfloor n/p^j\rfloor$, so $(p-1)\nu\le n$. The factorial is nonzero and has norm $\rho^\nu$. The hypothesis implies $|c|\le1$ since $p-1\ge1$ and $\rho<1$. Thus $|c|^n\le (|c|^{p-1})^\nu\le \rho^\nu$. This includes $n=0$. This is `Formalism.LT.ExpP.expIntegral`, forwarded by `Formalism.LT.exp_integral` to the wrapper at `LubinTateExample.lean:45`. $\square$

**Formal exponential and the actual consumer.** If $H(0)=0$ and all coefficients of $H$ have norm at most $\rho^{1/(p-1)}$, the coefficient of $\exp H$ in any multi-index $\alpha$ is
$$
[X^\alpha]\exp H=\sum _ {n=0}^{|\alpha|}\frac{[X^\alpha]H^n}{n!}.
$$
Each product in $[X^\alpha]H^n$ is bounded by $\rho^{n/(p-1)}$, so every summand after division has norm at most $1$ by the same factorial inequality. One can apply the scalar lemma directly to $H=cU$ if such a $c$ exists and $U$ is integral. The real norm bound above also works when the radius is absent from the value group. For $\Delta$ the choice $c=p$ exists, and $|p|^{p-1}\le\rho$. This is the paper composition of the two supplies, using the familiar $p$-multiple special case already used in the Dwork material.

The actual multivariable consumer in the archive is `RescaleExact_of`. Its argument `hE` is the distinct `G7.ExpIntegral`, supplied in `FinalS.lean:25,30` by the zero-weight specialization in `TopsChoicePartA.lean:446–458`. At `TopsChoicePartB.lean:423–439` the argument is the negative scaled tail $-R=-\sum _ e G _ 1(a _ e)$ after the leading monomial is removed. The proof establishes $R(0)=0$ and the coefficient bound $p^{-1/(p-1)}$ for this tail, with $|p|=p^{-1}$, before passing them to `hE`. The resulting integral factor $\exp(-R)$ is multiplied by the exponential of the distinguished leading phase. This call uses the factorial mechanism just explained. The shift-to-exponential composition above is a paper consequence. The archive call uses the G7 wrapper.

**Remarks and failure tests.**

- *Deleting the translation scale.* For every prime $p$ over $\mathbb Q _ p$ take $z(T)=T^p/p$, so $z'=T^{p-1}$. With shift $Y$ the pure $Y^p$ coefficient is $1/p$, of valuation $-1$. Even its exponential fails integrality because the defect is homogeneous of degree $p$, so its first homogeneous piece survives exponentiation unchanged.
- *Deleting derivative integrality.* Take $z(T)=T/p$ and retain the shift $pY$. The defect is $Y$, whose coefficient has valuation $0$. The exponential's $Y^p$ coefficient is $1/p!$, of valuation $-1$. Both tests apply to $p=2$.
- *Formal and analytic domains.* The shift has no completeness requirement. The inequality $|p|<1$ forces characteristic zero or $p$, since any other positive characteristic would make the image of $p$ a unit of norm $1$. In characteristic $p$ the shift is identically zero, and the ordinary factorial exponential generally cannot be formed. Even the derivative can lose all information about coefficients of $T^{pj}$. In characteristic zero, $|a _ d|\le\rho^{-v _ p(d)}$ gives at most polynomial growth in $d$. In a complete such field, $z$ therefore evaluates for $|X|<1$, and the formal identities can be evaluated when $|X|<1$ and $|Y|<1$. There the norm of $\Delta(X,Y)$ is at most $\rho |Y|<\rho^{1/(p-1)}$, by its factor $Y$ and the coefficient bound, so the scalar exponential also converges. The formal critical inequality permits equality. An analytic exponential at an element $c$ with $|c|^{p-1}=\rho$ diverges because at $n=p^r$ the term $c^n/n!$ has constant norm $\rho^{1/(p-1)}$, from the factorial count. Incomplete coefficient fields can be used throughout the formal proofs. The analytic sums in general require the completion.
- *Sources.* The shift proof and scalar supply are local proof-body readings from A2 (Levent Alpöge with Claude), SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`, in `src/Formalism/TorsionNormIteration/InverseIntegralClasses/NormNatCastOfNotDvd.lean:15–187`. The worked examples and combination of interfaces are book exposition. Dwork's splitting functions use a different input: his truncated phases use a chosen root of valuation $1/(p-1)$ and additional cancellation, as in §4(a), pp. 55–56. The shared numerical radius has the factorial interpretation above. [A2 and bibliography](../sources/SOURCES.md#ch08-quasilog-shift-sources) · [Dwork 1962](https://www.numdam.org/item/PMIHES_1962__12__5_0.pdf#page=52)

### 8.4.28 Weighted formal exponentials and uniform substitution

**Motivation.** The leading term of the uniformly scaled phase carries a specified scalar. To isolate its exponential, we need the exponential of the *negative tail* to be integral in every degree. Before scaling, the tail may have denominators growing with its degree. A weight records how much of that denominator the substituted variables can absorb. A second part of the weight pays for the factorials introduced by exponentiation. For each output monomial, the calculation only uses the input coefficients in its box of coordinatewise divisors. The scalar result of §8.4.27 supplies the integer norm identity.

**Two bivariate calculations.** We use $v(p)=1$ and $|a|=p^{-v(a)}$, with $v(0)=+\infty$. The all-orders formulas follow by multinomial expansion in the first example and by the formal exponential product proved below in the second.

1. **A weighted bound with nonintegral coefficients.** Over $\mathbb Q _ 2$ take $B=(X+XY)/2$ and coordinate weights $(2,0)$. The two nonzero coefficients satisfy $v([X]B)+2=v([XY]B)+2=1$, the critical weight at two. For $a,b,k\ge0$ the coefficient $[X^aY^b]B^k$ is $2^{-k}\binom{k}{b}$ if $a=k$ and $b\le k$, and is zero otherwise. Hence every coefficient of $B^k$ has $v([X^aY^b]B^k)+2a\ge k$. In a product of two such powers, the contributing binomial factors sum to $\binom{k+\ell}{b}$ by taking the coefficient of $Y^b$ in $(1+Y)^k(1+Y)^\ell$. This verifies the addition of the two weights even when several summands contribute. For the exponential,
   $$
   [X^aY^b]\exp B=
   \begin{cases}
   2^{-a}\binom{a}{b}/a! & 0\le b\le a,\\
   0 & b>a.
   \end{cases}
   $$
   On the first branch the weighted valuation is $s _ 2(a)+v _ 2(\binom{a}{b})$, where $s _ 2(a)$ is the binary digit sum. In particular $a=b=2^j$ gives weighted valuation $1$, while the ordinary valuation is $1-2a$. The weight-zero conclusion means a bound in the weighted coordinates. Indeed $X=4x,\ Y=y$ makes every exponential coefficient integral.

2. **A ramified, nonlinear substitution at the critical weight.** Over $K=\mathbb Q _ 3(t)$ with $t^2=3$ and $v(t)=1/2$, take
   $$
   F(U,V)=t\left(U/3+V/t+UV/(3t)\right),\qquad
   a _ U=3(X+XY),\qquad a _ V=tY.
   $$
   With source weights $(1,1/2)$, the three nonzero coefficients of $F$ have respective valuations $-1/2,0,-1$. Adding the source coordinate weight gives $1/2$ in all three cases. The target coordinate weights are $(0,0)$. The two entries $a _ U,a _ V$ have zero constants and coefficient valuations at least $1,1/2$, respectively. The substitution gives $B=F(a _ U,a _ V)=t(X+Y+2XY+XY^2)$. Its mixed coefficient at $(1,1)$ receives two contributions, each equal to $t$. For arbitrary $a,b\ge0$,
   $$
   [X^aY^b]\exp B
     =\sum _ {\substack{i,j,u,z\ge0\\ i+u+z=a\\ j+u+2z=b}}
       \frac{2^u t^{i+j+u+z}}{i!\,j!\,u!\,z!}.
   $$
   This is the finite product of the four exponential coefficient formulas at that bidegree. Each summand has valuation $(s _ 3(i)+s _ 3(j)+s _ 3(u)+s _ 3(z))/2$, since $2$ is a unit. Thus all coefficients are integral. For instance the coefficient at $(1,1)$ is $2t+3$, of valuation $1/2$. On the $Y$-axis the coefficient at every $(0,3^j)$ has valuation $1/2$. These formulas apply on every box.

**Definitions.** Let $K$ be an ultrametric normed field and let $I$ be any set. Multi-indices are finitely supported maps $n:I\to\mathbb N$. Write $[X^n]f$ for a coefficient, $|n|=\sum _ i n _ i$, and $D _ r(n)=\sum _ i n _ i r _ i$ for real coordinate weights $r:I\to\mathbb R$. The box $[0,\kappa]$ consists of $n$ with $n _ i\le\kappa _ i$ for every $i$. It is finite, with cardinality $\prod _ {i\in\operatorname{supp}\kappa}(\kappa _ i+1)$, even when $I$ is infinite. For a real base $b>0$ say that $f$ has weight at least $w$ on the box when
$$
 |[X^n]f|\le b^{w-D _ r(n)}\qquad(n\le\kappa).
$$
Use $W _ b(r,w;\kappa)$ for this condition and $W _ b(r,w)$ for the condition at every index. These series are coefficient families indexed by finitely supported multi-indices, with the Cauchy product. The archive names the coefficient predicate <code>MonoWtGe</code>, the boxed condition <code>WtGeLe</code>, and the global condition <code>WtGe</code>. With $b<1$, increasing $w$ strengthens the bound. The weighted size of a single coefficient is $|[X^n]f|b^{D _ r(n)}$. At $r=0$ and $w=0$ the global condition is coefficientwise integrality.

**Lemma (products and powers on a box) [Lean, read].** For $b>0$, any $I,r,\kappa$, and real $w _ 1,w _ 2$, the product of $f\in W _ b(r,w _ 1;\kappa)$ and $g\in W _ b(r,w _ 2;\kappa)$ belongs to $W _ b(r,w _ 1+w _ 2;\kappa)$. In particular if $f\in W _ b(r,w;\kappa)$, then $f^k\in W _ b(r,kw;\kappa)$ for every $k\ge0$. For a finite family with one common box and possibly different factor weights, the product has weight at least their sum. The same rule holds globally.

*Proof.* The coefficient at $n$ is the finite Cauchy sum over pairs $\alpha+\beta=n$. Both indices are coordinatewise at most $n$, so both weight hypotheses apply when $n\le\kappa$. The product of their bounds is
$$
 b^{w _ 1-D _ r(\alpha)}b^{w _ 2-D _ r(\beta)}
 =b^{w _ 1+w _ 2-D _ r(n)}.
$$
The ultrametric inequality preserves this same bound under finite summation. For the unit, $D _ r(0)=0$ and only its constant coefficient is nonzero, of norm $1$. This proves the empty-product case, and induction using the two-factor result proves the power and finite-product claims. All coefficient arguments use $b>0$ alone. [Source record](../sources/SOURCES.md#ch08-weighted-exp-sources)

**Theorem (formal exponential on a box) [Lean, read].** Suppose $K$ has characteristic zero, $p$ is prime, and $\rho=|p|<1$. Let $I,r,\kappa$ be arbitrary and set $w _ p=1/(p-1)$. If $B(0)=0$ and $B\in W _ \rho(r,w _ p;\kappa)$, then
$$
 \exp B\in W _ \rho(r,0;\kappa).
$$
If the input weight condition holds at every index, so does the conclusion.

*Proof.* Characteristic zero gives $\rho>0$ and makes each factorial invertible. At a fixed $n$, only $0\le k\le |n|$ can contribute to the coefficient of $\exp B$. In a nonzero Cauchy term of $B^k$, each of the $k$ indices has positive degree and the degrees sum to $|n|$. Thus the formal substitution of $B$ into the rational exponential has coefficient
$$
 [X^n]\exp B=\sum _ {k=0}^{|n|}\frac{[X^n]B^k}{k!}.
$$
Within a nonzero summand, every index contributing to $[X^n]B^k$ lies in $[0,n]$. This permits the boxed hypothesis even for an infinite set of variables.

Use the integer norm identity $|m|=\rho^{v _ p(m)}$ for positive $m$. The factorization of $m$ into its $p$-power and a prime-to-$p$ part gives the identity with the prime-to-$p$ part of norm one, by the integer unit argument in §8.4.27. Legendre's count, in the digit-sum form used by the archive, is
$$
 v _ p(k!)=\sum _ {j\ge1}\lfloor k/p^j\rfloor
        =\frac{k-s _ p(k)}{p-1}.
$$
The first equality counts multiples of successive powers of $p$ and the second sums the geometric progressions for the base-$p$ digits of $k$. The identities include $k=0$ with $s _ p(0)=0$. By the power lemma and the norm of $1/k!$,
$$
 \left|\frac{[X^n]B^k}{k!}\right|
 \le \rho^{kw _ p-v _ p(k!)-D _ r(n)}
 =\rho^{s _ p(k)/(p-1)-D _ r(n)}
 \le \rho^{-D _ r(n)}.
$$
The last inequality uses $0<\rho<1$. The budget pays $k/(p-1)$ across the $k$ factors, and the factorial spends $(k-s _ p(k))/(p-1)$, leaving exactly the digit-sum surplus in the *bound*. The archive uses the weaker inequality $v _ p(k!)\le k/(p-1)$ at the final step. The finite ultrametric sum gives the claimed bound. For a global hypothesis take $\kappa=n$ for each $n$. [Source record](../sources/SOURCES.md#ch08-weighted-exp-sources)

**Theorem (uniform substitution) [Lean, read].** Let $K$ be an ultrametric normed field and $0<b<1$. Let $S$ be a finite set of source variables and let $I$ be any set of target variables. Let $r:S\to\mathbb R$ and $s:I\to\mathbb R$. Suppose $F\in W _ b(r,w)$ and each replacement $a _ i$, $i\in S$, has zero constant coefficient and belongs to $W _ b(s,r _ i)$. Then $F(a)\in W _ b(s,w)$.

*Proof.* For an outer multi-index $d$ put $a^d=\prod _ {i\in S}a _ i^{d _ i}$. The product lemma puts $a^d$ in $W _ b(s,D _ r(d))$. If $[X^n]a^d\ne0$ then $|d|\le |n|$ by the positive degree of all contributing factors. Since $S$ is finite, there are only finitely many such $d$. Therefore
$$
 [X^n]F(a)=\sum _ {|d|\le |n|}[U^d]F\,[X^n]a^d.
$$
On each term the two weight estimates multiply to
$$
 b^{w-D _ r(d)}b^{D _ r(d)-D _ s(n)}=b^{w-D _ s(n)}.
$$
The inner weights cancel the outer coordinate discount before the summation. The ultrametric inequality now gives the asserted weight at every $n$. In the archive this uses global products and powers, followed by the finite-support substitution formula. The proof uses positivity of the base in the weight calculation. The declared interface also requires $b<1$. With infinitely many source variables, further finiteness of the replacement family can be necessary: sending every $U _ i$ to the same $X$ in $\sum _ i U _ i$ would give infinitely many contributions at $X$. [Source record](../sources/SOURCES.md#ch08-weighted-exp-sources)

**Application (the negative tail in <code>RescaleExact_of</code>) [Lean, read].** Let $K$ be a characteristic-zero ultrametric normed field, $p$ prime, $|p|=\rho=p^{-1}$, and $\varpi\in K$ with $\varpi^{p^2-1}=p$. Put $q=p^2$ and $u=1/(q-1)$, so $|\varpi|=\rho^u$. Let $E$ be finite and $|c|,|c'|\le1$. The source phase $G _ {\rm ser}=cA-c'A^{\rm op}$ is a series in $U,W$. The term of $A$ indexed by $0\le i\le j$ is $p^{-(i+j+1)}U^{q^i}W^{pq^j}$. In $A^{\rm op}$ the variables exchange roles. These formulas give exactly the two coefficient supports because $q>1$. The $(0,0)$ term in each orientation gives the leading phase $(cUW^p-c'WU^p)/p$. Let $G _ 1$ be the remainder after subtracting it.

For the term indexed by $(i,j)$, its valuation plus its coordinate weight for $(u,u)$ equals
$$
 L(i,j)=\frac{q^i+pq^j}{q-1}-(i+j+1),
$$
before multiplication by $c$ or $c'$. The case $j=0$ forces $i=0$ and gives $L(0,0)=w _ p-1$. At $j\ge1$ the minimum is $L(0,1)=w _ p+p-2$. In fact
$$
 L(i,j)-L(0,1)
  =\frac{q^i-1}{q-1}-i
    +pq\,\frac{q^{j-1}-1}{q-1}-(j-1)\ \ge\ 0
$$
because each geometric quotient with exponent $d$ is at least $d$ for $d\ge0$. This is the numerical <code>ValTable</code> bound used to produce <code>weight_ge_g_one</code>. Multiplication by $c,c'$ preserves the bound and the ultrametric inequality does so for their difference. Hence $G _ 1\in W _ \rho((u,u),w _ p)$, and $G _ 1(0)=0$ by its support.

For $e\in E$ substitute $a _ e=(\varpi X _ e,\varpi Y _ e)$, where $(X _ e,Y _ e)$ denotes the variables tagged by $(\mathrm{false},e),(\mathrm{true},e)$. Each entry has zero constant term and weight $u$ with target weights zero, so the uniform substitution theorem gives $G _ 1(a _ e)\in W _ \rho(0,w _ p)$. For
$$
 R=\sum _ {e\in E}G _ 1(a _ e),\qquad
 H=\sum _ {e\in E}(cX _ eY _ e^p-c'Y _ eX _ e^p),
$$
we have $R(0)=0$ and $-R\in W _ \rho(0,w _ p)$ by the finite ultrametric sum and invariance of the norm under negation. The leading monomials scale by $\varpi^{p+1}$, giving $G _ {\rm tot}=(\varpi^{p+1}/p)H+R$. The archive's argument to <code>hE</code> is precisely $-R$. The <code>exp_integral</code> producer takes $r=0$ and $\kappa=n$ separately for every requested coefficient of $\exp(-R)$. Normalization turns $\rho^{w _ p}$ into $p^{-w _ p}$ on input, and the output bound at $n$ is $1$. Thus $V=\exp(-R)$ is integral.

For any two zero-constant series $C,D$, one has $\exp(C+D)=\exp(C)\exp(D)$. Indeed at a given degree $N$ the binomial theorem with $\binom{k}{i}/k!=1/(i!(k-i)!)$ replaces the sum over $k\le N$ by the sum over $i+j\le N$. That is also the coefficient of the product, since $C^iD^j$ starts in degree $i+j$. Applying this to the negative leading phase and $-R$ gives
$$
 \exp(-G _ {\rm tot})=\exp\!\left(-(\varpi^{p+1}/p)H\right)V.
$$
This is the identity and integral witness returned by <code>RescaleExact_of</code>. Here $H$ is <code>hh1</code> and the sum of the substituted <code>Gser</code> phases is <code>Gtot</code>. The separate constant-term argument is essential because positive weight alone allows a small nonzero constant. The leading exponential is kept as a factor with its explicit scalar. The critical weight is used on the tail.

For a nonzero instance of the actual phase, take $p=3$, $E$ a singleton, $(c,c')=(1,0)$, and $K=\mathbb Q _ 3(\varpi)$ with $\varpi^8=3$. The Eisenstein polynomial $T^8-3$ gives this extension with its extended norm; the linear degree-one-in-$X$ slice is supported by $i=0$. At $(1,27)$ the tail has the unique contribution $\varpi^{28}/9=\varpi^{12}$. Since every tail monomial is divisible by $X$, $[XY^{27}]V=-\varpi^{12}$ and $V(0)=1$. In that bidegree the leading exponential contributes zero and the product contributes $-\varpi^{12}$. This witnesses a nonzero mixed tail and an integral factor different from $1$. At $p=2$ with the same singleton and coefficients and with $\varpi^3=2$, the corresponding tail term at $(1,8)$ is $\varpi^9/4=2$, attaining $w _ 2=1$. If $E$ is empty, both phase terms vanish and the formula gives $V=1$. [Source record](../sources/SOURCES.md#ch08-weighted-exp-sources)

**Remarks and failure tests.**

- *What the box bounds.* In the first example, adding $2^{-M}X^{A+1}$ for any integer $M$ leaves all coefficients on a box with first corner coordinate $A$ unchanged, in both the phase and its formal exponential. Every product that uses this new term has $X$-degree at least $A+1$. This illustrates why bounds outside the box play no role.

- *Below the critical budget.* For any prime $p$, the mixed phase $B=XY$ over $\mathbb Q _ p$ has zero constant and weight zero for zero coordinate weights, but $[X^pY^p]\exp B=1/p!$ has valuation $-1$. More generally, for any real $w<w _ p$, choose rational $h$ with $\max(0,w)<h<w _ p$, write $h=a/e$, and take $\gamma=\eta^a$ in $\mathbb Q _ p(\eta)$ with $\eta^e=p$. The phase $\gamma XY$ meets budget $w$. In bidegree $(k,k)$ for $k=p^j$, its exponential coefficient has valuation $k(h-w _ p)+w _ p<0$ for all sufficiently large $j$. This proves sharpness of the threshold uniformly over the allowed fields, and gives a failure on the finite box with corner $(k,k)$.
- *Dropping the zero constant.* Over $\mathbb Q _ 2$ with zero coordinate weights, $B=2(1+XY)$ still meets the critical budget. In the attempted formal substitution defining $\exp B$, the constant coefficient would receive the nonzero term $2^k/k!$ for every $k$. Consequently the defining coefficient family fails the finite-support requirement. This is a failure of the formal substitution hypothesis.
- *Formal sums and analytic evaluation.* The proofs above require neither completeness nor a point of evaluation. For finite $I$ over a complete $K$, the exponential's bound gives convergence as a series in the variables on every polydisk with $|x _ i|\le\lambda\rho^{r _ i}$ for some $0<\lambda<1$, provided the global input bound holds. Each degree-$N$ term is at most $\lambda^N$ and there are finitely many terms of bounded degree. The zero-constant input also gives $|B(x)|\le\lambda\rho^{w _ p}$ on that polydisk, inside the scalar exponential's convergence disk. At the boundary the formal estimate by itself gives no decay. In the first example, at $X=4$, $Y=0$, the terms with $a=2^j$ have valuation $1$. The scalar critical divergence and the quasi-logarithm's two open unit-disk conditions belong to §8.4.27.
- *Reading status.* The general weight proofs and the G7 application follow the named bodies in A2 (Levent Alpöge with Claude; SHA-256 <code>9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc</code>). The all-orders examples, the sharpness argument across ramified fields, and the polydisk estimate are textbook proofs. The local reading label records comparison with the source bodies. In Dwork's original §4(a), the choice of a root with valuation $1/(p-1)$ in (4.1) and the Artin–Hasse factorization in Lemma 4.1 serve the splitting-function construction. The present weighted box and substitution estimates are the A2 argument. [Source and reading record](../sources/SOURCES.md#ch08-weighted-exp-sources) · [Dwork 1962, pp. 55–56](https://www.numdam.org/item/PMIHES_1962__12__5_0.pdf#page=52)

### 8.4.29 From the exact exponential factor to the G7 coefficient class

**Motivation.** The factorization in [§8.4.28](#8428-weighted-formal-exponentials-and-uniform-substitution) isolates the potentially nonintegral exponential of a leading phase. A class representation keeps track of its denominators using powers of a specified controlling series. Multiplying by the integral tail changes the integral coefficient series in the representation. The controlling series and all its prescribed powers stay fixed.

**Two calculations in the original phase.** Let $E$ be a singleton and write its two variables as $X,Y$. Work in $K=\mathbb Q _ p(\varpi)$ with $\varpi^{p^2-1}=p$. The polynomial $T^{p^2-1}-p$ is Eisenstein, so this is a finite extension of $\mathbb Q _ p$ with the extended normalized norm and $v(\varpi)=1/(p^2-1)$, where $v(p)=1$. Use $p=2, (c,c')=(1,1)$ and $p=3, (c,c')=(1,2)$. In each case both scalars are units. Put $q=p^2$, and compute on the coordinatewise box with corner $(q+1,p^3+p)$, taking the coefficient at the corner. Terms outside that box cannot feed this coefficient through products or powers.

At scale $1$, on this box the negative phase $-G _ {\rm tot}$ has exactly four terms. Write the leading part as $LX Y^p+M X^pY$ and the negative tail as $T X Y^{p^3}+S X^qY^{p^3}$, where
$$
 L=-c/p,\qquad M=c'/p,\qquad T=-c/p^2,\qquad S=-c/p^3.
$$
In the orientation $X^{q^i}Y^{p q^j}$ the possible pairs are $(0,0),(0,1),(1,1)$. In the exchanged orientation only $(0,0)$ survives on the box, since $p^3>q+1$. The exchanged tail is present in the full series. At its first point $(p^3,1)$ the exponential of the negative tail has coefficient $c'/p^2$ before scaling and $c'\varpi^{p^3+1}/p^2$ after scaling. In that coefficient two tail factors cannot occur because each has positive $Y$-degree.

Write $F _ 1=\exp(LXY^p+MX^pY)$ and let $V _ 1$ be the exponential of the negative tail at scale $1$. The coefficient of $F _ 1$ at $(a+pb,pa+b)$ is $L^a M^b/(a!b!)$ for nonnegative $a,b$. The two equations determine $a,b$ uniquely because $p^2-1\ne 0$. The only tail indices contributing to $F _ 1V _ 1$ at the corner are $0$, $(1,p^3)$ and $(q,p^3)$, since $2p^3>p^3+p$. For those three indices the leading exponent pairs $(a,b)$ are respectively $(q+1,0)$, $(0,p)$ and $(1,0)$. Thus the three Cauchy terms give
$$
 [X^{q+1}Y^{p^3+p}](F _ 1V _ 1)
   = \frac{L^{q+1}}{(q+1)!}+\frac{M^p}{p!}T+LS.
$$
Scaling both variables by $\varpi$ multiplies each contributing coefficient by $\varpi$ to its total degree, so all three terms at the corner acquire the same factor $\varpi^{q+1+p^3+p}$. This argument computes the same coefficient in the actual $F _ \varpi V _ \varpi$, where $V _ \varpi$ is the integral witness of §8.4.28.

1. **At two.** The corner is $(5,10)$, of degree $15$. The three terms at scale $1$ are $-1/3840$, $-1/32$ and $1/16$, giving $119/3840$. Since $\varpi^3=2$, scale $\varpi$ multiplies the coefficient by $32$. The three contributions become $-1/120,-1,2$, giving $119/120$. The first tail coefficient of $V _ \varpi$ is $-\varpi^9/4=-2$ and the next is $-\varpi^{12}/8=-2$. The negative tail itself has first coefficient of valuation $1=1/(p-1)$, the critical boundary in the inherited estimate. The exchanged first tail coefficient of $V _ \varpi$ is $2$.
2. **At three.** The corner is $(10,30)$, of degree $40$. At scale $1$ the terms are $1/(3^{10}10!)$, $-4/729$ and $1/81$. Their sum is $1/(3^{10}10!)+5/729$. Since $\varpi^8=3$, scale $\varpi$ multiplies by $243$. The terms become $1/(3^5 10!),-4/3,3$, giving $1/(3^5 10!)+5/3$. The first two forward tail coefficients of $V _ \varpi$ are $-\varpi^{12}$ and $-\varpi^{12}$, since $\varpi^{28}/9=\varpi^{36}/27=\varpi^{12}$. The exchanged first tail coefficient is $2\varpi^{12}$. The corner coefficient has valuation $-9$, since $v _ 3(10!)=4$ and $v _ 3(5/3)=-1$. Thus the full scaled exponential can have a nonintegral coefficient even though its tail factor is integral.

**Definitions.** Let $K$ be an ultrametric normed field and $I$ a variable set. Denote by $[n]F$ the coefficient at the finitely supported multi-index $n$, by $|n|$ its total degree, and by $F(0)$ its constant coefficient. A series is integral when $|[n]F|\le1$ for all $n$. Write $F\in\mathcal C _ {\pi}(H)$ for the archive's <code>InClass</code>. By definition there is a single sequence $(U _ i) _ {i\ge0}$ of integral series such that for every $n$,
$$
 [n]F=\sum _ {i=0}^{|n|}(\pi^i)^{-1}[n](H^i U _ i).
$$
Here $\pi\in K$ is an arbitrary denominator parameter for the class definition and the multiplication lemma. The displayed inverse uses the field convention $0^{-1}=0$ if needed, with $\pi^0=1$. The G7 exponential and rescaling use $\pi=p$. The condition with control $H=0$ is exactly integrality, since only $U _ 0$ contributes. Thus the archive's multiplication step pairs a class with control $H$ with the class of control $0$.

Define $\operatorname{Low}(m)$ to consist of series whose coefficients of degree strictly less than $m$ vanish. Define the finite partial sum
$$
 C _ m(\pi,H,U)=\sum _ {i=0}^{m-1}(\pi^i)^{-1} H^i U _ i .
$$
For $m=0$ this is the empty sum and $\operatorname{Low}(0)$ contains every series.

**Lemma (finite class truncations) [Lean, read].** If $H(0)=0$, the class condition is equivalent to the existence of a sequence of integral $U _ i$ such that $F-C _ m(\pi,H,U)\in\operatorname{Low}(m)$ for every $m$.

*Proof.* In the coefficient of a product at $n$, the pairs of indices $d+e=n$ form a finite set, with both supports contained in the support of $n$. If the factors are in $\operatorname{Low}(a)$ and $\operatorname{Low}(b)$ and $|n|<a+b$, each pair has $|d|<a$ or $|e|<b$. Every summand vanishes. Taking $H\in\operatorname{Low}(1)$ and inducting on $i$ gives $H^i U _ i\in\operatorname{Low}(i)$. Consequently, in degree $|n|<m$, extending the defining sum from $i\le|n|$ to $i<m$ adds only zeros. Conversely take $m=|n|+1$ and extract the coefficient at $n$. Both directions keep the same sequence of witnesses. [Source record](../sources/SOURCES.md#ch08-class-rescale-sources)

**Lemma (class multiplication) [Lean, read].** For any such $K,I,\pi$, let $H(0)=0$, let $V$ be integral, and let $F\in\mathcal C _ {\pi}(H)$. Then $FV\in\mathcal C _ {\pi}(H)$.

*Proof.* Use the original controls $U _ i$ and set $W _ i=U _ iV$. For each $n$ the coefficient of $W _ i$ is $\sum _ {d+e=n}[d]U _ i[e]V$. Every summand has norm at most one, and the finite ultrametric sum has norm at most one. This pays the integral-witness condition for each $i$, even when $F$ has coefficients of norm greater than one. Distributivity in the finite sum gives
$$
 FV-C _ m(\pi,H,W)=(F-C _ m(\pi,H,U))V.
$$
For $|n|<m$ each $d+e=n$ has $|d|\le |n|<m$, so the coefficient of the first factor on the right is zero at $d$. The error remains in $\operatorname{Low}(m)$. The truncation lemma, with $m=|n|+1$ at the requested index, gives exactly
$$
 [n](FV)=\sum _ {i=0}^{|n|}(\pi^i)^{-1}[n](H^i W _ i).
$$
This is the proof behind <code>class_multiplication</code>. Its use of $H(0)=0$ is the truncation equivalence. Its use of $V$ is both the integral Cauchy product and multiplication of the error by a series in $\operatorname{Low}(0)$. The constant coefficient of $V$ may be nonzero. [Source record](../sources/SOURCES.md#ch08-class-rescale-sources)

**Lemma (the leading exponential enters the class) [Lean, read].** Suppose $K$ also has characteristic zero, $p$ is prime, $|p|=p^{-1}$, and $\varpi^{p^2-1}=p$. For any variable set and any $H$ with $H(0)=0$, put $\lambda=\varpi^{p+1}/p$. Then $F _ \varpi=\exp(-\lambda H)$ belongs to $\mathcal C _ p(H)$.

*Proof.* For each $i$ use the constant series with value
$$
 u _ i=(-1)^i\frac{\varpi^{(p+1)i}}{i!}.
$$
For a nonzero element use $v(z)=-\log _ p|z|$, with $v(0)=+\infty$. The root equation gives $v(\varpi)=1/(p^2-1)$. The integer norm identity of §8.4.28 gives $v(i!)=v _ p(i!)$. By the digit-sum formula used in <code>pi_factorial</code>,
$$
 v(u _ i)=\frac{i}{p-1}-\frac{i-s _ p(i)}{p-1}=\frac{s _ p(i)}{p-1}\ge0 .
$$
This includes $u _ 0=1$ and $p=2$. Thus the coefficients of the constant series are integral at $n=0$ by the estimate and at $n\ne0$ by vanishing. The phase $-\lambda H$ has zero constant. Its exponential at $n$ is the finite sum over $0\le i\le |n|$ from <code>coeff_mvExp</code>: phase powers of larger index start above degree $|n|$. In the allowed range,
$$
 \frac{[n](-\lambda H)^i}{i!}=p^{-i}[n](H^i u _ i)
$$
because $(-\lambda)^i=(-1)^i\varpi^{(p+1)i}/p^i$. Substitution into the finite sum gives the defining class formula. The scalar factorial estimate pays for $\varpi^{p+1}$ raised to the $i$th power. The factor $p^{-i}$ is recorded explicitly in the class. [Source record](../sources/SOURCES.md#ch08-class-rescale-sources)

**Theorem (the G7 rescaling core) [Lean, read].** Let $K$ be a characteristic-zero ultrametric normed field, $E$ a finite index type, $p$ prime, $|p|=p^{-1}$, $\varpi^{p^2-1}=p$, and $|c|,|c'|\le1$. For variables $X _ e,Y _ e$ indexed by the two Boolean tags, set
$$
 H=\sum _ {e\in E}(cX _ eY _ e^p-c'X _ e^pY _ e),\qquad
 G _ {\rm tot}=\sum _ {e\in E}G _ {\rm ser}(\varpi X _ e,\varpi Y _ e),
$$
where
$$
 G _ {\rm ser}(U,W)=\sum _ {0\le i\le j}
 \frac{cU^{q^i}W^{p q^j}-c'U^{p q^j}W^{q^i}}{p^{i+j+1}},
 \qquad q=p^2.
$$
Then $\exp(-G _ {\rm tot})\in\mathcal C _ p(H)$, with $H$ the archive's <code>hh1</code>.

*Proof.* Invoke the exact factorization from §8.4.28 with these parameters. Writing $R=G _ {\rm tot}-\lambda H$, its witness is $V=\exp(-R)$, and it supplies integrality of $V$ and $\exp(-G _ {\rm tot})=F _ \varpi V$. The proof of that factorization supplies $R(0)=0$, the condition for forming $V$, so $V(0)=1$. Independently $H(0)=0$ because each monomial in both orientations has positive degree. This is <code>constant_coeff_hh_zero</code>. Apply the leading-exponential lemma using $H(0)=0$, then the multiplication lemma with the very same $V$ from the exact factorization. Equivalently the resulting controls are $W _ i=u _ i V$ at every $i$ and the class identity at $n$ uses precisely $i=0,\ldots,|n|$. The inherited non-strict tail estimate includes the critical case $p=2$. The empty $E$ case has $H=G _ {\rm tot}=0$ and $V=1$. [Source record](../sources/SOURCES.md#ch08-class-rescale-sources)

At the corner of either calculation, the three contributions to the resulting class sum occur at indices $i=q+1,p,1$, respectively. Indeed $[0]V=1$, and the only two other nonzero coefficients of $V$ on that box occur at the two forward tail indices. After multiplying by $p^{-i}u _ i$, the coefficient of $H^i$ at the complementary index is exactly the corresponding leading exponential coefficient computed above. In the example at two, $\lambda=1$, yet the $i=5$ class summand still has a denominator from $5!$. The integral control $u _ 5=-2^5/5!$ and the denominator $2^5$ account for it separately.

**Remarks.**

- *Failures of the hypotheses.* Over $\mathbb Q _ p$ take $H=X$, $F=1$ and $V=1/p$. The constant term of any member of $\mathcal C _ p(H)$ is $[0]U _ 0$ and is integral. The product has constant $1/p$ and cannot belong to the class. For the role of zero constant in the proof, take $H=1, F=1, U _ 0=U _ 1=1, U _ i=0$ for $i\ge2$. These witnesses satisfy the coefficient definition. At $m=2$, the constant of $F-C _ 2$ is $-1/p$, so the truncation condition for these witnesses fails. With $V=X$, the attempted witnesses $U _ iV$ give $1+1/p$ for the coefficient of $X$ instead of $1$. This example concerns witness transport. In the exponential step the same $H=1$ gives a nonzero constant phase and every power contributes to the constant coefficient, so the finite formal exponential extraction used by the proof fails.
- *The first downstream call.* In <code>FinalS.lean:23–31</code>, <code>valTable</code> and <code>expIntegral</code> feed <code>rescaleExact</code>, and <code>rescaleExact</code>, <code>classExp</code>, <code>classMul</code> feed <code>rescaleCore</code>. In <code>TheoremSFromKOneOf.lean:712–717</code>, put $E=\mathrm{EV}(\nu,r _ 0,r _ 1)=\mathrm{Fin}(\nu)\times\mathrm{Fin}(r _ 0)\times\mathrm{Fin}(r _ 1)$. With $\psi(x)=\varpi X _ x$ and $\phi=\mathrm{sSub}(om,oms,\mu)$, the preceding rewrite puts the substituted product in the form $(\exp(-G _ {\rm tot})\,U(\psi))(\phi)$. Line 715 calls <code>h1</code> on this $E$ with the original $p,c,c',\varpi$ and norm hypotheses. Line 716 multiplies its output by the additional integral $U(\psi)$ using <code>h4</code>, a second call to class multiplication. Line 717 uses <code>h2</code> to substitute $\phi$. The later control adjustment to <code>hhS</code> is a named boundary. [Source record](../sources/SOURCES.md#ch08-class-rescale-sources)
- *Reading and attribution.* The class and production proofs are from the pinned Alpöge–Claude archive A2. The factorial and power-series coefficient infrastructure is Mathlib's. The two exact mixed-coefficient calculations and the failure tests are textbook contributions. Dwork's splitting-function construction on printed pp. 55–56 uses the critical root valuation and an Artin–Hasse factorization. The class witnesses above are specific to the archive's argument. The reading label records local proof comparison. Lean kernel verification, independent review of this section and peer review are separate. [Source record](../sources/SOURCES.md#ch08-class-rescale-sources) · [Dwork 1962, pp. 55–56](https://www.numdam.org/item/PMIHES_1962__12__5_0.pdf#page=52)

### 8.4.30 Integral substitution preserves the controlling class

**Motivation.** The class in [§8.4.29](#8429-from-the-exact-exponential-factor-to-the-g7-coefficient-class) records possible denominators of $F$ in powers of a control $H$. The coordinate change in Theorem S acts on both $F$ and $H$. We need the same denominator parameter and one sequence of integral coefficient series that works in every target degree. The images of the original witnesses must be integral, and the error left by each finite class sum must still begin in the required degree after substitution.

**Two worked examples.** Use the normalized $2$-adic norm on $K=\mathbb Q _ 2$ and denominator parameter $2$. A polynomial identity $F=\sum _ i 2^{-i}H^iU _ i$ with finitely many nonzero integral $U _ i$ proves membership in the original class when $H(0)=0$. At any index of degree $N$, the layers with $i>N$ start too high to contribute. The examples give all-degree witnesses for the local class.

1. **One variable into two.** Start with $H=X$, $U _ 0=1+X^2$, $U _ 1=U _ 2=1+X$, $U _ 3=1$, and $U _ i=0$ for $i\ge4$. The four contributions are $1+X^2$, $(X+X^2)/2$, $(X^2+X^3)/4$, and $X^3/8$. Thus $F=1+X/2+7X^2/4+3X^3/8$. Send $X$ to $L=A+B+AB$. The new control is $L$, and the transported witnesses are $1+L^2,1+L,1+L,1$ followed by zeros. Their coefficients are integers. In degree two, $[AB]L=1$, $[AB]L^2=2$, and $[AB]L^3=0$. The first three layers contribute $2,3/2,1/2$, giving $4$. Using $F$ directly gives $1/2+(7/4)2=4$. The source error after keeping layers $0,1,2$ is $X^3/8$. Its image $L^3/8$ gives zero at $AB$ and contributes $3/8$ at $A^2B$. At that index $[A^2B]L^2=2$ from $2A(AB)$, and $[A^2B]L^3=3$ from the three placements of $B$ among the linear factors. The direct coefficient is $(7/4)2+(3/8)3=37/8$. The four layers give $2,1,5/4,3/8$, with the same sum.
2. **Two variables into one.** Start with $H=X+Y+XY$, $U _ 0=1+XY$, $U _ 1=1+Y$, $U _ 2=1+X$, and $U _ i=0$ for $i\ge3$. Take $F=U _ 0+HU _ 1/2+H^2U _ 2/4$. In the source, $[XY]H^2=2$ from the two orders of multiplying $X,Y$, so $[XY]F=1+2/2+2/4=5/2$. Send $X$ to $T+T^2$ and $Y$ to $T-T^2$. Then $XY$ goes to $T^2-T^4$, and the control goes to $H'=2T+T^2-T^4$. The witnesses go to $1+T^2-T^4,1+T-T^2,1+T+T^2$ followed by zeros. The coefficient of $T^2$ in $H'U' _ 1$ is $1+2=3$, and in $(H')^2U' _ 2$ it is $4$. The three layers give $1+3/2+4/4=7/2$. Directly from the source only $X,Y,X^2,XY,Y^2$ can feed $T^2$. Their coefficients are $1/2,1/2,1/4,5/2,3/4$, and their substitution coefficients at $T^2$ are $1,-1,1,1,1$, giving $7/2$ again. At $T^3$ the first layer gives zero. The second gives $(1-2)/2$ and the third gives $(4+4)/4$, where the two fours come from the cross term of $(H')^2$ and the linear term of $U' _ 2$. The sum is $3/2$. The original error $H^2U _ 2/4$ after keeping layers $0,1$ contributes zero in degrees zero and one and contributes $1$ at $T^2$, its first allowed degree.

**Definitions.** A series on a variable set $I$ has a coefficient $[e]G$ at each finitely supported function $e:I\to\mathbb N$. Write $|e|=\sum _ {x\in I}e(x)$. A series is integral if every coefficient belongs to the norm unit ball. For $\pi\in K$ the archive's $F\in\mathcal C _ \pi(H)$ means that there exists one sequence $(U _ i) _ {i\ge0}$ of integral series with
$$
 [e]F=\sum _ {i=0}^{|e|}(\pi^i)^{-1}[e](H^iU _ i)
 \quad\text{for every }e .
$$
The field inverse is totalized, so $0^{-1}=0$ and $\pi^0=1$ even when $\pi=0$. Let $\operatorname{Low}(m)$ mean that coefficients in degrees strictly less than $m$ vanish, and let $\tau _ m$ retain exactly those coefficients. The class sum is $C _ m(\pi,H,U)=\sum _ {0\le i<m}(\pi^i)^{-1}H^iU _ i$. By [§8.4.29](#8429-from-the-exact-exponential-factor-to-the-g7-coefficient-class), if $H(0)=0$, the coefficient identity for these witnesses is equivalent to $F-C _ m(\pi,H,U)\in\operatorname{Low}(m)$ for every $m$.

**Lemma (coefficients and low-degree errors under substitution) [Lean, read].** Let $I$ be finite and $J$ any variable set. For each $x\in I$ let $\phi _ x$ be a target series with zero constant coefficient. Write $\Phi G=G(\phi)$ and $P _ e=\prod _ {x\in\operatorname{supp}(e)}\phi _ x^{e(x)}$. Then for each target index $d$,
$$
 [d]\Phi G=\sum _ {|e|\le |d|}[e]G\,[d]P _ e .
$$
If $G\in\operatorname{Low}(m)$ then $\Phi G\in\operatorname{Low}(m)$.

*Proof.* Each Cauchy coefficient uses the finite set of pairs $a+b=d$. For arbitrary $J$, both indices are supported in the support of $d$, with $0\le a(j)\le d(j)$ there. Degrees add. Thus the product of a series in $\operatorname{Low}(u)$ and one in $\operatorname{Low}(v)$ belongs to $\operatorname{Low}(u+v)$. In a degree below $u+v$, every pair has an index below its respective cutoff. A zero constant coefficient is membership in $\operatorname{Low}(1)$. Induction on powers and multiplication over $\operatorname{supp}(e)$ give $P _ e\in\operatorname{Low}(|e|)$, including the empty product $P _ 0=1$. The finite source and zero constants give Mathlib's <code>HasSubst</code>. Its coefficient formula sums terms $[e]G[d]P _ e$. The product estimate makes them zero if $|e|>|d|$. Only finitely many indices remain because $I$ is finite and each $e(x)\le |d|$. The argument includes empty source and target sets.

Now fix $|d|<m$ and $G\in\operatorname{Low}(m)$. If $|e|<m$ the factor $[e]G$ vanishes. If $|e|\ge m$ then $|d|<|e|$ and the factor $[d]P _ e$ vanishes. This is the split in <code>low_subst_of_low</code>. [Source record](../sources/SOURCES.md#ch08-class-substitution-sources)

**Corollary (commutation with degree truncation) [Expository].** $\tau _ m(\Phi G)=\tau _ m\bigl(\Phi(\tau _ m G)\bigr)$, with the outer truncations taken in the target. The same identity holds if each $\phi _ x$ on the right is replaced by $\tau _ m\phi _ x$.

*Proof.* Apply the lemma to $G-\tau _ mG$, which belongs to $\operatorname{Low}(m)$. Linearity gives equality at $|d|<m$. Both outer truncations vanish in degrees at least $m$. For truncating the $\phi _ x$, expand $[d]P _ e$ as a finite Cauchy sum over one target index for each of the $|e|$ factors. Each index has degree at most $|d|$, so its coefficient in $\phi _ x$ is retained by $\tau _ m$ if $|d|<m$. The truncated inputs still have zero constant. For $m=0$ the outer truncations are zero. This formulation is an equality of coefficient-truncated series on any $J$. [Source record](../sources/SOURCES.md#ch08-class-substitution-sources)

**Theorem (the G7 class substitution) [Lean, read].** For every ultrametric normed field $K$, finite source set $I$, target set $J$, and $\pi\in K$, let $H,F$ be source series and $\phi=(\phi _ x) _ {x\in I}$ target series. Suppose that $H(0)=0$, every $\phi _ x(0)=0$, every coefficient of every $\phi _ x$ has norm at most one, and $F\in\mathcal C _ \pi(H)$. Then $\Phi F\in\mathcal C _ \pi(\Phi H)$ with witnesses $W _ i=\Phi U _ i$ for the very sequence $(U _ i)$ witnessing the input.

*Proof.* Apply the lemma at $m=1$ to $H$ to obtain $(\Phi H)(0)=0$. Choose the source sequence $(U _ i)$ once. In each Cauchy coefficient of a product of integral series, the summands have norm at most one. The ultrametric inequality bounds their finite sum by one. Since the constant series $1$ is integral, every $P _ e$ is integral. For each $i$ and target $d$, every term $[e]U _ i[d]P _ e$ in the substitution formula has norm at most one. Another finite ultrametric sum gives $|[d]W _ i|\le1$. This is <code>integralSubstV</code> applied to each $U _ i$.

The source truncation equivalence gives $E _ m=F-C _ m(\pi,H,U)\in\operatorname{Low}(m)$ for every $m$. Under <code>HasSubst</code>, $\Phi$ is a $K$-algebra map. It preserves subtraction, finite sums, multiplication and powers, and fixes the constant series with value $(\pi^i)^{-1}$. In particular the finite class sum commutes exactly with substitution:
$$
 \Phi(C _ m(\pi,H,U))=C _ m(\pi,\Phi H,W).
$$
The cutoff on the layer index $i$ is the same on both sides. Consequently $\Phi F-C _ m(\pi,\Phi H,W)=\Phi E _ m$. For each $|d|<m$, the lemma makes every substitution summand of this error vanish. The reverse truncation equivalence in the target uses $(\Phi H)(0)=0$. At any target index $d$ take $m=|d|+1$ to obtain the class coefficient identity with the sequence $(W _ i)$ already constructed. Its choice is independent of $d$ and $m$. [Source record](../sources/SOURCES.md#ch08-class-substitution-sources)

**Remarks.**

- **Deleting integrality.** Over $\mathbb Q _ 2$ take $H=X^2$, $F=1+X$, $U _ 0=F$, and $U _ i=0$ for $i>0$. Send $X$ to $T/2$. This has zero constant and gives formal substitution. The target control is $T^2/4$. At $T$ the $i=1$ layer of any class representation vanishes, so the coefficient must come from an integral $W _ 0$. But $[T](1+T/2)=1/2$ has norm two. The target series fails class membership for every witness.
- **Deleting zero constant.** In polynomial substitution take $H=X$, $F=X/2$, $U _ 1=1$, and all other $U _ i=0$. Send $X$ to $1+T$. The original error at $m=1$ is $X/2$ and its image has constant $1/2$. In degree zero only the $i=0$ summand is allowed, so the image is outside the class for every witness. The inputs here are polynomials and substitution agrees with ordinary evaluation. For unrestricted formal input, a nonzero constant may destroy existence of substitution. For example, every term of $\sum _ {n\ge0}X^n$ would contribute $1$ to the constant after $X\mapsto1+T$. With infinitely many source variables, zero constants alone would allow all terms of the series $\sum _ x X _ x$ to contribute to the same coefficient if every $X _ x$ were sent to $T$. The finite-source hypothesis supplies the needed finiteness.
- **The coordinate change in Theorem S.** Here $I=\mathrm{Bool}\times E$, with $E=\mathrm{Fin}(\nu)\times\mathrm{Fin}(r _ 0)\times\mathrm{Fin}(r _ 1)$, and $J=\mathbb Z/(2\nu)\times\mathrm{Fin}(r _ 0)\times\mathrm{Fin}(r _ 1)$, with $\nu\ne0$. For $e=(r,a,b)$ the false coordinate uses the linear form $\sum _ {s\ {\rm even}}\mathrm{oms}(r,s)Z _ {s,a,b}$ and the true coordinate uses $\sum _ {s\ {\rm odd}}\mathrm{om}(r,s)Z _ {s,a,b}$, with parity taken on the standard representatives. The archive's $\phi _ x=\mathrm{sSub}(\mathrm{om},\mathrm{oms},\mu)(x)$ is $\mu$ applied to that form. The forms have zero constant and $\mu(0)=0$ gives <code>hφ0</code>. The supplier <code>integral_sSub</code> gives <code>hφI</code> by comparing each composite with the corresponding integral <code>posW</code> coefficientwise within $1/p$. Its inputs are prime $p$, normalized norm $|p|=1/p$, <code>OmOK</code> (unit bounds, Frobenius step congruences and duality), and $|[n](\mu-\mathrm{altF})|\le 1/p$ for all $n$. The comparison uses the first two <code>OmOK</code> components. The bound on $\mu$ and the deeper estimates feeding <code>cg_mu_lin</code> remain named inputs.
- **The actual class passed to <code>h2</code>.** Write $U _ {\rm in}$ for the caller's separate integral factor and $\psi _ x=\varpi X _ x$. Lines 701–713 establish zero constants and integrality for $\psi$ and rewrite the caller's series as $\Phi(\exp(-G _ {\rm tot}(\varpi))\,U _ {\rm in}(\psi))$. The proof calls <code>h1</code> at line 715 for the rescaled phase in $\mathcal C _ p(\mathrm{hh1})$, then <code>h4</code> at line 716 for multiplication by the integral $U _ {\rm in}(\psi)$. At line 717 <code>h2</code> takes the resulting class <code>a2</code> with <code>hh0</code>, <code>hφ0</code>, <code>hφI</code>. Its result <code>a3</code> has control $\Phi(\mathrm{hh1})$ and denominator $p$. If $(A _ i)$ witnesses <code>a2</code>, then $(\Phi A _ i)$ witnesses <code>a3</code>. Lines 718–725 pass <code>a3</code> to the separate control change with $-Y$, using the <code>TwoSums</code> interface for $Y$. <code>ClassChange</code>, <code>TwoSums</code>, <code>LogRescale</code>, <code>LogRescaleUnique</code> and the total <code>ThmSCore_of</code> retain their named [Lean] status. [Source record](../sources/SOURCES.md#ch08-class-substitution-sources)
- **Scope and attribution.** Both examples instantiate every premise of <code>ClassSubst</code> over $\mathbb Q _ 2$. They are local interface models. The arithmetic and representation-theoretic premises of the larger kernel argument stay outside them. The proof comes from Alpöge and Claude's A2 archive and uses Mathlib's substitution API. The hand calculations, deletion tests and coefficient-cutoff presentation are textbook contributions. The tag records local source reading. Kernel checking and independent review are separate. [Source record](../sources/SOURCES.md#ch08-class-substitution-sources)

**The next step in Theorem S.** The transported class enters [§8.4.31](#8431-control-class-change-and-the-existence-and-uniqueness-of-the-rescaled-logarithm), where the rescaled logarithm supplies the inverse used in the substitution. [§8.4.32](#8432-why-the-two-controls-differ-by-a-multiple-of-p) supplies the correction that changes the control to the cyclic one.

### 8.4.31 Control-class change and the existence and uniqueness of the rescaled logarithm

**Motivation.** After uniform substitution by the parity-selected coordinates $\phi = \mathrm{sSub}(\mathrm{om},\mathrm{oms},\mu)$, the intermediate series in `ThmSCore_of` lies in the denominator-$p$ coefficient class controlled by $\Phi(\mathrm{hh1})$, whereas the target statement requires the shifted cyclic control $\mathrm{hhS}_p(u_S(c,c'))$ [Lean, read]. Their difference is divisible by $p$: the comparison interface `TwoSums` writes $\Phi(\mathrm{hh1}) = \mathrm{hhS}_p(u_S(c,c')) + pY$ for an integral series $Y$ with zero constant term [Lean]. Two independent supplies are therefore needed before the class chain can close [Expository]. First, shifting a zero-constant control $H$ to $H + \pi Y$ by $\pi$ times a zero-constant integral series $Y$ must preserve the class $\mathcal C_\pi(H)$ on **any** variable set, redistributing one fixed input witness sequence $(U_i)_{i \ge 0}$ across binomial powers so that every $\pi^a$ from $(\pi Y)^a$ cancels part of $(\pi^{b+a})^{-1}$. Second, `ThmSCore` accepts **any** zero-constant right inverse $\mu$ of the rescaled height-two logarithm $\mathrm{lamF}_{p,\varpi}$, without assuming that $\mu$ is integral or close to the alternating series $\mathrm{altF}_{K,p}$; `ThmSCore_of` must construct one canonical integral inverse $\mu_0$ congruent to $\mathrm{altF}_{K,p}$ modulo $p$ and prove that right inverses of $\mathrm{lamF}_{p,\varpi}$ with zero constant term are unique, transferring the modulo-$p$ approximation `hμa` onto the caller's $\mu$ [Lean, read].

**Two worked examples [Expository].** Work in the Eisenstein extension $K = \mathbb Q_p(\varpi)$ defined by $\varpi^{p^2 - 1} = p$, equipped with the unique ultrametric extension of the normalized $p$-adic norm $\lVert p \rVert = p^{-1}$, so $v_p(p) = 1$ and $v_p(\varpi) = 1/(p^2 - 1)$. In the `ClassChange` part of each example only finitely many $U_i$ are nonzero, so the polynomial sum defines a genuine all-degree member of $\mathcal C_p(H)$; in the `LogRescale` part we track finite truncations to display explicit coefficients, while the all-degree existence and uniqueness theorems are proved analytically below.

1. **Critical prime $p = 2$ on $K = \mathbb Q_2(\varpi)$ with $\varpi^3 = 2$.**
   - *Control change with mixed bivariate terms.* Take variables $\{A, B\}$, denominator $\pi = 2$ ($\pi \ne 0$, $\lVert 2 \rVert = 1/2 \le 1$), source control $H = A + B$, shift $Y = A + AB$, and new control $H' = H + 2Y = 3A + B + 2AB$. Choose integral witnesses $U_0 = 1$, $U_1 = 1 + B$, $U_2 = 1 + A$, and $U_i = 0$ for $i \ge 3$. Then
     $$F = 1 + \frac{1}{2}(A + B)(1 + B) + \frac{1}{4}(A + B)^2(1 + A) \in \mathcal C_2(H).$$
     The binomial formula $W_b = \sum_{a \ge 0} \binom{b+a}{b}(-Y)^a U_{b+a}$ terminates at $b + a \le 2$ and gives integral witnesses
     $$W_0 = 1 - (A + AB)(1 + B) + (A + AB)^2(1 + A), \quad W_1 = (1 + B) - 2(A + AB)(1 + A), \quad W_2 = 1 + A,$$
     with $W_b = 0$ for $b \ge 3$. At the degree-two mixed index $AB$, the source layers give $0 + \frac{1}{2}(1) + \frac{1}{4}(2) = 1$; under $H'$, $[AB]W_0 = -2$, $[AB](H' W_1) = 3(1) + 1(-2) + 2(1) = 3$, and $[AB]((H')^2 W_2) = 6$, so the new layers give $-2 + \frac{3}{2} + \frac{3}{2} = 1$. At the degree-three mixed index $A^2 B$, $[A^2 B]F = \frac{1}{4}[A^2 B]\bigl((A^2 + 2AB + B^2)(1 + A)\bigr) = \frac{1}{2}$, which is nonintegral ($\lVert 1/2 \rVert = 2 > 1$). Under $H'$, $[A^2 B]W_0 = 2$, $[A^2 B](H' W_1) = 3(-2) + 1(-2) + 2(-2) = -12$, and $[A^2 B]\bigl((H')^2 W_2\bigr) = 12 + 6 = 18$; multiplying by $1, 2^{-1}, 2^{-2}$ yields $2 - 6 + \frac{9}{2} = \frac{1}{2}$.
   - *Rescaled logarithm and sharp modulo-$2$ deviation.* With $q = p^2 = 4$ and $\varpi^3 = 2$, $\mathrm{lgF}_{K,2}(X) = X + \frac{1}{2}X^4 + \frac{1}{4}X^{16} + \frac{1}{8}X^{64} + \cdots$ rescales to
     $$\mathrm{lamF}_{2,\varpi}(X) = X + \frac{\varpi^3}{2}X^4 + \frac{\varpi^{15}}{4}X^{16} + \frac{\varpi^{63}}{8}X^{64} + \cdots = X + X^4 + 8X^{16} + 2^{18}X^{64} + \cdots.$$
     The $j = 0, 1$ terms cancel $X + X^4$ exactly, and at $j = 2$ ($n = 16$) the geometric factor $g_2 = 4 + 1 = 5$ leaves $2^{5 - 2} = 8$ of norm $1/8 \le 1/2$. Solving $\mu + \mu^4 + 8\mu^{16} + \cdots = X$ recursively gives
     $$\mu(X) = X - X^4 + 4X^7 - 22X^{10} + 140X^{13} - 977X^{16} + 7244X^{19} + O(X^{21}).$$
     In characteristic zero, $(X - X^4)^4$ contains the surviving binomial cross term $-\binom{4}{1}X^7 = -4X^7$, forcing $\mu_7 = 4$ whereas $[X^7]\mathrm{altF}_{K,2} = 0$; its norm is $\lVert 4 \rVert = 1/4 \le 1/2$. At $X^{16}$, the partitions $(1,1,1,13)$, $(1,1,4,10)$, $(1,1,7,7)$, $(1,4,4,7)$, $(4,4,4,4)$ of $\mu^4$ contribute $560 + 264 + 96 + 48 + 1 = 969$ and $8\mu^{16}$ contributes $8$, forcing $\mu_{16} = -977$. Since $[X^{16}]\mathrm{altF}_{K,2} = 1$, the difference $\mu_{16} - 1 = -978 = -2 \cdot 489$ has $\lVert -978 \rVert = 1/2 = p^{-1}$, showing that the $p^{-1}$ bound in `LogRescale` is sharp.

2. **Odd prime $p = 3$ on $K = \mathbb Q_3(\varpi)$ with $\varpi^8 = 3$.**
   - *Negative control shift matching `ThmSCore_of`.* Take variables $\{X, Z\}$, denominator $\pi = 3$, source control $H = X + Z$, and shift $-Y = -XZ$ so $H' = X + Z - 3XZ$ and $-(-Y) = +XZ$. Choose $U_0 = 1$, $U_1 = 1$, $U_2 = 1 + X$, $U_3 = 1$, and $U_i = 0$ for $i \ge 4$. Then $W_0 = 1 + XZ + X^2 Z^2(1 + X) + X^3 Z^3$, $W_1 = 1 + 2XZ(1 + X) + 3X^2 Z^2$, $W_2 = 1 + X + 3XZ$, $W_3 = 1$, and $W_b = 0$ for $b \ge 4$, displaying the third-order binomial coefficients $\binom{3}{1} = \binom{3}{2} = 3$. At $X^2 Z$, $[X^2 Z]F = \frac{2}{9} + \frac{3}{27} = \frac{1}{3}$ ($\lVert 1/3 \rVert = 3 > 1$), while the four $H'$-layers contribute $0$, $\frac{1}{3}(2) = \frac{2}{3}$, $\frac{1}{9}(-6 + 2) = -\frac{4}{9}$, and $\frac{1}{27}(3) = \frac{1}{9}$, summing to $\frac{1}{3}$.
   - *Rescaled logarithm at $p = 3$.* Here $q = 9$, $g_2 = 9 + 1 = 10$, and $\mathrm{lamF}_{3,\varpi}(X) = X + X^9 + 3^8 X^{81} + \cdots$ since $\varpi^{80}/9 = 3^{10}/3^2 = 3^8$. Recursive inversion gives $\mu(X) = X - X^9 + 9X^{17} + O(X^{21})$, whose first deviation from $\mathrm{altF}_{K,3}(X) = X - X^9 + X^{81} - \cdots$ comes from $-\binom{9}{1}X^{17}$ in $(X - X^9)^9$, with $\lVert 9 \rVert = 1/9 \le 1/3$.

**Definitions [Lean, read].** Let $K$ be a normed field and $I$ any variable set (`src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/OddLogRelation.lean:76–85`). For $\pi \in K$ and $H, F \in K\llbracket X_I \rrbracket$, write $F \in \mathcal C_\pi(H)$ (`InClass`) when there exists one sequence $(U_i)_{i \ge 0}$ of integral series ($\lVert [n]U_i \rVert \le 1$ for all $i$ and all $n : I \to_0 \mathbb N$) such that $[n]F = \sum_{i=0}^{\lvert n \rvert} (\pi^i)^{-1}[n](H^i U_i)$ for every $n$, with $0^{-1} = 0$ and $\pi^0 = 1$. Write $\operatorname{Low}(M)$ for vanishing of all coefficients in total degree $\lvert n \rvert < M$, and $C_M(\pi, H, U) = \sum_{0 \le i < M} (\pi^i)^{-1} H^i U_i$ (`src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/TopsChoicePartB.lean:17–19`). For $Y \in K\llbracket X_I \rrbracket$, $(U_i)_{i \ge 0}$, and $b, a \in \mathbb N$, define (`TopsChoicePartB.lean:86–92`)
$$T_{b,a}(Y, U) = \binom{b+a}{b}(-Y)^a U_{b+a}, \qquad [n]\mathrm{chU}(Y, U, b) = \sum_{a=0}^{\lvert n \rvert} [n]T_{b,a}(Y, U).$$
In one variable over a field $K$ (`OddLogRelation.lean:13–14`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/CyclicPowerClassOfExpEquiv.lean:35–40`), define
$$\mathrm{lgF}_{K,p}(X) = \sum_{j \ge 0} ((p : K)^j)^{-1} X^{p^{2j}}, \quad [X^n]\mathrm{lamF}_{p,\varpi} = \varpi^{n-1}[X^n]\mathrm{lgF}_{K,p}, \quad \mathrm{altF}_{K,p}(X) = \sum_{l \ge 0} (-1)^l X^{p^{2l}},$$
where the archive defines the $n$th coefficient of $\mathrm{lgF}_{K,p}$ and $\mathrm{altF}_{K,p}$ by the finite sum over $0 \le j \le n$ guarded by $n = (p^2)^j$. Over any commutative ring $R$, write $\mathrm{altR}_{R,p}$ for the same alternating series with coefficients $(-1)^l \in R$ (`src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/LogarithmEquivalence.lean:291–295`). For an ultrametric normed field $K$, write $\mathcal O_K = \mathrm{ballRing}(K) = \{x \in K : \lVert x \rVert \le 1\}$ (`src/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/BallRing.lean:3–29`).

**Theorem 8.31a (control-class shift `ClassChange`) [Lean, read].** *Let $K$ be an ultrametric normed field (of arbitrary characteristic), $I$ an arbitrary variable set, and $\pi \in K$ with $\pi \ne 0$ and $\lVert \pi \rVert \le 1$. Let $H, Y, F \in K\llbracket X_I \rrbracket$ satisfy $H(0) = 0$, $Y(0) = 0$, $\operatorname{Integral}(Y)$, and $F \in \mathcal C_\pi(H)$. If $(U_i)_{i \ge 0}$ is a witness sequence for $F \in \mathcal C_\pi(H)$, then $W_b = \mathrm{chU}(Y, U, b)$ defines a single sequence of integral series witnessing $F \in \mathcal C_\pi(H + \pi Y)$ across all multi-indices.* (`OddLogRelation.lean:81–85`, `TopsChoicePartB.lean:86–176`, `FinalS.lean:26`.)

*Proof.* Set $H' = H + \pi Y$. From $H(0) = 0$ and $Y(0) = 0$ we have $H'(0) = 0$ (`TopsChoicePartB.lean:150–151`), and $(-Y)(0) = 0$ gives $-Y \in \operatorname{Low}(1)$. Hence $(-Y)^a U_{b+a} \in \operatorname{Low}(a)$ and $T_{b,a}(Y, U) \in \operatorname{Low}(a)$ (`low_chT`, `:94–99`). For any cutoff $N \in \mathbb N$ and any multi-index $d$ with $\lvert d \rvert < N$, extending or restricting the sum $\sum_{a=0}^{\lvert d \rvert} [d]T_{b,a}$ to $0 \le a < N$ only adjoins indices $a > \lvert d \rvert$, where $[d]T_{b,a} = 0$; therefore $\sum_{a=0}^{N-1} T_{b,a}(Y, U) - W_b \in \operatorname{Low}(N)$ (`low_chU`, `:101–109`). Notice that $(W_b)_{b \ge 0}$ is defined once from $Y$ and the fixed input sequence $(U_i)_{i \ge 0}$, before $N$ or $d$ is chosen.

To check integrality of $W_b$ (`integral_chU`, `:110–120`), fix $n : I \to_0 \mathbb N$. Since $\operatorname{Integral}(Y)$ implies $\operatorname{Integral}(-Y)$, the inherited closure of integral series under powers and Cauchy products gives $\lVert [n]\bigl((-Y)^a U_{b+a}\bigr) \rVert \le 1$. In any ultrametric normed field (regardless of characteristic), the natural-number cast satisfies $\bigl\lVert \binom{b+a}{b}_K \bigr\rVert \le 1$ (`IsUltrametricDist.norm_natCast_le_one`). By the ultrametric inequality on the finite sum $0 \le a \le \lvert n \rvert$, $\lVert [n]W_b \rVert \le 1$.

Now expand each layer $i$ using $H = H' + \pi(-Y)$ (`term_change`, `:130–147`). Writing $i = b + a$ with $0 \le b \le i$ and $a = i - b$, the binomial theorem yields
$$(\pi^i)^{-1} H^i U_i = \sum_{b=0}^i \binom{b+a}{b} (\pi^{b+a})^{-1} \pi^a (H')^b (-Y)^a U_{b+a}.$$
Because $\pi \ne 0$ in the field $K$, $(\pi^{b+a})^{-1}\pi^a = (\pi^b)^{-1}$, so the $i$th summand equals $\sum_{b=0}^i (\pi^b)^{-1} (H')^b T_{b, i-b}(Y, U)$. Summing over $0 \le i < M$ and interchanging the triangular index set $\{(i, b) : 0 \le b \le i < M\}$ with $\{(b, a) : 0 \le b < M,\, 0 \le a < M - b\}$ via $i = b + a$ (`sum_triangle`, `:121–129`) gives the exact finite-sum identity
$$C_M(\pi, H, U) = \sum_{b=0}^{M-1} (\pi^b)^{-1} (H')^b \sum_{a=0}^{M-b-1} T_{b,a}(Y, U).$$
Subtracting $C_M(\pi, H', W)$ from $F$ therefore decomposes the target truncation remainder into
$$F - C_M(\pi, H', W) = \bigl(F - C_M(\pi, H, U)\bigr) + \sum_{b=0}^{M-1} (\pi^b)^{-1} (H')^b \left(\sum_{a=0}^{M-b-1} T_{b,a}(Y, U) - W_b\right)$$
(`classChange_statement`, `:156–170`). By the inherited truncation equivalence `inClass_iff` applied to $H(0) = 0$, the first term lies in $\operatorname{Low}(M)$ for every $M$. For each $0 \le b < M$, $H'(0) = 0$ gives $(H')^b \in \operatorname{Low}(b)$, while `low_chU` at $N = M - b$ places the parenthesized tail difference in $\operatorname{Low}(M - b)$; their product lies in $\operatorname{Low}(b + (M - b)) = \operatorname{Low}(M)$ (`:171–175`). Applying the converse direction of `inClass_iff` to $H'(0) = 0$ (evaluating at $M = \lvert n \rvert + 1$ for any multi-index $n$) yields $F \in \mathcal C_\pi(H')$ with the fixed sequence $(W_b)$. [Source record](../sources/SOURCES.md#ch08-control-class-change-log-rescale-sources) $\square$

**Lemma 8.31b (two-sided compositional inverses over commutative rings and uniqueness) [Lean, read].** *Let $R$ be a commutative ring with $1$ and $P \in R\llbracket X \rrbracket$ satisfy $P(0) = 0$ and $u = [X^1]P \in R^\times$.*
1. *There exists $Q \in R\llbracket X \rrbracket$ (`PowerSeries.substInvOfIsUnit`) with $Q(0) = 0$, $[X^1]Q = u^{-1}$, $P(Q(X)) = X$, and $Q(P(X)) = X$.*
2. *For any $\mu \in R\llbracket X \rrbracket$ with $\mu(0) = 0$ and $P(\mu(X)) = X$, one has $\mu = Q$.*
3. *(`LogRescaleUnique`.) In particular, for any field $K$, integer $p \ge 2$ with $(p : K) \ne 0$, scalar $\varpi \in K$, and $\mu, \mu' \in K\llbracket X \rrbracket$ satisfying $\mu(0) = \mu'(0) = 0$ and $\mathrm{lamF}_{p,\varpi}(\mu(X)) = \mathrm{lamF}_{p,\varpi}(\mu'(X)) = X$, one has $\mu = \mu'$.* (`Mathlib/RingTheory/PowerSeries/Substitution.lean:434–599`; `CyclicPowerClassOfExpEquiv.lean:53–58`; `LogarithmEquivalence.lean:178–220`.)

*Proof.* (1) Pinned Mathlib defines $q_n = \mathrm{substInvFun}(P, n)$ recursively by $q_0 = 0$, $q_1 = u^{-1}$, and
$$q_{n+1} = -u^{-1}\,[X^{n+1}]\,P\!\left(\sum_{i=0}^n q_i X^i\right) \qquad (n \ge 1)$$
(`PowerSeries/Substitution.lean:445–456`). Write $B_n = \sum_{i=0}^n q_i X^i$. Since $B_n(0) = 0$, $X$ divides $B_n$. For $n \ge 1$ and every degree $d \ge 2$, the binomial expansion of $(B_n + q_{n+1} X^{n+1})^d$ around $B_n^d$ contributes $d B_n^{d-1} q_{n+1} X^{n+1}$ at $j = 1$ (divisible by $X^{(d-1) + (n+1)}$, hence vanishing in degree $n + 1$) and multiples of $X^{2(n+1)}$ for $j \ge 2$ (`:485–493`). Only $d = 1$ contributes $u q_{n+1}$ to degree $n + 1$ beyond $[X^{n+1}]P(B_n)$, cancelling it by choice of $q_{n+1}$, while degrees $0$ and $1$ match $X$ directly (`coeff_subst_sum_C_substInvFun_mul_X_pow_sub_X`, `:459–507`). Setting $Q = \sum_{i \ge 0} q_i X^i$, $X^{n+1}$ divides $Q - B_n$ and hence divides $Q^m - B_n^m$ for all $m$, so $[X^n]P(Q) = [X^n]P(B_n) = [X^n]X$ for all $n$, giving $P(Q(X)) = X$ (`subst_substInv_right`, `:510–526`). Because $[X^1]Q = u^{-1} \in R^\times$ and $Q(0) = 0$, applying the same right-inverse construction to $Q$ yields $Q^* \in R\llbracket X \rrbracket$ with $Q^*(0) = 0$ and $Q(Q^*(X)) = X$. By associativity of zero-constant univariate substitution (`subst_comp_subst_apply`, `:391–393`),
$$Q^* = X(Q^*) = (P \circ Q)(Q^*) = P \circ (Q \circ Q^*) = P(X) = P,$$
whence $Q(P(X)) = X$ (`subst_substInv_left`, `:542–553`, wrapped by `substInvOfIsUnit`, `:566–596`).

(2) Given $Q(P(X)) = X$ with $P(0) = 0$ and $P(\mu(X)) = X$ with $\mu(0) = 0$, associativity gives
$$\mu = X(\mu) = (Q \circ P)(\mu) = Q(P(\mu)) = Q(X) = Q$$
(`right_inv_eq`, `LogarithmEquivalence.lean:178–190`).

(3) For $p \ge 2$, $p^2 \ge 4$, so $j \mapsto (p^2)^j$ is injective (`powq_inj`, `TopsChoicePartA.lean:109–111`) and $j < (p^2)^j + 1$ (`lt_powq`, `:124–126`). Thus $[X^{p^{2j}}]\mathrm{lgF}_{K,p} = ((p : K)^j)^{-1}$ (`coeff_lgF_pow`, `:145–150`) and $[X^0]\mathrm{lgF}_{K,p} = 0$. Consequently $\mathrm{lamF}_{p,\varpi}(0) = 0$ and $[X^1]\mathrm{lamF}_{p,\varpi} = \varpi^0 \cdot 1^{-1} = 1 \in K^\times$ for every $\varpi \in K$ (`constantCoeff_lamF`, `coeff_one_lamF`, `LogarithmEquivalence.lean:201–210`). Part (2) yields $\mu = Q = \mu'$ (`logRescaleUnique`, `:212–220`). [Source record](../sources/SOURCES.md#ch08-control-class-change-log-rescale-sources) $\square$

**Theorem 8.31c (rescaled logarithm existence and alternating approximation `LogRescale`) [Lean, read].** *Let $K$ be an ultrametric normed field, $p$ a prime, and $\varpi \in K$ with $\lVert (p : K) \rVert = p^{-1}$ and $\varpi^{p^2 - 1} = (p : K)$. Then:*
1. $\mathrm{lgF}_{K,p}(\varpi X) = \varpi\,\mathrm{lamF}_{p,\varpi}(X)$;
2. $\lVert [X^n](\mathrm{lamF}_{p,\varpi} - X - X^{p^2}) \rVert \le p^{-1}$ *for every $n \in \mathbb N$;*
3. *there exists $\mu \in K\llbracket X \rrbracket$ satisfying $\mu(0) = 0$, $\lVert [X^n]\mu \rVert \le 1$ for all $n$, $\mathrm{lamF}_{p,\varpi}(\mu(X)) = X$, $\mu(\mathrm{lamF}_{p,\varpi}(X)) = X$, and $\lVert [X^n](\mu - \mathrm{altF}_{K,p}) \rVert \le p^{-1}$ for all $n \in \mathbb N$.* (`CyclicPowerClassOfExpEquiv.lean:41–52`, `LogarithmEquivalence.lean:221–480`, `FinalS.lean:35`.)

*Proof.* (1) Rewriting substitution of $\varpi X$ as `PowerSeries.rescale ϖ` (`subst_lgF_scale`, `LogarithmEquivalence.lean:221–234`), the degree-$0$ coefficients vanish on both sides, and for $n = m + 1 \ge 1$ we have $\varpi^{m+1}[X^{m+1}]\mathrm{lgF}_{K,p} = \varpi \cdot \varpi^m [X^{m+1}]\mathrm{lgF}_{K,p} = \varpi [X^{m+1}]\mathrm{lamF}_{p,\varpi}$.

(2) From $\lVert (p : K) \rVert = p^{-1} > 0$ we have $(p : K) \ne 0$, and $p \ge 2$ implies $q = p^2 \ge 4 > 1$. If $[X^n]\mathrm{lgF}_{K,p} = 0$, then $n \ne 1$ and $n \ne p^2$, so $[X^n](\mathrm{lamF}_{p,\varpi} - X - X^{p^2}) = 0$ (`:258–270`). Otherwise `coeff_lgF_ne_zero` (`TopsChoicePartA.lean:152–161`) writes $n = q^j$ for a unique $j \ge 0$, where $[X^{q^j}]\mathrm{lamF}_{p,\varpi} = \varpi^{q^j - 1}((p : K)^j)^{-1}$.
- At $j = 0$ ($n = 1$), $\varpi^0 \cdot 1 = 1$ cancels $[X^1]X = 1$, leaving $0$.
- At $j = 1$ ($n = p^2$), $\varpi^{p^2 - 1} p^{-1} = p \cdot p^{-1} = 1$ cancels $[X^{p^2}]X^{p^2} = 1$, leaving $0$ (`:273–277`).
- For $j \ge 2$, induction on $j$ (`geom_sum_mul_pred`, `:235–246`) gives $q^j - 1 = (q - 1)g_j$ with $g_0 = 0$ and $g_{m+1} = q g_m + 1$. Since $q \ge 4$, $g_1 = 1$ and $g_2 = q + 1 \ge 5 \ge 3$, and inductively $g_j \ge j + 1$ for every $j \ge 2$. Writing $g_j = j + (t + 1)$ with $t \ge 0$ and using $\varpi^{p^2 - 1} = p$ yields
  $$[X^{q^j}]\mathrm{lamF}_{p,\varpi} = (\varpi^{p^2 - 1})^{g_j} p^{-j} = p^{j + t + 1} p^{-j} = p^{t + 1},$$
  whose norm is $p^{-(t+1)} \le p^{-1}$ (`norm_lamF_sub`, `:278–290`).

(3) By ultrametricity, $\mathcal O_K = \{x \in K : \lVert x \rVert \le 1\}$ is a subring of $K$ (`BallRing.lean:3–29`). By part (2) and $p^{-1} \le 1$, every coefficient of $\mathrm{lamF}_{p,\varpi} = (\mathrm{lamF}_{p,\varpi} - X - X^{p^2}) + X + X^{p^2}$ belongs to $\mathcal O_K$, lifting $\mathrm{lamF}_{p,\varpi}$ to a power series $l_0 \in \mathcal O_K\llbracket X \rrbracket$ with $\mathrm{map}(\iota)(l_0) = \mathrm{lamF}_{p,\varpi}$, $l_0(0) = 0$, and $[X^1]l_0 = 1 \in \mathcal O_K^\times$ (`LogarithmEquivalence.lean:417–442`). Applying Lemma 8.31b(1) over the commutative ring $R = \mathcal O_K$ produces $\mu_0 = \mathrm{substInvOfIsUnit}(l_0) \in \mathcal O_K\llbracket X \rrbracket$ satisfying $\mu_0(0) = 0$, $l_0(\mu_0(X)) = X$, and $\mu_0(l_0(X)) = X$ (`:443–448`). Push forward along the subring inclusion $\iota : \mathcal O_K \hookrightarrow K$ to set $\mu = \mathrm{map}(\iota)(\mu_0) \in K\llbracket X \rrbracket$. Then $\mu(0) = 0$, every $[X^n]\mu \in \mathcal O_K$ has norm at most $1$, and commutation of ring homomorphisms with univariate substitution (`ps_map_subst`, `:172–176, 455–456`) gives $\mathrm{lamF}_{p,\varpi}(\mu(X)) = X$ and $\mu(\mathrm{lamF}_{p,\varpi}(X)) = X$.

To compare $\mu$ with $\mathrm{altF}_{K,p}$, form the principal ideal $I_p = (p)_{\mathcal O_K}$ in $\mathcal O_K$ and the quotient ring $\overline R = \mathcal O_K / I_p$ with projection $\pi_p : \mathcal O_K \to \overline R$. For $x \in \mathcal O_K$, $x \in I_p$ holds if and only if $\lVert x \rVert \le p^{-1}$: if $x = p a$ with $\lVert a \rVert \le 1$ then $\lVert x \rVert = p^{-1}\lVert a \rVert \le p^{-1}$, and conversely if $\lVert x \rVert \le p^{-1}$ then $\lVert x/p \rVert = p\lVert x \rVert \le 1$, so $x/p \in \mathcal O_K$ witnesses $x = p(x/p)$ (`mem_span_p_iff`, `:366–388`). In particular $\lVert 1 \rVert = 1 > p^{-1}$ implies $1 \notin I_p$, so $\overline R$ is nontrivial; since $p$ is prime and $\pi_p(p) = 0$, $\overline R$ has characteristic $p$ (`charP_quot`, `:389–399`), and for any $f \in \mathcal O_K\llbracket X \rrbracket$, $\mathrm{map}(\pi_p)(f) = 0$ if and only if $\lVert [X^n]\mathrm{map}(\iota)(f) \rVert \le p^{-1}$ for all $n$ (`map_mk_eq_zero_iff`, `:400–408`).

Over any commutative ring $R$ with $p \ge 2$, the alternating series $\mathrm{altR}_{R,p}(X) = \sum_{l \ge 0} (-1)^l X^{q^l}$ satisfies the telescoping identity
$$\mathrm{altR}_{R,p}(X) + \mathrm{expand}_q(\mathrm{altR}_{R,p})(X) = X + \sum_{l \ge 0} \bigl((-1)^{l+1} + (-1)^l\bigr) X^{q^{l+1}} = X$$
(`altR_add_expand`, `:324–346`). When $\operatorname{char} R = p$, Mathlib's `MvPowerSeries.map_iterateFrobenius_expand` (`Mathlib/RingTheory/MvPowerSeries/Expand.lean:248–257`) gives $(\mathrm{altR}_{R,p})^{p^2} = \mathrm{map}(\mathrm{Frob}_p^2)\bigl(\mathrm{expand}_{p^2}(\mathrm{altR}_{R,p})\bigr) = \mathrm{expand}_{p^2}(\mathrm{altR}_{R,p})$ because every coefficient of $\mathrm{altR}$ lies in $\{0, 1, -1\}$ and is fixed by any ring homomorphism (`altR_pow`, `LogarithmEquivalence.lean:296–305, 347–354`). Thus over $\overline R$,
$$(X + X^{p^2}) \circ \mathrm{altR}_{\overline R,p} = \mathrm{altR}_{\overline R,p} + (\mathrm{altR}_{\overline R,p})^{p^2} = X$$
(`subst_altR`, `:355–361`). Meanwhile, part (2) and `map_mk_eq_zero_iff` reduce $l_0$ modulo $I_p$ to $\overline{l_0} = X + X^{p^2}$ (`:459–465`), so reducing the left-inverse equation $\mu_0(l_0(X)) = X$ along $\pi_p$ yields $\overline{\mu_0}(X + X^{p^2}) = X$ (`:466–467`). Pairing the left inverse $\overline{\mu_0}$ with the right inverse $\mathrm{altR}_{\overline R,p}$ of $P = X + X^{p^2}$ in Lemma 8.31b(2) (`right_inv_eq`, `:468–469`) forces $\overline{\mu_0} = \mathrm{altR}_{\overline R,p}$. Therefore $\mathrm{map}(\pi_p)(\mu_0 - \mathrm{altR}_{\mathcal O_K, p}) = 0$, which `map_mk_eq_zero_iff` translates back to $\lVert [X^n](\mu - \mathrm{altF}_{K,p}) \rVert \le p^{-1}$ for every $n$ (`:470–474`). [Source record](../sources/SOURCES.md#ch08-control-class-change-log-rescale-sources) $\square$

**Remarks: counter-controls, actual consumer wiring, and attribution.**

- **Dropping $Y(0) = 0$ fails genuinely in `InClass` [Expository].** Over $K = \mathbb Q_2$ with $\pi = 2$ ($\pi \ne 0$, $\lVert 2 \rVert = 1/2 \le 1$), take $H = X + \frac{1}{4}X^3$ ($H(0) = 0$), $U_3 = 1$, and $U_i = 0$ for $i \ne 3$. Then $F = 2^{-3}H^3 = \frac{1}{8}X^3 + \frac{3}{32}X^5 + \frac{3}{128}X^7 + \frac{1}{512}X^9$ belongs to $\mathcal C_2(H)$ with $[X^1]F = [X^2]F = 0$ and $[X^3]F = \frac{1}{8}$. Take $Y = 1$, which is integral and violates **only** $Y(0) = 0$. For the shifted control $H' = 2 + X + \frac{1}{4}X^3$, write $\widetilde{H}' = 2^{-1}H' = 1 + \frac{1}{2}X + \frac{1}{8}X^3$. Suppose $(W_b)_{b \ge 0}$ were any integral sequence witnessing $F \in \mathcal C_2(H')$, with $w_{b,m} = [X^m]W_b \in \mathbb Z_2$. At $n = 1$ ($b \in \{0, 1\}$), $0 = [X^1]F = w_{0,1} + w_{1,1} + \frac{1}{2}w_{1,0}$ forces $w_{1,0} \in 2\mathbb Z_2$. At $n = 3$ ($b \in \{0, 1, 2, 3\}$), the $b = 0$ term is $w_{0,3} \in \mathbb Z_2$; the $b = 1$ term $w_{1,3} + \frac{1}{2}w_{1,2} + \frac{1}{8}w_{1,0}$ lies in $\frac{1}{4}\mathbb Z_2$ because $2 \mid w_{1,0}$; the $b = 2$ factor $(\widetilde{H}')^2 = 1 + X + \frac{1}{4}X^2 + \frac{1}{4}X^3 + \cdots$ has coefficients in $\frac{1}{4}\mathbb Z_2$; and in $(\widetilde{H}')^3 = 1 + \frac{3}{2}X + \frac{3}{4}X^2 + (\frac{1}{8} + \frac{3}{8})X^3 + \cdots$, the constant term $1$ creates the cross term $3 \cdot 1^2 \cdot \frac{1}{8}X^3$ that combines with $(\frac{1}{2}X)^3 = \frac{1}{8}X^3$ into $\frac{1}{2}X^3$, keeping $[X^3]\bigl((\widetilde{H}')^3 W_3\bigr) \in \frac{1}{4}\mathbb Z_2$. Thus every integral $(W_b)$ produces $[X^3]\text{RHS} \in \frac{1}{4}\mathbb Z_2$ (norm at most $4$), which can never equal $[X^3]F = \frac{1}{8}$ (norm $8$). Dropping $\operatorname{Integral}(Y)$ fails even in degree one: $H = \frac{1}{2}X + X^2$, $F = 2^{-1}H = \frac{1}{4}X + \frac{1}{2}X^2 \in \mathcal C_2(H)$, and $Y = -\frac{1}{4}X$ ($Y(0) = 0$, $\lVert [X^1]Y \rVert = 4 > 1$) give $H' = X^2$, where $[X^1](W_0 + \frac{1}{2}X^2 W_1) = [X^1]W_0 \in \mathbb Z_2 \ne \frac{1}{4}$.

- **Dropping nonzero/normalized denominators and zero constant in the logarithm [Expository].** Two distinct zero-denominator phenomena must not be conflated. In `ClassChange`, if $\pi = 0$, Lean's totalized field inverse $0^{-1} = 0$ with $0^0 = 1$ makes $H + 0 \cdot Y = H$, so the implication $\mathcal C_0(H) \to \mathcal C_0(H + 0 \cdot Y)$ holds tautologically while the binomial step `term_change` fails at $i = 1, b = 0$ because $(0^1)^{-1} 0^1 = 0 \ne 1 = (0^0)^{-1}$. Likewise `classChange_statement:149` leaves the signature hypothesis $\lVert \pi \rVert \le 1$ unused because $\pi$ cancels out of `chT`, though `ClassChange` retains $\lVert \pi \rVert \le 1$ and `ThmSCore_of:719` supplies it via $\lVert p \rVert = p^{-1} \le 1$. By contrast, in `LogRescale` dropping $(p : K) \ne 0$ or $\lVert (p : K) \rVert = p^{-1}$ falsifies the original conclusion itself: in the characteristic-$2$ ultrametric Laurent field $K = \mathbb F_2((t))$ with $p = 2$ and $\varpi = 0$, $\varpi^3 = 0 = (2 : K)$ holds, totalized inversion collapses $\mathrm{lamF}_{2,0}(X)$ to $X$ with unique zero-constant inverse $\mu(X) = X$, and at $n = 4$ both $\lVert [X^4](\mathrm{lamF}_{2,0} - X - X^4) \rVert = \lVert -1 \rVert = 1$ and $\lVert [X^4](\mu - \mathrm{altF}_{K,2}) \rVert = \lVert 1 \rVert = 1$ exceed $2^{-1}$ (while the classical non-totalized series $\sum_{j \ge 0} X^{p^{2j}}/p^j$ is undefined in characteristic $p$); in characteristic zero with a mismatched ultrametric norm such as $K = \mathbb Q_3(\varpi)$, $\varpi^3 = 2$, $p = 2$, $\lVert 2 \rVert_3 = 1$, one has $\lVert [X^{16}](\mathrm{lamF}_{2,\varpi} - X - X^4) \rVert_3 = \lVert 8 \rVert_3 = 1 > 1/2$ and $\lVert [X^7](\mu - \mathrm{altF}_{K,2}) \rVert_3 = \lVert 4 \rVert_3 = 1 > 1/2$. Finally, in `LogRescaleUnique`, dropping $\mu'(0) = 0$ on the polynomial principal part $P(T) = T + T^4$ over $\mathbb Q_2(\varpi)$ admits a second $2$-adically integral compositional inverse $\mu'_P(X) = -1 - \frac{1}{3}X + \frac{2}{9}X^2 - \frac{20}{81}X^3 + \frac{1}{3}X^4 - \cdots$ expanded around the nonzero root $c = -1$ of $T + T^4 = 0$ ($P'(-1) = -3 \in \mathbb Z_2^\times$), whereas on the full infinite series $\mathrm{lamF}_{2,\varpi}$ ($\varpi \ne 0$) a nonzero constant in a field is non-nilpotent, so formal substitution diverges at the constant term and Mathlib's `PowerSeries.subst` falls back to the dummy series $0 \ne X$ (`Mathlib/RingTheory/MvPowerSeries/Substitution.lean:188–195`).

- **Actual consumption in `ThmSCore_of` (`src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/TheoremSFromKOneOf.lean:682–726`) [Lean, read].** The proposition `ThmSCore` (`CyclicPowerClassOfExpEquiv.lean:112–122`) quantifies over a characteristic-zero ultrametric field $K$, prime $p$, $\nu \ne 0$, $r_0, r_1$, matrices $\mathrm{om}, \mathrm{oms}$ satisfying `OmOK`, scalars $\lVert c \rVert, \lVert c' \rVert \le 1$, $\varpi^{p^2-1} = p$, an integral series $U_{\mathrm{in}}$, and an arbitrary $\mu \in K\llbracket X \rrbracket$ assuming **only** $\mu(0) = 0$ and $\mathrm{lamF}_{p,\varpi}(\mu(X)) = X$. Its proof `ThmSCore_of` consumes the supplies in exact order:

| Lines in `TheoremSFromKOneOf.lean` | Call & supplied arguments | Same-object witness / conclusion produced | Reading grade |
|---|---|---|---|
| `:685–686` | `h6 K p ϖ hp hn hϖ` (`LogRescale`) | Internal series $\mu_0$ with $\mu_0(0) = 0$, $\mathrm{lamF}_{p,\varpi}(\mu_0) = X$, and `hμa : ∀ n, ‖[X^n](μ0 - altF K p)‖ ≤ p⁻¹` | Local R3 (`[Lean, read]`) |
| `:687` | `h7 K p ϖ μ μ0 hp.two_le hpK hμ0 hμ00 hμ hμ0s` (`LogRescaleUnique`, with `hpK` from `[CharZero K]`) | Identifies `μ = μ0` (`rfl`), transferring `hμa` onto the caller's $\mu$ | Local R3 (`[Lean, read]`) |
| `:688–717` | `h1` (`RescaleCore`), `h4` (`ClassMul` with $U_{\mathrm{in}}(\psi)$, $\psi_x = \varpi X_x$), `h2` (`ClassSubst` with $\phi = \mathrm{sSub}(\mathrm{om},\mathrm{oms},\mu)$, using `hμa` in `integral_sSub`) | `a3` placing $F_{\mathrm{sub}} = \Phi(\exp(-G_{\mathrm{tot}}(\varpi)) U_{\mathrm{in}}(\psi))$ in $\mathcal C_p(\Phi(\mathrm{hh1}))$ with fixed witnesses $B_i = \Phi(u_i V \cdot U_{\mathrm{in}}(\psi))$ | Inherited §§8.4.28–8.4.30 (same-source reviewed) + local R3 glue |
| `:718` | `h5 K p ν r0 r1 om oms c c' μ hp hn hO hc hc' hμ0 hμa` (`TwoSums`) | Integral $Y$ with $Y(0) = 0$ and $\Phi(\mathrm{hh1}) = \mathrm{hhS}_p(u_S(c,c')) + pY$ | Named `[Lean]` boundary |
| `:719–725` | `h3 K _ (p:K) hpK _ _ (-Y) _ ... a3` (`ClassChange` with shift **$-Y$**) | `a4` placing $F_{\mathrm{sub}}$ in $\mathcal C_p(\Phi(\mathrm{hh1}) + p(-Y)) = \mathcal C_p(\mathrm{hhS}_p(u_S(c,c')))$ with fixed witnesses $W_b = \mathrm{chU}(-Y, B, b)$, where $[n]W_b = \sum_{a=0}^{\lvert n \rvert} \binom{b+a}{b} Y^a [n]B_{b+a}$ | Local R3 (`[Lean, read]`) |

  In `FinalS.lean:26, 35–41, 63`, `classChange_statement`, `log_rescale_alt`, and `log_rescale_unique` instantiate `h3`, `h6`, and `h7` in `thmSCore`, which feeds `theorem_s_from_k_one` (`CyclicPowerClassOfExpEquiv`) and `thmSFull`; `Top.logRescale` is also called directly in `ThetaIntegerIsSSubstitution.lean:264` (`kernel_of_f`) and `WChain.lean:54` (`chainModel_statement`). Meanwhile `TwoSums` (`two_sums`), the deeper comparison helpers inside `integral_sSub` (`cg_subst_of_small`, `cg_altF_lin`, `wE_step2`, `norm_pow_sub_pow`), `SimeqRules`, `theorem_s_from_k_one_of`, `ThmSFull_of`, and the three Gauss kernels (`kernel_a_one_generic`, `kernel_a_two_generic`, `kernel_b_generic`), `ea_brClass`, and `minor_hits` remain at their named `[Lean]` boundaries.

- **Literature precedent and attribution [Expository].** Existence and uniqueness of the two-sided compositional inverse of a zero-constant formal power series $P(X) = uX + O(X^2)$ ($u \in R^\times$) over an arbitrary commutative ring $R$ are classical (`[Lazard1955]`, §I, p. 253, eq. (1.4), citing Bourbaki *Algèbre*, Ch. IV, §5) and are formalized in pinned Mathlib (`PowerSeries/Substitution.lean:434–599`, by Antoine Chambert-Loir and María Inés de Frutos Fernández), while iterated Frobenius compatibility with `expand` comes from `MvPowerSeries/Expand.lean:233–258` (by Wenrong Zou). The height-two logarithm $\sum_{j \ge 0} X^{p^{2j}}/p^j$ is the classical Lubin–Tate formal logarithm associated with the endomorphism $pT + T^{p^2}$ (`[LubinTate1965]`, pp. 380–384; cf. `[Hazewinkel1978]`), and the root $\varpi^{p^2-1} = p$ mirrors Dwork's splitting-function scaling (`[Dwork1962]`, §4(a), pp. 55–56) [Paper]. Specializing ring-level inversion to $\mathcal O_K$ and $\mathcal O_K/(p)$ to extract `hμa` for `lamF` and `altF`, together with the arbitrary-variable binomial control-class shift `ClassChange` and the `ThmSCore_of` assembly, belongs to the Alpöge–Claude A2 archive. Our worked calculations at $p = 2, 3$, the sharp degree-$16$ check, and the original-definition counter-controls are textbook exposition verified by exact rational arithmetic (`710` assertions in `verify_examples.py`), distinct from Lean kernel replay or full export verification. [Source record](../sources/SOURCES.md#ch08-control-class-change-log-rescale-sources)

### 8.4.32 Why the two controls differ by a multiple of p

**Motivation.** The class after integral substitution has control $\Phi(\mathrm{hh1})$, where $\Phi=\operatorname{subst}(\mathrm{sSub}(\mathrm{om},\mathrm{oms},\mu))$. The target control is the cyclic sum $\mathrm{hhS}_p(u_S(c,c'))$. The discrepancy matters because the class uses powers of the control divided by powers of $p$. [§8.4.31](#8431-control-class-change-and-the-existence-and-uniqueness-of-the-rescaled-logarithm) permits an integral change in the control divided by $p$, provided the change has zero constant coefficient. To find that change, we first compare each substituted coordinate with a series that stays within its parity class. Raising a coordinate to the $p$th power shifts the **coefficient index** one step. Same-parity duality then pairs the shifted coefficient with its matching index in the second factor. The result is the cyclic sum.

**Worked examples [Expository].** In both examples take $\nu=r_0=r_1=1$, suppress the singleton indices, and write $x,y$ for the even and odd target variables. Put $A(t)=\sum_{j\ge0}(-1)^jt^{p^{2j}}$, $\mu(t)=A(t)+pt^2$, and take $c=1$, $c'=2$. This gives $\mu(0)=0$ and the all-coefficient bound on $\mu-A$, with the only nonzero difference equal to $p$ in degree two. If $U=\mu(\mathrm{oms}(0)x)$ and $V=\mu(\mathrm{om}(1)y)$, the two controls in these examples are the full series
$$
 H=UV^p-2U^pV,\qquad H'=A(y)^pA(x)-2A(x)^pA(y).
$$
Indeed, the shift by $2j$ is trivial in $\mathbb Z/2$. The displayed coefficient computations below use these series in the given fields.

1. **At $p=2$ over $\mathbb Q_2$.** Take $\mathrm{om}=(3,3)$ and $\mathrm{oms}=(1/3,1/3)$. Both rows consist of units. Their one-step Frobenius differences are $3-9=-6$ and $1/3-1/9=2/9$ at both indices, and $\mathrm{oms}(s)\mathrm{om}(s)=1$ on each parity. Write $U=x/3+2x^2/9+O(x^4)$ and $V=3y+18y^2+O(y^4)$. The degree-two and degree-three parts of $V^2$ are $9y^2$ and $108y^3$, and those of $U^2$ are $x^2/9$ and $4x^3/27$. Through degree four,
   $$
   \begin{aligned}
   H&=3xy^2-\tfrac23x^2y+36xy^3-2x^2y^2-\tfrac89x^3y+O(5),\\
   H'&=xy^2-2x^2y+O(5),\\
   Y&=xy^2+\tfrac23x^2y+18xy^3-x^2y^2-\tfrac49x^3y+O(5).
   \end{aligned}
   $$
   Here $O(d)$ denotes terms of total degree at least $d$. At $x^2y^2$, the two products of $H$ give $(2/9)9=2$ and $-2(1/9)18=-4$. The coefficient of $xy^2$ in $H-H'$ is $2$ and attains the bound $1/2$. A factor from the first sparse tail, of degree four in one coordinate, can first enter either control in degree six.

2. **At $p=3$ over $\mathbb Q_3(i)$, $i^2=-1$.** The polynomial $t^2+1$ is irreducible modulo $3$, and the norm of $a+bi$ is $\max(|a|_3,|b|_3)$. To see multiplicativity directly, scale each nonzero factor by a power of $3$ to make its coefficients integral with a nonzero reduction. Their product has nonzero reduction in $\mathbb F_3[t]/(t^2+1)$. Take $\mathrm{om}=(i,-i)$ and $\mathrm{oms}=(-i,i)$ in even–odd order. Cubing sends each entry to the next in its row, including the wrap from odd to even. The entries are units and the two same-parity products are $1$. Now $U=-ix-3x^2+O(x^9)$ and $V=-iy-3y^2+O(y^9)$, so $U^3=ix^3+9x^4+O(x^5)$ and $V^3=iy^3+9y^4+O(y^5)$. Through degree five,
   $$
   \begin{aligned}
   H&=xy^3-2x^3y-9ixy^4-3ix^2y^3+6ix^3y^2+18ix^4y+O(6),\\
   H'&=xy^3-2x^3y+O(6),\\
   Y&=-3ixy^4-ix^2y^3+2ix^3y^2+6ix^4y+O(6).
   \end{aligned}
   $$
   For instance $[x^2y^3]H=(-3)i$, and $[x^3y^2]H=-2i(-3)$. The coefficient $-3i$ of $H-H'$ has norm $1/3$. The first sparse tail has degree nine and can first enter either control in degree twelve.

**Definitions [Lean, read].** Let $K$ be an ultrametric normed field, let $p$ be prime with $|p|=p^{-1}$, and put $q=p^2$. Let $S=\mathbb Z/(2\nu)$ for $\nu>0$, $B=\mathrm{Fin}(r_0)\times\mathrm{Fin}(r_1)$, $E=\mathrm{Fin}(\nu)\times B$, and $J=S\times B$. These last two sets are the archive's `EV` and `ZV`. The parity of $s\in S$ is the parity of its standard representative. Addition by one exchanges the two parities even at wraparound, since reducing modulo $2\nu$ subtracts a multiple of two. Addition by two preserves parity. For $b\in B$ write $Z_{s,b}$ for the target variables and $X_{0,e},X_{1,e}$ for the false and true source variables.

For $\mathrm{om},\mathrm{oms}:\mathrm{Fin}(\nu)\times S\to K$, the three `OmOK` conditions are
$$
 \begin{aligned}
 |u(r,s)|&\le1,\qquad |u(r,s+1)-u(r,s)^p|\le p^{-1}
 &&(u=\mathrm{om},\mathrm{oms};\ r,s\text{ arbitrary}),\\
 \sum_r\mathrm{oms}(r,t)\mathrm{om}(r,s)&=\delta_{t,s}
 &&(s,t\text{ of the same parity}).
 \end{aligned}
$$
The first line gives the norm and Frobenius hypotheses, and the second is exact same-parity duality. Define
$$
 A(T)=\mathrm{altF}_{K,p}(T)=\sum_{j\ge0}(-1)^jT^{q^j},\qquad
 P_{s,b}=\mathrm{sPos}_p(s,b)=\sum_{j\ge0}(-1)^j Z_{s-2j,b}^{q^j}.
$$
The powers and cyclic shifts have separate roles. At degree $d$, a displayed sum only uses $j$ with $q^j\le d$. Let $c,c'\in K$ have norms at most one. Set
$$
 \begin{aligned}
 \mathrm{hh1}&=\sum_{e\in E}(cX_{0,e}X_{1,e}^p-c'X_{0,e}^pX_{1,e}),\\
 u_S(c,c')(s)&=\begin{cases}-c'&s\text{ even},\\c&s\text{ odd},\end{cases}\qquad
 \mathrm{hhS}_p(u)=\sum_{s\in S}\sum_{b\in B}u(s)P_{s,b}^pP_{s+1,b}.
 \end{aligned}
$$
Given one $\mu\in K\llbracket T\rrbracket$ with $\mu(0)=0$ and $|[T^n](\mu-A)|\le p^{-1}$ for every $n\ge0$, define
$$
 L_{0,e}=\sum_{s\text{ even}}\mathrm{oms}(r,s)Z_{s,b},\qquad
 L_{1,e}=\sum_{s\text{ odd}}\mathrm{om}(r,s)Z_{s,b},\qquad
 F_{k,e}=\mu(L_{k,e})\quad(e=(r,b)).
$$
Thus $F_{k,e}$ is the original `sSub` and $\Phi$ sends $X_{k,e}$ to $F_{k,e}$. Write $C(a)$ for the constant series with value $a$ whenever scalar multiplication is written explicitly. The finite source and the zero constants of $F_{k,e}$ give `HasSubst`. The substitution algebra map fixes $C(a)$ and sends variables to $F_{k,e}$. [Source record](../sources/SOURCES.md#ch08-two-sums-sources)

**Lemma (the coordinate and its powered comparison) [Lean, read].** For fixed $e=(r,b)$ and $k=0,1$, take $u=\mathrm{oms}(r,\cdot)$ for $k=0$ and $u=\mathrm{om}(r,\cdot)$ for $k=1$. Define the two masks, corresponding to `wE` and `wE'`, by
$$
 w(s)=\mathbf1_{s\equiv k\bmod 2}\,u(s),\qquad
 w'(s)=\mathbf1_{s\equiv k\bmod 2}\,u(s+1).
$$
Set $D_{k,e}=\sum_s w(s)P_{s,b}$ and $Q_{k,e}=\sum_s w'(s)P_{s,b}^p$, the corresponding `posW` and `posW'`. They are integral and have zero constant term. For every coefficient,
$$
 F_{k,e}\equiv D_{k,e},\qquad F_{k,e}^p\equiv Q_{k,e}\pmod {p}.
$$
Here integral means that coefficients lie in $\mathcal O=\{a\in K:|a|\le1\}$, and the congruences mean that every difference coefficient has norm at most $p^{-1}$.

*Proof.* The norm relation gives $p\ne0$ in $K$ and $a\in p\mathcal O$ exactly when $|a|\le p^{-1}$. The coefficient reduction $\mathcal O\llbracket Z_J\rrbracket\to(\mathcal O/p\mathcal O)\llbracket Z_J\rrbracket$ is a ring homomorphism by finite Cauchy products. The quotient has characteristic $p$ since $p$ is prime and $1\notin p\mathcal O$. This argument works even if $\mathcal O/p\mathcal O$ has nilpotents. Use a bar for reduction. The integral series available here include $A$, the $P_{s,b}$, the masks and their sums, and the substituted coordinates by the inherited integrality supply. In the proof, integral powers and sums use the closure results of [§8.4.31](#8431-control-class-change-and-the-existence-and-uniqueness-of-the-rescaled-logarithm).

First compare $\mu(L_{k,e})$ with $A(L_{k,e})$. If $L=L_{k,e}$ and $d$ is the degree of the target index $m$, the difference is
$$
 [m]\bigl(\mu(L)-A(L)\bigr)=
 \sum_{n=0}^{d}[T^n](\mu-A)\,[m]L^n.
$$
The formula is the pinned coefficient formula at a zero-constant input. Terms with $n>d$ vanish and each displayed summand belongs to $p\mathcal O$ by integrality of $L^n$. This is `cg_subst_of_small`.

Next, the one-step congruence gives $\bar u(s+1)=\bar u(s)^p$. Iterating twice and using unchanged parity gives $\bar w(s+2)=\bar w(s)^q$, including the inactive parity where both sides vanish. The archive proves this through `wE_step2` using the estimate on powers of unit-ball elements. That estimate follows by induction from
$$
 a^{m+1}-b^{m+1}=a^m(a-b)+(a^m-b^m)b.
$$
Multiplication by either integral factor and the ultrametric bound preserve $|a-b|\le p^{-1}$ through the induction, starting at $a^0-b^0=0$. Equivalently, equality of the reductions is preserved by powers.

By the binomial theorem in characteristic $p$, the $p$th power of a finite sum is the sum of its $p$th powers. The middle binomial coefficients for two summands are divisible by $p$, and induction adds further summands. Iterating $2j$ times in the target ring gives
$$
 \overline{L^{q^j}}
 =\sum_{s\in S}\bar w(s+2j) Z_{s,b}^{q^j}.
$$
Consequently
$$
 \overline{A(L)}
 =\sum_{j\ge0}(-1)^j\sum_s\bar w(s+2j)Z_{s,b}^{q^j}
 =\sum_s \bar w(s)\overline{P_{s,b}}.
$$
The second equality makes the change $s\mapsto s+2j$ at each $j$. Each coefficient uses finitely many $j$, which justifies reducing and reorganizing the full series. This is `cg_lin_pow` followed by `cg_altF_lin`. It proves the first congruence with the same $\mu$ as in the substitution.

For the powered comparison, $\bar w(s)^p=\bar w'(s)$ by the one-step congruence on the active parity and the zero masks on the other parity. Thus
$$
 \overline{F_{k,e}^p}=\overline{D_{k,e}}^{,p}
 =\sum_s\bar w(s)^p\overline{P_{s,b}}^{,p}
 =\overline{Q_{k,e}}.
$$
The mask in $w'$ is still tested at $s$. Its coefficient is sampled at $s+1$ while the variable series is $P_{s,b}^p$. This is the distinction that yields the required adjacent pairing. [Source record](../sources/SOURCES.md#ch08-two-sums-sources)

**Theorem (comparison of the two original controls, `TwoSums`) [Lean, read].** For every choice of the field, parameters, matrices, scalars and single series $\mu$ under the hypotheses above, there is an integral $Y\in K\llbracket Z_J\rrbracket$ with $Y(0)=0$ and
$$
 \operatorname{subst}(\mathrm{sSub}(\mathrm{om},\mathrm{oms},\mu))(\mathrm{hh1})
 =\mathrm{hhS}_p(u_S(c,c'))+C(p)Y.
$$

*Proof.* The algebra map gives the first exact expansion, `subst_hh_eq_sum`,
$$
 H=\Phi(\mathrm{hh1})=\sum_e(cF_{0,e}F_{1,e}^p-c'F_{0,e}^pF_{1,e}).
$$
For the second, fix $b\in B$ and expand the product of the two finite cyclic sums in each term. In $\sum_r D_{0,e}Q_{1,e}$, the coefficient of the product written as $P_{t,b}P_{s,b}^p$ in the double sum is zero unless $t$ is even and $s$ odd. At those indices it is
$$
 \sum_r \mathrm{oms}(r,t)\mathrm{om}(r,s+1)=\delta_{t,s+1}.
$$
Here $t$ and $s+1$ have the same parity. For $\sum_r Q_{0,e}D_{1,e}$ the indices are $s$ even and $t$ odd, with coefficient $\sum_r\mathrm{oms}(r,s+1)\mathrm{om}(r,t)=\delta_{s+1,t}$. These are weights in a finite expansion before collecting power-series coefficients. Both contractions therefore leave $P_{s,b}^pP_{s+1,b}$, with weight $c$ on odd $s$ and $-c'$ on even $s$. It follows that the second exact expansion, `hhS_eq`, is
$$
 H'=\mathrm{hhS}_p(u_S(c,c'))=\sum_e(cD_{0,e}Q_{1,e}-c'Q_{0,e}D_{1,e}).
$$

To construct the correction term by term, put
$$
 R_{k,e}=\frac{F_{k,e}-D_{k,e}}p,\qquad
 T_{k,e}=\frac{F_{k,e}^p-Q_{k,e}}p .
$$
The lemma gives norm at most one for every coefficient of both quotients. Their constants vanish because $F_{k,e}$, $D_{k,e}$ and $Q_{k,e}$ have zero constant and the norm relation ensures that $(p:K)\ne0$. Define
$$
 Y=\sum_e\bigl(
   cF_{0,e}T_{1,e}+cQ_{1,e}R_{0,e}
   -c'F_{0,e}^pR_{1,e}-c'D_{1,e}T_{0,e}
 \bigr).
$$
Each product is integral by closure under multiplication and the scalar unit bounds. Its constant vanishes, and the same holds for the finite sum. The two differences of products telescope as
$$
 \begin{aligned}
 F_{0,e}F_{1,e}^p-D_{0,e}Q_{1,e}
   &=F_{0,e}(F_{1,e}^p-Q_{1,e})+Q_{1,e}(F_{0,e}-D_{0,e}),\\
 F_{0,e}^pF_{1,e}-Q_{0,e}D_{1,e}
   &=F_{0,e}^p(F_{1,e}-D_{1,e})+D_{1,e}(F_{0,e}^p-Q_{0,e}).
 \end{aligned}
$$
Multiplying the definition of $Y$ by $p$ now gives $H-H'$. Since $p$ is nonzero, the result is exactly the archive's witness $C(p^{-1})(H-H')$. At each multi-index the proof of `cg_two_sums` supplies $|[m](H-H')|\le p^{-1}$, and `two_sums` multiplies that coefficient bound by $|p^{-1}|=p$. Thus the construction and the archive agree in all degrees. [Source record](../sources/SOURCES.md#ch08-two-sums-sources)

**Notes.**

- **Boundary cases.** At $p=2$, the norm and Frobenius arguments still apply, and the signs in the asserted identity are identities over $K$ even when their reductions coincide. The parity comes from $2\nu$, independent of $p$. If $r_0=0$ or $r_1=0$, both $E$ and $J$ are empty, the two controls vanish and the quotient gives $Y=0$. The `OmOK` hypotheses remain as stated on the matrices indexed by $\mathrm{Fin}(\nu)\times S$.
- **Deleting same-parity duality [Expository].** In the legal $p=3$ example multiply the entire $\mathrm{oms}$ row by $2$ and leave everything else fixed, including $\mu$. The entries retain norm one and the new Frobenius difference for that row is $(2-2^3)u(s+1)=-6u(s+1)$, which belongs to $3\mathcal O$. The diagonal pairings are now $2$. At $xy^3$ only the linear term of $U$ and the cubed linear term of $V$ can contribute. They give $[xy^3]H=(-2i)i=2$, whereas $[xy^3]H'=1$. Hence $[xy^3]Y=1/3$ would have norm three. No integral correction exists.
- **Deleting the one-step Frobenius congruence [Expository].** In the same $p=3$ example use constant rows $\mathrm{om}=(i,i)$, $\mathrm{oms}=(-i,-i)$, leaving the other inputs fixed. The unit bounds and same-parity duality hold. In the $\mathrm{om}$ row the Frobenius difference is $i-i^3=2i$, a unit, and the $\mathrm{oms}$ row has the opposite difference. Now $[xy^3]H=(-i)i^3=-1$, so the difference from $H'$ has coefficient $-2$. The forced coefficient $-2/3$ of $Y$ has norm three. In fact the two-step congruence still holds exactly in these constant rows because $i^9=i$ and $(-i)^9=-i$. The comparison of the powered coordinate needs the one-step condition.
- **The actual direction of the change [Lean, read].** In `ThmSCore_of`, lines 686–687 apply `LogRescale` and `LogRescaleUnique` from §8.4.31 to identify the caller's right inverse with the inverse carrying the all-coefficient bound `hμa`. Lines 698 and 717 use that same series for `integral_sSub` and the `ClassSubst` conclusion `a3` with control $H$. At line 718, `h5` receives the same $K,p,\nu,r_0,r_1,\mathrm{om},\mathrm{oms},c,c',\mu$, the same `OmOK`, and `hμa`. Lines 719–725 call `ClassChange` on `a3` with shift $-Y$, since $H+p(-Y)=H'$. The zero constant and integrality conditions hold for $-Y$. The class witness formula from §8.4.31 consequently uses powers of $Y$ inside the new witnesses. [Source record](../sources/SOURCES.md#ch08-two-sums-sources)
- **Reading scope and attribution.** The comparison is the Alpöge–Claude archive's `two_sums`. The formal substitution API is pinned Mathlib. The quotient calculation specializes the classical Frobenius endomorphism in characteristic $p$. The two local models, deleted-hypothesis examples and coefficientwise exposition are contributions of this book. `SimeqRules`, the outer Theorem S assembly and the three Gauss kernels are named inputs or downstream steps. The local proof-body reading, exact arithmetic examples, Lean kernel replay and peer review are distinct records. [Source record](../sources/SOURCES.md#ch08-two-sums-sources)

### 8.4.33 Sharp row bounds for true columns

**Motivation.** An integral input to a composite column can acquire denominators along the chain. At a place $w$ over the level prime $T_u$, the reference column and the twisted column must land in the final lattice after multiplication by a scalar of sufficient valuation. The threshold is $m\,\mathrm{EatT}(D,u,w)$ in units normalized by the ramification index. Away from the level prime and the generator primes, the period argument of §§8.4.1–8.4.5 uses the gain from the local formal-group system. The two estimates enter different branches of the same admissibility proof.

#### Two worked examples

Use a discrete valuation with $v_w(\pi)=1$, a final local lattice $O_w b$, and an input lattice $O_w a$. Each row specifies a linear map by the image of $a$. These are lattice models of the numerical bound, with the rank and weight parameters substituted into the archive formula. In the global theorem the level prime must exceed $2fN(m)+1$. Here $5$ and $7$ serve as the primes of the local test lattices.

**At $p=5$.** Take $m=2$, $k=6$, $t=13$, $f=2$, one top embedding, sum of weights $3$, and a seen place. Then $N(m)=6+2(13+1)=34$ and
$\mathrm{EatT}=2\cdot3+2\cdot34+14\cdot3/4=169/2$.
Use ramification index $1$ and uniformizer $5$. The integral scale exponent is $169$.

| Image of $a$ | Valuation | Image after scaling by $5^{169}$ |
| --- | ---: | --- |
| $5^{-169}b$ | $-169$ | $b$ |
| $2\cdot5^{-168}b$ | $-168$ | $10b$ |
| $5^{-3}b$ | $-3$ | $5^{166}b$ |

Every integral multiple of $a$ has integral scaled image. On the first row, $5^{168}$ leaves $5^{-1}b$. Thus $-169$ is attained and $169$ is the least uniform scaling exponent.

**At $p=7$.** Take $m=4$, $k=8$, $t=17$, $f=4$, one top embedding, sum of weights $5$, and a seen place. Then $N(m)=8+4(17+1)=80$ and
$\mathrm{EatT}=2\cdot5+4\cdot80+18\cdot5/4=705/2$.
Use a local field with $\pi^2=7$ and ramification index $2$. The normalized bound is $-1410$ and the ordinary valuation bound is $-2820$.

| Image of $a$ | Valuation | Image after scaling by $7^{1410}=\pi^{2820}$ |
| --- | ---: | --- |
| $\pi^{-2818}b$ | $-2818$ | $\pi^2 b$ |
| $3\pi^{-2820}b$ | $-2820$ | $3b$ |
| $7^{-2}b$ | $-4$ | $\pi^{2816}b$ |

Every integral multiple again has integral scaled image. The second row attains the bound. A scalar of ordinary valuation $2819$ leaves a nonintegral multiple of $b$ on that row. In both examples, $\mathrm{EatT}$ is half-integral but $m\,\mathrm{EatT}$ is integral.

**Odd powers at the same two numerical primes.** For a separate off-level gain calculation, use two cyclic positions $0,1$, top set $\mathrm{TT}=\{0\}$, $k_1=1$, $t=1$, $j=1$, zero shifts at all levels, and the weight lists $(p^3,0)$ and $(1,0)$. The top gap is $\alpha_0=p^3$. Every odd shift of position $0$ goes to position $1$, of capacity $1$. The set of excluded opposite-parity top distances is empty. The dimension factors in the error are $NN(0)=2$, $NN(1)=4$, and the residual sizes are $0,1$. The logarithmic counts of $p^3$ and $1$ are $4$ and $1$, giving $\mathrm{de}=4\cdot4+2\cdot4\cdot1+4^2=40$.

| $p$ | Odd terms before taking positive parts | Positive-part sum | $g_A$ | $g_B$ |
| --- | --- | ---: | ---: | ---: |
| $5$ | $25-1,\ 1-1,\ 1/25-1,\ 1/625-1,\ldots$ | $24$ | $-16$ | $625/24-40=-335/24$ |
| $7$ | $49-1,\ 1-1,\ 1/49-1,\ 1/2401-1,\ldots$ | $48$ | $8$ | $2401/48-40=481/48$ |

All terms past the second are negative. No odd top contributes a clipped sum to $g_B$, so its full geometric sum is $p^3\cdot p/(p^2-1)$ before the error. These are gain values before the subsequent place and service tests.

#### True columns and the exact bound

**Definition.** The true-column datum $I:\mathrm{TC}(B,X)$ is an abbreviation for $\mathrm{ColIn}(B,X)$. Over a base $B$ and parameters $X:\mathrm{PreX}(B.\mathrm{toPre})$, it includes the Hermitian frame, characters, prime selector, finite injectively indexed tuples with a trivial reference tuple, and auxiliary chain data. Its `Ok` predicate includes the diagonal spaces, ties of character data, selector and prime conditions, sharp flags, indices and ambient compatibility. `JetsIn` requires, for every tuple, word and adjacent step, that the designated rational-degree jet coefficients lie in the coefficient field. `BaseSigns B` is the sign law for the base weights. The proof $l:I.\mathrm{Laws}$ ties the chains, levels, forms, periods and lattices. The proof $l_0:I.\mathrm{Law0}(l)$ gives a linear equivalence on level zero for each twist, preserving the lattice and intertwining the embeddings. The later data $Z:\mathrm{TC.Later}(B,I.\mathrm{cols}(l))$ complete $D=I.\mathrm{rec7}(l,Z)$ and the twisted forms $T=I.\mathrm{tw}(l,l_0,Z)$.

Write $e_w$ for the ramification index, $H$ for the set counted by `topsOf`, and $W_\tau$ for `Wtau D u τ`. If the reference frame sees $w$, then
$E=\mathrm{EatT}(D,u,w)=2\sum_\tau W_\tau+fN(m)+|H|(t+1)(m+1)/4$.
Otherwise $E=0$. At threshold $s$, `VGe` means that the final output $y$ has a factorization $y=c z$, where $z$ is in the localized final lattice and $c=0$ or $v_w(c)\ge e_w s$. The predicate `ColGeTw` additionally requires that the embedding of $y$ be the composite column applied to the embedded and twisted input.

**Lemma 8.33 (Reference and twisted sharp row bounds) [Lean, read].** For every $B,X,I$ with `I.Ok`, `I.JetsIn` and `BaseSigns B`, for every $l,l_0,Z$ as above, every division datum $D_x:\mathrm{DivX}(D)$, and every word $u$, the following hold.

1. `Conclusion5Sharp D u`. At every $w$ above $T_u$, for every scalar $c$ of finite integral valuation $n\ge e_w mE$, the scaled reference column sends every $x\in\mathrm{Nlam}(D,u,w)$ into the final local lattice.
2. For every $w$ of residue characteristic $T_u$, every $\mu$ satisfying `UsedT D μ`, $\mu\ne\mu_0$ and $T_u\notin D_x.Q_p(\mu)$, and every $x\in\mathrm{Nlam}(D,u,w)$, the twisted column satisfies `ColGeTw` at $s=-mE$. It has a final-lattice witness with scalar of ordinary valuation at least $-e_w m E$.

#### Proof

1. **Assemble the chain and its five laws.** The wrapper `trueColumns_row_sharp_bounds` calls `row_true`. For a tuple $a$ and word $u$, `fivePointLaws_trueChains` supplies the specific record `dat I l Z u a`, identifies its chain with that twist of $T$, and supplies split charts up through level $m$ and the `Sees` condition. For each step $i<m$ it supplies a kernel satisfying `KerEq`, `KerDil`, `KerUK`, `KerBar` and `KerP`. In `laws_true_fam`, normalized theta equivariance and lattice data feed the representative comparison for `KerEq`. Jet field membership enters the movement law used for `KerUK`. The conjugate-prime and level-prime laws use `JetMoments` and the `Published.InducedSimpleLowestAlcove` interface supplied by `weylModule_simple_closedLowestAlcove`.
2. **Supply the size and weight hypotheses.** The host CM degree is $2f$. Combining `X.a_gt` and `X.T_gt u` gives $2fN(m)+1<T_u$, the required dimension-times-rank inequality for the assembled record. The equivalence `wtSigns_assemble_iff` takes the base sign condition to weight signs for the same record.
3. **Pass from coefficient to point kernels.** Choose a level-prime point model for each split chart, then coordinates whose value lattices agree with the Weyl lattices. Realize the five-law coefficient kernels as point kernels. The target law gives stability of forms, the Hecke law gives $U$-operator commutation, and the size bound gives unit stabilizer orders. The sign law gives weight bounds. For a seen place put $A=2\sum_\tau W_\tau+fN(m)$ and $h=|H|$. The one-step proof applies the point-kernel lattice law, uses the unit stabilizer denominators, and applies the $U$-operators and the coordinate restriction. Its exponent is bounded by $A$ because the sum of the remaining leading weights and the sum of the division weights are each bounded by $\sum_\tau W_\tau$, and $fN(i)\le fN(m)$. At an unseen place the conjugate-prime kernel bound gives the step with exponent zero. Set $s_0=(t+1)/2$. At a seen place, moving the product of the $h$ local $U$-operators through one kernel contributes a factor $T_u^{s_0h}$. Moving it through a partial chain of length $i+1$ contributes $T_u^{s_0h(i+1)}$. Starting with exponent zero, the lattice induction therefore adds $A+s_0h(i+1)$ at step $i\to i+1$. Its final exponent is
   $mA+s_0h\sum_{j=1}^m j=mA+h(t+1)m(m+1)/4=mE$.
   The induction acts first on the local level-zero lattice. The definition of $\mathrm{Nlam}$ applies the initial $U$-product to the power $m$ on $\mathrm{Sram}$, a sublattice of the local level-zero lattice, and includes a factor $T_u^a$ with $a\ge0$ by the weight bounds. Thus on this input the ratio $c T_u^a/T_u^{mE}$ is integral whenever $v_w(c)\ge e_wmE$. Multiplying the inductive witness by that ratio proves the stated inclusion. At an unseen place the $U$-index set is empty and the loss is zero. Rewriting the chain equality returns `Conclusion5Sharp` for the given tuple's twist.
4. **Read the reference case and transport the twisted inputs.** For $a=\mu_0$, `own_eq` identifies the chain with the reference chain, and `levelChainSharpColumnValuation_ownChain_iff` gives the first assertion. For each twist, `Step0Tie` supplies agreement of the seen flag and inclusion of the image of the reference $\mathrm{Nlam}$ in the twisted $\mathrm{Nlam}$. Its producer uses the level-zero equivalence together with the compatibility of the norm and $U$ operators. The weights agree because both chains use the same weight specification. Their suprema in the exponent formula therefore agree, and the seen flags give the same $E$. Applying the last-step estimate to the transported input produces a final-lattice vector $z$ representing $c$ times the desired column.
5. **Remove the scalar.** Since $m$ is even and $t$ is odd, $m(t+1)/4$ is integral, so $K=mE$ is integral in both cases of the seen flag. Surjectivity of the place valuation gives a scalar $c$ of valuation $e_wK$. The valuation is finite, so $c\ne0$. The vector $y=c^{-1}z$ embeds as the unscaled column, and the scalar $c^{-1}$ has valuation exactly $-e_wK$. This proves `VGe` and hence `ColGeTw`. In this branch `row_true` discards the proofs of the used-tuple, nonreference and exclusion conditions. They specify the exported consumer domain. The local transport and scalar argument apply to every tuple at that level prime. $\square$

**Deleting a premise.** Keep the five-adic example's first map on the twisted lattice $O_w a$ and the scaling exponent $169$. Delete preservation of the input lattice by the level-zero twist and use $a\mapsto 5^{-1}a$. The twisted chain still sends its own integral inputs into the final lattice after multiplication by $5^{169}$. The reference input $a$ now gives $5^{-170}b$, and scaling leaves $5^{-1}b$. The bound fails in the local lattice implication of steps 4–5 without the input transport supplied by `Step0Tie`.

#### How the two branches meet

For a prime $p$, the supersingular height-two slope parameter in `FormalGroupSystem.gam` is
$p/(p^2-1)=p^{-1}/(1-p^{-2})=\sum_{e\ge0}p^{-(2e+1)}$.
Multiplying by $\alpha_s$ gives the uncut contribution for top position $s$. The gain $g_B$ subtracts the capacity-clipped terms for odd tops and the degree error. The gain $g_A$ takes positive excess over the capacity at each cyclic odd shift, omits the exact distances in `dSet`, and subtracts the degree error. The formal-group system uses these as `gv` and `g0v`. In particular `VolumeRatio₂` reads `g0v`, and `gainD_le_gainS` compares the arithmetic chain gain to the served gain in `totS`. The odd powers enter this off-level gain calculation. The level-prime constant in Lemma 8.33 comes from the weights, rank and length of the chain.

| Read site | Value consumed |
| --- | --- |
| `ClosingTrueCols.lean:12–14` and `LevelPrimeColumnValuationsBundlePointsOverColumn.lean:11–19` | Package the conjunction as `Conclusion5Sharp` and `TwistedColumnBoundAtT` and transport it to the constructed bundle-point row. |
| `SixRowsAtMember.lean:24`, `LinkROfIsLinked.lean:50–66`, `NonemptyHypsOfAllRows.lean:27,90` and `ShapeOf.lean:30` | Carry that row as `aP10` to the family closure. |
| `AdmissibleAtGeneratorPlaces.lean:102–105,227–236,294` | At $T_u$ use the reference and twisted bounds in the period pairing. Away from $T_u$ and the generator primes, use the service's `WeilJacquetShalikaLaw.Conclusion1` through `admissible_off_twist_places` at lines 175 and 187. |
| `TopShape.lean:40–47`, `IndefiniteRealisationChoice.lean:56–61,100–112` and `DIVRecBridgeSel.lean:178–205` | Pass the joined family result `adm2` into `DivisionKernelConstantBounds.adm2`. The bridge uses these bounds alongside the independently assembled `DivisionKernelData` to close `LinkDIVt`. |

**Reading boundary.** Local R3 covers the statement, `row_true`, the last-step producer and the first-layer chain, stability, lattice-transport and scalar bodies. The unit-period jet-moment supply is read in [§8.4.34](#8434-unit-period-moments-and-the-two-kernel-lattice-bounds). The deeper point models and theta inputs, including the lowest-alcove supplier, retain their own reading scope. On the off-level branch, `FormalGroupSystem.admitted` is an explicit conjunction. `entry_mem` projects `adm7` and uses its coefficient-to-lattice implication for `FormB`; it also uses `ArchimedeanSignatureMatching`. The `adm11` hypothesis enters the low-term route recorded in §8.4.5. The off-level `Conclusion1` and the full `DivisionKernelData` cone retain their audit status. `FormalGroupSystem.Conclusion1` and `Conclusion2` are the distinct single-kernel expansion and operator interfaces in that system. [Source ledger](../sources/SOURCES.md#ch08-true-column-row-sources)

---

### 8.4.34 Unit-period moments and the two kernel lattice bounds

**Motivation.** The kernels of §8.4.33 are tested at the two types of coefficient-field place above $p=T_u$. A finite list of Taylor coefficients can be recovered from integral combinations of point evaluations, with arbitrarily small error. That is the moment argument. At an inert site in the sum-over-primes service, the tests are instead the coefficients of column polynomials formed from a pending formal-group series. The local interpolation rule there is `FormalGroupSystem.adm7`. Identifying the coefficients, prime and lattice at each call explains where the two arguments meet the period bound.

#### Two worked examples [Expository]

**One atom, one variable.** Over $\mathbb Q_5$, start with evaluation at $1$ and push it forward by the translation $a\mapsto a+5$. The resulting functional is $\mu(h)=h(6)$ on continuous functions on $\mathbb Z_5$. Its norm is $1$ by the sup-norm bound and the constant function $1$. Use trivial phase, the point table $x^m$ and unit period $\Omega=2$. For $h_m(a)=(a/\Omega)^m$, the moments at $m=0,1,2$ are $(1,3,9)$. In the normalized point table $(x/\Omega)^m$ the single row $x=6$ with coefficient $1$ gives every moment exactly. At residue depth one the representative is $1$ and the row is $(1,1/2,1/4)$. Its errors in degrees $1,2$ are $5/2,35/4$, both of valuation $1$. At depth two the representative is $6$ and the errors are zero. In general the difference of the two $m$-th powers is divisible by the difference of their arguments, with the other factor integral, so a residue depth bounds the error simultaneously in every degree in this model.

Delete the unit-period condition and set $\Omega=5$. Before changing the point table, the identical integral functional on $a^m$ gives $(1,6,36)$. The normalized first moment is now $6/5$. Any integral combination of the **unscaled** integral rows $x^m$ with $x\in\mathbb Z_5$ has integral first coordinate. Its distance from $6/5$ is $5$. Thus normalized moments can leave the original integral ball even though the measure is contractive. If the table itself is rescaled by $5^{-m}$, a one-row representation still exists, but loses the unit normalization required of the archive's matrix factors. The same one-row formula works in every degree for evaluation at any translate in $1+5\mathbb Z_5$. It uses no assertion about existence of a global theta model.

**A skew target lattice and a class weight.** Take $O=\mathbb Z_7[\pi]$ with $\pi^2=7$, normalized by $v_7(7)=1$. Use $L'=O b_1+O b_2$ with $b_1=e_1$, $b_2=e_1+\pi e_2$. The coordinate tests of $(x,y)$ in this basis are $x-y/\pi$ and $y/\pi$. For a normalized summand take $z=\pi^3 b_1+2\pi^4 b_2=(\pi^3+2\pi^4,2\pi^5)$. Its pair of test valuations is $(3/2,2)$, giving $z\in\pi^3L'$ at $g=3/2$. With common scalar $1$ and class weight $14$, the coefficients of $z/14$ are $\pi/2,\pi^2$, giving valuations $(1/2,1)$. The loss $d_G=1$ is attained. For the deletion test, preserve the test values and allow the scalar converting tests into lattice coefficients to be $\pi^{-1}$ instead of an integral scalar. The first coordinate of $\pi^{-1}z/14$ has valuation $0$, below $g-d_G=1/2$. This isolates the integral normalization used in the interpolation proof of §8.4.7. It is a model of the lattice implication, with the Hecke normalization already included in $z$.

#### Definitions

For an odd split prime $p$ prime to the curve ideal norm, use an embedding $\lambda\colon\overline{\mathbb Q}\to\mathbb C_p$. On each admitted period-lattice pair and for each translate $t$ of order prime to $p$ modulo its period lattice, `MomentsAt` asks for $N_0$ prime to $p$. For each permitted basis $b$ indexed by $r$ coordinates, there is one continuous $\mathbb C_p$-linear functional $\mu$ on $C(\mathbb Z_p^r,\mathbb C_p)$ with operator norm at most one. For every depth $n$ and $y$ in `goodLifts` at $N_0,n$, the Weil translate of the translate by $t$ has algebraic coefficients. Its embedded directional jets equal $\mu$ applied to the continuous test functions specified by the phase $\kappa$ and products of the period-normalized pairings `pairN`. The functional is chosen before the depth, lift and direction tests. Its test at a natural vector $a$ is the embedded phase at $y$ times $\prod_{\ell=1}^{k}\operatorname{pairN}(b,y'_\ell)(a)$, for $k$ test directions. A generator of the good-lift group is a lattice vector scaled by the chosen complex embedding of $\kappa_0 N_0/p^n$, with $\kappa_0$ integral and its conjugate of embedded norm at most $p^{-2n}$. The Taylor-lattice predicate `admitted` here concerns the Hermitian lattice pair, whereas the pending-system predicate has the thirteen fields listed in `FormalGroupSystem.lean:771–773`. [Source ledger](../sources/SOURCES.md#ch08-unit-period-moment-sources)

For support $S_0$, table $A(x,m)$ and allowed indices $M$, `InIntClosure` means that for every finite $F\subseteq M$ and $\epsilon>0$ there are finitely supported $c_x$ on $S_0$ of norm at most $1$ such that $\lvert J(m)-\sum_x c_x A(x,m)\rvert_p<\epsilon$ for every $m\in F$. `JetMoments` specifies a unit $u_\tau$ at each embedding and uses this closure for the embedded finite coset sum `jetSum`, restricted to `RatIdx`. The rationality test defining `RatIdx` runs over the contributing cosets with nonzero weight. At a conjugate-prime place the support is `suppBar`, preserving the decorated maps on the local lattices. At a seen level-prime place the support is `suppP`, testing the adjoint on the kernel of the target decoration. The second point table is multiplied by $p^{-fN(i)}$. Both are assertions over places above the same $p=T_u$. [Source ledger](../sources/SOURCES.md#ch08-unit-period-moment-sources)

#### Lemma 8.34 (Transport of the level-prime moments) [Lean, read]

Given the translated Taylor algebraicity and movement laws of `MomEq.eq_and_alg`, and the lattice and smoothness transport `LatticeFactsAll`, the archive obtains `JetSumTable.JetMoments` on the data of `Dat.Ok` and `AnaOk`. For each word $u$, assume $p=T_u$ is prime and coprime to the curve ideal norm, and take $w,\iota$ with `Induces` $\iota,w$. The unit vector is chosen as $u_\tau=\lambda(c_D(s.iT\,\tau))/\Omega$ before the `MomAt` tests. Those tests retain the selector and host-set conditions, the coprimalities at the row primes, $i<m$ with $b=N(i+1)$, the two standard-at-$T$ decorations, and `OffDatum` (integral, coset-invariant) for the coset weight $\Xi_0$. The conclusions are the two place-conditional closures above. Supplying the separately named lowest-alcove input and the true-column data of §8.4.33 gives the two kernel laws used there.

**Proof.**

1. **Construct the unit and the functional.** `MomEq.eq_and_alg` pairs the Euler-product comparison $B.\mathrm{EqP}(\chi)$ with algebraicity for Taylor coefficients of translates of the normalized vector by lattice-torsion points. `MomFin.moments_fin` uses the split-prime period construction with scale $\delta_0$, chooses a ring equivalence extending $\lambda$, and sets the new period to $\Omega_0\,N(\mathfrak c)\,\lambda(\delta/\delta_0)$. Each factor has norm $1$. The base period supplies the first unit. The ideal coprimality gives the second, and the discriminant scale-ratio theorem gives the third. The analytic setup identifies the original Hermitian form and period lattice with a coordinate model. It transports the basis, and the witness $N_0t$ in the lattice gives the prime-to-$p$ translate in those coordinates. Algebraicity at $t=0$ supplies the algebraic jets of the original vector for the translated-moment existence theorem. That theorem gives $\mu$ together with a moment identity and a norm value.

2. **Bound that same functional.** `transPrime_int` supplies `LatInt` for the translated normalized vector. The proof uses split-prime unitary approximation, covariance from $B.\mathrm{EqP}(\chi)$, and prime-to-$p$ torsion preserved by the coordinate map. On the new pair it writes the translate as a finite sum of translates of the standard tensor-power theta vector with embedded coefficients of norm at most one. The tensor-power integrality input and the sum rule give the bound on the standard period lattice. The pullback uses the product of two prime-to-$p$ clearing integers. In `latInt_pull`, a finite family of directions is first cleared into the known lattice, then the inverse diagonal change has entries in $\mathbb Z_p^\times$. The chain rule identifies the jets in the pulled-back directions. In the analytic model of step 1 the chart carries the period lattices exactly, so its clearing integer can be $1$. For the direction of `norm_le_one_iff_latInt` used here, take the dual frame with clearing integer $s'$ prime to $p$. The lattice supplies bounded moments in those frame directions. The diagonal change by $(s')^{-1}$ preserves their norm bound, and uniqueness on moments identifies the resulting functional with the $\mu$ already chosen. Thus $\lVert \mu\rVert\le 1$.

3. **Carry the translation identities back.** A good lift in the original lattice becomes a good lift in the coordinate setup. The good-lift identity relates the Weil translation to the lift used by the coordinate moment formula. Multiplication by $p^n$ clears the lift into the lattice. The translated-Taylor algebraicity and the integral phase conditions now give algebraicity of the Weil translate. The test functions agree on natural vectors by the phase and scaled-pairing identities. Density gives equality on $\mathbb Z_p^r$. Transport of iterated derivatives by the linear chart then reads the coordinate moment identity as the original jet. This gives `MomentsAt` with the same $\mu$ for every required lift and test.

4. **Turn moments into point-table closure.** `MomLat.latticeFactsAll` transports the self-dual period lattices, integral form and semicharacter across the seam for even ranks. It obtains the theta relation by transporting the original normalized vector and obtains smoothness by composing its smooth representative with the reindexing. `jetMoments_of_unitPeriod` constructs an embedding $\lambda$ compatible with $\iota$, gets $p\ne 2$ and the split condition from the host and level data, and obtains $\Omega$ from steps 1–3. The eigen-generator norms and $\lVert\Omega\rVert=1$ give $\lVert u_\tau\rVert=1$. With a split generator $\varpi$ for the place under consideration, `ptMom` uses $N_0\overline{\varpi}/\varpi$ times the period direction as a depth-one good lift. Indeed $p\varpi^{-1}\overline{\varpi}=\overline{\varpi}^{\,2}$ and the small embedding of $\varpi$ supplies the squared norm condition. The phase on natural vectors factors modulo $p$ by period-lattice integrality. The coordinate jet identity converts the directional moments to tests whose natural-vector values are this phase times the adjoint point table. The extra translate phase multiplying $\mu$ has norm one.

   For a finite collection of these tests, choose a single sufficiently fine partition modulo $p^n$ by compactness and uniform continuity. If $1_a$ denotes the indicator of the residue class of $a$, $\lVert \mu(1_a)\rVert\le 1$. Linearity gives the Riemann sums with coefficients $\mu(1_a)$ and contractivity bounds the error by the sup-norm error of the common step approximation. Push the finitely supported coefficients to the corresponding period-lattice points. Coincident points add coefficients, whose norms stay at most one by the ultrametric inequality. This proves the point-table closure of `PtMom`.

5. **Sum over cosets and use the correct lattice.** The split and row-prime data give `Ctx`, including the period-ideal unit conditions and prime-to-$p$ row factors. Determinant-character normalization has norm one. In the conjugate branch use the conjugate split generator in `ptMom`. The coset theorem and the decoration law put the points in `suppBar`. In the seen branch use $\varpi$ and the companion target lattice. The move identity with the square root of its representative count, the bound on the determinant ratio, and the relative-index estimate enter `moments_coset_sum`. The coset theorem uses the table scaled by $p^{-|\mathrm{divs}(\varpi)|N(i)}$. Here $|\mathrm{divs}(\varpi)|=f$. The companion-lattice adjoint condition gives `suppP`. In both branches `assemble` regroups the finite lattice sum, uses the invariance and norm bound of the weights, and restricts to `RatIdx` for descent to the coefficient field. Closure under finite sums then gives `MomAt`.

   The direct users, `barStd` and `pTerm_std`, specialize the two `MomAt` clauses. They check the admissible adjoint point matrices with the decorated lattices, and turn the closure into an integral operator witness using the point-kernel comparison. They apply the lowest-alcove identification to compare the Weyl lattices. The character and determinant scalars give a conjugate-branch factor $p^{f(t+1)/2}$ on an integral vector of the target sharp lattice. On the seen branch the term lands in the target lattice after multiplication by $p^{fN(i)-\sum_\tau \mathrm{detShift}_\tau}$. The two true-chain wrappers return `KerBar` and `KerP` to `fivePointLaws_trueChains`. This supplies exactly the moment argument used for Lemma 8.33. $\square$

#### The precise interface at the inert sites

**Proposition (which argument supplies which input) [Lean, read].** The true-column assembly applies `JetMoments` at $p=T_u$ and passes its two closures to `KerBar` and `KerP`. The service `twU` gives a possibly replaced chain, `CmpV`, and `SysTw` for the same chain. In `SysTw`, an eligible $p$ satisfies `GIdx`, which requires inert class and $p\nmid T_u$, together with the twist exclusion $p\notin D_x.Q_p(\mu)$. There it gives a pending system $Y_5$ with `FormalGroupSystem.admitted` and additional `LowAt` witnesses. For $Y_5$, the `adm7` of lines 613–622 is supplied by local interpolation. `FormB` uses it together with the separately supplied `EntB` for the same $X,Y_5,j,i_0,g$. Since a prime $T_u$ divides itself, a site satisfying `GIdx` is outside the domain of the level-prime moment call for that word.

**Proof.** Fix the word $u$ throughout. The moment call uses $p=T_u$, whereas the last conjunct of `GIdx` is $\neg(p\mid T_u)$ (`RhoDetPrimeEqMuTildeMulChiPow.lean:68–69`). Substituting $p=T_u$ would give $\neg(T_u\mid T_u)$, contradicting reflexivity of divisibility. Thus the two calls cannot be made at the same prime for this word. This is a boundary between their domains, not a missing implication from a finite list of moments to the inert-site coefficient premise.

In both service conversions `twU := h.twU` copies the field. `pdv` comes from the selected kernel and its orbit data. In the model route of §8.4.6, `sysTw_sites` takes the same pending object and proof of `admitted` from `SiteAdm` and adds $F_n$ and the bound for `lowS`. In the constructor of `admitted`, `pending_tuple_admissible` fills the eleventh conjunct from the frame and lattice inputs. The same constructor uses a separate inert-kernel law for `adm2`, `adm2b` and `adm3`.

In `entry_mem`, `ArchimedeanSignatureMatching` supplies the class expansion and `adm7` is applied after the step, source tuple, destination tuples, bounded Hecke indices and edge relation have been fixed. It chooses its frame before $f$, $g$ and $G$. The proof takes $f$ to be `ThZA(ThA)` in that frame, reads `EntB` for every column and coefficient there, and uses the integral value of $G$ on the source tuple. This gives the inclusion in `inLatC` at $g$ for the Hecke-normalized summand. The frame identity identifies the actual kernel. The class-weight denominator costs at most $d_G(j)$, so the entry descends at $g-d_G(j)$. `formB_of` also uses `adm3b` and operator equivariance, with the duplicate-free list supporting $i_0$, to give the chain-level result. The two closures enter the true-column kernel laws at $T_u$. The coefficient premise of this call to `adm7` concerns the whole substituted series at the inert site. The local estimates of §§8.4.4–8.4.13 supply the entry bounds through `EntCondition`. $\square$

| Input at the consumer | What the proof reads |
| --- | --- |
| `CmpV` and `SysTw` | The comparison for the replaced chain and the local packet for used twists at eligible sites. `SumOverPrimesHypotheses` forwards them with the separate size and orbit data. |
| `adm7` and `EntB` | The interpolation implication and its whole-series coefficient premise. The former comes from shape, branching, pairing and edge facts. The latter comes from the placewise entry estimates at the stated indices and threshold. |
| `ArchimedeanSignatureMatching`, `adm3b`, `RestTmEquiv` | Class expansion, preservation of the rational span, and Hecke equivariance. They remain separate from the coefficient premise. |
| `adm2c`, `adm11`, $F_n$ and `lowS` | In `sysTw_sites` the second-embedding estimate uses `adm2c` below the cutoff. Above it `adm11` supplies the zero threshold. The local packet and the remaining comparison and size hypotheses enter `JointsTw` as in §8.4.6. |

**Remark.** The two numerical examples in §8.4.33 illustrate the different branches after these inputs have been supplied. Their true-column exponents are $169$ and $2820$ in ordinary valuation units. Their odd-power calculations illustrate $g_A,g_B$ for the inert-site loss and gain formulas. These previously audited values serve here as examples of the outputs of the two routes.

The [period-pairing step](#8433-sharp-row-bounds-for-true-columns) uses the two results in separate prime branches.

The existing independent, different-source review confirms local R3 for Lemma 8.34, the two worked examples and their premise-deletion arguments, the two true-column kernel handoffs, and the inert-site breakpoint and its stated consumers. This is proof-body reading in the R0–R3 dimension, not a new kernel certification or an upgrade of all P8. The moment, closure and assembly windows are identified in the source ledger. The split CM period and standard tensor-power integrality bodies, the inner coset and point-kernel comparison inputs, and `Published.InducedSimpleLowestAlcove` retain their named status where indicated. The interpolation and low-term arguments retain the scope of §§8.4.5–8.4.13. [Source ledger](../sources/SOURCES.md#ch08-unit-period-moment-sources)

### 8.4.35 Finite coset sums and all-order point moments

**Motivation.** In [§8.4.34](#8434-unit-period-moments-and-the-two-kernel-lattice-bounds) a contractive functional gives Riemann sums on a period lattice. The companion-lattice branch needs a sum of induced theta jets over a finite quotient. A character sum selects the surviving translates, a vacuum identity moves them to the companion lattice, and an index bound pays for their coefficients before rational descent.

#### Examples [Expository]

**Several surviving terms.** Let $p=5$ and $\xi$ be a primitive fifth root of unity. On a vector space with basis $v_{r,s}$ for $0\le r<5$, $0\le s<3$, let operator $j$ multiply $v_{r,s}$ by $\xi^{jr}$. Applying the sum of the five operators to the sum of the fifteen vectors gives $5(v_{0,0}+v_{0,1}+v_{0,2})$. Indeed $\sum_{j=0}^4\xi^{jr}$ is $5$ at $r=0$ and zero otherwise. Replacing any $j$ by $j+5$ leaves its action unchanged. Divide by the shape denominator $5$ and use the readout $v_{r,s}\mapsto ((1+r+2s)/2)^m$. The resulting moments are $(1/2)^m+(3/2)^m+(5/2)^m$ for every $m$. In orders $0,1,2$ they are $3,9/2,35/4$. The same functional, evaluation at $1,3,5$ summed on $C(\mathbb Z_5,\mathbb C_5)$, gives these moments using the tests $(z/2)^m$. Its norm is at most one by the ultrametric inequality. Deleting the character factors gives $15$ in order zero. Each deleted factor has norm one.

**A skew lattice and a residual sign.** On the span of $v_r$ for $r\in\mathbb Q/\mathbb Z$, put $W(a,b)v_r=e^{2\pi i br}v_{r+a}$ for $a\in\mathbb Q$, $b\in\mathbb Z$. Then $W(a,b)W(c,d)=e^{2\pi i bc}W(a+c,b+d)$. The lattice $M=\mathbb Z(1,0)+\mathbb Z(1,2)$ fixes $v_0$. Its extension $B=\mathbb Z(1/2,0)+\mathbb Z(1,2)$ has basis dot product $1/2$ and integral cocycle $-bc$ on $B\times B$. For $B/M$ take $(0,0),(1/2,0)$. Translating their vacuum sum by $W(0,1)$ gives $v_0-v_{1/2}$. Replacing $(1/2,0)$ by $(3/2,2)$ preserves the vacuum term and the residual sign, since the first coordinate changes by $1$. Assign the two vectors the rows $(1/2)^i(1/2)^j$ and $(3/2)^i(5/2)^j$. The signed functional is evaluation at $(1,1)$ minus evaluation at $(3,5)$ on $\mathbb Z_5^2$, with both tests scaled by the same period $2$. The moments at $(0,0),(1,0),(0,1),(1,1)$ are $0,-1,-2,-7/2$. Deleting the residual sign gives $2$ in order zero. These two models isolate the operator and moment steps. Their jet readouts can be realized by sending each basis vector to the exponential with linear coefficient vector given by its row coordinates, then differentiating at zero. In particular, the readouts in order two are derivatives of the exponentials, with the Taylor factorial canceled.

#### Definitions and theorem [Lean, read]

Use the original $\mathrm{Ctx}(A,a,b,S,S_G,\varpi,p,g,c_A)$ of the archive, with $E=X.E$, $V=\mathrm{HomE}(E,a,b)$, $\sigma=\overline\varpi$, and $c=pg$. It requires $X.\mathrm{Ok}$, $A.\mathrm{LaHyp}(a,b,S)$, the period ideal unit condition at $\operatorname{divs}(\sigma)$, and $A.\mathrm{ESmooth}(a,b)$. The prime satisfies $\varpi\sigma=p$ with coprime factors. A place belongs to $S$ exactly when it divides $\varpi$ or belongs to $S_G$, where $p$ is a unit. Both $g$ and $c_A$ are coprime to $p$. Take self-dual $N,N',N''$ with $\varpi N'\subset N''$ and $\sigma N''\subset N'$.

Put $M=\mathrm{per}_A(N,N')$, $M''=\mathrm{per}_A(N,N'')$, $B=\mathrm{halfBO}(S,M,c)$, $L=\mathrm{halfAO}(S,M,c_Ac)$, $Z=\mathrm{mulLat}(c,\mathrm{homAt}(S,N,N'))$, and $C=c_Ag\sigma(M\cap M'')$. The lattice $\mathrm{homAt}(U,N,N')$ consists of maps sending $N_Q$ into $N'_Q$ at every $Q\in U$. Multiplication by $c$ gives $\mathrm{mulLat}(c,H)=cH$, and $\mathrm{divLat}(c_A,H)=\{x:c_Ax\in H\}$. The period lattice is the $\mathcal O_E$-span of products of elements of $A.\mathrm{AA}$ with maps taking the source lattice into the target lattice. The two half lattices impose local membership in $c^{e_S(Q)}M_Q$ and $(c_Ac)^{-e_S(Q)}M_Q$ respectively. Here $e_S$ is $1$ on $S$, $-1$ on conjugates of $S$, and zero elsewhere. Write $[D:U]=|D/(D\cap U)|$ for a finite relative index. Representatives for $D$ modulo $U$ lie in $D$ and meet each class exactly once.

Let $e=A.e(a,b,N,N')$, $e''=A.e(a,b,N,N'')$, $W_t=\mathrm{Wx}(A,t)$, $q(t,y)=\mathrm{coc}(A,t,y)$, and $\omega(t,y)=\mathrm{imH}(A,t,y)$. Then $W_tW_y=\exp(-2\pi i q(t,y))W_{t+y}$ and $W_tW_y=\chi_y(t)W_yW_t$, with $\chi_y(t)=\exp(-2\pi i\omega(t,y))=\mathrm{brkE}(A,y,t)$. The jet $D_m$ is the iterated derivative at zero in the coordinate directions repeated according to $m$, times $\prod_k c_D(k.1)^{m_k}$. It uses the derivative itself, including the factorial that converts an ordinary Taylor coefficient into a derivative. The row $P_m(v)=\mathrm{ptTab}(\iota,\mathrm{un},v,m)$ is the product to powers $m_k$ of the scaled adjoint coordinates $\mathrm{un}(k.1)\iota(X.\mathrm{emb}(k.1,(\mathrm{adj}\,v)(e_{k.2.1})_{k.2.2}))$. In the period construction $\mathrm{un}(\tau)=\lambda_C(c_D(s.iT\,\tau))/\Omega$, so degree $|m|=\sum_k m_k$ contributes $\Omega^{-|m|}$. The embedding $\lambda$ is defined on algebraic numbers and $\lambda_C$ extends it by zero. Its sum and product rules below apply on algebraic operands.

**Point-moment input.** For each self-dual pair with period lattice $P$ and vacuum $e_P$, and each translate $t'$ with $dt'\in P$ for some integer $d$ prime to $p$, $\mathrm{PtMom}$ supplies a positive $N_0$ prime to $p$. For every $w\in P$ and $m$ the jet of $W_{(N_0\sigma/\varpi)w}W_{t'}e_P$ is algebraic. Its embedded values, as a family in $(w,m)$, lie in the integral closure of the rows $\lambda_C(\mathrm{brkE}(A,(N_0\sigma/\varpi)w,v))P_m(v)$, $v\in P$. This means approximation on every finite set of pairs to every positive error by one finite row combination with coefficients in the valuation ring.

**Theorem (moments_coset_sum).** Fix the prime instance for $p$, the embeddings $\lambda:\overline{\mathbb Q}\to\mathbb C_p$ and $\iota:X.K\to\mathbb C_p$, and a scale function $\mathrm{un}:X.\mathrm{Tau}\to\mathbb C_p$. Assume $\mathrm{PtMom}(A,a,b,\lambda,\iota,\mathrm{un},\sigma/\varpi)$. Fix $F\in\mathbb N$ and algebraic $\kappa$ with $|\lambda_C(\kappa)|_p^2\le p^F$ and $[M:M'']\mid p^F$. Assume that for every $R_1$ representing $M''$ modulo $M$, $\sum_{y\in R_1}W_y e=\sqrt{|R_1|}\,\kappa e''$ as functions. For any representatives $J$ of $C$ modulo $Z$, and any $x\in\mathrm{divLat}(c_A,\mathrm{homAt}(S,N,N'))\cap\mathrm{homAt}(\operatorname{divs}(\varpi),N,N')$, put $G_j=A.\mathrm{thInd}(S,N,N',c,x+j)$. Each $\sum_{j\in J}D_mG_j$ is algebraic. For each finite set $I$ of multi-indices and each $\epsilon>0$ there are finitely supported coefficients $a_v$ in $\mathbb C_p$ supported on $M''$ with $|a_v|_p\le1$ such that for all $m\in I$,
$\left|\lambda_C(\sum_{j\in J}D_mG_j)-\sum_v a_v p^{-F}P_m(v)\right|_p<\epsilon$.
This is the archive's integral closure on the set of all multi-indices. The approximating family can depend on $I$ and $\epsilon$.

#### Lemmas and proof [Lean, read]

**The finite quotients.** The split-prime lattice identities give $(g\varpi/\sigma)M\subset B$, $(g\sigma/\varpi)B\subset M$, integral $q$ on $B\times B$ and $L\times L$, and $c_Ag t_0\in M$ for a lift $t_0\in L$ with $t_0-x\in Z$. They give $C\subset M\cap L$ and, for $m\in M$, $c_Ag\sigma m\in Z$ exactly when $m\in\varpi M$. For the last test, division by $pg$ gives $(c_A/\varpi)m$ to test locally at $S$. At primes dividing $\varpi$, the period ideal is a local unit there by $A.\mathrm{LaHyp}$ and $c_A$ is a unit by coprimality. Elsewhere $\varpi$ is a unit. The reverse uses preservation of local membership under $c_A$. The half-lattice proof checks the exponents $1,-1,0$ place by place. To clear the lift at primes dividing $\varpi$, use local membership of $x$ and $t_0-x$ there. At the other places of $S$, $p$ is a unit. At the conjugate and remaining primes use the defining local exponents of $L$. For the cocycle the exponents at conjugate primes are opposite, giving the reciprocal scalar condition in the two arguments of the local integrality test. Existence of $t_0$ is supplied by the rational lift theorem.

Set $B'=\{y\in B:\omega(C,y)\subset\mathbb Z\}$, $B_1=B\cap M''$ and $B_2=pB$. The generator definition gives $\varpi M\subset M''$ and $\sigma M''\subset M$. The form $\omega$ is integral on $B$ and both period lattices are self-dual for it. Thus $B_1\subset B'$ since $C\subset M''$, and $B\cap M\subset B'$ since $C\subset M$. Also $B_2\subset B'$: move $p$ to the first slot, where $p(c_Ag\sigma)m$ belongs to $B$ by the first half-lattice inclusion. The reverse half-lattice inclusion gives $gB_2\subset M$ by multiplying by $\varpi^2$.

For $y\in B'$ put $d=c_Ag$. Self-duality gives $\varpi^2 d y\in M''$: pair with $m\in M''$, move the scalar to the other slot by conjugation and use $\sigma m\in M\cap M''$ in the defining condition of $B'$. Also $\sigma d y\in M''$ by applying $c_A\varpi$ to $g\sigma y/\varpi\in M$. Bézout for $\varpi^2,\sigma$ gives $d y\in M''$. Bézout for $d,p$ writes $y=u_0 d y+v_0 p y$ in $B_1+B_2$. If $y_1+y_2\in M$ for $y_i\in B_i$, then $g y_1\in M$ from $gB_2\subset M$ and $\sigma y_1\in M$ from $y_1\in M''$. Coprimality gives $y_1\in M$, then $y_2\in M$. This gives the product decomposition modulo $M$. Also $B_1$ meets every class of $M''$ modulo $M$: use $1=u_1g\varpi+v_1\sigma$ and $g\varpi M''\subset B$, the latter by applying $g\varpi/\sigma$ to $\sigma M''\subset M$.

Fullness and finite generation give finite principal-scalar quotients. The inclusions $g\sigma B\subset M$ and $\sigma M''\subset M$ embed the quotients of $B$ and $M''$ modulo $M$ in those of $M$ modulo $g\sigma M$ and $\sigma M$. Take representatives $R,R_1,R_2$ of $B,B_1,B_2$ modulo $M$. Then $R\cap B'$ represents $B'$ since $B\cap M\subset B'$. The pairing modulo $\mathbb Z$ between $M/(M\cap M'')$ and $M''/(M\cap M'')$ has zero kernel on each side by self-duality. Finite abelian groups and their character duals have equal cardinality, so $k=|R_1|=[M'':M]=[M:M'']$.

The chain $g\varpi M\subset\varpi M\subset M\cap M''\subset M$ has successive indices $u,|J|,k$ in ascending order. The middle index uses the scalar map $m\mapsto c_Ag\sigma m$ and the test for $Z$. The first quotient is killed by $g$, so $p\nmid u$. Also $g\varpi M\subset B$, hence $[M:B]\mid u|J|k$. The moved-coset shape has denominator $n=[M\cap L:B]$. Its analysis-side quotient count gives $n\ne0$ and $n\mid[M:B]$. The volume factors cancel in the shape formula, which gives
$G_j=n^{-1}W_{-t_0}W_{-j}\sum_{y\in R}W_y e$.
Here $t_0+j$ is a lift for $x+j$ and integral $q$ on $L$ permits the composition. In particular $n\mid u|J|k$.

**Projection and phases.** Since $C\subset M$, $W_{-j}$ fixes $e$. Commuting through $W_y$ leaves $\chi_y(-j)$. This character is trivial on $C\cap Z$: if $j=c_Ag\sigma m\in Z$ then $m\in\varpi M$, hence $j\in B$ by the half-lattice inclusion, and $\omega(B,B)\subset\mathbb Z$. Summing the character gives $|J|$ on $B'$ and zero elsewhere. In the nontrivial case a translation permutes the finite quotient and multiplies its sum by a value different from one. The character therefore descends before the summation, and the resulting projector is independent of $J$. Each $G_j$ is invariant under a difference in $C\cap Z$ by the shape formula using the same lift for both arguments.

For $y,y+l\in B$ and $l\in M$ we have $W_{y+l}e=W_y e$: the cocycle is integral on $B$ and $W_l$ fixes $e$. Integral $q$ also gives $W_{y_2}W_{y_1}=W_{y_1+y_2}$ for $y_i\in B_i$. The product quotient and vacuum move now give the exact function identity
$\sum_{j\in J}G_j=\sum_{y\in R_2} b_y W_{-t_0+y}e''$,
where $b_y=n^{-1}|J|\sqrt{k}\,\kappa\zeta_y$ and $\zeta_y=\exp(-2\pi i q(-t_0,y))$. The residual scalar remains in this identity. For a change of $R_2$ representative, $\sqrt{k}\kappa W_y e''=\sum_{z\in R_1}W_{z+y}e$ is invariant before applying $W_{-t_0}$, by the $B$-period calculation term by term. After composition the invariant object includes both $\zeta_y$ and its translate. In detail, if $y+l$ is the new representative, bilinearity gives $\zeta_{y+l}/\zeta_y=\exp(-2\pi i q(-t_0,l))$. When the move scalar is nonzero, invariance before composition gives the inverse factor on $W_{-t_0+y+l}e''$ relative to $W_{-t_0+y}e''$. The product is unchanged, even when the ratio of the two residual phases is nontrivial. Changing $t_0$ within the allowed lift class preserves the shape formula as a whole. Individual choices of approximating rows may vary.

**The rational translate and the Riemann sums.** For $t=-t_0+y$ we have $(c_Ag\varpi)t\in M''$ by the lift condition, $gy\in M$, and $\varpi M\subset M''$. To use $\mathrm{PtMom}$, write $d=c_Ag$ and choose $\alpha d\sigma+\beta\varpi=1$ in $\mathcal O_E$. The initial translate $t'=\beta\varpi t$ is cleared into $M''$ by the integer $d$ prime to $p$. Use its $\mathrm{PtMom}$ scale $N_0$ to choose $\alpha'N_0+\beta'p=1$. Put $m_1=\alpha'\alpha(d\varpi t)$ and $l=\beta'\sigma^2\alpha(d\varpi t)$ in $M''$. The identities give $t=y_0+t'+l$ with $y_0=(N_0\sigma/\varpi)m_1$. Since $W_l e''=e''$,
$W_t e''=\eta W_{y_0}W_{t'}e''$,
where $\eta=\exp(2\pi i(q(t',l)+q(y_0,t'+l)))$. Both cocycles are rational by clearing their arguments into the period lattice and using integrality and bilinearity. The same scalar applies to every order.

In the proof of $\mathrm{PtMom}$, the initial translate $t'$ and the chosen basis give a functional $\mu_{t'}$ of norm at most one. The depth-one good lift attaches a character locally constant modulo $p$ to each period-lattice direction parameter $w$. At natural chart coordinates $a$, the continuous test for $(w,m)$ has value
$\lambda_C(\mathrm{brkE}(A,(N_0\sigma/\varpi)w,v(a)))P_m(v(a))$,
where $v(a)=\sum_i a_i\beta_i$ is the corresponding period-lattice point. The embedded jet is $\mu_{t'}$ of this test times the fixed algebraic unit from $\mathrm{alV}(\mathrm{emb}(t'))$. The Riemann coefficients are $\mu_{t'}$ of residue indicators, of norm at most one. Uniform continuity gives convergence with a common residue depth for each finite family of tests. Push the coefficients along $a\mapsto v(a)$ and add them when points coincide. The ultrametric bound survives. Specialize $w=m_1$ and absorb the pointwise character and $\lambda_C(\eta)$ into the coefficients. These roots of unity have norm one and implement the exact translated test. This gives algebraicity and unscaled point closure for $D_m W_t e''$. The construction keeps the same $\Omega$ and, for each fixed initial translate and basis, the same functional through every order and residue depth. Different initial translates may use different functionals.

**The scalar bound and all orders.** By the first half-lattice inclusion and $p=\varpi\sigma$, $gp(c_Ag)(-t_0)\in B$. Since $y\in B_2\subset B$, homogeneity and cocycle integrality on $B$ give $q(-t_0,y)$ as an integer divided by $gp(c_Ag)$ and $\zeta_y$ is an algebraic root of unity. Its embedded norm is one even when the order is divisible by $p$. The positive real square root of $k$ is algebraic with embedded norm squared $|k|_p$. Put $A_0=|J|_p/|n|_p$ and $K=|k|_p$. Since $n\mid u|J|k$, $p\nmid u$, and $k\mid p^F$, we have $A_0K\le1$ and $K\ge p^{-F}$. In particular
$|\lambda_C(b_y)|_p^2=A_0(A_0K)|\lambda_C(\kappa)|_p^2\le p^{2F}$.
Thus the coefficient multiplier $p^F\lambda_C(b_y)$ for the rescaled rows has norm at most one.

The function identity precedes differentiation. The Weyl calculus and $\mathrm{ESmooth}$ give every required order of smoothness. Applying $D_m$ commutes with the finite sums for each $m$ and keeps the same scalars $b_y$. The right-hand jets and scalars are algebraic by the preceding steps, giving algebraicity of the total and justifying application of $\lambda_C$ across the products and sum. For given $I,\epsilon$, approximate each translated jet family with sufficiently small error before rescaling, then add the coefficient families. The ultrametric inequality bounds both coefficients and errors. This proves closure for any finite family chosen from the unrestricted set of orders.

#### Notes and the handoff to JetMoments

**A normalization failure [Expository].** In the scalar estimate take $p=5$, $F=1$, $k=5$, $|J|=5$, $u=1$, $n=25$, $\kappa=1/\sqrt5$ and $\zeta=1$. Both divisibilities hold and $|\lambda_C(\kappa)|_5^2=5$, giving $b=1/5$. With evaluation at $1$ and period $2$, the constant moment is $1/5$. Every integral combination of unscaled constant rows has distance $5$ from it. Scaling the table by $5^{-1}$ represents the family in every degree with coefficient $1$. Replacing the shape denominator $25$ by $5$ changes the constant moment to $1$. This is a model of the scalar and closure steps.

**The consumer [Lean, read].** At the companion branch, the index bound uses local standard basis vectors and the decoration maps into the product of $\mathcal O_E/Q$ over $Q\mid\varpi$, with $a$ copies at each place. The kernel lies in the companion period lattice by the decoration condition at $Q\mid\varpi$ and invertibility of $\varpi$ away from those primes. The quotient order divides the product size $p^{|\operatorname{divs}(\varpi)|a}$. The call in the companion branch enlarges $M''$ to the support $\mathrm{suppP}$ without changing the rows. The assembly uses coset-invariance of the weights, discards zero blocks, and multiplies each nonzero block by $\iota(\Xi(x))\lambda_C(\chi_F)^{-1}$ of norm at most one. The rational-index condition $\mathrm{RatIdx}$ supplies descent at every dividing-lattice point of nonzero weight to produce $\iota(\mathrm{jetSum})$. In the unit-period consumer $p=T_u$, $a=D.R.N(i)$ and $|\operatorname{divs}(\varpi)|=D.X.f$, giving exactly $p^{-D.X.f\,D.R.N(i)}$ on this table. The conjugate-place branch uses the unscaled table and the conjugate split factor from the same period output. This places the finite coset result in the companion branch of $\mathrm{MomAt}$ within $\mathrm{JetMoments}$ and identifies the integral rows with the Riemann-sum step in §8.4.34.

**Provenance.** The classical finite character identity appears in Conrad's Theorem 4.1 [Paper]. LUMI records the broader P8 route [Community]. The proof-body reading is author-level local R3 [Lean, read]. Deeper theta algebraicity, the CM period and chart, standard tensor-power integrality, the monomial-to-jet calculation and the geometric vacuum move are named inputs [Lean]. Independent review and kernel replay of this scope remain [Open]. [Source ledger](../sources/SOURCES.md#ch08-coset-moment-sources)

## 8.5 Remarks, formalization notes, and Masullo's counterpart

### 8.5.1 Why `Conclusion1` is an input `Prop` to `off_level_bound` — and what `src/Formalism/SharpRestriction/GrowthBounds/WeilJacquetShalikaLaw.lean` actually proves

In early community summaries (including LUMI's `docs/02-proof-map.md`, which cited line 101, the
closing line of `def Conclusion1` whose header sits at line 97) [Community],
`WeilJacquetShalikaLaw.Conclusion1` was sometimes referred to as if `src/Formalism/SharpRestriction/GrowthBounds/WeilJacquetShalikaLaw.lean`
itself proved $p$-adic theta-kernel divisibility. Reading all 633 lines of
`src/Formalism/SharpRestriction/GrowthBounds/WeilJacquetShalikaLaw.lean` (`R3`, leaf-inclusive import cone **321** modules) clarifies the exact
division of labor [Lean, read]:

- `Conclusion1` (`:97–101`) is a **`def ... : Prop`** specifying the $m$-step composite column bound
  `InNP ... → ColGe ... (totS ...)` under `Ties9` and `ErrDefs`;
- `off_level_bound` (`:504`) and `off_level_bound_family` (`:614`) **take `(h : Conclusion1 ... 1)` as
  an explicit input hypothesis**, check `InNP` on `NuLat`, pair the composite column against test
  forms via `val_step` (`:401`) and `period_ge` (`:419–437`) so the $\pm v_{\mathrm{DG}}$ denominator
  offsets cancel, and apply `gainD_le_gainS` (`:552`) to deduce period divisibility at order `L.sg u w`;
- Sections 8.4.4–8.4.5 read the formal-group side. The two declarations named
  `Conclusion1` have different conclusions. The single-kernel
  `FormalGroupSystem.Conclusion1` is packed into `Conclusion₂` as the field `R.S1`, but
  none of the three read sites projects it. They use only `VolumeRatio₂` and
  `LowTermBound`, which reach the service proof through `unitBoundAtTwistedPlaces` and
  `SmallInertPrimeSmallOrderLengthBound`. Both fields come from the same exponential
  estimate `inClass_of_exp` through `ea_restSU_of`, not through `Conclusion1`.
  [Lean, read] `src/Formalism/SharpRestriction/GrowthBounds/FormalGroupSystem.lean:633,775`,
  `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/PrvAndKernelCommutationUpToUnitsOfRests.lean:94,97`,
  `src/Formalism/SharpRestriction/GrowthBounds/WeilJacquetShalikaLaw.lean:172,185`,
  `src/Formalism/SharpRestriction/SmoothDesignExistence/SumOverPrimesHypotheses.lean:187,202,219`.

### 8.5.2 Why even powers of $p$ cancel and why ramified primes are harmless

Two small structural points save readers hours of puzzlement [Expository]:

1. **Why only odd powers $p^{2e+1}$ appear in `ASK` (`src/Formalism/SizeWindowBrackets/FirstPrimeNeSecondPrime.lean:76`) and
   `FormalGroupSystem.gA` (`:66`).** On the analytic Fourier side (Chapter 5, Theorem 5.1), an
   inert prime $p$ has Frobenius element $\mathrm{frob}(p) \in \Phi^c$ (first bit $1$ in
   $\mathbb Z/2\mathbb Z$), so $i \cdot \mathrm{frob}(p)$ lands in $\Phi^c$ **if and only if $i$ is
   odd**; even powers $p^{2e}$ have $2e \cdot \mathrm{frob}(p) \in \Phi$ and cancel out of `De`! On
   the $p$-adic formal-group side (Section 8.1), $\frac{1}{p - 1} - \frac{1}{p^2 - 1} = \frac{p}{p^2 - 1} = \sum_{e \ge 0} p^{-(2e+1)}$
   produces the **exact same odd-power series**! That miraculous agreement between finite abelian
   Fourier parity on $\operatorname{Gal}(E/\mathbb Q)$ and height-$2$ Lubin–Tate Newton polygons is
   the heartbeat of the entire proof.
2. **Why `Exc D p` (`p ∣ condN * g₀ * g₁`) causes zero trouble.** Primes dividing $2$, $q$, or
   $\psi.N$ were arranged in Chapter 4 (Lemma 4.1(2)) to **split** in $K = \mathbb Q(\sqrt{-d})$, so
   they contribute $0$ to `ASK` anyway; the single ramified prime $d \asymp \exp(Y^{\varepsilon/5}(\log Y)^2)$
   can exceed the prime truncation $N$ or be absorbed into `Sram` (`nuIn_mem_Sram_of_locLe`, `:463`),
   and the fixed auxiliary Green primes $g_0, g_1$ contribute at most $O(1)$ bounded error.

### 8.5.3 Masullo's counterpart

Masullo's draft *The Music of the Primes* has **no counterpart** to inert-prime $p$-adic divisibility,
supersingular CM reductions, Lubin–Tate formal groups, or `Conclusion1` [Expository]:

- In **Chapter 2 ("Adelic $\theta$-functions", pp. 57, 74–78)** [Paper; Masullo pp. 57, 74–78], local
  places $v \nmid \infty$ enter only through standard Bruhat–Schwartz indicator functions
  $\mathbf{1}_{\mathcal O_{F_v}}$ in Tate's $\mathrm{GL}_1$ local zeta integrals `[Tate1967]`, with no
  distinction between split and inert primes in an auxiliary CM extension and no $p$-adic valuation
  cascades.
- In **Chapter 14, Section 14.2 ("Function fields", pp. 534–536)** [Paper; Masullo pp. 534–536],
  Masullo discusses $\mathbb F_q(X)$ only to explain why his archimedean shell/trace method breaks
  down when all places are non-Archimedean — the exact opposite of Stepanov's method, which is native
  to $\mathbb F_q(X)$ and which the Lean archive transports to $\mathbb Z$ via $p$-adic divisibility
  at inert primes!

---

## 8.6 Lean counterpart for this chapter

| Declaration | File:line | Mathematical content / role in Sections 8.3–8.4 | Tag |
|---|---|---|---|
| `VGe`, `ColGe0`, `ColGeTw`, `ColGe`, `Exc`, `gainS`, `g0S`, `GainZero`, `InNP`, `vDG`, `lowS`, `totS`, `TwLoc`, `Ties9`, `Conclusion1` | `src/Formalism/SharpRestriction/GrowthBounds/WeilJacquetShalikaLaw.lean:19,24,28,33,37,49,54,57,60,67,73,76,79,92,97` | Definitions 8.1–8.2: field-scalar localized valuation `VGe D w Λ y s`, $m$-step composite column divisibility `ColGe`, exceptional primes `Exc`, initial-vector predicate `InNP`, three-field `Ties9`, and `Conclusion1` (import cone 321). | [Lean, read] |
| `IntegralKernelValuation`, `TupleLatticeValuation`, `LatticeGrowthAtPlace`, `admitted`, `Stmt`, `Serv`, `KudlaFamilyStatement`, `ServF`, `PairInt` | `src/Formalism/SharpRestriction/GrowthBounds/WeilJacquetShalikaLaw.lean:113,137,146,224,234,241,245,252,383` | Definition 8.3(1): single-step denominator bound `IntegralKernelValuation`, served-orbit growth `LatticeGrowthAtPlace`, period integrality `PairInt`, and family service `ServF`. | [Lean, read] |
| `VGe_mono`, `ColGe_mono`, `kernel_valuation_served`, `serv_of`, `vAdd_mul'`, `val_step`, `period_ge`, `nuIn_mem_Sram_of_locLe`, `stable_lattice_of_no_served_orbit`, `off_level_bound`, `gainD_le_gainS`, `isCs_drop`, `off_level_bound_family` | `src/Formalism/SharpRestriction/GrowthBounds/WeilJacquetShalikaLaw.lean:325,332,348,376,395,401,419,463,486,504,552,606,614` | Lemma 8.1 and Theorem 8.2: monotonicity, denominator cancellation `val_step`, period pairing `period_ge` (`:419–437`), comparison `gainD ≤ gainS` from `ParametersFill`, and deduction of `sg` period bounds from input `Conclusion1`. | [Lean, read] |
| `MramL`, `ur`, `Iu`, `NprimeDef`, `LocLe`, `NuDef`, `hExpl` | `src/Formalism/LocalRingCardinality/DataDIVDefs.lean:12,15,17,22,31,48,89` | Definition 8.1(1): ramification-scaled threshold `ur D w s = ramIdx w * s`, fractional ideal $I_u = \prod_w \mathfrak p_w^{-\lfloor e_w \mathrm{sg}(u,w)\rfloor}$, and fractional-ideal span equality `NprimeDef`. | [Lean, read] |
| `Scale`, `lpFeasible`, `lpF`, `SizeData₂`, `sz`, `lifts`, `gainD`, `sg`, `Fo`, `Ga`, `MAIN`, `vonMangoldtClassSum` | `src/Formalism/LocalRingCardinality/DataParams₂.lean:9,51,58,76,205,208,212,215,218,220,232,240` | Definition 8.3(3): chain step gains `gainD`, total place gain `sg`, and odd-power prime ramp `vonMangoldtClassSum` matching Chapter 5's `ASK`. | [Lean, read] |
| `Extra` | `src/Formalism/LocalRingCardinality/DataExtra.lean:40` | Auxiliary slack record accompanying `DataParams₂`. | [Lean, read] |
| `SandwichE`, `EpDef`, `kapISet`, `KapIDef` | `src/Formalism/SharpRestriction/GrowthBounds/DefsInst.lean:11,18,38,54` | Upstream module-inclusion sandwich $p^e M_{\mathrm{na}} \le M \le M_{\mathrm{na}}$ and parameter definitions instantiating `DataG`. | [Lean, read] |
| `deltaL`, `Places`, `Level`, `GAtP` | `src/Formalism/SharpRestriction/GrowthBounds/DataG.lean:11,33,106,163` | Definition 8.3(2): Weyl / divided-power polynomial data at prime $p$. | [Lean, read] |
| `ColBr`, `NPc`, `JointAt`, `SecondLevelHypothesisAt`, `SecondLevelHypothesisFamily` | `src/Formalism/LocalToGlobal/GroupLattices/JointServices.lean:13,72,95,125,163` | Proposition 8.3(1): spans `InNP`-admissible vectors into the local $\mathcal O_L$-submodule `NPc` away from $T_u, g_0, g_1$ (`OffTG`) and merges it with `ColBr`. | [Lean, read] |
| `SelectionServed`, `closed_servF_of_servT_of_dGamSize` | `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/GServT.lean:13,31` | Proposition 8.3(2): discharges `ServF` (supplying `Conclusion1`) from served orbit selection and gamma-factor bounds. | [Lean, read] |
| `DivisionKernelData`, `pkg_of_rowsK_alt`, `DivisionKernelConstantBounds`, `linkDIVt_of_bridge_kernel`, `closed_linkDIVt_of_closed_bridge_kernel` | `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/DIVRecBridgeSel.lean:32,113,166,193,197` | Proposition 8.3(2): supplies `Conclusion1` to `off_level_bound_family` alongside `SecondLevelHypothesisFamily` to prove `LinkDIVt` (import cone 4,699). | [Lean, read] |
| `gam`, `gB`, `gA`, `Conclusion1`, `Conclusion2` | `src/Formalism/SharpRestriction/GrowthBounds/FormalGroupSystem.lean:51,57,66,633,649` | Definition 8.3(2) (`R2`): supersingular height-$2$ slope $\frac{p}{p^2-1} = \sum_{e \ge 0} p^{-(2e+1)}$, odd-power gain `gA`, and statement interfaces. Sections 8.4.4–8.4.5 read the kernel expansion and the production of `VolumeRatio₂` and `LowTermBound`; [§§8.4.5.1–8.4.5.2](#8451-from-the-gauss-point-to-the-unscaled-kernel-jet), [§8.4.9](#849-the-second-gauss-bound-and-the-even-position-loss) and [§8.4.10](#8410-the-positive-hecke-index-and-the-weighted-gauss-bound) read the three Gauss kernel bounds and `EntryStar_of` at their stated conditional scopes, while deeper class and `admitted` inputs stay `[Lean]`/`[Open]`. | [Lean] |
| `trueColumns_row_sharp_bounds`, `row_true`, `trueColumns_chain_last_step_sharp_bound` | `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TrueColumnsRowSharpBoundsStatement.lean:8–9` and `TrueColumnsRowSharpBounds.lean:17–50` | [§8.4.33](#8433-sharp-row-bounds-for-true-columns), local R3 for the level-prime proof and its first-layer production. The off-level service and its admitted inputs keep their own audit scope. | [Lean, read] |
| `atPi`, `applyD`, `Sys.vsc`, `Sys.vGe`, `Sys.Iprod`, `Pend.geC`, `Pend.LowAt`, `adm7`, `adm11`, `VolumeRatio₂`, `LowTermBound`, `lowAt_max`, `admitted`, `Conclusion₂`, `Stmt` | `src/Formalism/SharpRestriction/GrowthBounds/FormalGroupSystem.lean:253,256,309,311,361,522,529,613,627,658,708,718,771,775,779` | Section 8.4.5 definitions: rescaling, column tests, lattice valuation, integer encoding of a real bound, low bound of one exponential factor, the packet and its hypotheses. | [Lean, read] |
| `ea_restSU_of`, `ea_InClassA`, `ea_RestSU`, `ea_applyD_map`, `ea_geC_of_norm`, `ea_Rp_le_ball`, `ea_lowN`, `ea_A1U`, `ea_A2U`, `ea_BU`, `first_theorem_place_bound`, `second_lemma_place_bound`, `hecke_place_bound`, `restEnt_of_rest`, `kernel_product_form`, `restEnt_of`, `restPlaces_of` | `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaRestSExpV.lean:28`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EntryAOneParity.lean:88,101,106`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaGeCOfNorm.lean:53,71,91,198,211,224`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/FirstTheoremPlaceBound.lean:20,24,28`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/AuxUOfFirstTheoremPlaceBound.lean:66`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/RestEntOf.lean:20,62`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/KernelProductForm.lean:118` | Lemmas 8.4–8.5, Theorem 8.6 and its corollary: one-place class expansion, transfer to `LowAt`, the three place bounds and `EntCondition`. | [Lean, read] |
| `low_term_bound_of_eO_eq_zero_of_aux0`, `prv_and_kernel_commutation_up_to_units_of_rests`, `rests`, `stmt_proved`, `basic₂`, `PrZ_cast`, `lift_bound_of_integrality`, `ZL_chain`, `bbJ`, `main_ind`, `Zop_gen`, `ZL_mem`, `ZL_bound`, `ent_strict`, `formB_lim`, `form_of_place` | `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/PrvAndKernelCommutationUpToUnitsOfRests.lean:45,80,97,107`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/LiftBoundOfIntegrality.lean:24,91,103`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/YEPEComm.lean:110,127,131`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/AofUpdate.lean:91,152,172`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/RamifiedLatticeOfChainEstimates.lean:46,65,90` | Theorem 8.7: production proof of `LowTermBound` in both cases of $e_O$, the chain induction, the one-step bound, and the rational and ceiling bookkeeping. | [Lean, read] |
| `SysUAt`, `UAt_of`, `unit_bound_of_local_system`, `unit_bound_of_sum_over_primes`, `UAt`, `unitBoundAtTwistedPlaces`, `eO_eq_vUnit`, `scale_pow_mono` | `src/Formalism/SharpRestriction/GrowthBounds/JointsTw.lean:9,23,216,243`; `src/Formalism/SharpRestriction/GrowthBounds/WeilJacquetShalikaLaw.lean:161,172`; `src/Formalism/SharpRestriction/GrowthBounds/Joints.lean:1608,1618` | Proposition 8.8: the reader of `VolumeRatio₂`, `adm11` and `LowTermBound`. | [Lean, read] |
| `ea_restSExpV_of`, `ea_RestSExpV`, `ea_RestGcV`, `ea_GtV`, `ea_reduce`, `ea_Simeq_refl`; `restSIntA`, `atPi_map_ThZA`, `atPi_eq_rescale`; `genInt`, `inParam_map`, `log_at`, `restSInt`; `lamF_mem`, `exists_mu`, `IntR_subst`, `IntR_psubst`; `tOf`, `th_reduce`; `E0`, `ren`, `th_subst_expK`, `th_map_expK`; `RestSIntA`, `RestSExpA`; `RestBeta`, `RestGc`, `th_coordZA_int`; `ea_restSU` | `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaRestSExpVOf.lean:260,245,249,102,227`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaRestSExpV.lean:15`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/AtPiEqRescale.lean:64,49,12`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/InParamMap.lean:58,99,29,124`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/IntRPsubst.lean:97,124,53,80`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/SubstitutionOfVariables.lean:17,199`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/IntegralExpRename.lean:61,88,30,48`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/KernelExpansionOfRestrictions.lean:41,29`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/DworkExponentialRestrictions.lean:15,19,78`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/FirstTheoremPlaceBound.lean:17` | Section 8.4.14: the rescaled logarithm $\lambda=\pi^{-1}\ell(\pi T)$ and its `Rp`-integral inverse $\mu$, the identity $\ell(\pi\mu(L))=\pi L$ transferring integrality from `inParamK U` to $U(\pi\,\mathrm{coordZA})$ (`restSIntA`), the exponential-factor reduction $\exp(-\Phi)(\pi L)=\exp(-G_s)(\pi\mu(L))\,V'$ with $W$-integral `RestBeta`/`Simeq` factors (`ea_reduce`), and the assembly `ea_restSU` from `restBeta`, `th_restGcV_of`, `ea_restSExpV_of`, `ea_restSU_of` at the three place bounds. | [Lean, read] |
| `restBeta`, `biadditive_second_variable`, `biadditive_first_variable`, `sx_conj`, `sx_root`, `sx_betaHyp`, `sx_unrOK`, `param_substitution_pair`, `sx_divAB`, `sx_simeq_of`, `integralExp_of_equiv`, `equiv_zero_of_integralExp`, `integralExp_param_of_equiv_zero`; `sx_norm_le_one_iff`, `sx_sig_frob` | `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/BiadditiveSecondVariable.lean:137,37,100,61,130,134`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/BiadditiveFirstVariable.lean:111,83,30`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/IntegralExpParamOfEquivZero.lean:78,87,106,113`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/PositivityConditionHolds.lean:21,45` | [§8.4.16](#8416-the-biadditive-supply-restbeta-from-beprop-to-the-frobenius-fixed-class-of-gser): `BeProp` in geometric coordinates becomes `BetaHyp` in logarithmic coordinates (biadditivity along the law $F$ with $\ell(F(x,y))=\ell(x)+\ell(y)$, Teichmüller lifts of the $(p^2-1)$-th roots of unity for `conj`), `betaIsG` returns the Frobenius-fixed $c$, and the unit ball of $K_0$ is the image of $W$; $5\le p$ is used once as $2<p$. `lawExists`, `witt_teichmuller_root` kept named (`BetaIsG_of` read in [§8.4.17](#8417-assembling-betaisg-partial-coboundary-remainders-the-two-variable-support-test-and-the-frobenius-fixed-scalar)). | [Lean, read] |
| `Top.betaIsG`, `BetaIsG_of`, `divAB_of_suppOK`, `norm_lift_le_one`, `ThmSFull_of`; `StepII_of`, `partial_coboundary_linear`, `subst_g_zero_eq_log`, `subst_pow_g_zero`, `pderiv_prod`, `norm_sigma_le`; `constantCoeff_first_two_of_three`, `partial_coboundary_product`, `partial_coboundary_h_series`, `suppOK_Hser`, `coeff_lg_lg_eq_zero`, `eq_zero_of_div`, `StepH_of`, `c_add_sigma_c_eq_zero`, `StepIV_of`; `g_zero_relation_holds`, `identity_b`, `frobenius_expression_g`; `swap_rules`; `frob_congr`, `pderiv_psubst` | `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FinalS.lean:61`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/NormLiftLeOne.lean:32,13,20,58`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/PartialCoboundaryLinear.lean:225,178,106,115,167,206`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/ConstantCoeffFirstTwoOfThree.lean:24,88,103,192,198,223,277,338,389`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/TopsChoicePartA.lean:250,355,362`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/ScalingSwapLemmas.lean:276`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/LocalComponentGL.lean:239`; `src/Formalism/FormalGroupLog/FormalGroupLogProofs/ChainRule.lean:115` | [§8.4.17](#8417-assembling-betaisg-partial-coboundary-remainders-the-two-variable-support-test-and-the-frobenius-fixed-scalar): derivative compensation turns `DerivIs` and `Simeq (d1 F G) 0` into the integral partial-coboundary remainder of `DeS` (`StepII_of`); three-variable zero-constant embedding, coboundary linearity, `LemmaTwo`, and disjointness of `SuppOK` from $\ell(X_0)\ell(X_1)$ make `Hser` integral (`StepH_of`); comparing $(1,p^{2i+1})$ coefficients gives $c+\sigma(c')=0$ and $c'+\sigma(c)=0$, hence $\sigma^2(c)=c$, and `FrobExprG` with `DworkMv` returns `Simeq be (Gser p c (σ c))` to `restBeta`. `DworkMv`, `DivDeriv`, `DeIntegral`, `LawSymm`, `LemmaTwo`, `StepZero`, `StepI`, `SimeqRules` kept named. | [Lean, read] |
| StepZero_of, LamModule_of, FirstDeriv_of, CobLin_of, StepI_of | src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/ScalingSwapLemmas.lean:314–447 and ConstantCoeffLawFirstTwoOfThree.lean:178–474 | [§8.4.18](#8418-projection-and-first-derivatives-for-betaisg): congruence projection, integral derivatives on two coordinate faces and the bounded scalars passed to BetaIsG_of. | [Lean, read] |
| `Top.lemmaOne`, `LemmaOne_of`; `not_dvd_choose_pow_mul`, `exists_not_dvd_choose`, `padicValNat_choose_pow`, `coeff_pow_top`, `norm_coeff_mul_choose`, `low_up`, `correct`, `g_zero_low_coeff_norm`, `lg_low`, `cob_rem_integral`, `good_zero`, `good_succ`, `exists_limit`; `norm_natCast_eq_one_of_not_dvd`, `norm_natCast_eq_pow_padicValNat` | `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FinalS.lean:48`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/NotDvdChoosePowMul.lean:16–539`; `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormNatCastEqOneOfNotDvd.lean:7–28`; `src/Formalism/GaussJetBounds/GaussJetProofs/NormNatCastEqPowPadicValNat.lean:17–29` | [§8.4.19](#8419-classifying-slice-coboundaries-and-the-lemmaone-supply): Lazard binomial dichotomy, two-step $g_0$/$\ell$ Cauchy approximation for one-variable slice coboundaries $f=\alpha g_0+\beta\ell+R$ ($\lVert\alpha\rVert\le 1$), and congruence elimination of $\beta\,\ell$ in `StepI_of` (`DeIntegral`, `LawSymm`, `LemmaTwo`, `DworkMv` kept named). | [Lean, read] |
| `Top.lemmaTwo`, `LemmaTwo_of` | `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FinalS.lean:49`; `FrobeniusLiftNorms/LemmaTwoOf.lean:280–475` | [§8.4.20](#8420-two-variable-coboundaries-and-the-lemmatwo-supply): both partial defects on the same `Hser` give an integral remainder modulo the logarithm product. Support removes the product in `StepH_of`. | [Lean, read] |
| `Top.deIntegral`, `DeIntegral_of` | `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FinalS.lean:46,48,55`; `FrobeniusLiftNorms/IntegralPderivLgF.lean:24–277` | [§8.4.21](#8421-frobenius-congruence-and-the-integral-odd-logarithm-coboundary): the one-variable integral-derivative increment gives the integral odd-logarithm coboundary used in `LemmaOne_of` and `StepII_of`. | [Lean, read] |
| `Top.dworkMv`, `dwork_multivariable`; `Top.simeqRules`, `equivalence_rules` | `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FinalS.lean:33–34,55,59,61–62`; `FrobeniusLiftNorms/LocalComponentGL.lean:18–479`; `FrobeniusLiftNorms/LogarithmEquivalence.lean:18–143,477` | [§8.4.22](#8422-the-multivariable-dwork-criterion-and-exponential-equivalence): all-degree Dwork recursion and five equivalence rules. `StepII_of` goes forward on each partial-coboundary phase, `StepIV_of` goes backward on the normalized difference, and `BetaIsG_of` uses symmetry and transitivity. | [Lean, read] |
| `ClassChange`, `chT`, `chU`, `low_chT`, `low_chU`, `integral_chU`, `sum_triangle`, `term_change`, `classChange_statement`; `lamF`, `altF`, `LogRescale`, `LogRescaleUnique`, `ballRing`, `right_inv_eq`, `logRescaleUnique`, `subst_lgF_scale`, `geom_sum_mul_pred`, `norm_lamF_sub`, `altR_add_expand`, `altR_pow`, `subst_altR`, `mem_span_p_iff`, `charP_quot`, `map_mk_eq_zero_iff`, `logRescale`; `ThmSCore_of` | `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/OddLogRelation.lean:81–85`; `TopsChoicePartB.lean:86–176`; `CyclicPowerClassOfExpEquiv.lean:35–58,112–122`; `LogarithmEquivalence.lean:18–23,172–482`; `BallRing.lean:3–29`; `TopsChoicePartA.lean:109–162`; `TheoremSFromKOneOf.lean:682–726`; `FinalS.lean:26,35–40` | [§8.4.31](#8431-control-class-change-and-the-existence-and-uniqueness-of-the-rescaled-logarithm): triangular binomial witness rearrangement for $H \mapsto H + \pi Y$ on arbitrary variable sets, two-sided unit-ball inversion and mod-$(p)$ alternating congruence for $\mathrm{lamF}_{p,\varpi}$, right-inverse uniqueness transferring `hμa` to the caller's $\mu$, and the `-Y` control shift in `ThmSCore_of` (`TwoSums`, deeper `integral_sSub` helpers, and `SimeqRules` kept named). | [Lean, read] |
| `Top.entry_a_one`, `entryExcessBound_of`, `cyclicShiftLeast`, `excessGainBound`; `generic_elements_exist`, `EGaussK.reduce`, `gauss_a_one_generic_of_entry`, `gauss_a_one_generic`; `frameJet_scale`, `deg_eq`, `norm_unif_pow`, `EGaussK.descend`, `kernel_a_one_generic_of_gauss`, `kernel_a_one_generic` | `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/KOneConsequence.lean:30–31,43`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/EntryAOneParity.lean:14–312`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/ABArith.lean:185–238`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/EGaussK.lean:16–101,103–156,186,192–197,213–214`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/EKernel.lean:18–84` | [§8.4.5.1](#8451-from-the-gauss-point-to-the-unscaled-kernel-jet) (local R3, same-source preliminary review): conditional first Gauss bound from `EntryStar` and `HitsCapPos` through Gauss-point evaluation and $\pi^d$ homogeneous descent to `ea_A1U` / `ea_lowN` (`geC` at `g0v`). `HitsCapPos`, deeper class membership, and `adm7` stay named `[Lean]`/`[Open]`. | [Lean, read] |
| `Top.entryStar`, `EntryStar_of`, `StarEntryOperators`; `TermBound_of`, `term_bound`, `closure_sum`, `fact_dvd`; `decomposition_of_hh`, `class_substitution`, `jet_pair_linearity`, `gainFactorialInequality`, `hasseDerivSupport`, `minorProdBlockDegree` | `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/KOneConsequence.lean:29,35–41`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/NormLeOfDvd.lean:18–403`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/NormNatCastLeOfDvd.lean:267–314,397–487,495–543`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/EDecomp.lean:498–546`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/TopsChoicePartB.lean:65–84`; `src/Formalism/GaussJetBounds/GaussJetProofs/ConstantCoeffAevalLinP.lean:236–278`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/ABArith.lean:15–183`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/MinorProdBlockDegree.lean:275–289,329–347,351–358` | [§8.4.5.2](#8452-from-a-finite-jet-expansion-to-entrystar) (local R3, same-source preliminary review): conditional finite-term multinomial expansion, $B!$ divisibility, and Legendre digit-sum loss producing `EntryStar`. See [§8.4.10.1](#84101-from-directional-hasse-coefficients-to-minor-capacity) for the archive induction `e_one_identity_of`. The `e_one_integral_of` induction and deeper theta-class bridges retain their `[Lean]`/`[Open]` scopes. | [Lean, read] |
| `restGc`, `th_restGcV_of` (proof body), `nm_restNorm_of_place`, `eb_brJet`, `ea_brClass`, `ea_brNum`, `ea_brScale`, `kernel_a_one_generic`, `kernel_b_generic`, `theorem_of_alternate_form` | `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/CommonEigenvectorThird.lean:21`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/ThRestGcVOf.lean:27`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NmRestNormOfPlace.lean:21`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EbBrJet.lean:41`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaDegreeMapDomain.lean:162`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/GainOfCapacityLoss.lean:252`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaApplyDScale.lean:98`; `src/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/EGaussK.lean:213,219`; `src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean:561` | Inputs of Theorems 8.6–8.7. The first Gauss bound `kernel_a_one_generic` and its `EntryStar_of` supplier are indexed in [§§8.4.5.1–8.4.5.2](../sources/SOURCES.md#ch08-first-gauss-entrystar-sources), and the four production bodies of §§8.4.10–13 are indexed in [§§8.4.10–13](../sources/SOURCES.md#ch08-positive-hecke-jet-norm-sources). Other inputs retain their separate reading records. | [Lean] |

**Summary of the chapter.** At primes $p$ inert in the imaginary quadratic core $K = \mathbb Q(\sqrt{-d})$,
supersingular height-$2$ formal groups have $D^p \equiv 0 \pmod p$ and Newton-polygon slope
$\frac{1}{p^2 - 1}$, whose difference from Legendre's factorial slope $\frac{1}{p - 1}$ equals
$\frac{p}{p^2 - 1} = \frac{1}{p} + \frac{1}{p^3} + \frac{1}{p^5} + \dots$ `[Katz1976]`, generating
the odd-power Riesz ramp `vonMangoldtClassSum` / `ASK` while split primes contribute zero [Expository].
In `src/Formalism/SharpRestriction/GrowthBounds/WeilJacquetShalikaLaw.lean`, `Conclusion1` (`:97`) states the $m$-step composite column bound
`InNP ... → ColGe ... (totS ...)` (supplied upstream via `FormalGroupSystem.lean` and
`DIVRecBridgeSel.lean`), and `off_level_bound` (`:504`) plus `off_level_bound_family` (`:614`) combine
that `Conclusion1` input with `PairInt`, `val_step`, `period_ge`, and `gainD_le_gainS` to deduce period
divisibility at order `L.sg u w`, feeding `LinkDIVt` (`src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/DIVRecBridgeSel.lean:197`) [Lean, read].
On the formal-group side, one exponential estimate (`inClass_of_exp`) yields, through
`ea_restSU_of`, the place bound `VolumeRatio₂` and the chain bound `LowTermBound`. These are the only
packet fields read downstream, and the passage from column tests to lattices is the `admitted` field
`adm7` (Sections 8.4.4–8.4.5, with the first Gauss bound `entryExcessBound_of` $\to$ `gauss_a_one_generic` $\to$ `kernel_a_one_generic` and its finite `EntryStar_of` supplier opened conditionally in [§§8.4.5.1–8.4.5.2](#8451-from-the-gauss-point-to-the-unscaled-kernel-jet)). Section 8.4.14 reads the producers `restSIntA` and `ea_restSExpV_of` that supply `ea_RestSU` by one change of variables, the formal-group logarithm rescaled by $\pi$, which makes the residual factor integral and the exponential factor Dwork-normalized, and Section 8.4.16 reads the biadditive supply `restBeta`, whose two outputs, the Frobenius-fixed $c$ and the $W$-integral exponential of $\mathrm{inParam}\,\mathrm{be}-\mathrm{Gser}(c,\sigma c)$, feed `th_restGcV_of` and the $Y$-factor of `ea_reduce`, while Section 8.4.17 reads the conditional classification assembly `BetaIsG_of` (`StepII_of`, `StepH_of`, `StepIII`, `StepIV_of`, `FrobExprG`, `SwapRules`) that produces $c$, proves $\sigma^2(c)=c$, and closes `G7.Simeq` from the named `DworkMv`, `DivDeriv`, `DeIntegral`, `LawSymm`, and `LemmaTwo` supplies, with `StepZero_of`/`StepI_of` and the one-variable coboundary producer `LemmaOne_of` opened in [§8.4.18](#8418-projection-and-first-derivatives-for-betaisg)–[§8.4.19](#8419-classifying-slice-coboundaries-and-the-lemmaone-supply), and the two-variable comparison, odd-logarithm coboundary and Dwork equivalence supplied in [§§8.4.20–22](#8420-two-variable-coboundaries-and-the-lemmatwo-supply). The general `DivDeriv` and `LawSymm` producers stay named at this interface. The control-class shift `ClassChange`, together with the existence and uniqueness of the rescaled logarithm inverse (`LogRescale`, `LogRescaleUnique`) and their consumption in `ThmSCore_of`, is opened in [§8.4.31](#8431-control-class-change-and-the-existence-and-uniqueness-of-the-rescaled-logarithm). In
Chapter 9 we see how Bost's Arakelov slope inequality converts this local $\mathfrak p_w$-adic
divisibility into a global numerical inequality!
