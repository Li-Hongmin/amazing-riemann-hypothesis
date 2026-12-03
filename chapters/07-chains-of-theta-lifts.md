# Chapter 7. Chains of theta lifts

In Chapter 6 we saw why Stepanov's proof over $\mathbb F_q(C)$ produces the exponent $1/2$: applying
$m \asymp \sqrt{Q}$ Hasse–Schmidt derivations $D_t^{(0)}, \dots, D_t^{(m-1)}$ to a Frobenius-power
polynomial creates $m$ independent layers of vanishing at rational points without multiplying the
leading pole degree by $m$, balancing $\frac{Q}{m} + m$ at $Q^{1/2}$ (Theorem 6.3) `[Stepanov1969]`,
`[Bombieri1973]` [Expository]. We also proved `each_unit_bound_statement`
(`src/Formalism/SizeWindowBrackets/ChainSlopeWindows/LevelOfCongruence.lean:175`, Theorem 6.6) [Lean, read],
showing that *if* a chain datum of length $m \asymp \sqrt{x}$ satisfies the 11 clauses of `SizeData₂`
(`src/Formalism/SizeWindowBrackets/SChain.lean:17`), then the exact same balance yields the Chebyshev
prime-sum bound of `core_gm`.

Now we face the central structural question of Part II: **what replaces $m$ derivatives when the
base is a number field $E$, and how can $m \approx \sqrt{x}$ automorphic operations be composed in a
chain with controlled analytic, spectral, and arithmetic behavior?**

Alpöge's timeline summarizes the mechanism in a single line (`remark.pdf` p. 4, item 8) [Paper;
remark p. 4]:

> "11/15/26: Iterated theta lifts $U(X_0) \to U(X_1) \to \dots \to U(X_m)$ between totally definite
> unitary groups, $\pi \mapsto \pi \boxplus \mu_j[t]$, wins multiplicity $m$. Time to take $m$ like
> $\sqrt{X}$..."

This chapter introduces **theta kernels and chains of theta lifts** from the ground up and connects
the classical theory directly to node `P17` (and its interface with `P7` and `P4`) of the Lean archive:

1. **Classical harmonic analysis and representation theory (`[Expository]`, citing `[Jacobi1829]`,
   `[Riemann1859]`, `[Tate1967]`, `[Weil1964]`, `[Howe1979]`, `[Rallis1984]`, `[KudlaRallis1994]`,
   `[GanTakeda2016]`):** Starting from Jacobi's theta series and Poisson summation, we work out
   explicit finite-field quadratic Gauss sums and binary quadratic Hecke theta lifts by hand, define
   bilinear kernel transforms, reductive dual pairs $(U(V), U(V')) \subset \mathrm{Sp}(W)$, the Weil
   representation, and the Howe correspondence, and prove in full detail the **two-step and $m$-step
   chain rule for integral kernel composition** — stating every sigma-finiteness, joint measurability,
   and Tonelli/Fubini absolute-integrability hypothesis explicitly rather than sweeping convergence
   under the rug.
2. **Formal P17/P7 chain architecture (`[Lean, read]` on the assembly and kernel-transfer layer,
   honestly auditing `structure` bundles):** We read line by line the archive's Weil-tensor model
   `WeilTensorModels.lean`, convergence and rapid-decay proofs `ThetaKernelFundamentalProperties.lean`,
   `TwistedThetaKernelMulCuspFormIntegrableOn.lean`, `LiftConvContGrowth.lean`, and
   `IntegrableThetaKernelProduct.lean`, spectral/Hecke parameter transfer along the chain
   (`ThetaChainUpwardLiftHeckeParamTransferred.lean`, `PairLiftOfHoweDualityBernstein.lean`,
   `FirstOccurrenceRuleThetaChainStepBothDirections.lean`, `ThetaChainUpwardInductionFixedMetric.lean`,
   `EvenCeil.lean`), and the top-level `P17` $\to$ `P7` $\to$ `P4` assembly
   (`src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/BernsteinUnitaryProductIrreducible.lean`, `LiftLambdaBound.lean`, `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/Hyps.lean`,
   `SiegelEisensteinSecondTermHypotheses.lean`, `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/TopShape.lean`, `DesWin.lean`, `TopPlug.lean`),
   mapping out where every remaining obligation of Chapters 8–11 plugs in.

---

## 7.1 Motivation

### 7.1.1 From Jacobi's theta series and Poisson summation to bilinear automorphic kernels

Every theta lift in modern automorphic forms descends from a single nineteenth-century identity of
Jacobi `[Jacobi1829]`: for $\tau = x + i y$ in the upper half-plane $\mathcal H = \{\tau \in \mathbb C : \Im\tau > 0\}$,
the classical **Jacobi theta series**
$$\vartheta(\tau) := \sum_{n \in \mathbb Z} e^{\pi i n^2 \tau}$$
satisfies the modular transformation law
$$\vartheta\Bigl(-\frac{1}{\tau}\Bigr) = \sqrt{-i\tau}\,\vartheta(\tau)$$
(with principal branch $\sqrt{y} > 0$ along $\tau = iy$, $y > 0$) [Expository]. Why does summing
$e^{\pi i n^2 \tau}$ over the lattice $\mathbb Z \subset \mathbb R$ produce a function invariant
(up to a half-integral weight factor) under $\tau \mapsto -1/\tau$? Because on the real line
$\mathbb R$, the Gaussian $\phi_y(t) := e^{-\pi y t^2}$ ($y > 0$) has Fourier transform
$$\widehat{\phi}_y(\xi) = \int_{-\infty}^{\infty} e^{-\pi y t^2 - 2\pi i t \xi}\,dt
= y^{-1/2}\,e^{-\pi \xi^2 / y} = y^{-1/2}\,\phi_{1/y}(\xi),$$
and **Poisson summation** $\sum_{n \in \mathbb Z} \phi_y(n) = \sum_{m \in \mathbb Z} \widehat{\phi}_y(m)$
turns the lattice sum at scale $y$ into the dual lattice sum at scale $1/y$!

In 1859, Riemann `[Riemann1859]` took one further step that revealed $\vartheta$ as an **integral
kernel coupling two groups**: integrating $\frac{1}{2}(\vartheta(iy) - 1) = \sum_{n=1}^\infty e^{-\pi n^2 y}$
against the multiplicative character $y^{s/2}\,\frac{dy}{y}$ of $\mathbb R_{>0} \cong O(1) \setminus \mathrm{GL}_1(\mathbb R)$
produces the completed zeta function $\pi^{-s/2}\Gamma(s/2)\zeta(s)$, transferring the modular
symmetry $y \leftrightarrow 1/y$ on $\mathcal H$ into the functional equation $s \leftrightarrow 1 - s$
on $\mathrm{GL}_1$! Look at what just happened in modern language (`[Weil1964]`, `[Howe1979]`):

1. We had **two commuting symmetry groups** acting on the same Schwartz space $\mathcal S(\mathbb R^d)$:
   - the **orthogonal (or unitary) group $G$** preserving a quadratic or Hermitian form $Q(v)$ on $V$,
     acting geometrically by $(\omega(g)\Phi)(v) = \Phi(g^{-1} v)$ (which commutes with summing over
     a $G(\mathbb Z)$-stable lattice $L \subset V$!); and
   - a **symplectic (or partner unitary) group $G'$** acting Fourier-analytically by scaling,
     quadratic phase multiplication $e^{\pi i b Q(v)}$, and partial Fourier transforms $\Phi \mapsto \widehat{\Phi}$
     (which preserve the lattice sum $\sum_{v \in L} (\omega(g, g')\Phi)(v)$ modulo $G'(\mathbb Z)$
     by **Poisson summation**!).
2. Forming the lattice sum
   $$\theta_\Phi(g, h) := \sum_{\xi \in V(F)} \bigl(\omega_\psi(g, h)\Phi\bigr)(\xi),
   \qquad (g, h) \in G(\mathbb A_F) \times G'(\mathbb A_F),$$
   produces a **bilinear automorphic kernel** left-invariant under $G(F) \times G'(F)$!
3. Integrating an automorphic form $f$ on $[G] := G(F) \setminus G(\mathbb A_F)$ against $\theta_\Phi(g, h)$,
   $$\Theta_\Phi(f)(h) := \int_{[G]} \theta_\Phi(g, h)\,\overline{f(g)}\,dg,$$
   transports $f$ from $G$ to an automorphic form $\Theta_\Phi(f)$ on $G'$!

### 7.1.2 Why iterate $m$ theta lifts between definite unitary groups?

Now ask how a theta lift $\Theta_{\Phi_j} : \mathcal A\bigl(U(X_j)\bigr) \to \mathcal A\bigl(U(X_{j+1})\bigr)$
can play the role of a single Hasse–Schmidt derivative $D_t^{(1)}$ in Stepanov's method (`remark.pdf`
pp. 1, 4) [Paper; remark pp. 1, 4] [Expository]:

1. **Compact quotients on the definite side (`DefiniteSideCondition`):** Suppose $E / F$ is our CM
   host extension from Chapter 4 ($F = E^+$ totally real of degree $2n$, $E = F(\sqrt{-d})$) and
   $X_j$ is a **totally positive-definite** Hermitian space over $E$ of rank $r_j$ (`HasSig ... r_j 0`
   at every infinite place $w$ of $F$, `src/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/WeilTensorModels.lean:172,184` [Lean, read]). Then at every
   archimedean place $w \mid \infty$, the real Lie group $U(X_j)(F_w) \cong U(r_j)$ is **compact**!
   Consequently, the global automorphic quotient
   $$[U(X_j)] := U(X_j)(F) \setminus U(X_j)(\mathbb A_F)$$
   is **compact** (in fact, at any open compact finite-adele level $K_f \subset U(X_j)(\mathbb A_{F,f})$,
   the double coset space $U(X_j)(F) \setminus U(X_j)(\mathbb A_{F,f}) / K_f$ is a **finite set** of
   Hermitian lattice classes, and automorphic forms of fixed archimedean weight are finite-dimensional
   algebraic spaces of functions on that finite genus!). Compactness buys two decisive analytic
   simplifications:
   - **Automatic absolute convergence:** Every continuous function on a compact space $[U(X_j)]$ is
     bounded and $L^1$ with respect to finite Haar measure, so iterating $m$ theta integrals along
     $U(X_0) \to U(X_1) \to \dots \to U(X_m)$ never diverges at cusps on the definite chain itself!
   - **Integral / $\mathcal O_E$-lattice structure:** Spaces of algebraic modular forms on definite
     unitary groups carry natural $\mathcal O_E$-lattices (`NuLat`, `src/Formalism/LocalRingCardinality/DataParams₂.lean:134` [Lean, read])
     and positive-definite Petersson/Hermitian metrics (`IsMet`, whose Schur uniqueness `ip_unique` is
     proved at `src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaChainUpwardInductionFixedMetric.lean:25` [Lean, read]), making them ready-made
     inputs for Bost's Arakelov slope inequality!
2. **Rank growth $r_{j+1} = r_j + t$ and spectral splicing $\pi \mapsto \pi \boxplus \mu_j[t]$:**
   In `src/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EvenCeil.lean:25,33,35` and `src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaChainUpwardLiftHeckeParamTransferred.lean:42` [Lean, read],
   the base space $X_0$ has rank $r_0 = r := k + m - 1$, each step adds a fixed odd rank increment
   $t = \mathrm{tAt} > 3m$ (`Ranks.t_odd`, `three_m_lt_t`, `src/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EvenCeil.lean:52,56`), so
   $$\operatorname{rank}_E(X_j) = r + j\,t \qquad (0 \le j \le m),$$
   and step $j \to j + 1$ twists the Weil representation by an algebraic Hecke character $\mu_j$ of
   $E^\times \setminus \mathbb A_E^\times$ whose archimedean Harish-Chandra weights `(b_j, e_j)` sit
   in pairwise non-interlacing windows (`HCIn.hc`, `src/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EvenCeil.lean:109` [Lean, read]:
   $b_j = B + 2 j\,\mathrm{hh}$, $e_j = b_j + \mathrm{hh}$ with $2\,\mathrm{hh} \ge t + 3$!). Under
   local Howe correspondence at split/unramified places (`src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/PairLiftOfHoweDualityBernstein.lean:17`
   [Lean, read]), lifting from $U(r_j)$ to $U(r_j + t)$ sends a base-change Arthur/Langlands
   parameter $\Pi_j$ to $\Pi_j \boxplus \mu_j[t]$ (`speh`, `:57`), adjoining one fresh character-twisted
   block per lift!
3. **Seesaw / adjointness and non-vanishing:** Under the chain rule for integral kernels (Theorem 7.2
   and Proposition 7.3 below), the $m$-fold upward lift $x_m = (\Theta_m \circ \dots \circ \Theta_1)(u)$
   is dual with respect to the Petersson inner products to the composite downward adjoint
   $\Theta = \Theta_1^\ast \circ \dots \circ \Theta_m^\ast$:
   $$\langle y, x_m \rangle_{U(X_m)} = \langle \Theta(y), u \rangle_{U(X_0)}$$
   (`thetaChain_upward_induction_fixed_metric`, `src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaChainUpwardInductionFixedMetric.lean:41–63`
   [Lean, read]), while Rallis's inner-product formula `[Rallis1984]`, `[KudlaRallis1994]` relates the
   norm-squared of each step to shifted Hecke $L$-values at the right of the critical strip (non-zero
   by `LNe`, `:43`) and, at primes inert in $K = \mathbb Q(\sqrt{-d})$, produces one additive unit of
   $p$-adic divisibility per step!

---

## 7.2 Worked examples

We work out two completely explicit low-dimensional calculations before giving the general definitions:
first, one-dimensional quadratic Gauss sums and the finite-field Weil transform over $\mathbb Z/3\mathbb Z$
and $\mathbb Z/5\mathbb Z$ (matching `gauss` and `eps` in `src/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/WeilTensorModels.lean:125,131`); second,
binary quadratic / rank-$1$ unitary theta lifts on $\mathbb Z[i] \subset \mathbb Q(i)$, illustrating
both Siegel–Weil ($L$-value matching) and Hecke spectral-parameter transfer.

### 7.2.1 One-dimensional Gauss sums and the finite Weil kernel over $\mathbb Z/3\mathbb Z$ and $\mathbb Z/5\mathbb Z$

Let $p$ be an odd prime and $\psi_p(x) := e^{2\pi i x / p}$ the standard additive character of
$\mathbb F_p = \mathbb Z/p\mathbb Z$. On the $p$-dimensional Hilbert space $\mathbb C[\mathbb F_p]$
with inner product $\langle f_1, f_2 \rangle = \sum_{x \in \mathbb F_p} f_1(x)\overline{f_2(x)}$,
consider the two basic unitary operators generating the finite metaplectic/Weil representation of
$\mathrm{SL}_2(\mathbb F_p)$ `[Weil1964]`, `[IwaniecKowalski2004]` [Expository]:

- **Quadratic phase (chirp) multiplication** by $T_b$ ($b \in \mathbb F_p$): $(M_b f)(x) := \psi_p(b x^2)\,f(x)$,
  with diagonal kernel $K_{M_b}(x, y) = \psi_p(b x^2)\,\delta_{x,y}$;
- **Normalized finite Fourier kernel** $F_p$:
  $$(F_p f)(y) := \frac{1}{\sqrt{p}} \sum_{x \in \mathbb F_p} \psi_p(x y)\,f(x),
  \qquad K_{F_p}(x, y) := \frac{1}{\sqrt{p}}\,\psi_p(x y).$$

Check unitarity and two-step kernel composition by hand:

1. **Two-step kernel of $F_p^2$:** Summing over the intermediate variable $y \in \mathbb F_p$ (the
   finite prototype of Theorem 7.2!) gives
   $$K_{F_p^2}(x, z) = \sum_{y \in \mathbb F_p} K_{F_p}(x, y)\,K_{F_p}(y, z)
   = \frac{1}{p} \sum_{y \in \mathbb F_p} \psi_p\bigl(y(x + z)\bigr) = \delta_{x, -z},$$
   so $(F_p^2 f)(z) = f(-z)$ and $F_p^\ast = F_p^{-1} = F_p^3$!
2. **Three-step Gauss-sum composition $F_p \circ M_1 \circ F_p$:** Composing $K_{F_p}(x, y) = p^{-1/2}\psi_p(xy)$,
   $M_1(y) = \psi_p(y^2)$, and $K_{F_p}(y, z) = p^{-1/2}\psi_p(yz)$ produces the composite kernel
   $$K(x, z) = \frac{1}{p} \sum_{y \in \mathbb F_p} \psi_p\bigl(y^2 + (x + z)y\bigr)
   = \frac{1}{p}\,\psi_p\bigl(-4^{-1}(x + z)^2\bigr) \sum_{y \in \mathbb F_p} \psi_p\Bigl(\bigl(y + 2^{-1}(x + z)\bigr)^2\Bigr)
   = \frac{G(1; p)}{p}\,\psi_p\bigl(-4^{-1}(x + z)^2\bigr),$$
   where $G(a; p) := \sum_{u \in \mathbb F_p} \psi_p(a u^2)$ ($a \in \mathbb F_p^\times$) is the
   **quadratic Gauss sum**! Notice how completing the square factored out the scalar Weil constant
   $\gamma_p := p^{-1/2} G(1; p)$ (`gauss` and `eps` in `src/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/WeilTensorModels.lean:125,131` [Lean, read]).
   Let us evaluate $G(1; p)$ explicitly at $p = 3$ and $p = 5$ (`[Davenport2000]`, Ch. 2):
   - **$p = 3$ ($p \equiv 3 \pmod 4$):** With $\omega = e^{2\pi i/3} = -\frac{1}{2} + i\frac{\sqrt{3}}{2}$,
     the squares mod $3$ are $0^2 = 0$, $1^2 = 1$, $2^2 \equiv 1$, so
     $$G(1; 3) = \omega^0 + \omega^1 + \omega^1 = 1 + 2\Bigl(-\frac{1}{2} + i\frac{\sqrt{3}}{2}\Bigr) = i\sqrt{3},
     \qquad \gamma_3 = \frac{G(1; 3)}{\sqrt{3}} = i!$$
   - **$p = 5$ ($p \equiv 1 \pmod 4$):** With $\zeta_5 = e^{2\pi i/5}$, the squares mod $5$ are
     $0^2 = 0$, $(\pm 1)^2 = 1$, $(\pm 2)^2 = 4$, so
     $$G(1; 5) = 1 + 2\zeta_5 + 2\zeta_5^4 = 1 + 4\cos\Bigl(\frac{2\pi}{5}\Bigr)
     = 1 + 4 \cdot \frac{\sqrt{5} - 1}{4} = \sqrt{5},
     \qquad \gamma_5 = \frac{G(1; 5)}{\sqrt{5}} = +1!$$
   In general, $\lvert G(1; p) \rvert^2 = \sum_{u, v \in \mathbb F_p} \psi_p(u^2 - v^2) = \sum_{s, v} \psi_p(s(s + 2v)) = p$
   (the $s = 0$ slice gives $p$ and every $s \neq 0$ slice sums to $0$), and Gauss's sign evaluation
   gives $G(a; p) = \bigl(\frac{a}{p}\bigr)\varepsilon_p\sqrt{p}$ with $\varepsilon_p = 1$ for
   $p \equiv 1 \pmod 4$ and $\varepsilon_p = i$ for $p \equiv 3 \pmod 4$ `[Davenport2000]`, `[IwaniecKowalski2004]`.

### 7.2.2 Binary quadratic norm form on $\mathbb Q(i)$: Siegel–Weil and Hecke theta lifts

Now step up to a rank-$1$ positive-definite Hermitian space $V = E$ over the imaginary quadratic CM
field $E = \mathbb Q(i)$ ($F = \mathbb Q$, involution $\sigma(z) = \bar z$), with Hermitian form
$\langle z, w \rangle = z\bar w$ and self-dual $\mathbb Z[i]$-lattice $L = \mathbb Z[i]$ (`Spc.IsHerm`
at $n = 1$, proven in the archive's own sanity check `example : HasSig (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 0 ∧ IsCartan 1 1`
at `src/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/WeilTensorModels.lean:596–602` [Lean, read]!) [Expository].

Here the definite unitary group at $\infty$ is the compact circle
$$U(1)(\mathbb R) = \{u \in \mathbb C^\times : u\bar u = 1\} = S^1,$$
and globally $[U(1)] = E^1 \setminus \mathbb A_E^1$ (where $E^1 = \{\alpha \in \mathbb Q(i)^\times : \alpha\bar\alpha = 1\}$
by Hilbert's Theorem 90 is isomorphic to $\mathbb A_E^\times / E^\times \mathbb A_{\mathbb Q}^\times$).
Pair $U(1)$ with $\mathrm{SL}_2$ (or $U(1, 1)$) via the norm form $N(a + b i) = a^2 + b^2$ on
$L = \mathbb Z[i]$:

1. **Trivial input $f = 1$ on $[U(1)]$ (the Siegel–Weil prototype):** For $\tau = x + iy \in \mathcal H$
   and the standard Gaussian $\Phi_\infty(z) = e^{-2\pi \lvert z \rvert^2}$ at $\infty$ times
   $\mathbf{1}_{\widehat{\mathbb Z}[i]}$ at finite primes, summing over $\lambda = a + bi \in \mathbb Z[i]$ gives
   $$\Theta_{\Phi}(1)(\tau) = \sum_{\lambda \in \mathbb Z[i]} e^{2\pi i (\lambda\bar\lambda)\tau}
   = \bigl(\vartheta(2\tau)\bigr)^2 = 1 + \sum_{n = 1}^{\infty} r_2(n)\,q^n \qquad (q = e^{2\pi i\tau}),$$
   where $r_2(n) = \#\{(a, b) \in \mathbb Z^2 : a^2 + b^2 = n\}$. Because $\mathbb Z[i]$ is a unique
   factorization domain with $\lvert \mathbb Z[i]^\times \rvert = 4$ ($1, -1, i, -i$) in which primes
   $p \equiv 1 \pmod 4$ split, $p \equiv 3 \pmod 4$ stay **inert** ($p \parallel n$ with odd exponent
   forces $r_2(n) = 0$!), and $2 = -i(1+i)^2$ ramifies, unique factorization of ideals in $\mathbb Z[i]$ gives
   $$r_2(n) = 4 \sum_{d \mid n} \chi_{-4}(d) \qquad (n \ge 1),$$
   where $\chi_{-4}$ is the primitive character mod $4$ (`[IwaniecKowalski2004]`, §14.1)! Taking the
   Mellin transform gives
   $$\sum_{n = 1}^{\infty} \frac{r_2(n)}{n^s} = 4\,\zeta_{\mathbb Q(i)}(s) = 4\,\zeta(s)\,L(s, \chi_{-4}).$$
   Look at two phenomena here that echo throughout Part II:
   - **Siegel–Weil identity (`[Weil1964]`, `[KudlaRallis1994]`):** Integrating the theta kernel against
     the constant function $1$ on $[U(1)]$ produces an **Eisenstein series** whose Fourier coefficients
     encode $L(s, \chi_{-4})$ (compare `dlogL` and `logDerivative_at_one_eq` for $L'/L(1, \chi_{-d})$ in
     `src/Formalism/LocalRingCardinality/DataParams₂.lean:69,127` [Lean, read]!);
   - **Inert-prime vanishing:** At every prime $p \equiv 3 \pmod 4$ **inert** in $\mathbb Q(i)$, the
     $p$-th Fourier coefficient $r_2(p) = 4(1 + (-1)) = 0$ vanishes identically!
2. **Nontrivial Hecke input $\chi_k$ on $[U(1)]$ (cuspidal lift and spectral-parameter transfer):**
   Replace $\Phi_\infty(z)$ by the harmonic polynomial Schwartz function $\Phi_{\infty,k}(z) = z^k e^{-2\pi\lvert z \rvert^2}$
   ($k \ge 4$ a multiple of $4$, say $k = 4$) and integrate against the unitary Hecke character on
   $\mathbb Q(i)$ (associated to the algebraic Hecke character $\psi_k((\lambda)) = \lambda^k$) given on
   nonzero principal ideals $(\lambda)$ ($\lambda \in \mathbb Z[i] \setminus \{0\}$; since $4 \mid k$,
   $u^k = 1$ on $\mathbb Z[i]^\times = \{\pm 1, \pm i\}$, so $\chi$ is everywhere unramified!)
   by $\chi((\lambda)) = (\lambda / \lvert \lambda \rvert)^k$. The constant term at $\lambda = 0$ vanishes
   ($0^k = 0$), and the theta lift
   $$\Theta_{\Phi_k}(\chi)(\tau) = \frac{1}{4}\sum_{\lambda \in \mathbb Z[i] \setminus \{0\}} \lambda^k\,e^{2\pi i (\lambda\bar\lambda)\tau}
   \in S_{k+1}\bigl(\Gamma_0(4), \chi_{-4}^{k+1}\bigr)$$
   is a **holomorphic cusp form** of weight $k + 1$ whose $L$-function equals the shifted Hecke
   $L$-function $L(s, \Theta_{\Phi_k}(\chi)) = L_{\mathbb Q(i)}(s, \psi_k)$ ($\psi_k((\lambda)) = \lambda^k$)!
   In Langlands parameters, the $1$-dimensional parameter of $\psi_k$ on $U(1)$ has been lifted to the
   $2$-dimensional dihedral cuspidal parameter $\operatorname{Ind}_{W_{\mathbb Q(i)}}^{W_{\mathbb Q}}(\psi_k)$
   on $\mathrm{GL}_2$ — the rank-$1 \to 2$ prototype of $\pi \mapsto \pi \boxplus \mu_j[t]$!

---

## 7.3 Definitions

We now give precise definitions of (1) general bilinear kernel integral transforms and classical
unitary dual pairs / Howe correspondence, and (2) the exact P17 and P7 Lean data structures that
represent them inside the archive.

### 7.3.1 Bilinear kernel integral transforms, unitary dual pairs, and the Howe correspondence

**Definition 7.1 (Bilinear kernel integral operators and formal adjoints).** Let $(X, \mathcal M_X, \mu)$
and $(Y, \mathcal M_Y, \nu)$ be sigma-finite measure spaces, and let $K : X \times Y \to \mathbb C$ be
a $(\mathcal M_X \otimes \mathcal M_Y)$-measurable function [Expository]:

1. For any measurable function $f : X \to \mathbb C$, the **domain of absolute convergence** of the
   integral transform $T_K f$ is the measurable set
   $$\Omega_{K, f} := \Bigl\{y \in Y : \int_X \lvert K(x, y)\,f(x) \rvert\,d\mu(x) < \infty\Bigr\},$$
   and we define the measurable function $T_K f : Y \to \mathbb C$ unconditionally by zero-extension off
   $\Omega_{K, f}$ (matching Mathlib's Bochner integral convention):
   $$(T_K f)(y) := \begin{cases} \displaystyle\int_X K(x, y)\,f(x)\,d\mu(x) & \text{if } y \in \Omega_{K, f},\\[6pt] 0 & \text{if } y \notin \Omega_{K, f}.\end{cases}$$
2. The **dual (seesaw / adjoint) kernel** is $K^{\ast}(y, x) := \overline{K(x, y)}$ on $Y \times X$, with
   integral operator $T_K^{\ast} := T_{K^{\ast}}$ given by $(T_K^{\ast} g)(x) = \int_Y \overline{K(x, y)}\,g(y)\,d\nu(y)$
   for $x \in \Omega_{K^{\ast}, g}$ and $0$ for $x \notin \Omega_{K^{\ast}, g}$.

**Definition 7.2 (Unitary reductive dual pairs, Weil representation, and global/local theta lifts).**
Let $F$ be a totally real number field, $E / F$ a quadratic CM extension with nontrivial Galois
involution $\sigma \in \operatorname{Gal}(E/F)$, $\mathbb A_F$ and $\mathbb A_E = \mathbb A_F \otimes_F E$
their adele rings, and $\psi : F \setminus \mathbb A_F \to \mathbb C^1$ the standard nontrivial
additive character (`IsStd`, `src/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/WeilTensorModels.lean:98` [Lean, read]) `[Weil1964]`, `[Howe1979]`,
`[KudlaRallis1994]` [Expository]:

1. **Hermitian / skew-Hermitian dual pair (`Spc.IsHerm`, `Spc.IsSkew`, `src/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/WeilTensorModels.lean:182,192`):**
   Let $(V, \langle \cdot, \cdot \rangle_V)$ be an $a$-dimensional $\sigma$-Hermitian space over $E$
   ($\sigma\langle x, y \rangle_V = \langle y, x \rangle_V$) and $(V', \langle \cdot, \cdot \rangle_{V'})$
   an $a'$-dimensional $\sigma$-skew-Hermitian space over $E$ ($\sigma\langle x', y' \rangle_{V'} = -\langle y', x' \rangle_{V'}$;
   multiplying by $\sqrt{-d} \in E^\times$ with $\sigma(\sqrt{-d}) = -\sqrt{-d}$ identifies any
   Hermitian space $X'$ with a skew-Hermitian space $V'$ having the exact same unitary group
   $U(V') = U(X')$!). On the $2aa'$-dimensional $F$-vector space $W := V \otimes_E V'$, the trace form
   $$\langle\!\langle v_1 \otimes v_1',\,v_2 \otimes v_2' \rangle\!\rangle_W
   := \operatorname{Tr}_{E/F}\bigl(\langle v_1, v_2 \rangle_V \cdot \sigma\langle v_1', v_2' \rangle_{V'}\bigr)$$
   is nondegenerate $F$-alternating, embedding the commuting isometry groups
   $$\bigl(U(V),\,U(V')\bigr) \subset \mathrm{Sp}(W)$$
   as a **reductive dual pair** (two subgroups of $\mathrm{Sp}(W)$ that are each other's full centralizers!).
2. **Splitting of the metaplectic cover and the theta kernel:** Choosing a pair of conjugate-symplectic
   / conjugate-orthogonal Hecke characters $(\chi_V, \chi_{V'})$ of $\mathbb A_E^\times / E^\times$
   whose restrictions to $\mathbb A_F^\times$ are $\eta_{E/F}^{a'}$ and $\eta_{E/F}^a$ splits Weil's
   metaplectic $\mathbb C^1$-cover $\mathrm{Mp}(W)(\mathbb A_F) \to \mathrm{Sp}(W)(\mathbb A_F)$ over
   $U(V)(\mathbb A_F) \times U(V')(\mathbb A_F)$ (`isUSplitting`, `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/ThetaKernelFundamentalProperties.lean:16`
   [Lean, read]), yielding a genuine **Weil representation** $\omega_{\psi, \chi}$ on the adelic
   Schwartz–Bruhat space $\mathcal S(\mathbb X(\mathbb A_F))$ for a Lagrangian polarization
   $W = \mathbb X \oplus \mathbb Y$. For any $\Phi \in \mathcal S(\mathbb X(\mathbb A_F))$, the
   **global theta kernel** is the absolutely convergent sum
   $$\theta_\Phi(g, h) := \sum_{\xi \in \mathbb X(F)} \bigl(\omega_{\psi, \chi}(g, h)\Phi\bigr)(\xi),
   \qquad (g, h) \in U(V)(\mathbb A_F) \times U(V')(\mathbb A_F),$$
   which is continuous and left-invariant under $U(V)(F) \times U(V')(F)$ (`theta_kernel_basic_properties`,
   `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/ThetaKernelFundamentalProperties.lean:14` [Lean, read]).
3. **Global theta lift and local Howe correspondence (`[Howe1979]`, `[Rallis1984]`, `[GanTakeda2016]`):**
   For a cusp form (or automorphic form on compact $[U(V)]$) $f$ on $[U(V)]$, whenever
   $g \mapsto \theta_\Phi(g, h)\,\overline{f(g)}$ is integrable on $[U(V)]$ with respect to Tamagawa /
   Haar measure $dg$, the **global theta lift** is
   $$\Theta_\Phi(f)(h) := \int_{[U(V)]} \theta_\Phi(g, h)\,\overline{f(g)}\,dg \qquad \bigl(h \in U(V')(\mathbb A_F)\bigr).$$
   Locally at each place $v$ of $F$, for any irreducible admissible representation $\pi_v$ of
   $U(V)(F_v)$, let $\Theta(\pi_v)$ be the maximal $\pi_v$-isotypic quotient $\bigl(\omega_{\psi_v, \chi_v} \otimes \widetilde{\pi}_v\bigr)_{U(V)(F_v)}$
   as a smooth $U(V')(F_v)$-representation; the **Howe duality theorem** (conjectured by Howe `[Howe1979]`,
   proved at archimedean places by Howe, for $p \neq 2$ by Waldspurger, and in all residue characteristics
   by Gan–Takeda `[GanTakeda2016]`) states that whenever $\Theta(\pi_v) \neq 0$, $\Theta(\pi_v)$ has a
   **unique irreducible quotient** $\theta(\pi_v)$, and $\pi_v \mapsto \theta(\pi_v)$ is injective on
   its non-vanishing domain!

### 7.3.2 Formal P17 and P7 structures (`WeilTensorModels`, `UnitaryGroupThirdPlaceHypotheses`, `HypsAlt`, `TopG`)

Let us inspect the exact declarations in `RH-lean-archive` that formalize node `P17` and wire it to `P7` and `P4`:

**Definition 7.3 (The Lean archive's P17 theta-correspondence and chain-family structures).**

1. **Adelic unitary groups, Witt towers, and Rallis/Siegel–Weil step relations (`src/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/WeilTensorModels.lean:48,160,182,532,559,571,581,585`):**
   Over number fields `F, E` with involution `σ : E →ₐ[F] E`, `UA σ J` (`:48`) is the adelic unitary
   group of a matrix `J` over `AE F E = AF F ⊗[F] E`, with height `ht` and quotient height `qht` (`:57, 59`).
   `Spc F E n` (`:160`) packages `(J, L, θ, bas)` (form matrix, $\mathcal O_E$-lattice, archimedean
   Cartan involution, split local bases), verified Hermitian of signature $(r, s)$ by `Spc.IsHerm` (`:182`).
   `Plane.IsAdapted σ B H Y Y₁ i₀ i₁` (`:532`) records an orthogonal Witt decomposition $n = n_1 + 2$
   splitting off a hyperbolic plane `H.x, H.y` ($\langle x, x\rangle = \langle y, y\rangle = 0$,
   $\langle x, y\rangle = 1$) at both lattice and Cartan levels! On top of this, `LocalMatching` (`:581`)
   asserts local test-vector matching for admissible triples, and `ThetaIntegralsAgree` (`:585`)
   conjoins decay, nonzero proportionality-constant uniqueness and coinvariant vanishing (`OneConst` at
   `:503`, `Coinv` at `:508`), and the inductive
   rank-$+2$ $L$-factor recursion clauses `StepBeta` (`:559`) and `StepAlpha` (`:571`) involving
   `charL` and local Gauss/epsilon factors `stepFac` (`:552`, built from `gauss`, `:125`, and `eps`, `:131`) [Lean, read].
2. **Named-literature bundle (`UnitaryGroupThirdPlaceHypotheses`, `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/BernsteinUnitaryProductIrreducible.lean:22–82`):**
   A `Prop`-valued `structure` bundling **60 fields**, mostly named literature propositions in
   `GlobalTheory.Published.*` — including `weilSiegelFormulaUnitary` (`:32`),
   `siegelWeilUnitaryConvergent` (`:33`), `doublingMethod` (`:34`), `bernsteinZelevinskyFiniteness` (`:36`),
   `bernsteinUnitaryProductIrreducible` (`:38`), `cuspRapidDecay` (`:31`), `casselmanWallach` (`:59`),
   `weilRepresentationUnitaryPair` (`:60`), `discreteSeriesClassification` (`:62`), `strongApproxSU` (`:63`),
   `greenRegularCharacters` (`:50`), and local Galois cohomology (`localFiniteness`, `localTateDuality`,
   `localEulerChar`, `:80–82`) [Lean, read].
3. **Definite-chain hypothesis bundle (`GlobalTheory.Fc.HypsAlt`, `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/Hyps.lean:22–90`):**
   A `Type 1` `structure` parameterized by a residual class condition `N : FamClass → Prop` (instantiated
   as `Closed 𝒞 fun Fm _ => LinkN Fm`!) and `DefiniteSideCondition`. It packages **46 fields**: a family
   class `𝒜 : FamClass` of `FamP eps` families, a raw level/row selector `σ`, constants `cT, c30, cIc`,
   and **41 operational/structural clauses**
   connecting indefinite/definite realizations (`hRB`, `selJ`, `rRows`), twist compatibility (`hTw`),
   inert-prime row divisibility (`hDivG`, `hDcPtG`), class-number / Siegel–Minkowski mass formulas
   (`hn4`, `hInstR`, `hU`, `hG`), spectral decay (`hWu`), Weyl period bounds (`aPer0`, `aPerTw`),
   level-projection surjectivity (`zL`), and `nRest : N (D3 3 𝒜)` [Lean, read].
4. **Top-level connection predicate (`UpperTheory.Top.TopG`, `src/Development/AutomorphicArithmetic/CharacterBoxes/ZeroFreeAllOfTopG.lean:12`):**
   Asserts that for every window exponent $\lambda > 1$ (instantiated at $\lambda = 3/2$) and family
   requirement `G : FReq` (instantiated at `GChi ψ`), given host window supply `HostExW la G.req`
   (proved by `supplyChi` in Chapter 4!) and the $Ш^1$-hypothesis `HypV` on the class, the family
   class is `FamilyClassConnected (G.cls la)` — i.e., there exist uniform exponents `(eD, eL, ε₁)`
   such that for every $0 < \varepsilon < \varepsilon_1$, some `Fm : FamP eps` in `G.cls la` satisfies
   `ChainTied Fm eD eL K cHH eK CL x` across all large scales $x \in \mathrm{Fm.Win}$ [Lean, read]!

---

## 7.4 Lemmas and proofs

We now prove four load-bearing results with complete mathematical rigor:
(1) $d$-dimensional Poisson summation and lattice theta inversion;
(2) the **two-step and $m$-step chain rule for bilinear integral kernels** with explicit Fubini–Tonelli
integrability conditions, together with its specialization to compact definite unitary quotients and
to rapid-decay cusp forms (`lift_conv_cont_growth`, `integrable_core`);
(3) **spectral / Harish-Chandra parameter transfer and adjoint inner-product induction** along an
$m$-step chain (`HCIn.hc`, `upPar_of_transfer`, `thetaChain_upward_induction_fixed_metric`); and
(4) the top-level **P17 $\to$ P7 $\to$ P4 assembly** (`nonempty_hyps_definite_side_of_closed_bound`
$\to$ `every_character_of_green_v_win`).

### 7.4.1 Lattice Poisson summation and theta inversion

**Lemma 7.1 ($d$-dimensional Poisson summation and positive-definite lattice theta inversion).**
*Let $d \ge 1$, and let $f \in C(\mathbb R^d)$ satisfy the pointwise moderate-decay bounds*
$$\lvert f(x) \rvert \le C_1\,(1 + \lVert x \rVert)^{-d - \delta}, \qquad
\lvert \widehat{f}(\xi) \rvert \le C_2\,(1 + \lVert \xi \rVert)^{-d - \delta}$$
*for some constants $C_1, C_2 > 0$ and $\delta > 0$, where $\widehat{f}(\xi) := \int_{\mathbb R^d} f(x) e^{-2\pi i x \cdot \xi}\,dx$*
`[Jacobi1829]`, `[Weil1964]`, `[IwaniecKowalski2004]` [Expository]:

1. *(Poisson summation)* *Both series below converge absolutely and satisfy*
   $$\sum_{n \in \mathbb Z^d} f(n) = \sum_{m \in \mathbb Z^d} \widehat{f}(m).$$
2. *(Lattice theta transformation)* *Let $\Lambda = A \mathbb Z^d \subset \mathbb R^d$ ($A \in \mathrm{GL}_d(\mathbb R)$)
   be a full-rank lattice of covolume $\operatorname{vol}(\mathbb R^d/\Lambda) = \lvert \det A \rvert$,
   with dual lattice $\Lambda^\ast := \{\eta \in \mathbb R^d : \eta \cdot \lambda \in \mathbb Z\ \forall \lambda \in \Lambda\} = (A^\top)^{-1}\mathbb Z^d$.
   For every $y > 0$ and shift $v \in \mathbb R^d$, the lattice theta series
   $\Theta_\Lambda(y; v) := \sum_{\lambda \in \Lambda} e^{-\pi y \lVert \lambda + v \rVert^2}$ satisfies*
   $$\Theta_\Lambda(y; v) = \frac{y^{-d/2}}{\operatorname{vol}(\mathbb R^d / \Lambda)}
   \sum_{\eta \in \Lambda^\ast} e^{2\pi i v \cdot \eta}\,e^{-\pi \lVert \eta \rVert^2 / y}.$$

*Proof.*
(1) For $x \in [0, 1]^d$ and $n \in \mathbb Z^d$, the triangle inequality $1 + \lVert n \rVert \le 1 + \sqrt{d} + \lVert n + x \rVert \le (2 + \sqrt{d})(1 + \lVert n + x \rVert)$
gives $\lvert f(n + x) \rvert \le C_1 (2 + \sqrt{d})^{d+\delta} (1 + \lVert n \rVert)^{-d-\delta}$.
Comparing with $\int_{\mathbb R^d} (1 + \lVert u \rVert)^{-d-\delta}\,du < \infty$ in spherical coordinates
($\int_0^\infty (1 + r)^{-d-\delta} r^{d-1}\,dr < \infty$ since $\delta > 0$), the Weierstrass $M$-test
shows that $P(x) := \sum_{n \in \mathbb Z^d} f(n + x)$ converges **absolutely and uniformly** on $[0, 1]^d$
to a continuous $\mathbb Z^d$-periodic function! For each $m \in \mathbb Z^d$, uniform convergence on
the compact cube $[0, 1]^d$ justifies interchanging $\int_{[0,1]^d}$ and $\sum_{n \in \mathbb Z^d}$:
$$\widehat{P}(m) = \int_{[0, 1]^d} \Biggl(\sum_{n \in \mathbb Z^d} f(n + x)\Biggr) e^{-2\pi i m \cdot x}\,dx
= \sum_{n \in \mathbb Z^d} \int_{[0, 1]^d + n} f(u)\,e^{-2\pi i m \cdot u}\,du
= \int_{\mathbb R^d} f(u)\,e^{-2\pi i m \cdot u}\,du = \widehat{f}(m),$$
since $\mathbb R^d = \bigsqcup_{n \in \mathbb Z^d} ([0, 1)^d + n)$ up to Lebesgue-null boundaries and
$f \in L^1(\mathbb R^d)$. Because $\sum_{m \in \mathbb Z^d} \lvert \widehat{P}(m) \rvert = \sum_{m \in \mathbb Z^d} \lvert \widehat{f}(m) \rvert \le C_2 \sum_{m \in \mathbb Z^d} (1 + \lVert m \rVert)^{-d-\delta} < \infty$,
the Fourier series $Q(x) := \sum_{m \in \mathbb Z^d} \widehat{f}(m) e^{2\pi i m \cdot x}$ also converges
absolutely and uniformly to a continuous function on $(\mathbb R / \mathbb Z)^d$ having the exact same
Fourier coefficients as $P$. By $L^2((\mathbb R/\mathbb Z)^d)$-completeness of $\{e^{2\pi i m \cdot x}\}_{m \in \mathbb Z^d}$
and continuity of $P - Q$, we have $P(x) = Q(x)$ everywhere; evaluating at $x = 0$ gives (1).

(2) Apply (1) to the Schwartz function $f(u) := e^{-\pi y \lVert A u + v \rVert^2}$ ($u \in \mathbb R^d$),
which decays super-polynomially (so $\delta > 0$ is arbitrary). Substituting $w = \sqrt{y}(A u + v)$
($dw = y^{d/2}\lvert \det A \rvert\,du$) and factoring the $d$-fold product of 1D Gaussian integrals
$\int_{\mathbb R} e^{-\pi w_j^2 - 2\pi i w_j \zeta_j}\,dw_j = e^{-\pi \zeta_j^2}$ gives
$$\widehat{f}(m) = \int_{\mathbb R^d} e^{-\pi y \lVert A u + v \rVert^2 - 2\pi i u \cdot m}\,du
= \frac{y^{-d/2}}{\lvert \det A \rvert}\,e^{2\pi i v \cdot (A^\top)^{-1} m}\,e^{-\pi \lVert (A^\top)^{-1} m \rVert^2 / y}.$$
As $m$ runs over $\mathbb Z^d$, $\eta = (A^\top)^{-1} m$ runs bijectively over $\Lambda^\ast$, giving (2). $\square$

### 7.4.2 The chain rule for bilinear kernel composition: Fubini conditions and unitary-group convergence

Why must an honest account of iterated theta lifts state its measure-theoretic interchange hypotheses
explicitly? Because for general kernels $K_1(x, y)$ and $K_2(y, z)$, the iterated integral
$\int_Y K_2(y, z) \bigl(\int_X K_1(x, y) f(x)\,d\mu(x)\bigr)\,d\nu(y)$ need **not** equal
$\int_X \bigl(\int_Y K_1(x, y) K_2(y, z)\,d\nu(y)\bigr) f(x)\,d\mu(x)$ without absolute integrability
(as classic counterexamples on $[0, 1]^2$ or non-convergent Siegel–Weil ranges $r + s \le n$ show!).
We state and prove the exact chain rule first for general sigma-finite spaces, and then verify the
hypotheses both for **compact definite unitary quotients** and for **non-compact rapid-decay cusp
forms** (matching `lift_conv_cont_growth`, `src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LiftConvContGrowth.lean:22`, and `integrable_core`,
`src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableThetaKernelProduct.lean:131` [Lean, read]).

**Theorem 7.2 (Two-step and $m$-step chain rule for bilinear kernel transforms, with explicit Fubini–Tonelli hypotheses).**
*Let $(X_0, \mu_0), (X_1, \mu_1), \dots, (X_m, \mu_m)$ ($m \ge 2$) be sigma-finite measure spaces,
and for each $1 \le j \le m$ let $K_j : X_{j-1} \times X_j \to \mathbb C$ be $(\mathcal M_{X_{j-1}} \otimes \mathcal M_{X_j})$-measurable*
[Expository]:

1. *(Pointwise two-step composition, $m = 2$)* *Let $f : X_0 \to \mathbb C$ be $\mathcal M_{X_0}$-measurable,
   and fix $z \in X_2$ satisfying the **iterated Tonelli domination hypothesis***
   $$I(z) := \int_{X_1} \Biggl(\int_{X_0} \bigl\lvert K_1(x, y)\,K_2(y, z)\,f(x) \bigr\rvert\,d\mu_0(x)\Biggr) d\mu_1(y) < \infty.$$
   *Then:*
   - *(a)* *for $\mu_0$-almost every $x \in X_0$ on $\{f \neq 0\}$, $y \mapsto K_1(x, y) K_2(y, z)$
     lies in $L^1(X_1, \mu_1)$, so the **composite kernel**
     $K_{12}(x, z) := \int_{X_1} K_1(x, y)\,K_2(y, z)\,d\mu_1(y)$ is well-defined $\mu_0$-a.e. on
     $\{f \neq 0\}$ and $x \mapsto K_{12}(x, z) f(x)$ lies in $L^1(X_0, \mu_0)$ with
     $\int_{X_0} \lvert K_{12}(x, z) f(x) \rvert\,d\mu_0(x) \le I(z) < \infty$;*
   - *(b)* *for $\mu_1$-almost every $y \in X_1$ on $\{K_2(\cdot, z) \neq 0\}$, $(T_{K_1} f)(y) = \int_{X_0} K_1(x, y) f(x)\,d\mu_0(x)$
     converges absolutely, $y \mapsto K_2(y, z) (T_{K_1} f)(y)$ lies in $L^1(X_1, \mu_1)$, and the
     **exact kernel-composition identity** holds:*
     $$\bigl(T_{K_2}(T_{K_1} f)\bigr)(z)
     = \int_{X_1} K_2(y, z) \Biggl(\int_{X_0} K_1(x, y)\,f(x)\,d\mu_0(x)\Biggr) d\mu_1(y)
     = \int_{X_0} K_{12}(x, z)\,f(x)\,d\mu_0(x) = (T_{K_{12}} f)(z).$$
2. *($L^1$-global $m$-step chain and seesaw / adjoint identity)* *Suppose $f : X_0 \to \mathbb C$ and
   $h : X_m \to \mathbb C$ are measurable and satisfy the **$m$-fold joint Tonelli bound***
   $$\mathcal I_m(f, h) := \int_{X_0} \cdots \int_{X_m} \lvert f(x_0) \rvert
   \Biggl(\prod_{j = 1}^{m} \lvert K_j(x_{j-1}, x_j) \rvert\Biggr) \lvert h(x_m) \rvert\,d\mu_m(x_m)\cdots d\mu_0(x_0) < \infty.$$
   *Define inductively $K^{[1]} := K_1$ and $K^{[j+1]}(x_0, x_{j+1}) := \int_{X_j} K^{[j]}(x_0, x_j) K_{j+1}(x_j, x_{j+1})\,d\mu_j(x_j)$
   (where absolutely convergent, $0$ otherwise). Then the $m$-step iterated transform
   $f_m := (T_{K_m} \circ \dots \circ T_{K_1})(f)$ coincides $\mu_m$-a.e. on $\{h \neq 0\}$ with
   $T_{K^{[m]}} f$, and satisfies the **seesaw adjoint identity***
   $$\bigl\langle (T_{K_m} \circ \dots \circ T_{K_1})(f),\,h \bigr\rangle_{L^2(X_m, \mu_m)}
   = \int_{X_0 \times X_m} K^{[m]}(x_0, x_m)\,f(x_0)\,\overline{h(x_m)}\,d(\mu_0 \otimes \mu_m)
   = \bigl\langle f,\,(T_{K_1}^\ast \circ \dots \circ T_{K_m}^\ast)(h) \bigr\rangle_{L^2(X_0, \mu_0)}.$$
3. *(Verification on unitary theta chains: compact definite case and rapid-decay cuspidal case)*
   - *(Definite chain)* *If $[U(X_0)], \dots, [U(X_m)]$ are quotients of totally definite unitary
     groups over $E/F$, each $[U(X_j)]$ is compact with finite Haar measure $\mu_j([U(X_j)]) < \infty$,
     and for Schwartz test functions $\Phi_j$ the theta kernels $K_j(x_{j-1}, x_j) = \theta_{\Phi_j}(x_{j-1}, x_j)$
     are continuous (`src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/ThetaKernelFundamentalProperties.lean:14` `[Lean, read]`), hence bounded:
     $\sup_{[U(X_{j-1})]\times[U(X_j)]} \lvert \theta_{\Phi_j} \rvert = M_j < \infty$. Thus for every
     $f \in L^1([U(X_0)])$ and $h \in L^1([U(X_m)])$,
     $\mathcal I_m(f, h) \le \lVert f \rVert_{L^1} \lVert h \rVert_{L^1} \bigl(\prod_{j=1}^m M_j\bigr)\bigl(\prod_{j=1}^{m-1} \mu_j([U(X_j)])\bigr) < \infty$
     holds unconditionally!*
   - *(Non-compact moderate-growth $\times$ rapid-decay step, `src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LiftConvContGrowth.lean:22–76` `[Lean, read]`)*
     *On a general adelic unitary quotient $\mathcal F_T \subset U(T)(\mathbb A_F)$ of finite Haar
     volume $\mu_T(\mathcal F_T) < \infty$, if a kernel $\theta_\Phi(g, h)$ is continuous and satisfies
     uniform moderate growth $\lvert \theta_\Phi(g, h) \rvert \le C\,\mathrm{ht}_S(g)^A\,\mathrm{ht}_T(h)^A$
     and $G : U(T)(\mathbb A_F) \to \mathbb C$ is left-$U(T)(F)$-invariant, continuous, and of rapid
     decay ($\forall N,\ \exists B_N,\ \lvert G(h) \rvert\,\mathrm{qht}_T(h)^N \le B_N$), then for
     every $g$, $\lvert \theta_\Phi(g, h) G(h) \rvert \le C \cdot 2^A B_A\,\mathrm{ht}_S(g)^A$
     uniformly in $h \in \mathcal F_T$, so $h \mapsto \theta_\Phi(g, h) G(h)$ is integrable on
     $(\mathcal F_T, \mu_T)$, and $g \mapsto \int_{\mathcal F_T} \theta_\Phi(g, h) G(h)\,d\mu_T(h)$
     is continuous and of moderate growth $\le C \cdot 2^A B_A \mu_T(\mathcal F_T)\,\mathrm{ht}_S(g)^A$!*

*Proof.*
(1) Fix $z \in X_2$. Because $K_1, K_2(\cdot, z), f$ are measurable and $(X_0, \mu_0), (X_1, \mu_1)$
are sigma-finite, the function $F_z(x, y) := K_1(x, y) K_2(y, z) f(x)$ is $(\mathcal M_{X_0} \otimes \mathcal M_{X_1})$-measurable,
and **Tonelli's theorem** on the nonnegative measurable function $\lvert F_z \rvert : X_0 \times X_1 \to [0, \infty]$ gives
$$\iint_{X_0 \times X_1} \lvert F_z(x, y) \rvert\,d(\mu_0 \otimes \mu_1)
= \int_{X_1} \Biggl(\int_{X_0} \lvert F_z(x, y) \rvert\,d\mu_0(x)\Biggr) d\mu_1(y) = I(z) < \infty,$$
and simultaneously
$$\int_{X_0} \Biggl(\int_{X_1} \lvert K_1(x, y) K_2(y, z) \rvert\,d\mu_1(y)\Biggr) \lvert f(x) \rvert\,d\mu_0(x) = I(z) < \infty.$$
Therefore $F_z \in L^1(X_0 \times X_1, \mu_0 \otimes \mu_1)$! For every $x \in X_0$ with $f(x) \neq 0$
where the inner $y$-integral is finite (a full-measure subset of $\{f \neq 0\}$ since its integral
against $\lvert f(x) \rvert > 0$ is $I(z) < \infty$), $y \mapsto K_1(x, y) K_2(y, z)$ belongs to
$L^1(X_1, \mu_1)$, $\lvert K_{12}(x, z) f(x) \rvert \le \bigl(\int_{X_1} \lvert K_1(x,y) K_2(y,z) \rvert\,d\mu_1(y)\bigr)\lvert f(x) \rvert$
belongs to $L^1(X_0, \mu_0)$ with $L^1$-norm $\le I(z)$ (proving (a)), and **Fubini's theorem** on
$F_z \in L^1(\mu_0 \otimes \mu_1)$ equates the two iterated integrals:
$$\int_{X_1} K_2(y, z) \Biggl(\int_{X_0} K_1(x, y) f(x)\,d\mu_0(x)\Biggr) d\mu_1(y)
= \int_{X_0} \Biggl(\int_{X_1} K_1(x, y) K_2(y, z)\,d\mu_1(y)\Biggr) f(x)\,d\mu_0(x)
= \int_{X_0} K_{12}(x, z) f(x)\,d\mu_0(x),$$
proving (b)!

(2) By sigma-finiteness of $(X_0, \mu_0), \dots, (X_m, \mu_m)$, the $(m+1)$-fold product measure
$\mu_0 \otimes \dots \otimes \mu_m$ is associative and sigma-finite, and Tonelli's theorem implies that
$$\Phi(x_0, \dots, x_m) := f(x_0)\Biggl(\prod_{j=1}^m K_j(x_{j-1}, x_j)\Biggr)\overline{h(x_m)} \in L^1(X_0 \times \dots \times X_m, \mu_0 \otimes \dots \otimes \mu_m)$$
with $L^1$-norm $\mathcal I_m(f, h) < \infty$. Applying Fubini's theorem inductively $m - 1$ times —
integrating first in $x_0, x_1, \dots, x_{m-1}$ in that order gives $\int_{X_m} f_m(x_m)\overline{h(x_m)}\,d\mu_m$;
integrating first over the internal variables $(x_1, \dots, x_{m-1})$ produces $K^{[m]}(x_0, x_m)$;
and integrating in reverse order $x_m, x_{m-1}, \dots, x_1$ produces $\overline{(T_{K_1}^\ast \circ \dots \circ T_{K_m}^\ast)(h)(x_0)}$
since $\int_{X_j} K_j(x_{j-1}, x_j)\overline{g_j(x_j)}\,d\mu_j = \overline{\int_{X_j} \overline{K_j(x_{j-1}, x_j)} g_j(x_j)\,d\mu_j} = \overline{(T_{K_j}^\ast g_j)(x_{j-1})}$!
Equating all three Fubini slicings proves (2).

(3) The compact definite case is immediate because continuous functions on compact Hausdorff spaces
$[U(X_{j-1})] \times [U(X_j)]$ are bounded and measurable (`BorelSpace`, `SecondCountableTopology`).
For the non-compact rapid-decay claim, follow `lift_conv_cont_growth` (`src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LiftConvContGrowth.lean:39–59`
[Lean, read]): because $\theta_\Phi(g, \gamma h) = \theta_\Phi(g, h)$ for all $\gamma \in U(T)(F)$
(`hleft`), for every $h \in U(T)(\mathbb A_F)$ we may pick $\gamma \in U(T)(F)$ with
$\mathrm{ht}_T(\gamma h) \le 2\,\mathrm{qht}_T(h)$ (by definition of the infimum quotient height
`qht`, `src/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/WeilTensorModels.lean:59`, `norm_le_quotHeight_pow` at `src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LiftConvContGrowth.lean:40`), obtaining
$$\lvert \theta_\Phi(g, h) \rvert = \lvert \theta_\Phi(g, \gamma h) \rvert
\le C\,\mathrm{ht}_S(g)^A\,(2\,\mathrm{qht}_T(h))^A = C \cdot 2^A\,\mathrm{ht}_S(g)^A\,\mathrm{qht}_T(h)^A.$$
Multiplying by $\lvert G(h) \rvert$ and applying rapid decay $\mathrm{qht}_T(h)^A \lvert G(h) \rvert \le B_A$
cancels $\mathrm{qht}_T(h)^A$ completely, giving the **uniform $h$-independent envelope**
$\lvert \theta_\Phi(g, h) G(h) \rvert \le C \cdot 2^A B_A\,\mathrm{ht}_S(g)^A$ (`hbd`, `:39–48`)!
Because $\mu_T(\mathcal F_T) < \infty$ (`vol_ne_top`, `:29`), the constant function $C \cdot 2^A B_A\,\mathrm{ht}_S(g)^A$
is integrable on $(\mathcal F_T, \mu_T)$, giving both $L^1(\mathcal F_T, \mu_T)$-integrability (`hint`, `:36`),
continuity in $g$ by Lebesgue's dominated convergence theorem (`continuousAt_of_dominated`, `:56`),
and the moderate-growth bound $C \cdot 2^A B_A \mu_T(\mathcal F_T)\,\mathrm{ht}_S(g)^A$ (`:75`). $\square$

*(Remark on the 4-factor Fubini step in `src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableThetaKernelProduct.lean:131–198`: when the archive
unfolds a pair of theta kernels along a Witt/Jacobi block decomposition $n = \operatorname{rank} W + t$
using upper-triangular unipotent matrices `bl hn 1 y 0 1` of determinant $1$, `lintegral_bl` (`:52–68`
[Lean, read]) proves unimodular Haar invariance `addEquivAddHaarChar φ = 1` from $\det = 1$, and
`integrable_core` (`:131–199` [Lean, read]) applies the four-factor Tonelli identity `Fub4` (`:192`)
to bound $\int_y \int_h \int_U \int_k F(k, h, U, y)$ by the factored product
$(\int_h \lVert N(\mathrm{ww}\,x_0\,h) \rVert_e\,dI.m) \cdot (\int_y \lVert \eta(y) \rVert_e\,d\mu) < \infty$!)*

### 7.4.3 Spectral parameter transfer and inductive inner-product preservation along an $m$-step chain

[§7.4.3.24](#74324-jacquets-lemma-and-admissibility-at-congruence-level) uses congruence subgroups to lift fixed Jacquet classes and prove admissibility. [§7.4.3.25](#74325-from-restricted-pivot-elimination-to-iwahori-factorization) gives the scalar elimination supplying the two factorizations.

How does the archive ensure that after $m \approx \sqrt{x}$ theta lifts
$$U(X_0) \longrightarrow U(X_1) \longrightarrow \dots \longrightarrow U(X_m),$$
neither the archimedean Harish-Chandra discrete-series parameters nor the unramified Satake / Hecke
parameters collide or collapse to zero? We read four files in `DecoratedLatticeProofs/` and
`ThirdPlaceSeries/` (`R3` / `[Lean, read]`) that prove this transfer cleanly:

**Proposition 7.3 (Non-interlacing Harish-Chandra schedule, local Hecke transfer, and $m$-step chain induction).**
*Fix `D : D7` with chain length $m = D.R.m$ and rank step $t = D.R.t$* [Lean, read]:

1. *(Verified non-interlacing archimedean schedule: `HCIn.hc`, `src/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EvenCeil.lean:109–161`)* *Given
   `I : HCIn` satisfying `I.OK R` (`1 ≤ Del`, `t + 3 ≤ 2 * hh`, `(k - 2) * (4 * Del) ≤ U1`, `Uk ≤ -1`,
   `-B ≤ Uk`, `:100`), the rational sequences
   $u_i = u_{\mathbb Z}(i) + \frac{1}{2}$ ($0 \le i < k$), $v_i = (k - 2 - i)(4\,\mathrm{Del})$
   ($0 \le i < k - 1$), $b_j = B + 2 j\,\mathrm{hh}$, and $e_j = B + 2 j\,\mathrm{hh} + \mathrm{hh}$
   ($0 \le j < m$) strictly interlace on the base ($v_i < u_i$ and $u_{i+1} < v_i$) while maintaining
   a **strict gap $\ge (t + 3)/2$** along all $m$ lift steps:*
   $$e_j - b_j = \mathrm{hh} \ge \frac{t + 3}{2}, \qquad b_{j+1} - e_j = \mathrm{hh} \ge \frac{t + 3}{2},
   \qquad -b_0 < u_{k-1}.$$
   *Consequently, at every step $0 \le j < m$, the base parameters lie strictly "far from" the
   archimedean Rallis singular locus $(t + 1)/2$ (`FarFrom`, proved in `rulePar_of_pairPar` and
   `rulePar_step`, `src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FirstOccurrenceRuleThetaChainStepBothDirections.lean:21,58`)!*
2. *(Local Satake / Weil–Deligne parameter splicing: `pairLift_of_howeDuality_bernstein_alt` and
   `upPar_of_transfer`)* *At every finite place $w \notin S$ split in $E/F$ (where $U(r_j)(F_w) \cong \mathrm{GL}_{r_j}(E_w)$
   with $r_0 = r < t$, `:25`), local theta lifting from $\mathrm{GL}_{r_j}$ to $\mathrm{GL}_{r_j + t}$
   coupled with `RecLawsH` sends the Weil–Deligne parameter of a row representation $\sigma$ to the
   direct sum with the $t$-dimensional twisted Speh / determinant parameter $\mu_i[t]$
   (`src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/PairLiftOfHoweDualityBernstein.lean:17–58`), and globally transfers Hecke eigenvalues across
   $r_{k+1} = r_k + t$ whenever the upward theta integral `Step.up` is nonzero (`upPar_of_transfer`,
   `src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaChainUpwardLiftHeckeParamTransferred.lean:42,46–67`).*
3. *($m$-step inductive adjointness and parameter propagation: `thetaChain_upward_induction_fixed_metric`,
   `src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaChainUpwardInductionFixedMetric.lean:41–77`)* *Assume stage metric existence `hMet : MetEx D`
   and node gap `hgap : NodeGap D` (`src/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ParBoundW.lean:24`). Suppose $s_0$ is a stage-$0$ localization with
   Hermitian metric `(ipD₀, ip₀)`, $u \in s_0.\mathrm{CC}(c)$ is nonzero with initial spectral parameter
   `IsPar u B`, every step $0 \le k < m$ has non-vanishing $L$-value `LNe c (c.chT (k + 1)) (chainPar c B k)`
   (ensuring non-vanishing of the single-step lift `StepUp D`), and `Reach c s₀ k s Θ` ($k \le m$)
   records a $k$-step downward chain operator $\Theta : s.\mathrm{CC}(c) \to s_0.\mathrm{CC}(c)$. Then
   for any admissible metric `(ipD, ip)` on $s$, there exists $x_k \in s.\mathrm{CC}(c)$ such that:*
   $$\forall y \in s.\mathrm{CC}(c),\quad \mathrm{ip}(y, x_k) = \mathrm{ip}_0(\Theta y, u)
   \qquad\text{and}\qquad \mathrm{IsPar}\,x_k\,(\mathrm{chainPar}\,c\,B\,k).$$

*Proof.*
(1) Every inequality in `HCIn.hc` (`src/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EvenCeil.lean:114–161`) is immediate integer arithmetic: since
$\mathrm{Del} \ge 1$, for $i = 0$ we have $v_{\mathbb Z}(0) = (k - 2)(4\,\mathrm{Del}) \le U_1 = u_{\mathbb Z}(0)$,
for $i = k - 1$ there is no $v_{k-1}$, and for $0 < i < k - 1$ we have
$u_{\mathbb Z}(i) = (k - 1 - i)(4\,\mathrm{Del}) - 1 - \delta_{i-1}\mathrm{Del} \ge (k - 2 - i)(4\,\mathrm{Del}) + 3\,\mathrm{Del} - 1 \ge v_{\mathbb Z}(i)$,
so $v_i < u_{\mathbb Z}(i) + \frac{1}{2} = u_i$. Similarly $u_{\mathbb Z}(i+1) + 1 \le (k - 2 - i)(4\,\mathrm{Del}) = v_{\mathbb Z}(i)$
gives $u_{i+1} < v_i$, and $2\,\mathrm{hh} \ge t + 3$ gives $e_j - b_j = \mathrm{hh} \ge \frac{t+3}{2}$
and $b_{j+1} - e_j = \mathrm{hh} \ge \frac{t+3}{2}$. In `src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FirstOccurrenceRuleThetaChainStepBothDirections.lean:23–35`,
if any entry $y$ of the base parameter satisfied $y = \frac{t+1}{2}$, then $y + a_T$ would violate
`FarFrom aT ((t+3)/2)` ($\lvert (y + a_T) - a_T \rvert \ge \frac{t+3}{2} > \frac{t+1}{2}$), a contradiction
by `linarith`!

(2) In `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/PairLiftOfHoweDualityBernstein.lean:19–58`, non-orthogonality `hpair` implies the $\sigma$-isotypic
space is nonzero (`hne`), `R.rank_add_five_le` gives $r < t$ (`hrt`), `theta_lift_general_linear`
identifies the untwisted $\mathrm{GL}_{r + t}$ theta lift $\pi'$ with the parabolic induction
$\mathrm{prod}_2(\sigma, \det_{\mu, t})$, and injectivity of `(T.e w)` equates the Weil–Deligne
parameters `liftPar = (X.rc ...).lpSum (speh ... R.t)`. In `src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaChainUpwardLiftHeckeParamTransferred.lean:46–67`,
taking complex conjugates under the integral sign (`← integral_conj`, `:56`) expresses
$\overline{(p.\mathrm{up}\,\varphi\,y)(x)} = \int_{s.\mathrm{fd}} \theta_{p.\omega}(g, x, p.\mathrm{pt}\,\varphi)\,\overline{y(g)}\,ds.\nu$,
and for every finite place $w_0 \notin c.S$ where the Fock lattice vector is the unramified vacuum
(`fock_vectors_lattice_vacua_off_finite_set`, `:67`), `thetaIntegral_conjCuspForm_parameterTransfer`
transfers the spherical Hecke parameter!

(3) Follow the induction in `src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaChainUpwardInductionFixedMetric.lean:46–63`!
- **Base case $k = 0$ (`Reach.zero`, $\Theta = \mathrm{id}$, $s = s_0$):** First prove metric
  uniqueness `ip_unique` (`:25–39`): because pure tensors span $s.\mathrm{M}$ (`PiTensorProduct.span_tprod_eq_top`),
  any nonzero $z \in s.\mathrm{CC}(c)$ evaluates non-trivially on some pure tensor $v_\otimes = \bigotimes_\tau v_\tau \neq 0$
  (`exists_tprod_ne_zero_of_cc`, `:14`). Both admissible metrics `(ipD, ip)` and `(ipD₀, ip₀)` agree
  on pure tensors (`ipD v_⊗ v_⊗ = ipD₀ v_⊗ v_⊗ ≠ 0` by positivity `posD`) and satisfy Schur
  proportionality `ip x y * ipD v_⊗ v_⊗ = ...`, so cancelling `ipD v_⊗ v_⊗ ≠ 0` gives
  `ip y u = ip₀ y u` for every $y$! Taking $x_0 := u$ satisfies `ip y x₀ = ip₀ (id y) u` and `IsPar u B`.
- **Inductive step $k \to k + 1$ (`Reach.step`, $\Theta_{k+1} = \Theta_k \circ p.\mathrm{dn}$):**
  Pick a stage-$k$ metric `(ipD, ip)` via `hMet`. By the induction hypothesis at step $k$, there
  exists $x_k \in s.\mathrm{CC}(c)$ with `ip z x_k = ip₀ (Θ_k z) u` for all $z$ and
  `IsPar x_k (chainPar c B k)`. Because $k < m$, hypothesis `hL k` supplies the non-vanishing
  $L$-factor `LNe c (c.chT (k + 1)) (chainPar c B k)`. Feeding `x_k` and `hL k` into the single-step
  upward theorem `hSU` (`StepUp D`, `:57`) produces $x_{k+1} \in s'.\mathrm{CC}(c)$ satisfying both
  $$\mathrm{ip}'(y, x_{k+1}) = \mathrm{ip}(p.\mathrm{dn}\,y, x_k) = \mathrm{ip}_0\bigl(\Theta_k(p.\mathrm{dn}\,y), u\bigr) = \mathrm{ip}_0(\Theta_{k+1} y, u)$$
  for all $y \in s'.\mathrm{CC}(c)$ and `IsPar x_{k+1} (chainPar c B (k + 1))` (`chainPar_succ`, `:62`)! $\square$

#### 7.4.3.1 Spherical transfer at a split place

A full-rank rectangular matrix records an $r$-plane inside a space of dimension $r+t$. The stabilizer of that plane acts on a quotient of dimension $t$. Extracting a coefficient of the Schwartz pairing at this matrix reveals the quotient's determinant character. The spherical Hecke algebra then measures that character as a string of $t$ entries.

For orientation, in the smallest positive-rank case $r=1$, $t=2$, the added determinant character has a one-dimensional representation space. Its first Hecke eigenvalue comes from $q+1$ lattice neighbors. After normalization, the eigenvalue encodes two Satake entries.

**Conventions.** Let $k$ be the nonarchimedean field at a split place, with integers $\mathcal O$, uniformizer $\varpi$, and residue cardinality $q$. Set $|\varpi|=q^{-1}$, $G_m=\mathrm{GL}_m(k)$, $K_m=\mathrm{GL}_m(\mathcal O)$, and $n=r+t$. Let $P$ be the upper block parabolic of type $(r,t)$, with diagonal blocks $a,d$. Its modulus is $\delta_P(p)=|\det a|^t|\det d|^{-r}$. The normalized induction $I=\operatorname{Ind}_P^{G_n}(\sigma\boxtimes(\mu\circ\det))$ consists of right-smooth functions with
$$
f(ph)=\delta_P(p)^{1/2}\mu(\det d)\sigma(a)f(h),
$$
with right translation by $G_n$. The Schwartz space consists of locally constant compactly supported functions on $M_{n,r}(k)$. Its split oscillator action is
$$
(\omega_\mu(g,h)\Phi)(x)=\mu(\det g)\mu(\det h)^{-1}|\det g|^{n/2}|\det h|^{-r/2}\Phi(h^{-1}xg).
$$
A theta pairing is a nonzero linear $B$ from this space to $\operatorname{Hom}_{\mathbb C}(V_\pi,V_\sigma)$ with
$$
B(\omega_\mu(g,h)\Phi)(\pi(h)w)=\sigma(g) B(\Phi)(w).
$$
The large-group action is on the argument of $B(\Phi)$. In the tensor convention this gives the smooth contragredient on the large side.

Our normalized Satake multiset consists of $\chi_j(\varpi)$ for the spherical constituent of normalized upper Borel induction of the unramified characters $\chi_j$. On this side $\mu[t]$ denotes the values at $\varpi$ of $\mu |\cdot|^{(t-1)/2-j}$ for $0\le j<t$, and $\boxplus$ is multiset union. The archive's rank-one Speh parameter is the direct sum of these twists of the rank-one parameter. In the unramified case its monodromy is zero. The archive's reciprocity interface takes inverses of its Satake coordinates when reading Frobenius eigenvalues. With its product and determinant laws the induced representation therefore gives the corresponding direct sum on the Weil–Deligne side, and its twist law applies the inverse character to the entire sum.

**Proposition 7.3f (Conditional spherical split-place transfer).** Suppose $1\le r<t$, $\sigma$ is smooth, irreducible, spherical and unitarisable, and $\mu$ is unitary and unramified. Assume $I$ is irreducible. If a smooth irreducible $\pi$ admits a theta pairing as above, then $\pi\simeq I$ and
$$
\operatorname{Sat}(\pi)=\operatorname{Sat}(\sigma)\boxplus\mu[t].
$$
In particular $\pi$ is spherical. Twisting it by $\eta^{-1}\circ\det$ for an unramified $\eta$ multiplies all entries by $\eta(\varpi)^{-1}$.

**Lemma (Rank descent).** Suppose $B$ kills every test vanishing at ranks at most $j$, for $0\le j<r$. Then it kills every test vanishing at ranks less than $j$.

*Proof.* Let $e_j$ be the matrix with an identity in its upper left $j$ by $j$ block and zeros elsewhere. Put $c=\varpi^s$ with $s\ge1$ and $U=e_j+cM_{n,r}(\mathcal O)$. For each $j$ by $r-j$ residue matrix $L$, choose an integral lift and put
$$
g_L=\begin{pmatrix}1_j&c L/\varpi\\0&1_{r-j}/\varpi\end{pmatrix}.
$$
On ranks at most $j$, $1_U(x)=\sum_L1_U(xg_L)$. In block coordinates $A,B_0,C,D$ for $x$, both sides require $A\equiv 1_j$ and $C\equiv0$ modulo $c$. Here $A$ is invertible and the rank condition forces $D=CA^{-1}B_0$. The condition that $B_0+cAL$ lie in $c\varpi M_{j,r-j}(\mathcal O)$ implies $B_0$ is divisible by $c$, and then $D$ is divisible by $c$. Conversely if $x\in U$, the class of $L$ is uniquely determined by $-A^{-1}B_0/c$ modulo $\varpi$. The bottom-right congruence follows from $D+cCL=CA^{-1}(B_0+cAL)$. For $j=0$ the identity is tested on the zero matrix and the sum has one term.

The oscillator scalar for $(g_L,1)$ has modulus $q^{n(r-j)/2}$ and is independent of $L$. Thus equivariance gives $B(1_U)w=s_j^{-1}\sum_L\sigma(g_L)B(1_U)w$ with $|s_j|=q^{n(r-j)/2}$. The invariant norm bounds the right side by $q^{(j-n/2)(r-j)}\|B(1_U)w\|$. This factor is below one since $2j<n$, so $B(1_U)=0$.

For localization, every rank-$j$ matrix in $e_j+\varpi M_{n,r}(\mathcal O)$ is carried from $e_j$ by integral invertible row and column operations, by the invertible block $A$ and the formula for $D$. These operations preserve all the standard ball lattices. A test supported in this neighborhood can be partitioned into finitely many sufficiently small standard cosets on which it is constant. For a coset meeting rank $j$, take its center at a rank-$j$ point and apply the ball calculation by equivariance. Cosets missing rank $j$ contribute a test vanishing on rank at most $j$ if the original test vanishes below rank $j$. Transport this neighborhood argument by rank normal form to each rank-$j$ point. For a general test vanishing below rank $j$, the intersection of its compact open support with the closed rank-at-most-$j$ locus is compact. Cover it by finitely many transported neighborhoods and refine them into disjoint compact open pieces by successive differences. The remaining test vanishes on rank at most $j$. This proves the lemma.

**Proof of Proposition 7.3f.** At $e=e_r$, take $s$ so large that the principal congruence subgroup of level $s$ in $K_n$ fixes $w$. For any $x\in e+\varpi^s M_{n,r}(\mathcal O)$, append the last $t$ standard columns to $x$ to obtain a matrix in this subgroup taking $e$ to $x$. It preserves the ball lattices and its determinant is a unit. Thus the values of $B(1_U)w$ on equal-radius smaller balls in this neighborhood coincide. Subdividing any test and the whole neighborhood at a common radius gives
$$
B(\Phi)w=\left(\int \Phi(x)\,dx\right)\operatorname{ev}(w)
$$
for tests supported sufficiently near $e$, with additive Haar measure normalized on the integer lattice. Testing on a common smaller ball shows uniqueness and hence linearity of $\operatorname{ev}$. If it were zero, transport by equivariance would give a zero germ at every full-rank point for each $w$. A compact-open partition then kills every test vanishing below full rank. The lemma, descending from $j=r-1$ to zero, would give $B=0$. Hence $\operatorname{ev}\ne0$.

For $p\in P$, $p^{-1}ea=e$. Take a test with nonzero integral and sufficiently small support for the germs of $w$ and $\pi(p)w$. In the integral of $\omega_\mu(a,p)\Phi$, the inverse Jacobian of $x\mapsto p^{-1}xa$ is $|\det p|^r|\det a|^{-n}$. With the oscillator scalar this gives $\mu(\det d)^{-1}\delta_P(p)^{-1/2}$. Equivariance now yields
$$
\operatorname{ev}(\pi(p)w)=\delta_P(p)^{1/2}\mu(\det d)\sigma(a)\operatorname{ev}(w).
$$
The upper unipotent radical acts trivially after applying $\operatorname{ev}$, so the coefficient factors through coinvariants, with the half-modulus removed on the normalized Jacquet module. Explicitly $w\mapsto[h\mapsto\operatorname{ev}(\pi(h)w)]$ takes values in $I$ by the displayed covariance and the open stabilizer of $w$. It intertwines by right translation and is nonzero by evaluation at the identity. Irreducibility gives the isomorphism.

By $G_n=PK_n$, evaluation at $1$ identifies $I^{K_n}$ with $V_\sigma^{K_r}$, since the image of $P\cap K_n$ in the Levi is $K_r\times K_t$. In the Schwartz model the integer-lattice indicator is fixed by $K_r\times K_n$. For every invariant test $B(\Phi)$ factors between the fixed lines by compact averaging. There is a nonzero such test: choose $w\in V_\pi^{K_n}$ with $\operatorname{ev}(w)\ne0$ by the evaluation isomorphism and average a small ball indicator at $e$ over the two compacts. Its value at $w$ is the average of $B(1_U)w$, which is already fixed by $K_r$ and equals $\operatorname{vol}(U)\operatorname{ev}(w)$. For a large-side Hecke operator $T$, integrating the pairing gives
$$
B(\omega_\mu(1,T)\Phi)w=B(\Phi)\pi(T^\vee)w,\qquad T^\vee(h)=T(h^{-1}).
$$
Inversion comes from placing $\pi$ on the argument of $B(\Phi)$.

On $G_t$, $\mu\circ\det$ embeds into normalized Borel induction of $\mu|\cdot|^{-(t+1-2j)/2}$, $1\le j\le t$. The function $h\mapsto\mu(\det h)$ has the required left covariance because the Borel half-modulus cancels the absolute-value twists. By the spherical classification, $\sigma$ is the spherical subquotient of normalized Borel induction for its multiset. Normalized induction in stages and exactness of induction give $I$ as a subquotient of the Borel induction for the concatenated lists. Compact fixed vectors are exact by averaging, so the fixed line has that principal series' Hecke character. This proves the parameter formula. Twisting multiplies every inducing character by $\eta^{-1}$.

**Computing the Hecke character.** Give $K_m$ volume one. For $1\le i\le m$ let $T_i$ be the indicator of $K_m\operatorname{diag}(\varpi 1_i,1_{m-i})K_m$. Its cosets $hK_m$ correspond to lattices between $\varpi\mathcal O^m$ and $\mathcal O^m$ with codimension $i$ modulo $\varpi$. An upper triangular representative has $\varpi$ on the diagonal at positions $J$ of size $i$ and $1$ elsewhere. In the residue subspace choose the echelon basis with last nonzero pivots in the complementary positions. The free entries are in rows $j\in J$ in columns $\ell\notin J$ with $\ell>j$. Lift those basis columns and add $\varpi$ times the remaining standard columns. This gives precisely $q^{\sum_{j\in J}(m-j)-i(i-1)/2}$ representatives for $J$. On each, the normalized Borel fixed vector with value $1$ at the identity takes the value $\prod_{j\in J} q^{-(m+1-2j)/2}z_j$, where $z_j=\chi_j(\varpi)$. Each coset has volume one. Multiplying the powers and summing gives
$$
\lambda(T_i)=q^{i(m-i)/2}e_i(z_1,\ldots,z_m),
$$
where $e_i$ is the elementary symmetric polynomial. The monic polynomial with those elementary symmetric coefficients recovers the multiset.

1. **Rank one and a rank-two block.** For $\sigma=\chi$ on $G_1$, the coset $\varpi K_1$ gives $a=\chi(\varpi)$. Put $b=\mu(\varpi)$. For $\mu\circ\det$ on $G_2$ the $q+1$ lines in the residue plane give $q+1$ cosets for $T_1$, each acting by $b$. The eigenvalues for $T_1,T_2$ are $(q+1)b,b^2$. The roots with sum $(q+1)b/q^{1/2}$ and product $b^2$ are $bq^{-1/2},bq^{1/2}$. With $G_0=\{1\}$, the boundary lift $0\to1$ has Schwartz space $\mathbb C$ with large-side action $\mu^{-1}$. Multiplication gives the pairing with the large partner $\mu$ and the eigenvalue $b$.
2. **Smallest positive ranks, $G_1\to G_3$.** For $T_1$ the three choices of $J$ give $q^2,q,1$ cosets with respective weights $q^{-1}a,bq^{-1/2},q bq^{1/2}$. Their sum is $qa+q^{1/2}(q+1)b$. For $T_2$, the pairs $\{1,2\},\{1,3\},\{2,3\}$ give $q^2,q,1$ cosets with weights $q^{-1}abq^{-1/2},abq^{1/2},qb^2$. The sum is $q^{1/2}(q+1)ab+qb^2$. The central $T_3$ gives $ab^2$. Divide the first two eigenvalues by $q$ to obtain the first two elementary symmetric functions. The polynomial is $(X-a)(X-bq^{-1/2})(X-bq^{1/2})$.

**Scope.** Proposition 7.3f starts with a nonzero local pairing and proves there is a spherical test with nonzero pairing on that pair. Global nonvanishing of an integral, occurrence in a specified automorphic isotypic space, and cuspidality require the global hypotheses of Proposition 7.3. In its archive consumer, PairRead supplies the local pairing, RowUnit supplies unitarisability, and rank_add_five_le supplies $r<t$. The Irr packages give smoothness and irreducibility, and mu_ok gives smoothness and unitarity of $\mu$. The large representation fed to the local theorem already carries the $\eta$ twist. The unramified restriction is used here to compute spherical Hecke eigenvalues.

**Classical comparison.** Mínguez gives the normalization in §1 and the matrix rank filtration in §2. Section 3 computes Jacquet modules of that filtration. Theorem 6.1 and Corollary 6.3 (pp. 733–734) give the Langlands-quotient description, with a contragredient in the tensor convention and the rank-difference string. The proof above follows the archive's split rank descent and full-rank germ. The spherical lattice counts make the parameter calculation explicit. [Mínguez, original article](https://www.numdam.org/item/ASENS_2008_4_41_5_717_0/).

**Verification.** See [Split-place supply for Proposition 7.3f](#split-place-supply-for-proposition-73f).

#### 7.4.3.2 Evaluation on a single Bruhat cell

The split theta argument needs to identify the representation contributed by one Bruhat cell. A section on the cell takes values in the original inducing space. Passing to the target Levi requires two operations: quotient the values by the action of the unipotent stabilizer, then average along the unipotent directions that move the point. The two cells of a principal series show why both operations occur.

**Example 1 (the two cells of $\mathrm{GL}_2$).** Let $B=TU$ be upper triangular, with $u(x)=1+xE_{12}$, and take normalized induction of $\chi_1\otimes\chi_2$. Use left covariance and right translations. Give $\mathcal O_F$ additive volume one. The identity cell is a point in the left quotient by $B$. Its section is determined by $v=f(1)$, and $U$ acts trivially. For $t=\operatorname{diag}(a,b)$, evaluation at $t$ gives $|a/b|^{1/2}\chi_1(a)\chi_2(b)v$. Jacquet normalization cancels $|a/b|^{1/2}$. Covariant extension of $v$ gives the inverse, and evaluation and extension undo each other.

For $s=(12)$ the points are $Bsu(x)$, with $x\in F$. A section is a compactly supported locally constant function $f(x)$. Right $U$ acts by translation. The cell map at $1$ is $I(f)=\int_F f(x)\,dx$ and its inverse sends $v$ to the class of $v1_{\mathcal O_F}$. Integration recovers $v$. For the other composite choose $K=\varpi^{-e}\mathcal O_F$ containing both supports. Averaging $f-I(f)1_{\mathcal O_F}$ over $K$ gives zero on $K$ by translation invariance and zero off $K$ by support. An average represents the same coinvariant class as the starting vector, since it is a finite weighted sum of translates with weights summing to one. Now $su(x)t=(sts^{-1})su(bx/a)$. Left covariance contributes $|b/a|^{1/2}\chi_1(b)\chi_2(a)$, substitution contributes $|a/b|$, and Jacquet normalization contributes $|a/b|^{-1/2}$. The resulting open-cell character is $\chi_1(b)\chi_2(a)$.

**Definitions.** Let $F$ be a nonarchimedean local field, $G=\mathrm{GL}_n(F)$, and $P=MU$, $Q=LN$ standard upper block parabolics. Write $\sigma$ for a smooth complex representation of $M$ on $W$, and set $\tau(p)=\delta_P(p)^{1/2}\sigma(p_M)$, where $\delta_P$ is the absolute determinant of conjugation on $U$. Fix a permutation matrix $w$. Put $H=Q\cap w^{-1}Pw$, $A=N\cap H$ and $D=L\cap H$. The block entry conditions give $H=AD$. The cell is presented as the left quotient of $Q$ by $H$, via $q\mapsto Pwq$. Let $C$ be the smooth functions on $Q$ with covariance $f(hq)=\tau(whw^{-1})f(q)$ and support compact modulo $H$. Let $p_A:W\to E$ be the quotient by the relations $\tau(waw^{-1})v-v$ for $a\in A$. Since $D$ normalizes $A$, it acts on $E$. Write $\lambda(d)$ for the measure multiplier of conjugation by $d$ on the left quotient of $N$ by $A$. Both unipotent groups are unimodular. Write $X$ for the left quotient of $N$ by $A$. Use the right invariant quotient measure on $X$, with the image of a compact open subgroup $K$ having volume $\operatorname{vol}(K)/\operatorname{vol}(A\cap K)$ for fixed compatible Haar normalizations.

**Proposition 7.3g (single-cell isomorphism).** Suppose the cell is presented by $C$. When applying this statement to a relative support quotient, assume that restriction identifies that quotient with $C$. The normalized $N$-coinvariants of $C$ are obtained by taking the normalized row Jacquet module of $\sigma$ for the refinements of the source blocks by target blocks, transporting its Levi action by $w$, and applying normalized column parabolic induction in $L$. This representation depends up to isomorphism on the intersection sizes. In the original cell coordinates the map is
$$
[f]\longmapsto \left(l\longmapsto \delta_Q(l)^{-1/2}
       \int_Xp_A f(nl)\,d\dot n\right).
$$

**Proof.** Write $Q=NL$. Uniqueness of the unipotent and Levi parts gives the fiber homeomorphism used below: locally over the base, the coordinates are $n l$, and two such coordinates over a fixed $l$ differ on the left by $A$. Indeed the decomposition $Q=N L$ is a homeomorphism of spaces, and the quotient map from $Q$ by left $H$-translations is open. Restricting to the inverse image of one base point gives the corresponding quotient topology, since saturation of an open subset of $Q$ commutes with restriction to an $H$-stable subset. First omit the outer half-modulus and call the resulting integral $I(f)$. The quotient on values makes the function independent of the representative of a left $A$-coset. The fiber over $Dl$ in the cell is homeomorphic to $X$. It is closed since the base quotient of $L$ by $D$ is Hausdorff. The support on that fiber is compact because the support in the cell is compact. The unprojected function on $N$ can have entire noncompact $A$-cosets in its support. The integral is a finite sum of values times volumes. For a compact open subgroup $K$ containing the support modulo $A$, it equals the normalized $K$-average of $p_A f(kl)$ times the volume of the image of $K$. It stabilizes under enlargement. Such subgroups exist: conjugate the integral upper unipotent matrices by diagonal powers of $\varpi$ with weights $0,1,2,\ldots$ on successive target blocks. The bounds on upper entries expand, giving increasing compact open subgroups exhausting $N$. Their images exhaust the quotient and are open, so a compact support fits at one level.

Right translation by $n_0$ changes the variable by right multiplication by $ln_0l^{-1}$, preserving the quotient measure. Thus $I$ factors through $C_N$. Right translation by $L$ commutes with the map and gives smooth sections. With $\overline{\tau}$ the induced action on $E$, substitution $n=d n'd^{-1}$ proves
$$
I(f)(dl)=\lambda(d)\overline{\tau}(wdw^{-1}) I(f)(l).
$$

To lift a section $\phi$ of this unnormalized target model, take a compact open right stabilizer $S\subset L$. There are finitely many sets $Dl_i S$, since $D$ is a parabolic in $L$ and this quotient is compact. Lift $\phi(l_i)$ to $v_i\in W$. Take $K_i$ compact open in $N$ small enough that $A\cap K_i$ acts trivially on $v_i$. Its normalizer in $L$ is open, by continuity of conjugation and compactness of $K_i$. Choose an open normal subgroup $S'\subset S$ so small that $L_i=l_iS'l_i^{-1}$ normalizes $K_i$ and $D\cap L_i$ fixes $v_i$ for the inducing action. These conditions are open and there are finitely many of them. Subdivide each $Dl_i S$ into double cosets for $S'$, choosing representatives $l=l_i s$. Normality makes $lS'l^{-1}=L_i$. On $H K_i L_i l$ define a section by covariance and right invariance under $l^{-1}(K_i L_i)l$, assigning the value $v_i/\operatorname{vol}(\operatorname{image}K_i)$ at $l$. The intersection of $H$ with $K_i L_i$ is $(A\cap K_i)(D\cap L_i)$ and fixes this value. Thus the factorization does not affect the section. Its support in this quotient is compact open, so extension by zero gives a smooth section. The projected fiber at $l$ has that constant value on the image of $K_i$ and vanishes elsewhere. The integral gives $\phi(l)$. By covariance and right $S'$-invariance the sum of the bumps gives $\phi$ everywhere.

For injectivity suppose $I(f)=0$. Choose $S\subset L$ compact open fixing $f$ and representatives $l_i$ for the double cosets of $D$ and $S$ in $L$. For each representative take a compact open subgroup $K_i$ containing the support modulo $A$ on its fiber. The $W$-valued $K_i$-average at $l_i$ lies in the kernel of $p_A$, so is a finite sum of relations $\tau(waw^{-1})v-v$. Enlarge $K_i$ to $K$ containing all the $a$ in these relations. Inside $K$ the function on the fiber is supported on $(A\cap K)K_i$. The new average is a scalar multiple of the $A\cap K$-average of the old one. Indeed product probability measure on $(A\cap K)\times K_i$ pushes forward to normalized Haar measure restricted to the product set, by invariance under left $A\cap K$ and right $K_i$. This average kills the relations. The same holds for every larger level. Right averaging the fiber over such a $K$ vanishes at every $n$: for $n\in AK$ use left covariance and Haar invariance in $K$, and for $n\notin AK$ use support.

Choose a common compact open $K_0\subset N$ normalized by $S$ whose conjugates by $l_i$ contain the enlarged levels. Start with one level containing the finitely many conjugated requirements, then generate a group by its $S$-conjugates. Their union is contained in a compact subset, which fits inside a single level of the exhaustion. The generated group is open and hence closed in that compact group. The right $K_0$-average remains right $S$-invariant since $S$ normalizes $K_0$. On the fiber over $Dl_i$ it is the average over $l_i K_0 l_i^{-1}$ in the $N$-coordinate. Hence it vanishes on every fiber over $Dl_iS$, by the fiber calculation, right invariance and left covariance. Thus $[f]=0$. The inverse on classes is the lift by the sum of bumps. Integrating gives the original section. In the other direction, subtract the bump lift of $I(f)$ from $f$. The difference has zero integral and is killed by a common compact average. This proves the second composite and independence from all choices of lifts, representatives and compact subgroups.

For normalization, transport the source partition through $w$ and compare its indices with the target indices on the same coordinates. The image of $A$ under conjugation and projection to $M$ is the row radical. The subgroup $D$ is the column parabolic. Conjugating and projecting to the refined row Levi agrees with projecting to the column Levi and then identifying the intersections by $w$. On that common Levi one has
$$
\delta_Q^{-1/2}\lambda\,(\delta_P^{1/2}\circ\operatorname{Ad}(w))
     =\delta_{\rm col}^{1/2}\delta_{\rm row}^{-1/2}.
$$
Pair the two opposite matrix directions for each pair of refined blocks. When the two indices increase in the same direction, the outer halves cancel and the target upper direction belongs to $A$. When they increase in opposite directions, the outer halves give the inverse of the target upper multiplier, which occurs in $\lambda$. When just the target index increases, its upper direction lies in $A$ and the negative outer half is the negative row half. When just the source index increases, the positive outer half is the column half. Equal indices contribute nothing. For a rectangular block of size $a$ by $b$ the multiplier is $|\det g_a|^b|\det g_b|^{-a}$, which gives the same calculation without any scalar-block assumption. All characters are trivial on the column radical, since its action on the relevant unipotent Lie algebras is unipotent. Multiplication by $\delta_Q(l)^{-1/2}$ implements the normalized action and its reciprocal reverses it.

Choose bases in the intersections, matched by $w$. The transport called `cell_iso` identifies the two relation spaces by the row group identification, hence takes the coefficient class of $v$ to the class of $v$. On sections it is pullback by the column Levi coordinate isomorphism followed by that coefficient map. Covariance follows from the preceding character identity. The inverse pulls back by the inverse group isomorphism and applies the inverse coefficient map. Substitution verifies both composites, and multiplicativity gives right equivariance.

For `cellFunctor_congr`, choose bijections between the refined bases of two placements of equal sizes. The resulting permutations $x\in M$ and $y\in L$ conjugate the respective parabolics and row radicals. The coefficient map is $J_x[v]=[\sigma(x)v]$, with inverse $J_{x^{-1}}$. It respects the row normalization since conjugation preserves determinants and block sizes. The map on sections is $F(l)\mapsto J_xF(y^{-1}l)$. To check covariance, move $d'$ past $y^{-1}$ by writing $y^{-1}d'=(y^{-1}d'y)y^{-1}$ and use the coefficient intertwining and the unchanged column modulus. Its inverse uses $J_{x^{-1}}$ and $yl$. Right translations commute with the change. The permutation representative enters the orbit chart and the matching of intersection bases. Changing the permutation within its double coset allows left and right block permutations, and the size-matrix transport identifies the resulting models. This is an existence statement for isomorphisms with specified choices. $\square$

**Example 2 (the first mixed two-block cell).** Take $P=Q$ of type $(2,1)$ in $\mathrm{GL}_3(F)$, $w=(23)$, and $\sigma=\chi\circ\det\boxtimes\eta$ for smooth characters. The intersection matrix has rows $(1,1)$ and $(1,0)$. Write $n(x,y)=1+xE_{13}+yE_{23}$. Under $w$ the two entries go to $E_{12}$ and $E_{32}$. Thus $A$ is the $x$-axis, the row radical is upper unipotent in the first $\mathrm{GL}_2$, and the fiber coordinate is $y$. The projection on the inducing line is the identity. In the first block of $L$, $E_{12}$ goes to $E_{13}$ and $E_{21}$ to $E_{31}$. Hence $D=B_2\times\mathrm{GL}_1$. For $d=\operatorname{diag}(a,b,c)$ the covariance is
$$
|ab/c^2|^{-1/2}|b/c|\,|ac/b^2|^{1/2}\chi(ac)\eta(b)
       =|c/b|^{1/2}\chi(a)\eta(b)\chi(c).
$$
The measure factor $|b/c|$ is the multiplier of $y$. The upper unipotent of $D$ shears $x$ and fixes $y$. The normalized row character is $|a/c|^{-1/2}\chi(a)\chi(c)$ and the column half-modulus is $|a/b|^{1/2}$. The result is the normalized $\mathrm{GL}_2$ induction of $\chi|\cdot|^{-1/2}$ and $\eta$, tensored with $\chi|\cdot|^{1/2}$ on the last factor.

For a concrete section, choose a deep principal congruence subgroup $S$ in $L$ and a normalized target section on $DS$ with value $v$ at $1$ and zero off $DS$. Lift by the covariant bump on $H n(\mathcal O_F,\mathcal O_F) S$ with value $v$ at $1$. The integral at $1$ is the integral of $v1_{\mathcal O_F}(y)$ and gives $v$. The known covariance gives the section on $DS$. For the reverse calculation, refine $S$ to a common stabilizer of a starting section and its lift. On each of the finitely many base pieces the fiber difference has integral zero. Its average over a ball containing its support in $y$ vanishes everywhere by the calculation of Example 1. The full two-coordinate average also vanishes because the function is constant in $x$. One common compact level after conjugating by the base representatives gives zero in the whole cell, so the original class is recovered. In the identity cell the matrix has rows $(2,0)$ and $(0,1)$, $A=N$ and $D=L$. The fiber is a point, the outer halves cancel and the result is $\sigma$, with inverse covariant extension.

**Unit evaluation in the support argument.** The declaration `Model.evalOne_bijective` concerns the bijection between $G$-maps $\pi\to i_P^G\rho$ and $M$-maps $r_P^G\pi\to\rho$. For the first map $T$, define $\psi([v])=T(v)(1)$. Since $T(\pi(u)v)(1)=T(v)(u)=T(v)(1)$ for $u\in U$, the definition descends. At $m\in M$, the induction half-modulus cancels the Jacquet inverse half-modulus. Conversely set $T_\psi(v)(g)=\psi([\pi(g)v])$. Writing $p=mu$ proves left covariance by the coinvariant relation and the normalized action of $m$. A subgroup fixing $v$ fixes the section on the right, and multiplication in $G$ proves equivariance. Evaluating at $1$ recovers $\psi$; the identity $T(v)(g)=T(\pi(g)v)(1)$ recovers $T$. For a determinant representation the unipotent relations are zero, so injectivity of the coefficient map implies injectivity of the resulting induced-model map. The inverse here uses the group action. The inverse of the fiber integral uses compact bumps and averaging.

**Notes on the proof and its use.** Bernstein and Zelevinsky give the orbit calculation in §§5.15–5.17, with the integral in §5.17 and the assembled filtration in Theorem 5.2. Their proof of the fiber isomorphism uses the regular representation and exactness. The proof above exhibits the inverse on classes using the finite averages and bumps of the archive's approach. [Paper] [Bernstein–Zelevinsky, pp. 460, 465–467](https://www.numdam.org/item/ASENS_1977_4_10_4_441_0/)

The geometric package $h_G$ supplied to the split theta argument has a filtration field and a cell multiplicity field. The graded-quotient assembly composes its support-quotient equivalence with `cell_iso` and `cellFunctor_congr`. `Mix.cellone` uses the filtration sum and extracts an off-diagonal row contribution through the multiplicity field. The same geometry enters the support branch through Mix.front and CuspEmbed.main. In its noncuspidal branch, L_jacq uses unit evaluation to embed the irreducible representation into an induction, and L_tens uses the geometry to identify the Levi factor. A nonzero irreducible Jacquet quotient gives a nonzero induced-model map by evaluation at $1$, and irreducibility of the source makes it injective. The determinant-character calculation is another application of the same evaluation. Filtration assembly and Jacquet exactness are inputs here; the assembly, and the one step of it at which exactness enters, are read in [§7.4.3.4](#7434-from-one-cell-to-the-full-bruhat-filtration). See [§7.4.3.1](#7431-spherical-transfer-at-a-split-place) for spherical Hecke eigenvalues and [Chapter 13](13-greens-theorem-and-the-literature-layer.md) for Green characters. The direct evaluation and transport bodies have the scoped read tags in §7.6.1. The bump and kernel suppliers are read in [§7.4.3.3](#7433-compact-bumps-and-averaged-kernels-on-a-single-cell), the full-block support supplier in [§7.4.3.5](#7435-levels-in-the-unipotent-radical-and-supports-on-a-cell), and the cell semisimplification together with exactness of column induction in [§7.4.3.6](#7436-composition-factors-of-a-cell-module).

#### 7.4.3.3 Compact bumps and averaged kernels on a single cell

Proposition 7.3g described the single-cell map and sketched its inverse with bumps and finite averages. The archive does not package that inverse as one isomorphism. It supplies two separate statements to the graded assembly: a surjectivity supply, `cellJacquetMap_surjective`, and a kernel supply, `exists_sub_mem_ker_of_cellJacquet_eq_zero`. Both are consumed at the same two call sites, one in the unnormalized geometric lemma and one in the normalized Bernstein–Zelevinsky assembly, where they produce the graded pieces of the Jacquet filtration. This subsection reads the two supplies and the four declarations behind them. The finite average used by the kernel is proved in [§7.4.3.28](#74328-why-compact-subgroup-averaging-needs-no-topology-on-the-representation-space). It explains three devices: a covariant bump on a tube $PxK$, an exhaustion of $N$ by compact open subgroups that every integral Levi element normalizes, and a positivity argument showing that a bump has nonzero image without computing any integral.

**Example 3 (what a bump looks like in $\mathrm{GL}_2$).** Keep the notation of Example 1 with $B=TU$, $s=(12)$, and the open cell $BsB$. Fix $J\ge 1$ and let $K_J$ be the principal congruence subgroup of level $J$. For a vector $v$ fixed by $\tau$ on $B\cap K_J$, define $b(g)=\tau(p)v$ when $g=psk$ with $p\in B$ and $k\in K_J$, and $b(g)=0$ otherwise. This is well defined: if $psk=p's k'$ then $p'^{-1}p=s(k'k^{-1})s^{-1}$ lies in $B\cap K_J$ and fixes $v$. Its cell function is $x\mapsto b(su(x))$. Now $su(x)\in BsK_J$ exactly when $u(x)\in \bar BK_J$ with $\bar B=s^{-1}Bs$ lower triangular. Writing $u(x)=\bar b k$ and $\bar b^{-1}=\begin{pmatrix}a&0\\c&d\end{pmatrix}$ gives $k=\begin{pmatrix}a&ax\\c&cx+d\end{pmatrix}$, so $k\in K_J$ forces $a\in 1+\varpi^J\mathcal O$ and $x\in\varpi^J\mathcal O$. Conversely $u(x)\in K_J$ for such $x$. Hence the cell function is $v\,1_{\varpi^J\mathcal O}(x)$, a compactly supported bump of height $v$, and
$$
\int_F b(su(x))\,dx=q^{-J}v .
$$
The level $J$ had to be positive: at level $0$ the tube $BsK_0$ is all of $G$, the bump is the spherical section, and its cell function, equal to $v$ for $|x|\le1$ and to $|x|^{-1}\chi_1^{-1}\chi_2(x)v$ for $|x|>1$, is not compactly supported. Example 5 below shows what goes wrong with the averages in that case.

**Definitions.** Keep the setting of Proposition 7.3g: $G=\mathrm{GL}_n(F)$, standard block parabolics $P=MU$ and $Q=LN$, a permutation matrix $w$, the cell $C_w=PwQ$, and $H=Q\cap w^{-1}Pw=AD$ with $A=N\cap H$ and $D=L\cap H$. A section of the inducing space means $f:G\to W$ with $f(pg)=\tau(p)f(g)$ for $p\in P$ and right invariance under some open subgroup. An open set $Y\subset G$ is a frame for $C_w$ if the closure of $C_w$ meets $Y$ exactly in $C_w$, $PY=Y$ and $YQ=Y$. In the consumer, $Y$ is the union of the first $j+1$ cells in the chosen ordering and $Y$ minus $C_w$ is the union of the first $j$ cells. Write $\mathcal I_Y$ for the sections vanishing off $Y$. Let $K_J\subset G$ be the principal congruence subgroup of level $J$. For $e\ge 0$ let $t_e$ be the diagonal matrix which is the scalar $\varpi^{-er}$ on the target block of rank $r$, where the rank of a target block is the number of coordinates in the target blocks before it (the archive's `blockRank`, `InductionParabolicGroups.lean:210`; for $Q$ of type $(2,1)$ the two ranks are $0$ and $2$, for the Borel subgroup of $\mathrm{GL}_3$ they are $0,1,2$). Put $N_e=N\cap t_e^{-1}\mathrm{GL}_n(\mathcal O)t_e$, so an entry of $N_e$ joining target blocks of ranks $r<r'$ lies in $\varpi^{-e(r'-r)}\mathcal O$. These are compact open subgroups of $N$, increasing in $e$, exhausting $N$, and each is normalized by $L\cap\mathrm{GL}_n(\mathcal O)$, because $t_e$ is central in $L$ and $L\cap \mathrm{GL}_n(\mathcal O)$ normalizes both $N$ and $\mathrm{GL}_n(\mathcal O)$; these properties are Lemma 7.3t of §7.4.3.5. For a section $f$ and $m\in L$ the cell function is $h_{f,m}(y)=f(wym)$ on $N$. It satisfies $h_{f,m}(ay)=\theta(a)h_{f,m}(y)$ for $a\in A$, where $\theta(a)=\tau(waw^{-1})$. Let $p_A:W\to E$ be the quotient by the relations $\theta(a)x-x$. Say $h_{f,m}$ has cell support at level $e$ if it vanishes off $AN_e$. For $f\in\mathcal I_Y$ and $m\in L$ such a level exists; this is the support supply `exists_cellSupp`, proved in [§7.4.3.5](#7435-levels-in-the-unipotent-radical-and-supports-on-a-cell) as Theorem 7.3v. For a compact open $K\subset N$ write $\operatorname{avg}_K\phi(y)$ for the average of $\phi(yk)$ over $k\in K$; for a smooth $\phi$ this is a finite average over cosets of a stabilizer. Write $c_K$ for the volume of the image of $K$ in the quotient of $N$ by $A$, normalized so that $c_{N_0}=1$. The level evaluation is
$$
\operatorname{ev}_K(f,m)=c_K\,p_A\!\left(\operatorname{avg}_K h_{f,m}(1)\right)\in E ,
$$
and $J_wf(m)$ is its common value for all cell-compact $K$ containing a support level. This is the map of Proposition 7.3g with the half-modulus omitted. The target $\mathcal J_w$ consists of the functions $\psi:L\to E$ with $\psi(dm)=\lambda(d)\overline{\theta}(d)\psi(m)$ for $d\in D$ and right invariance under an open subgroup of $L$. Right translation by $L$ commutes with $J_w$.

**Definition (covariant bump).** Let $x\in G$, let $K\subset G$ be a compact open subgroup, and let $v\in W$ be fixed by $\tau(p)$ for all $p\in P\cap xKx^{-1}$. The bump $b_{x,K,v}$ is the function equal to $\tau(p)v$ at $pxk$ and to zero off the tube $PxK$.

**Lemma 7.3h (bumps are sections).** The bump $b_{x,K,v}$ is well defined, left covariant, right $K$-invariant, supported in $PxK$, and takes the value $v$ at $x$.

*Proof.* If $pxk=p'xk'$ then $p'^{-1}p=x(k'k^{-1})x^{-1}\in P\cap xKx^{-1}$, so $\tau(p')v=\tau(p')\tau(p'^{-1}p)v=\tau(p)v$. For $p_0\in P$ the point $p_0pxk$ lies in the tube with value $\tau(p_0)\tau(p)v$, and a point off the tube stays off it under left $P$ and right $K$ translations. Right multiplication by $k'\in K$ sends $pxk$ to $pxkk'$ with the same value. $\square$

**Lemma 7.3i (small neighborhoods in a locally closed cell).** Let $Y$ be a frame for $C_w$. For every $J$ there is $J'\ge J$ such that for all $k\in K_{J'}$ one has $wk\in Y$, and if moreover $wk\in C_w$ then $wk=pwq$ with $p\in P\cap K_J$ and $q\in Q\cap K_J$.

*Proof.* Since the closure of $C_w$ meets the open set $Y$ in $C_w$, the cell is locally closed. The orbit map $(p,q)\mapsto pwq$ from $P\times Q$ onto the locally closed double coset is open onto its image. Hence there is a neighborhood $V$ of $w$ such that every point of $V\cap C_w$ is $pwq$ with $p$ and $q$ in prescribed neighborhoods of the identity, here $K_J$. Intersect $V$ with the open set $Y$, which contains $w$, and pull back along $k\mapsto wk$; the result is a neighborhood of $1$, which contains some $K_{J_1}$. Take $J'=\max(J,J_1)$. $\square$

In Example 3 this lemma is the factorization $k=\begin{pmatrix}1&0\\c/a&1\end{pmatrix}\begin{pmatrix}a&b\\0&d-cb/a\end{pmatrix}$ of a matrix $k\in K_J$ into a lower and an upper triangular factor, both in $K_J$, so $J'=J$ works for $J\ge1$. The same holds for the open cell of Example 2, where a matrix in $K_J$ factors as an element of $w^{-1}Pw$ times an element of $Q$, both in $K_J$, by clearing the entries $(2,1)$ and $(2,3)$ with a lower triangular $2\times2$ block and an upper right column. In general $J'$ can exceed $J$, and the proof above is the only place in the two supplies where local closedness of the cell is used.

**Lemma 7.3j (nonnegative averages do not cancel).** Let $\phi$ be a function on a group with values in $W$, let $K$ be a compact open subgroup over which $\phi$ has a finite average, and let $\pi:W\to E$ be linear. Suppose $\pi(\phi(xk))=r_k c_0$ with real $r_k\ge0$ for all $k\in K$. Then $\pi(\operatorname{avg}_K\phi(x))=rc_0$ with $r\ge0$, and $r>0$ whenever $\pi(\phi(x))=r_1c_0$ with $r_1>0$ and $c_0\ne0$.

*Proof.* The average is a finite sum over coset representatives $k_q$ with equal weights $1/\mathrm{index}$. Then $r$ is the mean of the $r_{k_q}$. If $c_0\ne0$ the coefficient of the representative of the trivial coset is determined and equals $r_1>0$, so the mean is positive. $\square$

**Lemma 7.3k (cell bumps).** Let $Y$ be a frame for $C_w$, let $J\ge0$, and let $v\in W$ be fixed by $\tau$ on $P\cap K_J$. There is $F\in\mathcal I_Y$ with the following three properties. If $J_wF(m)\ne0$ then $m\in D(L\cap K_J)$. For $k\in L\cap K_J$ one has $J_wF(mk)=J_wF(m)$. Finally $J_wF(1)=c\,p_A(v)$ for a nonzero scalar $c$.

*Proof.* Take $J'$ from Lemma 7.3i and let $f'=b_{w,K_{J'},v}$. The hypothesis of Lemma 7.3h holds, since $P\cap wK_{J'}w^{-1}\subset P\cap K_J$ because $w$ is integral and $J'\ge J$. By the first part of Lemma 7.3i the tube $PwK_{J'}$ lies in $Y$, so $f'\in\mathcal I_Y$. We first describe $f'$ on $wQ$. Suppose $y\in Q$ and $f'(wy)\ne0$. Then $wy=pwk$ with $k\in K_{J'}$, so $wk\in C_w$ and the second part of Lemma 7.3i gives $wk=p_1wq_1$ with $p_1\in P\cap K_J$ and $q_1\in Q\cap K_J$. Put $x=yq_1^{-1}$. Then $wxw^{-1}=pp_1\in P$, so $x\in H$, and
$$
f'(wy)=\tau(pp_1)v=\tau(wxw^{-1})v
$$
because $p_1$ fixes $v$. Thus the restriction of $f'$ to $wQ$ is supported on $wH(Q\cap K_J)$ and is given there by the $H$-covariance rule.

Let $F$ be the average of the right translates of $f'$ by $Q\cap K_J$. This is a finite average because $f'$ is right invariant under an open subgroup and $Q\cap K_J$ is compact; each translate is a section vanishing off $Y$, since $YQ=Y$. Thus $F\in\mathcal I_Y$, and $F$ is right invariant under $Q\cap K_J$, which gives the second property.

For the third property, consider any term $f'(wuk)$ with $u\in N$ and $k\in Q\cap K_J$. By the description above it is either zero or $\tau(wxw^{-1})v$ with $x\in H$ and $uk=xq_1$, $q_1\in Q\cap K_J$. Factor $x=ab$ with $b$ the Levi projection of $x$ and $a=xb^{-1}\in A$. Since the Levi projection of $u$ is trivial, $b$ is the product of the Levi projections of $k$ and $q_1^{-1}$, so $b\in D\cap K_J$ and $\tau(wbw^{-1})v=v$. Hence $p_A(\tau(wxw^{-1})v)=p_A(\theta(a)v)=p_A(v)$. Every term therefore projects to $p_A(v)$ or to $0$, that is, to a nonnegative multiple of $p_A(v)$, and the term with $u=1$ and $k=1$ is $v$ itself. Lemma 7.3j applied to the average over $k$ shows that $p_A(\operatorname{avg}_{Q\cap K_J}f'(wu\,\cdot))=r_u\,p_A(v)$ with $r_u\ge0$ and $r_1>0$ if $p_A(v)\ne0$. Applying Lemma 7.3j again to the average over $u\in N_e$ gives $p_A(\operatorname{avg}_{N_e}h_{F,1}(1))=r\,p_A(v)$ with $r>0$ when $p_A(v)\ne0$. Hence $J_wF(1)=c_{N_e}r\,p_A(v)$ with $c=c_{N_e}r\ne0$. If $p_A(v)=0$ any nonzero $c$ serves.

For the first property, suppose $J_wF(m)\ne0$. Then some term $F(wum)$ with $u\in N_e$ is nonzero, so some $f'(wumk)$ with $k\in Q\cap K_J$ is nonzero, and $umk=xq_1$ as above. Projecting to $L$ and using that $u$ projects to $1$ gives $m=b\cdot \mathrm{proj}_L(q_1)\,\mathrm{proj}_L(k)^{-1}$ with $b\in D$ and the second factor in $L\cap K_J$. $\square$

**Translated bumps.** For $s\in L\cap\mathrm{GL}_n(\mathcal O)$, right translation by $s^{-1}$ followed by division by $c$ turns $J_wF$ into an element $\chi_s$ of the image of $J_w$ which vanishes off $Ds(L\cap K_J)$ and equals $p_A(v)$ on $s(L\cap K_J)$. Here one uses that $J_w$ commutes with right translation and that $s$ normalizes $K_J$. Two elements of $\mathcal J_w$ that agree on $s(L\cap K_J)$ agree on $Ds(L\cap K_J)$ by the covariance rule.

**Theorem 7.3l (surjectivity of the cell map).** Let $\sigma$ be smooth and let $Y$ be a frame for $C_w$. Then $J_w:\mathcal I_Y\to\mathcal J_w$ is surjective.

*Proof.* Let $\varphi\in\mathcal J_w$ be right invariant under $L\cap K_{j_0}$. Since $D$ is a parabolic subgroup of $L$, the Iwasawa decomposition gives $L=D\,(L\cap \mathrm{GL}_n(\mathcal O))$, and $L\cap K_{j_0}$ has finite index in the compact group $L\cap\mathrm{GL}_n(\mathcal O)$. Choose a finite set $T\subset L\cap\mathrm{GL}_n(\mathcal O)$ with $L=D\,T\,(L\cap K_{j_0})$. For each $t\in T$ lift $\varphi(t)$ to $v_t\in W$. Smoothness of $\sigma$ gives a level $J\ge j_0$ such that every $v_t$ is fixed by $\sigma$ on $M\cap K_J$; on integral elements of $P$ the half-modulus is $1$ and $\tau$ acts through the Levi projection, so each $v_t$ is fixed by $\tau$ on $P\cap K_J$. Let $R$ be a set of representatives of $(L\cap K_{j_0})/(L\cap K_J)$. For each pair $(t,r)$ apply Lemma 7.3k and the translation by $s=tr$: this gives $\chi_{t,r}$ in the image of $J_w$, vanishing off $Dtr(L\cap K_J)$ and equal to $p_A(v_t)$ on $tr(L\cap K_J)$. Since $r$ and $k\in L\cap K_J$ lie in $L\cap K_{j_0}$, one has $\varphi(trk)=\varphi(t)=p_A(v_t)$, so $\chi_{t,r}$ agrees with $\varphi$ on $tr(L\cap K_J)$, hence on $Dtr(L\cap K_J)$. These finitely many sets cover $L$.

Now subtract bumps one pair at a time. Maintain a function $\psi$ in the span of $\varphi$ and the bumps constructed so far, together with a set of remaining pairs, such that $\psi$ is right invariant under $L\cap K_J$, $\psi$ vanishes off the union of $Dtr(L\cap K_J)$ over remaining pairs, and at each remaining base point $\psi(tr)$ is either $0$ or $\varphi(tr)$. Start with $\psi=\varphi$ and all pairs. Pick a remaining pair. If $\psi(tr)=0$ then $\psi$ vanishes on $Dtr(L\cap K_J)$ by the agreement rule, and the pair can be dropped. Otherwise replace $\psi$ by $\psi-\chi_{t,r}$: on $Dtr(L\cap K_J)$ the difference vanishes, and at another remaining base point $t'r'$ either $\chi_{t,r}$ vanishes and the value is unchanged, or $t'r'\in Dtr(L\cap K_J)$ and the value becomes $0$. In both cases the invariants persist and the pair can be dropped. When no pairs remain, $\psi=0$. Hence $\varphi$ is a finite sum of the $\chi_{t,r}$ and lies in the image. $\square$

The induction is needed because different pairs $(t,r)$ may produce the same set $Dtr(L\cap K_J)$; when the sets are pairwise disjoint, as in Example 4 below, $\varphi$ is simply the sum of the bumps.

**Lemma 7.3m (class-zero averages vanish at a higher level).** Let $\sigma$ be smooth, let $Y$ be a frame, let $f\in\mathcal I_Y$ and $m\in L$. If $J_wf(m)=0$ then there is a level $e$ at which $h_{f,m}$ has cell support and $\operatorname{avg}_{N_e}h_{f,m}(1)=0$ in $W$.

*Proof.* Let $e_0$ be a support level and $v_0=\operatorname{avg}_{N_{e_0}}h_{f,m}(1)$. The hypothesis says $p_A(v_0)=0$, so $v_0$ is a finite sum of relations $\theta(a_i)x_i-x_i$. The group $A$ is a closed subgroup of $N$ exhausted by the compact open subgroups $A\cap N_e$, so there is $e\ge e_0$ with all $a_i\in B:=A\cap N_e$. Because the support of $h_{f,m}$ lies in $AN_{e_0}$, the average over $N_e$ at $1$ is a positive multiple of $u:=\operatorname{avg}_B(\operatorname{avg}_{N_{e_0}}h_{f,m})(1)$: the product of normalized Haar measures on $B\times N_{e_0}$ pushes forward to normalized Haar measure on the set $BN_{e_0}$, which carries the support inside $N_e$, and the multiple is a ratio of indices. The vector $u$ is fixed by $\theta(B)$, since left multiplication by $b\in B$ acts by $\theta(b)$ on the $A$-covariant function and right multiplication by $b$ is absorbed by the average. Moreover $v_0-u$ lies in the span of $\theta(b)x-x$ for $b\in B$, because $\operatorname{avg}_{N_{e_0}}h_{f,m}(b)=\theta(b)v_0$. For a smooth representation of the compact open group $B$ there is exactly one $B$-fixed vector congruent to $v_0$ modulo that span, namely the $B$-average of $v_0$, and it is linear in $v_0$ and kills every $\theta(b)x-x$ with $b\in B$. Since all $a_i\in B$, the vector $v_0$ is itself in the span, so its $B$-average is $0$. Hence $u=0$ and $\operatorname{avg}_{N_e}h_{f,m}(1)=0$. $\square$

The coefficient projection used here is constructed in [§7.4.3.29](#74329-why-fixed-vectors-complement-the-coinvariant-relations). The point of the lemma is the passage from the quotient $E$ back to $W$. A vanishing class only says that $v_0$ is a finite combination of relations; the uniqueness of the fixed projection turns that into the vanishing of an actual average once the level absorbs the finitely many group elements in the relations.

**Theorem 7.3n (kernel of the cell map).** Let $\sigma$ be smooth and let $Y$ be an open set with $YQ=Y$ in which $C_w$ is closed. If $f\in\mathcal I_Y$ and $J_wf(m)=0$ for all $m\in L$, then there is a section $g$ vanishing off $Y\setminus C_w$ such that $f-g$ is a finite linear combination of differences $\pi(n)\varphi-\varphi$ with $n\in N$ and $\varphi$ a section. Conversely every section vanishing off $Y\setminus C_w$ has $J_w$ identically zero.

*Proof.* Let $U$ be an open subgroup fixing $f$ on the right and choose $j$ with $K_j\subset U$. As in Theorem 7.3l choose a finite $T\subset L\cap\mathrm{GL}_n(\mathcal O)$ with $L=D\,T\,(L\cap K_j)$. For each $t\in T$ Lemma 7.3m gives a level $e_t$ with cell support and vanishing average; let $E$ be the largest. Put $g=\operatorname{avg}_{N_E}f$, the average of right translates by $N_E$. It is a finite average, each translate is a section vanishing off $Y$ because $YQ=Y$, so $g$ is a section vanishing off $Y$.

First, $g$ vanishes on $wNt$ for $t\in T$. Since $t\in L\cap\mathrm{GL}_n(\mathcal O)$ normalizes $N_E$, the substitution $k\mapsto t^{-1}kt$ gives $g(wut)=\operatorname{avg}_{N_E}h_{f,t}(u)$ for $u\in N$. If $u=ak$ with $a\in A$ and $k\in N_E$, then by left covariance and right invariance this equals $\theta(a)\operatorname{avg}_{N_E}h_{f,t}(1)$, which vanishes: the average at level $e_t$ vanishes by Lemma 7.3m, and passing to the larger level $E$ multiplies a $B$-average of it by a positive constant as in the proof of that lemma. If $u\notin AN_E$ then every term $h_{f,t}(uk)$ vanishes by cell support at level $e_t\le E$.

Second, $g$ vanishes on $C_w$. Write a point as $pwq$ and $q=n_0m_0$ with $n_0\in N$, $m_0\in L$, then $m_0=btk$ with $b\in D$, $t\in T$ and $k\in L\cap K_j$. Then
$$
pwq=\bigl(p\,wbw^{-1}\bigr)\,\bigl(w\,n_1\,t\bigr)\,k,\qquad n_1=b^{-1}n_0b\in N .
$$
The element $k$ fixes $f$ on the right and normalizes $N_E$, so it fixes $g$ on the right. The first factor lies in $P$ and acts through $\tau$. Hence $g(pwq)=\tau(p\,wbw^{-1})g(wn_1t)=0$ by the first step. Therefore $g$ vanishes off $Y\setminus C_w$.

Third, writing the average as a sum over representatives $n_q$ of the cosets of the right stabilizer of $f$ in $N_E$,
$$
f-g=\frac{1}{[N_E:N_E\cap\mathrm{Stab}(f)]}\sum_q\bigl(f-\pi(n_q)f\bigr),
$$
which is the required combination. For the converse, if $f$ vanishes on $C_w$ then every cell function $h_{f,m}$ vanishes identically and so does every level evaluation. $\square$

Together with Theorem 7.3l this gives the consumer what it needs: the cell map on $\mathcal I_Y$ induces, modulo $N$-coinvariants, a surjection onto $\mathcal J_w$ whose kernel is the image of $\mathcal I_{Y\setminus C_w}$. The passage from this statement to the graded pieces of the filtration is read in [§7.4.3.4](#7434-from-one-cell-to-the-full-bruhat-filtration); the normalization by the half-modulus and the identification of $\mathcal J_w$ with the induced row Jacquet module are the transports of Proposition 7.3g.

**Example 4 (the open $(2,1)$ cell of $\mathrm{GL}_3$).** Keep the setting of Example 2, with $P=Q$ of type $(2,1)$, $w=(23)$, $\sigma=\chi\circ\det\boxtimes\eta$ unramified, $n(x,y)=1+xE_{13}+yE_{23}$, $A$ the $x$-axis, $D=B_2\times\mathrm{GL}_1$, and $L=\mathrm{GL}_2\times\mathrm{GL}_1$. The cell is open, so $Y=C_w$ is a frame and $Y\setminus C_w$ is empty. Here $\theta$ is trivial, so $E=W$ and $p_A$ is the identity; $A$-covariance says every cell function is constant in $x$. The last target block has rank $2$, so the levels are $N_e=n(\varpi^{-2e}\mathcal O,\varpi^{-2e}\mathcal O)$ and $c_{N_e}=q^{2e}$, the volume of the image $\varpi^{-2e}\mathcal O$ in the $y$-line.

*Bump.* Fix $J\ge1$ and a vector $v$. The bump $f_1=b_{w,K_J,v}$ has cell function $h_{f_1,1}(n(x,y))=v\,1_{\varpi^J\mathcal O}(y)$: the condition $wn(x,y)\in PwK_J$ means $n(x,y)\in (w^{-1}Pw)K_J$, and $w^{-1}Pw$ is the set of matrices with zero entries at $(2,1)$ and $(2,3)$; if $n(x,y)=mk$ then the second row of $k$ is $\mu(0,1,y)$ with $\mu\in1+\varpi^J\mathcal O$, forcing $y\in\varpi^J\mathcal O$, while for such $y$ the factorization $n(x,y)=n(x,0)\,n(0,y)$ with $n(x,0)\in A$ and $n(0,y)\in K_J$ exhibits the point in the tube. Averaging $f_1$ over $Q\cap K_J$ on the right does not change this cell function: for $k\in Q\cap K_J$, $wn(x,y)k\in PwK_J$ exactly when $wn(x,y)\in PwK_J$, and the value is again $v$. So $F=f_1$ on $wN$ and
$$
J_wF(1)=c_{N_e}\operatorname{avg}_{N_e}h_{F,1}(1)=\int_{\varpi^{-2e}\mathcal O}1_{\varpi^J\mathcal O}(y)\,dy\;v=q^{-J}v,
$$
independent of $e\ge0$. Every term in the average is $v$ or $0$, as Lemma 7.3j predicts, and $c=q^{-J}$.

*Surjectivity with disjoint bumps.* The base, the quotient of $L$ by $D$, is the quotient of $\mathrm{GL}_2(F)$ by $B_2$, that is, the projective line, via the bottom row of the $\mathrm{GL}_2$ factor. A set $T$ with $L=D\,T\,(L\cap K_1)$ is a set of representatives of $\mathbb P^1(\mathbb F_q)$, for instance the $q$ matrices $\begin{pmatrix}1&0\\ \lambda&1\end{pmatrix}$ with $\lambda$ running over lifts of $\mathbb F_q$ and the matrix $\begin{pmatrix}0&1\\1&0\end{pmatrix}$, each paired with $1\in\mathrm{GL}_1$. The sets $Dt(L\cap K_1)$ are the preimages of the $q+1$ points of $\mathbb P^1(\mathbb F_q)$ under reduction of the bottom row, hence pairwise disjoint. A function $\varphi\in\mathcal J_w$ invariant under $L\cap K_1$ is determined by its $q+1$ values $\varphi(t)$, each bump $\chi_t$ equals $\varphi$ on $Dt(L\cap K_1)$ and vanishes elsewhere, and $\varphi=\sum_t\chi_t$ with no subtraction needed.

*Kernel.* Let $t_\varpi=\operatorname{diag}(1,1,\varpi)$, central in $L$. Then $n(x,y)t_\varpi=t_\varpi n(\varpi x,\varpi y)$ and $wt_\varpi w^{-1}=\operatorname{diag}(1,\varpi,1)\in P$ with $\tau(\operatorname{diag}(1,\varpi,1))=q^{-1/2}\chi(\varpi)$. So the right translate $\pi(t_\varpi)f_1$ has cell function $q^{-1/2}\chi(\varpi)v\,1_{\mathcal O}(y)$ when $J=1$. Put
$$
f=q^{1/2}\chi(\varpi)^{-1}\pi(t_\varpi)f_1-q\,f_1,\qquad h_{f,1}(n(x,y))=v\bigl(1_{\mathcal O}(y)-q\,1_{\varpi\mathcal O}(y)\bigr).
$$
The integral in $y$ is $1-q\cdot q^{-1}=0$, and the support of $f$ in the $L$ direction lies in $D(L\cap K_1)$ because both bumps have that property, so $J_wf$ vanishes identically. The kernel theorem predicts that $f$ is a combination of $N$-differences with $g=0$. Indeed, at level $E=0$ the average over $N_0=n(\mathcal O,\mathcal O)$ of $h_{f,1}$ at $n(x_0,y_0)$ is $\int_{y_0+\mathcal O}(1_{\mathcal O}-q1_{\varpi\mathcal O})\,dy\;v$, which is $0$ for $y_0\in\mathcal O$ and $0$ by support otherwise; on the other slices $wNt$ with $t\in T$ outside $D(L\cap K_1)$ the function $f$ vanishes identically. Hence $g=\operatorname{avg}_{N_0}f=0$ and, since $f$ is right invariant under $N\cap K_1$,
$$
f=q^{-2}\sum_{(x,y)\in(\mathcal O/\varpi)^2}\bigl(f-\pi(n(x,y))f\bigr),
$$
the sum running over the $q^2$ cosets of $N\cap K_1$ in $N_0$. The averaging in the $x$ direction is harmless because every cell function is constant in $x$; it is what makes one level $N_E$ serve all slices at once.

**Example 5 (why compact support is needed).** Both suppliers rest on the eventual constancy of the level evaluations $\operatorname{ev}_{N_e}$, which holds for $f\in\mathcal I_Y$ because a support level exists. The spherical sections of the two principal series are not in $\mathcal I_Y$ for the open cell, since they do not vanish on the closed cell, and their level evaluations never become constant.

For $\mathrm{GL}_2$ with $\chi_1,\chi_2$ unramified unitary and $f_0$ the spherical section with $f_0(1)=v$, the decomposition $su(x)=\begin{pmatrix}x^{-1}&1\\0&x\end{pmatrix}\begin{pmatrix}-1&0\\x^{-1}&1\end{pmatrix}$ for $|x|>1$ gives $f_0(su(x))=|x|^{-1}\chi_1(x)^{-1}\chi_2(x)v$, and $f_0(su(x))=v$ for $|x|\le1$. With $\alpha=\chi_1^{-1}\chi_2(\varpi^{-1})$ the shell $|x|=q^k$ contributes $(1-q^{-1})\alpha^k$, so
$$
\operatorname{ev}_{N_e}(f_0,1)=\Bigl(1+(1-q^{-1})\sum_{k=1}^{e}\alpha^k\Bigr)v .
$$
Consecutive values differ by $(1-q^{-1})\alpha^{e+1}v\ne0$, so there is no eventual value; for $\chi_1=\chi_2$ the evaluations grow linearly in $e$.

For the open $(2,1)$ cell of $\mathrm{GL}_3$ and the spherical section $f_0$ with $\sigma=\chi\circ\det\boxtimes\eta$ unramified unitary, the decomposition for $|y|>1$ is
$$
wn(x,y)=\begin{pmatrix}1&x/y&x\\0&y^{-1}&1\\0&0&y\end{pmatrix}
\begin{pmatrix}1&0&0\\0&-1&0\\0&y^{-1}&1\end{pmatrix},
$$
where the first factor is $p$ with Levi part $g=\begin{pmatrix}1&x/y\\0&y^{-1}\end{pmatrix}$ and $d=y$, and the second factor is integral with unit determinant. Thus $\delta_P(p)=|\det g|\,|d|^{-2}=|y|^{-3}$ and $f_0(wn(x,y))=|y|^{-3/2}\chi(y)^{-1}\eta(y)v$, independent of $x$ as $A$-covariance requires. With $\alpha=\chi^{-1}\eta(\varpi^{-1})$ and $z=\alpha q^{-1/2}$, the shell $|y|=q^k$ contributes $(1-q^{-1})z^k$, and the level $N_e=n(\varpi^{-2e}\mathcal O,\varpi^{-2e}\mathcal O)$ reaches the shell $k=2e$, so
$$
\operatorname{ev}_{N_e}(f_0,1)=\Bigl(1+(1-q^{-1})\sum_{k=1}^{2e}z^k\Bigr)v .
$$
These values converge absolutely, but consecutive values differ by $(1-q^{-1})z^{2e+1}(1+z)v$, which is nonzero because $0<|z|<1$, so again no level is final. For instance $q=4$, $\alpha=1$ and $e=1$ give the coefficient $25/16$. The two failures are different: divergence or oscillation in $\mathrm{GL}_2$, convergence without stabilization in $\mathrm{GL}_3$. The archive's cell map is defined through an eventual value, so it excludes both. The convergent $\mathrm{GL}_3$ integral is the classical intertwining integral, and it is recovered in the archive only after the spherical section is cut off along the closed cell, that is, through the filtration rather than through a single cell.

**Notes on the proofs and their use.** Bernstein and Zelevinsky prove the fiber isomorphism in §5.17 by reducing to the regular representation, where both sides are one-dimensional, and then using free resolutions and the exactness of both functors. The archive avoids exactness and resolutions: Theorem 7.3l builds preimages from finitely many bumps, and Theorem 7.3n exhibits the kernel by a single averaged difference. The positivity argument of Lemmas 7.3j and 7.3k, which shows that a bump has nonzero image because all its averaged terms project to nonnegative multiples of one class, has no counterpart in the paper. [Paper] [Bernstein–Zelevinsky, pp. 466–467](https://www.numdam.org/item/ASENS_1977_4_10_4_441_0/)

The two theorems are consumed through the graded map at the two assembly sites named at the start of this subsection. The surjectivity input is passed unchanged, and the kernel input is the hypothesis of the lemma that the graded map vanishes exactly on the image of the previous filtration piece. The declarations behind Lemma 7.3h, Lemma 7.3i, Lemma 7.3j, Lemma 7.3k, Theorem 7.3l, Lemma 7.3m and Theorem 7.3n have the read tags recorded in §7.6.1 under the [bump and kernel supply](#bump-and-kernel-supply-for-theorems-73l-and-73n). The ambient support supply `exists_cellSupp` and the orbit-map openness statement are read in [§7.4.3.5](#7435-levels-in-the-unipotent-radical-and-supports-on-a-cell), down to Mathlib's open mapping theorem. The Iwasawa decomposition of the Levi with its finite index statement, the smooth fixed-vector projection, the counting lemmas relating averages at two levels, and the filtration assembly are named inputs here; their statements were read and their bodies were not.

#### 7.4.3.4 From one cell to the full Bruhat filtration

Theorems 7.3l and 7.3n concern one cell $C_w$ inside an open set $Y$ in which it is closed. The split theta argument uses the whole Jacquet module $r_Q(i_P\sigma)$, and it needs that module filtered so that each step is the module of one cell. Three things must be supplied. The first is a finite list of the cells and an order in which every initial union is open and the next cell is closed in the following union. The second is a filtration of the Jacquet module attached to these unions. The third is an identification of each step with the single-cell module, in both directions. Bernstein and Zelevinsky take for the second item the Jacquet modules of the spaces of sections supported in the unions; these are subspaces of $r_Q(i_P\sigma)$ because the Jacquet functor is exact. The archive takes the images of the support spaces in $r_Q(i_P\sigma)$ instead. Images are subspaces without any exactness, but then the cell map has to be shown to descend to them, and that descent is the one step of the filtration at which exactness enters. This subsection reads the producers of the three items, `GeometricLemmaCells.lean`, `GeometricLemmaFiltration.lean` and `GeometricLemmaGraded.lean`, and their assembly into the geometric lemma that the split theta argument consumes.

**Example 6 (the two layers for $\mathrm{GL}_2$).** Keep the notation of Examples 1 and 3: $P=Q=B$, $\sigma=\chi_1\otimes\chi_2$, $s=(12)$, $u(x)=1+xE_{12}$ and $t=\operatorname{diag}(a,b)$. A double coset is determined by whether the lower left entry vanishes: $BsB=\{g_{21}\ne0\}$ and $B=\{g_{21}=0\}$. The height defined below is $5$ on $BsB$ and $4$ on $B$, so the order is $C_0=BsB$, $C_1=B$. The unions are $Y_1=\{g_{21}\ne0\}$ and $Y_2=G$, both stable under left and right multiplication by $B$. The filtration is $0=V_0\subset V_1\subset V_2=r_B(i_B\sigma)$, where $V_1$ is the image of the sections supported in the open cell.

*Layer 1 (open cell).* Here $A=1$ and $D=T$. The two target blocks have ranks $0$ and $1$, so $N_e=u(\varpi^{-e}\mathcal O)$ and $c_{N_e}=q^e$. For $f\in\mathcal I_{Y_1}$ the cell function $\phi(x)=f(su(x))$ is compactly supported. Indeed the support of $f$ is open and closed, its image among the cosets $Bg$ is compact and lies in the image of $Y_1$, which is the affine line $x\mapsto Bsu(x)$, and compact subsets of that line are bounded. Hence
$$
\operatorname{ev}_{N_e}(f,1)=\int_{\varpi^{-e}\mathcal O}\phi(x)\,dx,
$$
which is constant once $\varpi^{-e}\mathcal O$ contains the support of $\phi$. For the bump $b_{s,K_J,v}$ of Example 3 this holds from $e=0$, with value $q^{-J}v$. By the computation of Example 1, $J_sf(t)=|a/b|\cdot|b/a|^{1/2}\chi_1(b)\chi_2(a)\,J_sf(1)$, where $|a/b|$ is the measure multiplier $\lambda(t)$ and $|b/a|^{1/2}\chi_1(b)\chi_2(a)=\tau(sts^{-1})$. The Jacquet normalization multiplies by $\delta_B(t)^{-1/2}=|a/b|^{-1/2}$, so layer 1 is the character $t\mapsto\chi_2(a)\chi_1(b)$.

*Layer 2 (closed cell).* Here $A=N$, the quotient of $N$ by $A$ is a point and $c_{N_e}=1$. Every section lies in $\mathcal I_{Y_2}$, its cell function $u\mapsto f(um)=f(m)$ is constant, cell support holds at level $0$, and $J_1f(m)=f(m)$. The twist is $\delta_B^{-1/2}(t)\,\delta_B^{1/2}(t)\chi_1(a)\chi_2(b)$, so layer 2 is $\chi_1\otimes\chi_2$.

*Both directions.* Since $D=L=T$, each target is one-dimensional, determined by the value at $1$. On layer 1 the graded map sends the class of $f\in\mathcal I_{Y_1}$ to $\int_Ff(su(x))\,dx$, and the inverse sends $c$ to the class of $c\,q^Jb_{s,K_J,1}$. On layer 2 the graded map sends the class of $f$ to $f(1)$, and the inverse sends $c$ to the class modulo $V_1$ of any section with value $c$ at $1$, for instance $c$ times the spherical section $f_0$ with $f_0(1)=1$. The second composite is the identity on classes: if $f(1)=0$ then $f$ vanishes on $B$ by covariance, so $f\in\mathcal I_{Y_1}$ and $[f]\in V_1$. Thus $V_1\simeq\chi_2\otimes\chi_1$ is a subrepresentation with quotient $\chi_1\otimes\chi_2$. The class of the spherical section maps to $1$ in the top layer, so it is not in $V_1$; Example 5 shows that the open-cell map cannot be evaluated on $f_0$ itself.

**Example 7 (three layers for $\mathrm{GL}_3$ with $P$ of type $(2,1)$ and $Q=B$).** Let $P$ have Levi $M=\mathrm{GL}_2\times\mathrm{GL}_1$, let $Q=B$ be the upper triangular Borel subgroup, with $L=T$ and $N$ the upper unipotent group, and let $\sigma=\chi\circ\det\boxtimes\eta$ for unramified characters $\chi,\eta$. (For $P=Q$ of type $(2,1)$, as in Examples 2 and 4, there are only two cells.) Since $p_{31}=p_{32}=0$ for $p\in P$, the coset $Pg$ is determined by the line through the last row of $g$; the cosets form the projective plane of row vectors, on which $B$ acts on the right. Write $u(x,y,z)=1+xE_{12}+yE_{23}+zE_{13}$, so that $u(x,y,z)\,u(x',y',z')=u(x+x',y+y',z+z'+xy')$.

*Order.* For this pair the rank array defined below records whether the last row vanishes on its first entry and on its first two entries. There are three cells:

- $w_0$, the permutation $1\mapsto3$, $2\mapsto1$, $3\mapsto2$, with last row $(1,0,0)$ and height $9$; $C_0=\{g_{31}\ne0\}$;
- $w_1=(23)$, with last row $(0,1,0)$ and height $8$; $C_1=\{g_{31}=0\ne g_{32}\}$;
- $w_2=1$, with last row $(0,0,1)$ and height $7$; $C_2=\{g_{31}=g_{32}=0\}=P$.

The unions are $Y_1=\{g_{31}\ne0\}$, $Y_2=\{(g_{31},g_{32})\ne(0,0)\}$ and $Y_3=G$. Each is stable under left multiplication by $P$, which rescales the last row, and under right multiplication by $B$, which multiplies it by an upper triangular matrix. The cell $C_1$ is the closed subset $\{g_{31}=0\}$ of $Y_2$. On the projective plane these are the three Schubert cells: the affine plane, an affine line, and a point.

*Levels.* The target blocks of $B$ have ranks $0,1,2$, so $t_e=\operatorname{diag}(1,\varpi^{-e},\varpi^{-2e})$ and
$$
N_e=\{u(x,y,z):\ x,y\in\varpi^{-e}\mathcal O,\ z\in\varpi^{-2e}\mathcal O\},
$$
a group because $xy'\in\varpi^{-2e}\mathcal O$. Its volume is $q^{4e}$.

*Layer 1 ($w_0$, open cell).* From
$$
w_0u(x,y,z)=\begin{pmatrix}0&1&y\\0&0&1\\1&x&z\end{pmatrix}
$$
one reads $w_0^{-1}Pw_0=\{g:\ g_{12}=g_{13}=0\}$, so $A=\{u(0,y,0)\}$ and $D=T$. Now $u(x,y,z)=u(0,y,0)\,u(x,0,z)$, and $w_0u(0,y,0)w_0^{-1}=1+yE_{12}$ has trivial image under $\tau$, so the cell function of $f\in\mathcal I_{Y_1}$ is $\phi_0(x,z)=f(w_0u(x,0,z))$. It is compactly supported, since the image of $Y_1$ among the cosets $Pg$ is the affine chart $[1:x:z]$. The quotient of $N$ by $A$ has coordinates $(x,z)$, the image of $N_e$ is $\varpi^{-e}\mathcal O\times\varpi^{-2e}\mathcal O$, and $c_{N_e}=q^{4e}/q^{e}=q^{3e}$. Hence
$$
\operatorname{ev}_{N_e}(f,1)=\int_{\varpi^{-e}\mathcal O}\int_{\varpi^{-2e}\mathcal O}\phi_0(x,z)\,dz\,dx,
$$
which is constant once the box contains the support of $\phi_0$; the $z$-direction reaches the shell $|z|=q^{2e}$ at level $e$. A point $w_0u$ lies in the tube $Pw_0K_J$ exactly when its last row $(1,x,z)$ is proportional to the first row of some $k\in K_J$, that is, when $x,z\in\varpi^J\mathcal O$; then $u=u(0,y,0)\,u(x,0,z)$ with $u(x,0,z)\in K_J$ gives the value $v$. So the bump $b_{w_0,K_J,v}$, which lies in $\mathcal I_{Y_1}$ because the first row of $k$ has a unit first entry, has $\phi_0=v\,1_{\varpi^J\mathcal O}(x)\,1_{\varpi^J\mathcal O}(z)$ and the stable value $q^{-2J}v$ from $e=0$. For $t=\operatorname{diag}(t_1,t_2,t_3)$, the identity $t^{-1}u(x,y,z)t=u(xt_2/t_1,\,yt_3/t_2,\,zt_3/t_1)$ gives $\lambda(t)=|t_1|^2|t_2|^{-1}|t_3|^{-1}$, and $w_0tw_0^{-1}=\operatorname{diag}(t_2,t_3,t_1)$ gives $\tau(w_0tw_0^{-1})=|t_2t_3|^{1/2}|t_1|^{-1}\chi(t_2t_3)\eta(t_1)$. With $\delta_B(t)^{-1/2}=|t_1|^{-1}|t_3|$ the layer is
$$
t\longmapsto \eta(t_1)\,\chi(t_2)|t_2|^{-1/2}\,\chi(t_3)|t_3|^{1/2},\qquad\text{that is,}\qquad \bigl(\eta,\ \chi|\cdot|^{-1/2},\ \chi|\cdot|^{1/2}\bigr).
$$

*Layer 2 ($w_1=(23)$).* Here
$$
w_1u(x,y,z)=\begin{pmatrix}1&x&z\\0&0&1\\0&1&y\end{pmatrix},
$$
$w_1^{-1}Pw_1=\{g:\ g_{21}=g_{23}=0\}$ and $A=\{u(x,0,z)\}$. From $u(x,y,z)=u(x,0,z-xy)\,u(0,y,0)$ and the triviality of $\tau$ on $w_1Aw_1^{-1}$, the cell function of $f\in\mathcal I_{Y_2}$ is $\phi_1(y)=f(w_1u(0,y,0))$. It is compactly supported: as $|y|\to\infty$ the point $[0:1:y]$ tends to $[0:0:1]$, which lies outside the image of $Y_2$. The quotient of $N$ by $A$ is the $y$-line, the image of $N_e$ is $\varpi^{-e}\mathcal O$, $c_{N_e}=q^e$, and
$$
\operatorname{ev}_{N_e}(f,1)=\int_{\varpi^{-e}\mathcal O}\phi_1(y)\,dy .
$$
The bump $b_{w_1,K_J,v}$ lies in $\mathcal I_{Y_2}$, because the last row of $w_1k$ is the second row of $k$, whose middle entry is a unit. The last row $(0,1,y)$ of $w_1u$ is proportional to the second row of some $k\in K_J$ exactly when $y\in\varpi^J\mathcal O$, so $\phi_1=v\,1_{\varpi^J\mathcal O}(y)$, with stable value $q^{-J}v$ from $e=0$. Here $\lambda(t)=|t_2/t_3|$ and $w_1tw_1^{-1}=\operatorname{diag}(t_1,t_3,t_2)$, so $\tau(w_1tw_1^{-1})=|t_1t_3|^{1/2}|t_2|^{-1}\chi(t_1t_3)\eta(t_2)$, and the layer is $\bigl(\chi|\cdot|^{-1/2},\ \eta,\ \chi|\cdot|^{1/2}\bigr)$.

*Layer 3 ($w_2=1$, closed cell).* Here $A=N$, $c_{N_e}=1$, $\lambda=1$ and $J_1f(t)=f(t)$. Since $\tau(t)=|t_1t_2|^{1/2}|t_3|^{-1}\chi(t_1t_2)\eta(t_3)$, the layer is $\bigl(\chi|\cdot|^{-1/2},\ \chi|\cdot|^{1/2},\ \eta\bigr)$.

The three layers are the three shuffles of $(\chi|\cdot|^{-1/2},\chi|\cdot|^{1/2})$ with $\eta$ that keep the order of the first two characters: $\eta$ comes first on the open cell and last on the closed cell. The modulus part of each twist, $\delta_B^{-1/2}\lambda\,(\delta_P^{1/2}\circ\operatorname{Ad}(w_j))$, equals the row half-modulus $\delta_{B_2}^{-1/2}$ on the two coordinates that $w_j$ sends into the $\mathrm{GL}_2$ block, as the identity in the proof of Proposition 7.3g requires when $Q=B$.

*The middle layer in both directions.* The graded map $\Psi_1$ sends the class of $f\in\mathcal I_{Y_2}$ to $\int_F\phi_1(y)\,dy$. Sections supported in $Y_1$ vanish on $C_1$, so $V_1$ lies in its kernel. The inverse sends $c$ to the class of $c\,q^Jb_{w_1,K_J,1}$ modulo $V_1$. To see that it inverts $\Psi_1$ on classes, let $f\in\mathcal I_{Y_2}$ with $\int\phi_1=0$, choose $E$ such that the support of $\phi_1$ lies in $\varpi^{-E}\mathcal O$, and put $g=\operatorname{avg}_{N_E}f$. The $y$-coordinate of $u(x,y,z)k$ is $y$ plus that of $k$, so $g(w_1u(x,y,z))$ is the average of $\phi_1$ over $y+\varpi^{-E}\mathcal O$. This average is $0$ for $y\in\varpi^{-E}\mathcal O$ because the integral vanishes, and $0$ for other $y$ by support. Hence $g$ vanishes on $w_1N$, and so on $C_1=Pw_1N$. Since $Y_2B=Y_2$, $g$ is a section supported in $Y_2$, hence in $\mathcal I_{Y_1}$, while $f-g$ is a finite combination of differences $f-\pi(k)f$ with $k\in N_E$. Therefore $[f]=[g]\in V_1$. This is Theorem 7.3n in the adjacent position, where the correction term $g$ may be nonzero on the open cell. If instead the class of $f$ vanishes in $r_B(i_P\sigma)$, then $f=\sum_i(\pi(n_i)\varphi_i-\varphi_i)$ with sections $\varphi_i$ that need not be supported in $Y_2$. Averaging over a compact open subgroup of $N$ containing all $n_i$ gives the zero function and does not change $\int\phi_1$, so $\Psi_1([f])=0$. This is the descent of Lemma 7.3p below.

*A repeated character.* If $\eta=\chi|\cdot|^{1/2}$, layers 2 and 3 are the same character $(\chi|\cdot|^{-1/2},\chi|\cdot|^{1/2},\chi|\cdot|^{1/2})$, which therefore occurs twice in $r_B(i_P\sigma)$. If $\eta=\chi|\cdot|^{-1/2}$, layers 1 and 2 coincide. Otherwise the three characters are distinct.

**Definitions.** Let $\beta$ and $\gamma$ be the block labelings of $P$ and $Q$: $\beta(i)$ is the index of the block of $P$ containing the coordinate $i$, so $P$ consists of the invertible $p$ with $p_{ij}=0$ whenever $\beta(j)<\beta(i)$, and similarly for $Q$. Write $\bar\beta$ and $\bar\gamma$ for the largest labels. For $g\in G$ and integers $a,b\ge0$ let $r_g(a,b)$ be the rank of the submatrix of $g$ formed by the rows $i$ with $\beta(i)\ge a$ and the columns $j$ with $\gamma(j)\le b$. Call $r_g$ the rank array of $g$, and its height
$$
h(g)=\sum_{a=0}^{\bar\beta+1}\ \sum_{b=0}^{\bar\gamma}r_g(a,b).
$$
A height enumeration is a list $C_0,\dots,C_{k-1}$ of the double cosets $PgQ$, each appearing once, along which $h$ is non-increasing, together with permutation matrices $w_j\in C_j$. Put $Y_j=C_0\cup\dots\cup C_{j-1}$. For a smooth representation $\sigma$ of $M$, let $I$ be the space of sections, $\pi$ the right translation, $r_Q(I)$ the space of $N$-coinvariants with $L$ acting by $r_Q(m)[f]=\delta_Q(m)^{-1/2}[\pi(m)f]$, and
$$
V_j=\{[f]:\ f\in\mathcal I_{Y_j}\}\subset r_Q(I),
$$
the image of the sections vanishing off $Y_j$. Write $\rho$ for right translation on the target modules $\mathcal J_{w}$ of §7.4.3.3.

**Theorem 7.3o (rank arrays order the cells).**

1. For $p\in P$ and $q\in Q$, $r_{pgq}=r_g$.
2. For a permutation matrix $w$, with $we_j=e_{w(j)}$, $r_w(a,b)$ is the number of $j$ with $\gamma(j)\le b$ and $\beta(w(j))\ge a$. Every double coset contains a permutation matrix, and two elements with the same rank array lie in the same double coset. In particular there are finitely many double cosets and height enumerations exist.
3. The closure of $PgQ$ is contained in the union of $PgQ$ with the set of $x$ such that $h(x)<h(g)$.
4. For a height enumeration, each $Y_j$ is open with $PY_jQ=Y_j$; $Y_0$ is empty and $Y_k=G$; the closure of $C_j$ meets $Y_{j+1}$ exactly in $C_j$; and $Y_{j+1}$ minus $C_j$ is $Y_j$. Thus $Y_{j+1}$ is a frame for $C_j$ in the sense of §7.4.3.3.

*Proof.* (1) Let $p\in P$ and let $i$ be a row with $\beta(i)\ge a$. Row $i$ of $pg$ is $\sum_kp_{ik}$ times row $k$ of $g$, and $p_{ik}\ne0$ only if $\beta(k)\ge\beta(i)\ge a$. So the rows of $pg$ with label at least $a$ are obtained from those of $g$ by multiplying by the square block of $p$ on these rows and columns. That block is invertible, because the same block of $p^{-1}$ is its inverse. The columns of $gq$ with label at most $b$ are treated in the same way, and multiplication by invertible matrices preserves rank.

(2) The submatrix of $w$ has a $1$ in column $j$ exactly when $\gamma(j)\le b$ and $\beta(w(j))\ge a$, and these entries lie in distinct rows and columns; this gives the count. That every $g$ lies in some $PwQ$ is the Bruhat decomposition. The archive sorts the left and right labels separately, then applies `exists_mem_doubleCoset_permGL`. The elimination and the two sorting maps are proved in [§7.4.3.26](#74326-how-gaussian-elimination-produces-double-coset-representatives). Suppose $w$ and $w'$ have the same counts for all $a$ and $b$. Differencing first in $b$ and then in $a$ shows that, for every pair $(a,b)$, the number of $j$ with $\beta(w(j))=a$ and $\gamma(j)=b$ is the same for $w$ and $w'$. Choose a bijection $v$ of the coordinates matching these fibres, so that $\gamma(v(j))=\gamma(j)$ and $\beta(w'(v(j)))=\beta(w(j))$ for all $j$. Then $u=w'vw^{-1}$ preserves $\beta$ and $v^{-1}$ preserves $\gamma$. A permutation matrix preserving the labels is block diagonal, so $u\in P$, $v^{-1}\in Q$ and $w'=uwv^{-1}\in PwQ$. Finally, if $r_x=r_g$, choose permutation matrices $w\in PgQ$ and $w'\in PxQ$. By (1) they have the rank arrays of $g$ and $x$, hence equal counts, so $x\in PwQ=PgQ$.

(3) If a matrix $A_0$ has rank $k$, there are matrices $L_0$ and $R_0$ with $L_0A_0R_0$ the identity of size $k$. The condition $\det(L_0AR_0)\ne0$ is open in $A$ and forces $\operatorname{rank}A\ge k$. Hence each set $\{x:\ r_x(a,b)\ge k\}$ is open, and
$$
Z_g=\{x:\ r_x(a,b)\le r_g(a,b)\text{ for all }a,b\}
$$
is closed, being an intersection of complements of such sets. By (1), $Z_g$ contains $PgQ$, hence its closure. Let $x$ be in the closure with $h(x)\ge h(g)$. The differences $r_g(a,b)-r_x(a,b)$ are nonnegative and their sum over the box $0\le a\le\bar\beta+1$, $0\le b\le\bar\gamma$ is $h(g)-h(x)\le0$, so they vanish on the box. Outside the box both arrays are determined by their values on it, since $r(a,b)=0$ for $a>\bar\beta$ and $r(a,b)=r(a,\bar\gamma)$ for $b\ge\bar\gamma$. Hence $r_x=r_g$, and $x\in PgQ$ by (2).

(4) The complement of $Y_j$ is the union of the closures of the $C_l$ with $l\ge j$. Every point outside $Y_j$ lies in some $C_l$ with $l\ge j$. Conversely, let a point of $C_{l'}$ with $l'<j$ lie in the closure of $C_l$ with $l\ge j$. The point is not in $C_l$, since the double cosets are disjoint, so by (3) $h(C_{l'})<h(C_l)$, which contradicts $h(C_{l'})\ge h(C_l)$. A finite union of closed sets is closed, so $Y_j$ is open. If a point of $Y_{j+1}$ lying in $C_l$ with $l<j$ were in the closure of $C_j$, the same comparison would give $h(C_l)<h(C_j)$; hence the closure of $C_j$ meets $Y_{j+1}$ only in $C_j$. The other assertions follow from the disjointness of the double cosets and from the fact that each $Y_j$ is a union of them. $\square$

The height is a linear extension of the closure order, and ties do no harm: by (3), two cells of equal height are never in each other's closures. For $P=Q=B$ in $\mathrm{GL}_3$ the six cells have heights $10,11,11,13,13,14$, and the two tied pairs are the two simple reflections and the two elements of length two, neither of which lies in the closure of the other. The archive proves only the inclusion (3); it does not need the converse description of the closure order by rank arrays.

**Lemma 7.3p (descent of the cell map to the image filtration).** Let $Y$ be an open set with $YQ=Y$ in which $C_w$ is closed, and let $f\in\mathcal I_Y$.

1. For every compact subgroup $K\subset Q$, $\operatorname{avg}_Kf\in\mathcal I_Y$.
2. For every compact subgroup $K\subset N$, $J_w(\operatorname{avg}_Kf)=J_wf$.
3. If the class of $f$ in $r_Q(I)$ is zero, then $J_wf=0$.

*Proof.* (1) The section $f$ is fixed on the right by an open subgroup, so its average over $K$ is a finite average of right translates and is a section. If $g\notin Y$ and $k\in K$, then $gk\notin Y$, since $gk\in Y$ would give $g\in YQ=Y$. So every term of the average vanishes at $g$.

(2) Fix $m\in L$. Writing $mk=(mkm^{-1})m$ shows that the cell function of $\operatorname{avg}_Kf$ at $m$ is an average of right translates of $h_{f,m}$:
$$
h_{\operatorname{avg}_Kf,\,m}(y)=\operatorname{avg}_{k'\in mKm^{-1}}h_{f,m}(yk') .
$$
The group $mKm^{-1}$ is a compact subgroup of $N$, because $L$ normalizes $N$. Its entries are bounded, so it lies in some level $N_{e_2}$. Choose $E\ge e_2$ at which both $f$ and $\operatorname{avg}_Kf$ have cell support; both lie in $\mathcal I_Y$ by (1). Averaging over the subgroup $mKm^{-1}$ and then over $N_E$ is the same as averaging over $N_E$. Hence $\operatorname{ev}_{N_E}(\operatorname{avg}_Kf,m)=\operatorname{ev}_{N_E}(f,m)$, and both sides are the stabilized values.

(3) The class of $f$ vanishes exactly when $f=\sum_i(\pi(n_i)\varphi_i-\varphi_i)$ for finitely many $n_i\in N$ and sections $\varphi_i\in I$, which need not lie in $\mathcal I_Y$. Every finite subset of $N$ lies in a compact open subgroup $K$ of $N$. Averaging over $K$ is linear and kills $\pi(n)\varphi-\varphi$ for $n\in K$, because a right translate by an element of $K$ has the same $K$-average. Hence $\operatorname{avg}_Kf=0$ as a function, and by (1) and (2)
$$
J_wf=J_w(\operatorname{avg}_Kf)=J_w(0)=0.\qquad\square
$$

Part (3) is where the exactness of the Jacquet functor is used in the filtration. It enters only through the key lemma behind exactness: an element of the kernel of the coinvariant map is a combination of relations from one compact open subgroup, and is therefore killed by one compact average. The same lines give a little more. The difference $f-\operatorname{avg}_Kf$ is a finite combination of differences $f-\pi(k)f$ with $k\in K$, and these lie in $\mathcal I_Y$. So a section in $\mathcal I_Y$ whose class vanishes in $r_Q(I)$ already has vanishing class in the $N$-coinvariants of $\mathcal I_Y$, and $V_j$ is isomorphic to the Jacquet module of $\mathcal I_{Y_j}$. This is the form in which Bernstein and Zelevinsky use exactness. The archive does not state the isomorphism; it uses only (3).

**Theorem 7.3q (adjacent support quotients are single-cell modules).** Let $\sigma$ be smooth and fix a height enumeration. Then $0=V_0\subset V_1\subset\dots\subset V_k=r_Q(I)$ is a filtration by $L$-subrepresentations, and for each $j$, with $\mathcal J_j=\mathcal J_{w_j}$:

1. there is a well-defined linear map $\Psi_j:V_{j+1}\to\mathcal J_j$ with $\Psi_j([f])=J_{w_j}f$ for $f\in\mathcal I_{Y_{j+1}}$, and $\Psi_j(r_Q(m)x)=\delta_Q(m)^{-1/2}\rho(m)\Psi_j(x)$ for $m\in L$;
2. $\Psi_j$ is surjective and its kernel is exactly $V_j$;
3. the map $\Phi_j$ sending $\varphi\in\mathcal J_j$ to the class modulo $V_j$ of any $f\in\mathcal I_{Y_{j+1}}$ with $J_{w_j}f=\varphi$ is well defined, and $\Phi_j$ and the map induced by $\Psi_j$ are inverse isomorphisms between $V_{j+1}/V_j$ and $\mathcal J_j$ with $L$ acting by $\delta_Q^{-1/2}\rho$. The preimage $f$ can be taken to be the finite sum of translated cell bumps from the proof of Theorem 7.3l.

*Proof.* Put $Y=Y_{j+1}$, $C=C_j$ and $w=w_j$. By Theorem 7.3o(4), $Y$ is a frame for $C$ and $Y$ minus $C$ is $Y_j$. Each $\mathcal I_{Y_i}$ is stable under right translation by $Q$, because $Y_iQ=Y_i$, so $V_i$ is stable under every $r_Q(m)$. Moreover $V_0=0$ because $Y_0$ is empty, $V_k=r_Q(I)$ because $Y_k=G$ and the coinvariant map is onto, and $V_i\subset V_{i+1}$ because $Y_i\subset Y_{i+1}$.

(1) The cell map $J_w$ is linear on $\mathcal I_Y$, since two sections have a common support level and the level evaluation is linear. If $f,f'\in\mathcal I_Y$ have the same class, then $f-f'\in\mathcal I_Y$ has class zero, and $J_w(f-f')=0$ by Lemma 7.3p(3). So $\Psi_j$ is well defined, and it is linear. For $m\in L$, $r_Q(m)[f]=\delta_Q(m)^{-1/2}[\pi(m)f]$ with $\pi(m)f\in\mathcal I_Y$. The cell function of $\pi(m)f$ at $m'$ is that of $f$ at $m'm$, so $J_w(\pi(m)f)=\rho(m)J_wf$.

(2) Surjectivity is Theorem 7.3l, whose hypotheses are the four frame conditions and the smoothness of $\sigma$. If $x=[g]$ with $g\in\mathcal I_{Y_j}$, then $g$ vanishes on $C$, so $J_wg=0$ by the converse in Theorem 7.3n; thus $V_j\subset\ker\Psi_j$. Conversely, if $\Psi_j([f])=0$, then $J_wf$ vanishes on $L$, and Theorem 7.3n gives a section $g$ vanishing off $Y_j$ such that $f-g$ is a finite combination of $N$-differences. Hence $[f]=[g]\in V_j$.

(3) If $f,f'\in\mathcal I_Y$ both have image $\varphi$, then $\Psi_j([f]-[f'])=0$ and $[f]-[f']\in V_j$ by (2). So $\Phi_j$ is well defined, and it is linear. By construction $\Psi_j\Phi_j$ is the identity. For $x=[f]\in V_{j+1}$, $\Phi_j\Psi_j(x)$ is the class of some $f'$ with $J_wf'=J_wf$, and $[f']\equiv[f]$ modulo $V_j$ by the same argument. The equivariance in (1) shows that the induced isomorphism intertwines $r_Q$ with $\delta_Q^{-1/2}\rho$. $\square$

**Theorem 7.3r (the geometric lemma, conditional form).** Let $\sigma$ be a smooth representation of $M$. The normalized Jacquet module $r_Q(i_P\sigma)$ has a filtration by $L$-subrepresentations
$$
0=V_0\subset V_1\subset\dots\subset V_k=r_Q(i_P\sigma),
$$
indexed by the double cosets of $P$ and $Q$ in an order of non-increasing height. Each quotient $V_{j+1}/V_j$ is isomorphic to the normalized cell module of $w_j$: the normalized column induction in $L$ of the normalized row Jacquet module of $\sigma$, taken for the refinement of the blocks of $P$ by those of $Q$ and transported by $w_j$. In block coordinates the cells are indexed by size matrices $b$, the nonnegative integer matrices whose row sums are the block sizes of $P$ and whose column sums are those of $Q$; here $b_{il}$ is the number of nonzero entries of the permutation matrix $w_j$ in the rows of block $i$ of $P$ and the columns of block $l$ of $Q$, and the quotient depends only on $b$. Consequently, for every irreducible representation $\tau$ of $L$, the extended multiplicity $m(\tau,r_Q(i_P\sigma))\in\mathbb N_\infty$ of Lemma 7.3w ([§7.4.3.6](#7436-composition-factors-of-a-cell-module))—the supremum of lengths of chains of disjoint subquotient steps isomorphic to $\tau$—equals the sum, over size matrices, of the extended multiplicities $m(\tau,-)$ in the cell modules; when $r_Q(i_P\sigma)$ has finite length (in particular when $\sigma$ has finite length under the Jacquet and induction finiteness clauses of `BernsteinZelevinskyFiniteness`), every term is a finite natural number and agrees with the Jordan–Hölder multiplicity in any composition series. The statement is conditional on the named inputs listed after the proof.

*Proof.* *Step 1 (order).* Theorem 7.3o. In the archive, `exists_cellEnumeration` sorts the finitely many rank arrays by height and chooses a permutation matrix in each double coset.

*Step 2 (graded pieces).* Theorem 7.3q. This is `filtration_of_cellEnumeration`: the filtration is the image filtration, the graded map is `gradedJacquetMap`, surjectivity comes from `cellJacquetMap_surjective` (Theorem 7.3l), and the kernel comes from `exists_sub_mem_ker_of_cellJacquet_eq_zero` (Theorem 7.3n) through `gradedJacquetMap_eq_zero_iff`.

*Step 3 (normalization).* `normalized_piece` composes $\Psi_j$ with two bijective intertwiners. The first moves $\delta_Q^{-1/2}$ inside the induction from $D_j$ to $L$. The second identifies the twisted coinvariant data with the normalized row Jacquet module, which is the identity $\delta_Q^{-1/2}\lambda\,(\delta_P^{1/2}\circ\operatorname{Ad}(w))=\delta_{\rm col}^{1/2}\delta_{\rm row}^{-1/2}$ of Proposition 7.3g. [§7.4.3.31](#74331-recovering-the-cell-modulus-from-integral-matrices-and-diagonal-powers) proves the diagonal evaluation and integral-subgroup reduction behind this equality. Composing with bijections preserves surjectivity and the kernel.

*Step 4 (block coordinates).* `jacquetOfInducedFiltration` transports the filtration from matrix coordinates to the block model and reindexes the cells by size matrices. The reindexing is a bijection because the size matrix determines the double coset and every size matrix is realized by a permutation. Each graded piece is then identified with the cell module through `cell_iso` and `cellFunctor_congr`, the transports of Proposition 7.3g.

*Step 5 (multiplicities).* `jhMult_eq` adds extended multiplicities in $\mathbb N_\infty$ along the finite filtration (`jhMult_filtration`, Lemma 7.3w(3) in [§7.4.3.6](#7436-composition-factors-of-a-cell-module)) and replaces each graded piece by the isomorphic cell module; finiteness under finite length is Lemma 7.3w(5). $\square$

Theorem 7.3o uses Borel coverage from [§7.4.3.26](#74326-how-gaussian-elimination-produces-double-coset-representatives). The following conditions retain their own reading boundaries. Lemma 7.3p uses the averaging identities proved in [§7.4.3.28](#74328-why-compact-subgroup-averaging-needs-no-topology-on-the-representation-space); its level supplies `exists_unipotentCompactG_of_isCompact`, `exists_cellSupp` with `exists_unipotentCompactG_support`, and `exists_compactOpen_unipotentRadical` are read in [§7.4.3.5](#7435-levels-in-the-unipotent-radical-and-supports-on-a-cell), down to the Iwasawa decomposition and Mathlib's open mapping theorem. Theorem 7.3q uses Theorems 7.3l and 7.3n with the named inputs listed in §7.4.3.3. Theorem 7.3r uses the normalization intertwiners `indTwistHom` and `indCongrHom`, the coordinate transports called by `jacquetOfInducedFiltration`, `cell_iso` and `cellFunctor_congr` at the read levels of §7.4.3.2; `jhMult_of_le` is read through `jhMult_exact` in [§7.4.3.6](#7436-composition-factors-of-a-cell-module).

**Example 7 through the theorem.** For $P$ of type $(2,1)$ and $Q=B$ in $\mathrm{GL}_3$ the size matrices have rows of sums $2$ and $1$ and three columns of sum $1$. They are determined by the column in which the second row has its $1$: the first column for $w_0$, the second for $w_1$ and the third for $w_2$. The row Jacquet module of $\chi\circ\det$ for the refinement $(1,1)$ is $\chi|\cdot|^{-1/2}\boxtimes\chi|\cdot|^{1/2}$, and every column induction is trivial because the blocks of $B$ have size one. The theorem therefore returns the three characters computed by hand in Example 7. For $\tau=(\chi|\cdot|^{-1/2},\eta,\chi|\cdot|^{1/2})$ with the three characters distinct, the multiplicity sum has exactly one nonzero term, the middle cell. For $\eta=\chi|\cdot|^{1/2}$ the middle and closed cells both contribute and the multiplicity is $2$.

**Notes on the proofs and their use.** *Where exactness is used.* In the filtration, the averaging form of exactness appears twice: in Lemma 7.3p(3) for the $N$-coinvariants of the whole induced space, and in Lemma 7.3m for the $A$-coinvariants of the inducing space inside Theorem 7.3n. Both call `exists_mem_coinvariantsKer`. Exactness is not used for the order (Theorem 7.3o), for surjectivity (Theorem 7.3l), for the normalization, or for the coordinate transports. The general theorem `exact_jacquetMap` is not called by any producer read here. In the archive it is called by the finite-length files, which lie outside this reading, as does the subquotient transfer used for the determinant witness in `Mix.top`; the exactness of column induction inside `CellSemis.cellSemisimplification` is read in [§7.4.3.6](#7436-composition-factors-of-a-cell-module).

*Comparison with the classical proof.* Bernstein and Zelevinsky prove in Proposition 1.9(a) (p. 445) that the Jacquet functor is exact when the unipotent group is a limit of compact subgroups. In 5.1(3) they assume that there are finitely many orbits and, citing their earlier paper, number them so that the successive unions are open; Theorem 5.2 (p. 460) states the filtration. In 5.3 (p. 461) they define the subfunctor attached to an open union by applying the Jacquet functor to the sections supported there, and note that it is a subfunctor because the functor is exact. In 5.4 they define the orbit functor as a quotient of two such subfunctors, which reduces Theorem 5.2 to one orbit at a time; exactness is used again in 5.15 and 5.17. [Paper] [Bernstein–Zelevinsky, pp. 445, 460–461, 465–467](https://www.numdam.org/item/ASENS_1977_4_10_4_441_0/) Zelevinsky's Theorem 1.2 and its reformulation 1.3 (pp. 170–171) state the version for $\mathrm{GL}_n$. He notes that the open-union condition suffices and that the closed cell may be put last, so that the closed-cell term is a quotient of the whole Jacquet module. Section 1.6 (pp. 171–172) indexes the cells by the matrices $B(w)$ used in Theorem 7.3r. [Paper] [Zelevinsky, pp. 170–172](https://www.numdam.org/item/ASENS_1980_4_13_2_165_0/) The archive replaces the citation for the order by the rank-array argument of Theorem 7.3o, replaces exactness in 5.3 by the descent of Lemma 7.3p, and replaces 5.15–5.17 by Theorems 7.3l and 7.3n.

*Use in the split theta argument.* `geometricLemma_of_filtration` pairs this filtration, `geometricLemmaFiltration_unconditional`, with the cell semisimplification `geometricLemma_cell_semisimplification_GL` ([§7.4.3.6](#7436-composition-factors-of-a-cell-module)). The resulting package $h_G$ is passed to `Mix.top` by the split-GL wrapper of §7.4.3.1. Inside it, `Mix.cellone` applies `jhMult_eq` to write the multiplicity of the original tensor in the Jacquet module of the product as a sum over size matrices, shows that every off-diagonal term vanishes by the cell semisimplification and the callback of `Mix.top`, and evaluates the diagonal term as $1$; this is the count used in §7.4.3.2. The same sum, followed by the cell semisimplification, is how `exists_cell_of_isSubquotient` finds a cell and row constituents for a given irreducible subquotient. The proofs are the archive authors' (Alpöge with Claude). The statements, the textbook proofs, Examples 6 and 7 and the comparison are this book's. The read tags are recorded in §7.6.1 under the [filtration supply](#filtration-supply-for-theorems-73o73r).

#### 7.4.3.5 Levels in the unipotent radical and supports on a cell

Every averaging argument in §§7.4.3.3–7.4.3.4 contains the step "choose a level large enough". The cell map $J_w$ is an eventual value of level evaluations. Lemma 7.3p puts a conjugated compact subgroup into a level, Lemma 7.3m puts finitely many relation elements of $A$ into a level, and Theorem 7.3n uses one level for finitely many base points. Four kinds of objects must fit into the levels $N_e$: single elements of $N$, compact subsets of $N$, the supports of cell functions, and families of these indexed by base points $m\in L$. This subsection reads the producers of all four, in `GeometricLemmaCompact.lean`, `GeometricLemmaCellGroups.lean`, `InductionParabolicLocal.lean`, `GLnLattice.lean` and `GeometricLemmaOrbit.lean`. The reading stops at two named inputs: the Iwasawa decomposition in its sorted form, and Mathlib's open mapping theorem, from which the archive derives the openness of the orbit map onto a locally closed double coset. A common level comes from three devices. Entry bounds of matrices add under products. The conjugation weights of the torus elements $t_e$ turn an entry bound into membership in a level. Compactness turns bounds that hold point by point into one bound. The support of a section enters through a compact subset of $Q$ that carries every nonzero value of the section on the cell. The archive states the support level pointwise in $m$. Its proof gives a level that is uniform on bounded sets of base points, and its consumers never need more than finitely many base points at a time.

**Example 8 (a two-ball section on the open cell of $\mathrm{GL}_2$).** Keep the notation of Examples 1, 3 and 6, with $\chi_1,\chi_2$ unramified: $P=Q=B$, $s=(12)$, $u(x)=1+xE_{12}$, $A=1$ and $D=H=T$. The two target blocks have ranks $0$ and $1$, so $t_e=\operatorname{diag}(1,\varpi^{-e})$, $t_eu(x)t_e^{-1}=u(\varpi^ex)$ and $N_e=u(\varpi^{-e}\mathcal O)$.

*The levels.* Since $u(x)u(x')=u(x+x')$ and $\varpi^{-e}\mathcal O$ is an additive group, $N_e$ is closed under products, and the inverse of $u(x)$ is $u(-x)$. For $k=\operatorname{diag}(\alpha,\delta)$ with $\alpha,\delta\in\mathcal O^\times$ one has $ku(x)k^{-1}=u(\alpha x/\delta)$ with $|\alpha/\delta|=1$, so the integral Levi group $T\cap K_0$ normalizes every $N_e$. The element $m_k=\operatorname{diag}(\varpi^{-k},1)$ with $k\ge1$ does not: $m_ku(x)m_k^{-1}=u(\varpi^{-k}x)$, so it carries $N_e$ onto $N_{e+k}$. The levels increase, $N_e\subset N_{e+1}$, and $u(x)$ lies in $N_e$ as soon as $|x|\le q^e$.

*The section.* Let $b=b_{s,K_1,v}$ be the bump of Example 3 at level $J=1$, with cell function $v1_{\varpi\mathcal O}(x)$, and put $f=\pi(u(\varpi^{-3}))b-2b$. Right translation by $B$ preserves $\mathcal I_{Y_1}$ because $Y_1B=Y_1$, so $f\in\mathcal I_{Y_1}$. Since $su(x)u(c)=su(x+c)$, the cell function of $f$ at $1$ is
$$
\phi(x)=v\bigl(1_{-\varpi^{-3}+\varpi\mathcal O}(x)-2\cdot 1_{\varpi\mathcal O}(x)\bigr).
$$
It takes the values $v$, $-2v$ and $0$. Its support consists of two balls of radius $q^{-1}$, one around $0$ and one around $-\varpi^{-3}$. The smallest level containing the support is $N_3$: the far ball is small, but its centre has absolute value $q^3$. Accordingly the level evaluation $\operatorname{ev}_{N_e}(f,1)=\int_{\varpi^{-e}\mathcal O}\phi(x)\,dx$ equals $-2q^{-1}v$ for $e=0,1,2$ and $-q^{-1}v$ for $e\ge3$.

*Moving the base point.* For $t=\operatorname{diag}(t_1,t_2)$ one has $su(x)t=(sts^{-1})\,su(xt_2/t_1)$, so $h_{f,t}(u(x))=\tau(sts^{-1})\phi(xt_2/t_1)$. Its support is $t_1/t_2$ times the support of $\phi$. On the compact group $T\cap K_0$ the support stays inside $\varpi^{-3}\mathcal O$, so the single level $N_3$ serves every base point of $T\cap K_0$. At $m_k$ the support lies in $\varpi^{-3-k}\mathcal O$ and in no smaller ball around $0$. The level evaluations change for the last time at $e=3+k$, and the stable value is $-q^{k/2-1}\chi_2(\varpi)^{-k}v$, as the covariance of Example 6 predicts. No single level serves all of $T$.

*The support fibre and the archive's level.* For $g=t'u(y)\in B$ one has $f(sg)=\tau(st's^{-1})\phi(y)$, so $f(sg)\ne0$ forces $g\in T\,u(\varpi^{-3}\mathcal O)$. Thus $\Lambda_f=u(\varpi^{-3}\mathcal O)$ is a compact subset of $B$ of the kind produced by Proposition 7.3u below. Every element of $\Lambda_f$ and its inverse have entries of absolute value at most $q^3$. The element $m_k$ has entries of absolute value at most $q^k$, and those of $m_k^{-1}$ are at most $1$. Theorem 7.3v below then gives the level $2\cdot3+2k=6+2k$ at $m_k$, and the level $6$ on all of $T\cap K_0$. The factorization behind this level can be seen directly. If $h_{f,m_k}(u(z))\ne0$, then $u(z)m_k=m_k\,u(\varpi^kz)$ with $m_k\in H$ and $u(\varpi^kz)\in\Lambda_f$. The Levi components of the two factors are $m_k$ and $1$, the $A$-component is $1$, and the remaining factor is $m_ku(\varpi^kz)m_k^{-1}=u(z)$. Its entry $z$ has absolute value at most $q^{3+k}$, well below the bound $q^{6+2k}$ used by the archive. The archive's level is not the smallest one, and nothing downstream needs it to be.

*A consumer.* Take $K=N_0=u(\mathcal O)$ in Lemma 7.3p(2), at the base point $m_k$. The conjugate $m_kKm_k^{-1}=u(\varpi^{-k}\mathcal O)$ is the level $N_k$. The average $g=\operatorname{avg}_Kf$ has cell function $\int_{x+\mathcal O}\phi=q^{-1}v\bigl(1_{-\varpi^{-3}+\mathcal O}(x)-2\cdot 1_{\mathcal O}(x)\bigr)$ at $1$. It has the same smallest level $3$ and the same integral $-q^{-1}v$. At $m_k$ the common level of the proof of Lemma 7.3p is $E=\max(3+k,\,3+k,\,k)=3+k$, and the stable values of $f$ and $g$ agree.

**Example 9 (the open $(2,1)$ cell of $\mathrm{GL}_3$: supports along $A$).** Keep the notation of Examples 2 and 4: $P=Q$ of type $(2,1)$, $w=(23)$, $\sigma=\chi\circ\det\boxtimes\eta$ unramified, $n(x,y)=1+xE_{13}+yE_{23}$, $A=\{n(x,0)\}$ and $D=B_2\times\mathrm{GL}_1$. The target blocks have ranks $0$ and $2$, so $t_e=\operatorname{diag}(1,1,\varpi^{-2e})$, $t_en(x,y)t_e^{-1}=n(\varpi^{2e}x,\varpi^{2e}y)$ and $N_e=n(\varpi^{-2e}\mathcal O,\varpi^{-2e}\mathcal O)$. The conjugation weight is $2$, the difference of the two ranks.

*The levels.* Since $n(x,y)n(x',y')=n(x+x',y+y')$ and $n(x,y)^{-1}=n(-x,-y)$, the group $N$ is abelian and each $N_e$ is a subgroup. For $k=\operatorname{diag}(g,c)\in L$ one has $k\,n(x,y)\,k^{-1}=n(x',y')$, where the column $(x',y')$ is $c^{-1}g$ times the column $(x,y)$. If $g\in\mathrm{GL}_2(\mathcal O)$ and $c\in\mathcal O^\times$, the box $(\varpi^{-2e}\mathcal O)^2$ is preserved, so $L\cap K_0$ normalizes $N_e$. Two non-integral elements of $D$ do not. The element $t_\varpi=\operatorname{diag}(1,1,\varpi)$ carries $N_e$ onto $n(\varpi^{-2e-1}\mathcal O,\varpi^{-2e-1}\mathcal O)$, which lies strictly between $N_e$ and $N_{e+1}$ and is not a level. The shear $s_\beta=\operatorname{diag}\Bigl(\begin{pmatrix}1&\beta\\0&1\end{pmatrix},1\Bigr)$ with $|\beta|>1$ carries $n(0,y)$ to $n(\beta y,y)$. An entry bound $|x|,|y|\le q^{e}$ places $n(x,y)$ in $N_e$ because $q^e\le q^{2e}$, so the weight only enlarges the level.

*The section.* Let $f_1=b_{w,K_1,v}$, whose cell function is $v1_{\varpi\mathcal O}(y)$ by Example 4, and put $f=\pi(n(0,\varpi^{-3}))f_1-2f_1$. Since $n(x,y)n(0,c)=n(x,y+c)$, the cell function at $1$ is $h_{f,1}(n(x,y))=\phi(y)$, with the $\phi$ of Example 8 now in the variable $y$. Its support in $N$ is the set of $n(x,y)$ with $y$ in the support of $\phi$, and this set is not compact: with each such $y$ it contains the whole line $A\,n(0,y)$. It is compact modulo $A$. This is why cell support at level $e$ means vanishing off $AN_e$ and not vanishing off $N_e$. Here $AN_e$ is the set of $n(x,y)$ with $y\in\varpi^{-2e}\mathcal O$. The smallest level is therefore $2$, the first $e$ with $2e\ge3$, and $\operatorname{ev}_{N_e}(f,1)=\int_{\varpi^{-2e}\mathcal O}\phi(y)\,dy$ is $-2q^{-1}v$ for $e=0,1$ and $-q^{-1}v$ for $e\ge2$. In the $y$-direction the levels move in steps of two.

*Scaling and shearing the base point.* For $m=\operatorname{diag}(1,1,c)\in D$ one has $n(x,y)m=m\,n(xc,yc)$, $wmw^{-1}=\operatorname{diag}(1,c,1)\in P$ and $\tau(\operatorname{diag}(1,c,1))=|c|^{1/2}\chi(c)$, so $h_{f,m}(n(x,y))=|c|^{1/2}\chi(c)\phi(yc)$. For $c=\varpi^k$ with $k\ge0$ the support requires $y\in\varpi^{-3-k}\mathcal O$, the smallest level is $\lceil(3+k)/2\rceil$, and the stable value is $-q^{k/2-1}\chi(\varpi)^kv$. For the shear, $n(x,y)s_\beta=s_\beta\,n(x-\beta y,y)$ and $ws_\beta w^{-1}=1+\beta E_{13}$ lies in the unipotent radical of $P$, so $h_{f,s_\beta}(n(x,y))=\phi(y)$ and the smallest level is $2$ for every $\beta$.

*The support fibre and the archive's factorization.* By the first step in the proof of Lemma 7.3k, which applies with $J'=J=1$ to this cell by the remark after Lemma 7.3i, $f_1(wg)\ne0$ with $g\in Q$ forces $g\in H(Q\cap K_1)$. Hence $f(wg)\ne0$ forces $g\in H\Lambda_f$ with
$$
\Lambda_f=(Q\cap K_1)\cup(Q\cap K_1)\,n(0,-\varpi^{-3}),
$$
a compact set whose elements and their inverses have entries of absolute value at most $q^3$. For $m=\operatorname{diag}(1,1,\varpi^k)$ and $u=n(x,y)$ with $h_{f,m}(u)\ne0$, one admissible factorization is $um=x_Hl$ with $x_H=m\,n(x\varpi^k,0)\in H$ and $l=n(0,y\varpi^k)\in\Lambda_f$. The Levi components are $m$ and $1$, the $A$-component is $a=n(x,0)$, and the remaining factor $n(0,y)$ lies in the smallest level $N_{\lceil(3+k)/2\rceil}$. For the shear with $|\beta|=q^k$ the same recipe gives $x_H=s_\beta\,n(x-\beta y,0)$ and $l=n(0,y)$. The $A$-component is then $a=n(x-\beta y,0)$, and the remaining factor is $s_\beta n(0,y)s_\beta^{-1}=n(\beta y,y)$. This factor carries the shear: for $y$ in the ball around $-\varpi^{-3}$ it lies in $N_e$ only when $2e\ge3+k$, although the cell support level is $2$ for every $\beta$, because the factorization $n(x,y)=n(x,0)\,n(0,y)$ is also available. The two-sided entry bound of $s_\beta$ is $k$, so the archive's level $2\cdot3+2k$ covers this factor. The decomposition $u=au'$ is not unique, and the level of Theorem 7.3v bounds one particular choice.

**Definitions.** Keep the setting of §7.4.3.3: $G=\mathrm{GL}_n(F)$, $K_0=\mathrm{GL}_n(\mathcal O)$, standard block parabolic subgroups $P=MU$ and $Q=LN$, a permutation matrix $w$, the cell $C_w=PwQ$, and $H=Q\cap w^{-1}Pw=AD$ with $A=N\cap H$ and $D=L\cap H$. Write $r(i)$ for the rank of the target block containing the coordinate $i$, the number of coordinates in the target blocks before it, and recall the torus elements $t_e$ and the levels $N_e=N\cap t_e^{-1}K_0t_e$, the cell functions $h_{f,m}(y)=f(wym)$ on $N$, and cell support at level $e$, which means vanishing off $AN_e$. For an integer $\epsilon\ge0$, a matrix $X$ with entries in $F$ has entry bound $\epsilon$ if $|X_{ij}|\le q^{\epsilon}$ for all $i,j$. The archive's `EntryBound` states this as $\varpi^{\epsilon}X_{ij}\in\mathcal O$. An element $g\in G$ is $\epsilon$-bounded if $g$ and $g^{-1}$ both have entry bound $\epsilon$. Write $\mathrm{pr}_L:Q\to L$ for the Levi projection, which keeps the diagonal blocks and replaces the blocks above them by zero; it is a homomorphism with kernel $N$. For a section $f$, a support fibre is a compact set $\Lambda_f\subset Q$ such that $f(wy)\ne0$ with $y\in Q$ implies $y\in H\Lambda_f$.

**Lemma 7.3s (entry bounds).**

1. If $X$ has entry bound $\epsilon$ and $X'$ has entry bound $\epsilon'$, then $XX'$ has entry bound $\epsilon+\epsilon'$.
2. Every $g\in G$ is $\epsilon$-bounded for some $\epsilon$. For every compact $S\subset G$ there is one $\epsilon$ such that every element of $S$ is $\epsilon$-bounded.
3. If $y\in Q$ has entry bound $\epsilon$, so does $\mathrm{pr}_L(y)$.

*Proof.* (1) Each entry of $XX'$ is a finite sum of products $X_{ik}X'_{kj}$, each of absolute value at most $q^{\epsilon+\epsilon'}$, and the absolute value is ultrametric. (2) Let $U_\epsilon$ be the set of $g\in G$ with entry bound $\epsilon$. It is open, because $\mathcal O$ is open in $F$ and the entries are continuous functions on $G$. The sets $U_\epsilon$ increase with $\epsilon$, and they cover $G$ because the finitely many entries of any $g$ have finite absolute values. A compact set covered by an increasing sequence of open sets lies in one of them. Apply this to $S\cup S^{-1}$, which is compact as the union of $S$ with its image under the continuous inversion. The first statement is the case $S=\{g\}$. (3) The entries of $\mathrm{pr}_L(y)$ are entries of $y$ or zero. $\square$

Part (2) is the first place where a statement that holds point by point is made uniform, and compactness is exactly what it uses. The closed set of the matrices $m_k=\operatorname{diag}(\varpi^{-k},1)$, $k\ge0$, in $\mathrm{GL}_2(F)$ is not compact, and $m_k$ is $k$-bounded and not $(k-1)$-bounded.

**Lemma 7.3t (the levels).** Let $e\ge0$.

1. For $u\in N$, $(t_eut_e^{-1})_{ij}=\varpi^{e(r(j)-r(i))}u_{ij}$. Hence $N_e$ consists of the $u\in N$ whose entries joining target blocks of ranks $r<r'$ lie in $\varpi^{-e(r'-r)}\mathcal O$.
2. $N_e$ is a compact open subgroup of $N$, $N_e\subset N_{e'}$ for $e\le e'$, and $N$ is the union of the $N_e$.
3. If $u\in N$ is $\epsilon$-bounded, then $u\in N_\epsilon$.
4. Every $k\in L\cap K_0$ normalizes $N_e$.
5. Every compact subset of $N$ lies in some $N_e$. In particular this holds for every finite subset of $N$, every compact subgroup $K\subset N$ and every conjugate $mKm^{-1}$ with $m\in L$. If $A'\subset N$ is a closed subgroup, the groups $A'\cap N_e$ are compact open subgroups of $A'$, and every finite subset of $A'$ lies in one of them.

*Proof.* (1) The matrix $t_e$ is diagonal with entries $\varpi^{-er(i)}$, which gives the formula. An element of $N$ is the identity on the diagonal blocks and zero below them, and so is its conjugate by $t_e$. Integrality of $t_eut_e^{-1}$ is therefore the stated condition on the entries above the diagonal blocks. The inverse of $t_eut_e^{-1}$ is then integral too, since a unipotent matrix with integral entries has determinant $1$ and an integral adjugate. (2) $N_e$ is the intersection of the subgroups $N$ and $t_e^{-1}K_0t_e$. It is open in $N$ because $K_0$ is open and conjugation is a homeomorphism, and compact because $N$ is closed and $t_e^{-1}K_0t_e$ is compact. For $e\le e'$ and $r<r'$ one has $\varpi^{-e(r'-r)}\mathcal O\subset\varpi^{-e'(r'-r)}\mathcal O$. The union is $N$ by (3) and Lemma 7.3s(2) applied to a single element. (3) If $r<r'$ are the ranks of two target blocks, then $r'-r\ge1$, because the rank of a block counts the coordinates of the blocks before it. So $q^{\epsilon}\le q^{\epsilon(r'-r)}$ and (1) applies. (4) The matrix $t_e$ is a scalar on each target block, so it commutes with $L$. Hence $t_e(kuk^{-1})t_e^{-1}=k(t_eut_e^{-1})k^{-1}\in K_0$, and $kuk^{-1}\in N$ because $L$ normalizes $N$. (5) By Lemma 7.3s(2) the elements of a compact $S\subset N$ are $\epsilon$-bounded for one $\epsilon$, and (3) gives $S\subset N_\epsilon$. Finite sets are compact. The conjugate $mKm^{-1}$ is compact as a continuous image of $K$, and it lies in $N$ because $L$ normalizes $N$. For a closed subgroup $A'$, the group $A'\cap N_e$ is closed in the compact group $N_e$ and open in $A'$, and a finite subset of $A'$ lies in some $N_e$. $\square$

The archive proves (3) from bounds on both $u$ and $u^{-1}$. The proof above needs only the bound on $u$, because the inverse condition in (1) is automatic. Part (4) is where "integral" matters. Examples 8 and 9 show non-integral Levi elements that move $N_e$ onto a larger level or onto a box that is not a level.

**Proposition 7.3u (compact support fibres).** Let $Y\subset G$ be open, with the closure of $C_w$ meeting $Y$ exactly in $C_w$, and let $f\in\mathcal I_Y$. Then $f$ has a support fibre: there is a compact set $\Lambda_f\subset Q$ such that $f(wq)\ne0$ for $q\in Q$ implies $q\in H\Lambda_f$.

The proof uses two named inputs. The first is the Iwasawa decomposition $G=PK_0$, supplied by [§7.4.3.23](#74323-from-an-integral-lattice-basis-to-ordered-iwasawa-decomposition). The second is the openness of the orbit map $P\times Q\to C_w$, $(p,q)\mapsto pwq$, onto a locally closed double coset. The archive derives the second from Mathlib's open mapping theorem for transitive actions of $\sigma$-compact groups on Baire spaces; a locally closed double coset is locally compact, hence a Baire space.

*Proof.* *Step 1 (the support is clopen and lies in $Y$).* The section $f$ is right invariant under an open subgroup $U'$, so it is constant on each coset $gU'$. Both the set where $f\ne0$ and the set where $f=0$ are unions of such cosets, so the support is open and closed. It lies in $Y$ because $f$ vanishes off $Y$.

*Step 2 (a compact piece of the cell).* The set $K_c=K_0\cap\{f\ne0\}\cap\overline{C_w}$ is closed in $K_0$, hence compact, and $K_c\subset\overline{C_w}\cap Y=C_w$. The cell is locally closed, being the intersection of the open set $Y$ with the closed set $\overline{C_w}$.

*Step 3 (local factorization).* Fix a compact neighbourhood $\Omega$ of $1$ in $G$. Let $c\in C_w$. Openness of the orbit map, applied with base point $c$, gives a neighbourhood $V_c$ of $c$ such that every $z\in V_c\cap C_w$ can be written $z=pcq$ with $p\in P$ and $q\in Q\cap\Omega$. This is a pointwise statement: the neighbourhood depends on $c$.

*Step 4 (uniform factorization).* Cover $K_c$ by finitely many $V_{c_1},\dots,V_{c_r}$ and write $c_i=p_iwq_i$ with $p_i\in P$ and $q_i\in Q$. The set $\Lambda=\bigcup_iq_i(Q\cap\Omega)$ is a compact subset of $Q$. Every $z\in K_c$ has the form $p\,w\,l$ with $p\in P$ and $l\in\Lambda$: if $z\in V_{c_i}$, then $z=pc_iq=(pp_i)\,w\,(q_iq)$. Compactness of $K_c$ turns the local factorizations into one compact set.

*Step 5 (from $K_c$ to all of $wQ$).* Let $q\in Q$ with $f(wq)\ne0$. By the Iwasawa decomposition, $wq=pk$ with $p\in P$ and $k\in K_0$. Covariance gives $f(wq)=\tau(p)f(k)$, so $f(k)\ne0$, and $k=p^{-1}wq$ lies in $C_w$. Hence $k\in K_c$ and $k=p'wl$ with $p'\in P$ and $l\in\Lambda$. Put $x=ql^{-1}\in Q$. Then
$$
wxw^{-1}=wql^{-1}w^{-1}=pkl^{-1}w^{-1}=pp'\in P,
$$
so $x\in H$ and $q=xl$. Take $\Lambda_f=\Lambda$. $\square$

The hypothesis on $Y$ is used only in Step 2. It puts the compact set $K_c$ inside the cell, where the orbit map can be inverted locally. Without it, $K_c$ could contain points of $\overline{C_w}$ outside $C_w$; such points are not of the form $pwl$ at all, and Step 4 fails.

**Theorem 7.3v (cell-support levels: pointwise, uniform, common).** Let $Y$ be an open set with $\overline{C_w}\cap Y=C_w$, let $f\in\mathcal I_Y$, and let $\Lambda_f$ be a support fibre of $f$. Choose $\epsilon_f$ such that every element of $\Lambda_f$ is $\epsilon_f$-bounded, which is possible by Lemma 7.3s(2).

1. Let $m\in L$ be $\epsilon_m$-bounded. If $u\in N$ and $f(wum)\ne0$, then $u=au'$ with $a\in A$ and $u'\in N_{2\epsilon_f+2\epsilon_m}$. In particular $h_{f,m}$ has cell support at level $2\epsilon_f+2\epsilon_m$.
2. (Pointwise.) For every $m\in L$ there is a level at which $h_{f,m}$ has cell support.
3. (Uniform on bounded sets.) Let $M\subset L$ be a set of base points that are all $\epsilon_M$-bounded for one $\epsilon_M$. Then the single level $2\epsilon_f+2\epsilon_M$ serves every $m\in M$. This applies to every compact $M\subset L$, and on $M=L\cap K_0$ the level $2\epsilon_f$ serves.
4. (Common levels.) Given finitely many sections $f_1,\dots,f_r\in\mathcal I_Y$, finitely many base points $m_1,\dots,m_s\in L$ and finitely many compact subgroups $K'_1,\dots,K'_t\subset N$, there is one $E$ such that every $h_{f_i,m_j}$ has cell support at level $E$ and every $m_jK'_lm_j^{-1}$ lies in $N_E$. Every $E'\ge E$ has the same property.
5. (No uniformity on $L$.) In general no single level serves all $m\in L$.

*Proof.* (1) Since $um\in Q$ and $f(w\cdot um)\ne0$, the support fibre gives $um=xl$ with $x\in H$ and $l\in\Lambda_f$. The projection $\mathrm{pr}_L$ kills $u$ and fixes $m$, so $m=\mathrm{pr}_L(x)\,\mathrm{pr}_L(l)$, that is, $\mathrm{pr}_L(x)=m\,\mathrm{pr}_L(l)^{-1}$. Put
$$
a=x\,\mathrm{pr}_L(x)^{-1},\qquad u'=\mathrm{pr}_L(x)\,l\,m^{-1}.
$$
Then $au'=xlm^{-1}=u$. The element $a$ lies in $N$, since its Levi projection is $1$. It also lies in $w^{-1}Pw$. Indeed, $w^{-1}Pw$ is the block upper group for the labels of $P$ transported by $w$, so it is defined by the vanishing of certain entries. The element $x$ satisfies these vanishing conditions, and so does $\mathrm{pr}_L(x)$, whose entries are entries of $x$ or zero. Hence $a\in N\cap w^{-1}Pw=A$, and $u'=a^{-1}u\in N$. Substituting for $\mathrm{pr}_L(x)$,
$$
u'=m\,\mathrm{pr}_L(l)^{-1}\,l\,m^{-1},\qquad u'^{-1}=m\,l^{-1}\,\mathrm{pr}_L(l)\,m^{-1}.
$$
Here $m$ and $m^{-1}$ have entry bound $\epsilon_m$, and $l$ and $l^{-1}$ have entry bound $\epsilon_f$. By Lemma 7.3s(3), $\mathrm{pr}_L(l)$ and $\mathrm{pr}_L(l)^{-1}=\mathrm{pr}_L(l^{-1})$ have entry bound $\epsilon_f$. By Lemma 7.3s(1), $u'$ and $u'^{-1}$ have entry bound $\epsilon_m+\epsilon_f+\epsilon_f+\epsilon_m$, and Lemma 7.3t(3) gives $u'\in N_{2\epsilon_f+2\epsilon_m}$.

(2) Proposition 7.3u gives $\Lambda_f$. Lemma 7.3s(2) gives $\epsilon_f$, and, for $S=\{m\}$, a bound $\epsilon_m$. Now apply (1).

(3) In (1) the level depends on $m$ only through $\epsilon_m$. A compact $M$ is $\epsilon_M$-bounded for one $\epsilon_M$ by Lemma 7.3s(2), and an integral matrix with integral inverse is $0$-bounded.

(4) Take the maximum of the finitely many levels from (2) and of the levels that Lemma 7.3t(5) provides for the compact sets $m_jK'_lm_j^{-1}$. Cell support at level $e$ implies cell support at every level $e'\ge e$, because $AN_e\subset AN_{e'}$ by Lemma 7.3t(2).

(5) In Example 8 the smallest level at $m_k$ is $3+k$. $\square$

The archive's statement is (2): `exists_unipotentCompactG_support`, repackaged as `exists_cellSupp`. Its level is $\epsilon_m+\epsilon_f+\epsilon_f+\epsilon_m$, the sum in (1). Part (4) for two sections at one base point is `exists_cellSupp_pair`. Part (3) is not stated in the archive. It is read off from the proof of (1), and no consumer uses it.

**How the consumers choose their levels.** Each consumer in §§7.4.3.3–7.4.3.4 takes its level from the statements above in one of three ways: at a single base point, as a maximum over finitely many objects, or with the normalization of Lemma 7.3t(4).

- *The cell map.* The eventual value $J_wf(m)$ exists because a support level $e_0$ at $m$ exists by (2), and the level evaluations at $m$ agree from $e_0$ on (`exists_cellEv_eventually`, `cellEv_eq_of_le`). For this reason $J_wf(m)$ is defined one base point at a time, as an eventual value, rather than through one level for all $m$. Example 8 shows that such a level would not exist.
- *Linearity.* The additivity of $J_w$ uses one level for $f$ and $g$ at the same base point, from (4).
- *Covariance under $D$.* The proof of $J_wf(dm)=\lambda(d)\overline\theta(d)J_wf(m)$ uses support levels at $m$ and at $dm$. Conjugation by $d$ carries $N_{e}$ to a compact open subgroup that is in general not a level, as $t_\varpi$ and $s_\beta$ in Example 9 show; Lemma 7.3t(5) puts it back into a level, and the maximum is taken.
- *Lemma 7.3p(2).* The proof takes a common support level $e$ of $f$ and $\operatorname{avg}_Kf$ at $m$ and a level $e_2$ with $mKm^{-1}\subset N_{e_2}$, and works at $E=\max(e,e_2)$. The base point $m$ need not be integral: only compactness of $mKm^{-1}$ is used, not normalization.
- *Lemma 7.3p(3).* A vanishing coinvariant class is a finite combination of relations, and the finitely many elements of $N$ in these relations lie in one compact open subgroup of $N$, by Lemma 7.3t(5) for finite sets (`exists_compactOpen_unipotentRadical`).
- *Lemma 7.3m.* The finitely many relation elements of $A$ lie in a compact open subgroup of $A$, by the last part of Lemma 7.3t(5). That subgroup lies in a level by the first part, and the maximum with the support level at the base point is taken.
- *Theorem 7.3n.* This is the one place where a level must serve infinitely many base points, and part (3) is not used. The proof takes the maximum $E$ of the levels at the finitely many $t\in T$. It then uses that every $k\in L\cap K_0$ normalizes $N_E$, which propagates the vanishing on $wNt$ to $wNtk$, and left covariance handles the factor in $D$.
- *Lemma 7.3k and the converse in Theorem 7.3n.* The bump supplier calls (2) at the base point under consideration and at $1$. The converse, that a section vanishing on $C_w$ has $J_w=0$, calls (2) once.
- *Proposition 7.3g.* The textbook proof in §7.4.3.2 places the union of the $S$-conjugates of a compact subgroup inside one level. That union is compact, as the image of $S\times K$ under conjugation, so this is Lemma 7.3t(5).

**Spherical sections.** The spherical section $f_0$ with $f_0(1)=v\ne0$ is the bump $b_{w,K_0,v}$ of level $0$. Its tube $PwK_0$ is all of $G$ by the Iwasawa decomposition, and $f_0(pk)=\tau(p)v$ vanishes nowhere. Hence $f_0\in\mathcal I_Y$ only for $Y=G$. Proposition 7.3u and Theorem 7.3v apply to $f_0$ exactly when $C_w$ is closed in $G$, that is, for the last cell of a height enumeration. In both examples that cell is $P$, with $w=1$ and $A=N$, and level $0$ serves every base point. For every other cell the hypothesis $f\in\mathcal I_Y$ fails. The proof then breaks at Step 2 of Proposition 7.3u: the compact set $K_0\cap\overline{C_w}$ contains points of smaller cells, such as $1\in\overline{BsB}$, and Step 3 says nothing at such points. The conclusion fails as well. By Example 5 the cell functions $f_0(su(x))=|x|^{-1}\chi_1(x)^{-1}\chi_2(x)v$ for $|x|>1$ on $\mathrm{GL}_2$ and $f_0(wn(x,y))=|y|^{-3/2}\chi(y)^{-1}\eta(y)v$ for $|y|>1$ on the $(2,1)$ cell of $\mathrm{GL}_3$ are nonzero at every point, so they vanish off no $AN_e$. Decay is no substitute. The $\mathrm{GL}_3$ cell function is integrable in $y$, yet its level evaluations never stabilize, because the archive's cell map needs vanishing off a level and not smallness. Cutting $f_0$ to a tube $PwK_J$ with $J\ge1$ gives the bump $b_{w,K_J,v}$, which lies in $\mathcal I_Y$ and has support level $0$ in both examples. The cut changes the class in $r_Q(I)$, so statements about $f_0$ itself pass through the filtration of Theorem 7.3q, where the image of its class in the top quotient is nonzero (Example 6).

**Notes on the proofs and their use.** *Where the topology is.* Everything above except two inputs is elementary and read in full: entry bounds, levels, the compact piece $K_c$ with its finite subcover, and the factorization $u=au'$. The two named inputs are the Iwasawa decomposition and the openness of the orbit map, a Baire category argument. Both are classical and enter only through Proposition 7.3u.

*Pointwise and uniform.* Uniformity is obtained in three places. Lemma 7.3s(2) uses an increasing open cover of a compact set. Step 4 of Proposition 7.3u uses a finite subcover of $K_c$. Theorem 7.3v(4) and the proof of Theorem 7.3n take maxima over finite sets. The archive never takes a cell-support level that is uniform over infinitely many base points; in Theorem 7.3n the passage from finitely many base points to all of them goes through the normalization of Lemma 7.3t(4). Theorem 7.3v(3) shows that it could do so on bounded sets, and Example 8 shows that it could not do so on all of $L$. The levels produced are not the smallest ones (Examples 8 and 9), and since cell support persists to larger levels, this costs nothing.

*Comparison with the classical setting.* Bernstein and Zelevinsky call an $l$-group $U$ a limit of compact subgroups if every compact subset of $U$ lies in a compact subgroup (1.9, p. 445). This is Lemma 7.3t(5) for the unipotent radical. It is the condition under which their Proposition 1.9(a) makes the Jacquet functor exact, and it is part of hypothesis 5.1(2) of the geometric lemma (p. 459). Their statements about orbits come from §§1.5–1.6 of their 1976 survey. An $l$-group that is countable at infinity and acts with finitely many orbits has an open orbit, and the orbit map onto it from any of its points is open; the proof is a Baire category argument. For a transitive action, the induced map from the quotient by a stabilizer is a homeomorphism (1.6). They use this for the numbering of the orbits in 5.1(3) (p. 460) and for the homeomorphism of an orbit with a quotient space in 5.14 (p. 464). [Paper] [Bernstein–Zelevinsky 1977, pp. 445, 459–460, 464](https://www.numdam.org/item/ASENS_1977_4_10_4_441_0/) [Paper] [Bernstein–Zelevinsky 1976, §§1.5–1.6, pp. 10–11 of the Russian original](https://www.mathnet.ru/eng/rm3720) The archive's `isOpenMap_doubleCoset` is the corresponding statement for the action of $P\times Q$ on one double coset. The archive's eventual-value cell map needs a support level for each cell function, and Proposition 7.3u and Theorem 7.3v supply it. Bernstein and Zelevinsky instead apply the exact Jacquet functor to the spaces of sections supported on open unions (5.3, p. 461).

*Use and attribution.* The level supplies feed the bump and kernel suppliers of §7.4.3.3 and the descent and graded map of §7.4.3.4, and through them the filtration field of the package $h_G$ that the split theta argument passes to `Mix.top`. The proofs are the archive authors' (Alpöge with Claude). The statements, the textbook proofs, Examples 8 and 9, the consumer analysis and the comparison are this book's, and part (3) of Theorem 7.3v is this book's reading of the archive proof. The read tags are recorded in §7.6.1 under the [level and support supply](#level-and-support-supply-for-theorem-73v). The Mathlib open mapping theorem `isOpenMap_smul_of_sigmaCompact` remains a named input. [§7.4.3.23](#74323-from-an-integral-lattice-basis-to-ordered-iwasawa-decomposition) follows the production proof of `exists_blockUpper_mul_integralGL`.

#### 7.4.3.6 Composition factors of a cell module

Theorem 7.3r decomposes the normalized Jacquet module $r_Q(i_P\sigma)$ along a finite filtration indexed by size matrices $b$ and identifies each graded piece with the cell module $\operatorname{cellFunctor}_{f,g}(\sigma)=\operatorname{relInd}_g(\operatorname{relJac}_f(\sigma)\circ\mathrm{swap}_c)$. For the split theta consumers, `Mix.cellone` and `exists_cell_of_isSubquotient`, this identification is only half of the geometric lemma. When $M=\prod_{i=1}^r\mathrm{GL}_{m_i}(F)$ and $\sigma=\bigotimes_{i=1}^r\rho_i$ is an exterior tensor product of smooth representations $\rho_i$ of finite length—even when each $\rho_i$ is irreducible—the normalized row Jacquet module $A_i=r_{f_i}(\rho_i)$ for the $i$-th row refinement $(b_{i1},\dots,b_{is})$ has finite length under Bernstein–Zelevinsky finiteness, but it need not be semisimple; and if some $\rho_i$ is itself a non-split finite-length extension, non-semisimplicity is present before taking coinvariants. One cannot split $A_i$ into a direct sum of irreducibles and commute a direct sum through exterior tensor products and column parabolic induction. Instead, the archive passes to multiplicities in $\mathbb N_\infty=\mathbb N\cup\{\infty\}$ and peels one composition series at a time. Four ingredients carry the proof, read here from `JhMultSubAddQuot.lean`, `PiTensorSmoothRepsExactEachFactor.lean`, `PiTensorDoublyIndexedSwapBlocksEquiv.lean`, `JordanHolderMultNormalisedInductionExact.lean` (with `SmIndCoinvariants.lean`, `InductionContragredient.lean` and `IwahoriProjSurjective.lean`), `AdditiveFamilyFunctionDeterminedConstituents.lean` and `GeometricLemmaCellSemisimplificationGL.lean`: an $\mathbb N_\infty$-valued extended multiplicity that is additive on every short exact sequence without assuming finite length (which also supplies the exact multiplicity convention of Theorem 7.3r); factorwise exactness of exterior tensor products, block swapping on doubly indexed tensors, and exactness of normalized column induction; an inductive expansion of any coordinatewise exact-additive $\mathbb N_\infty$-valued functional on finite-length tuples; and the reindexing of row-Levi irreducibles as exterior tensors of block irreducibles.

**Example 10 (two single blocks in $\mathrm{GL}_2$: a non-split self-extension on the torus).** Let $P=B=TU$ be the upper triangular Borel subgroup of $G=\mathrm{GL}_2(F)$, with two $1\times 1$ blocks ($m_1=m_2=1$) and $M=T=F^\times\times F^\times$. Write $v_F:F^\times\to\mathbb Z$ for the normalized valuation with $v_F(\varpi)=1$ and $v_F(\mathcal O^\times)=0$. Given smooth characters $\chi_1,\chi_2:F^\times\to\mathbb C^\times$, define a two-dimensional representation $E_{\chi_1}$ of $\mathrm{GL}_1(F)=F^\times$ on $\mathbb C^2$ by
$$
E_{\chi_1}(a)=\chi_1(a)\begin{pmatrix}1&v_F(a)\\0&1\end{pmatrix},\qquad a\in F^\times .
$$
Because $v_F(ab)=v_F(a)+v_F(b)$, this is a group homomorphism, and because $\ker\chi_1\cap\mathcal O^\times$ is an open subgroup of $F^\times$ on which both $\chi_1(a)=1$ and $v_F(a)=0$, every vector of $\mathbb C^2$ has an open stabilizer, so $E_{\chi_1}$ is smooth. A vector $(c_1,c_2)^\top$ with $c_2\ne 0$ is sent by $\varpi$ to $\chi_1(\varpi)(c_1+c_2,c_2)^\top$, which is not proportional to $(c_1,c_2)^\top$; hence $\mathbb Ce_1$ is the unique proper nonzero $F^\times$-invariant subspace, giving a non-split short exact sequence
$$
0\longrightarrow\chi_1\longrightarrow E_{\chi_1}\longrightarrow\chi_1\longrightarrow 0
$$
of smooth representations of finite length $2$. Its constituent multiplicities are $m(\chi_1,E_{\chi_1})=2$ and $m(\psi,E_{\chi_1})=0$ for every smooth character $\psi\ne\chi_1$. Put $\sigma=E_{\chi_1}\boxtimes\chi_2$ on $T$, a non-semisimple smooth representation of length $2$. Recall that $\mathrm{GL}_0(F)$ is the trivial group, with unique smooth irreducible representation class $\mathbf{1}_0$ (`IrrRep.det (Fin 0) 1`, `ExistsCellOfIsSubquotient.lean:145`). We compute every constituent multiplicity of $r_Q(i_B^G\sigma)$ for $Q=G$ and for $Q=B$.

*(a) One target block, $Q=G$ (infinite-dimensional induced constituents).* Here $L=G$, $r_G$ is the identity functor, and there is a single size matrix $b=\binom{1}{1}$, whose cell module is $i_B^G(E_{\chi_1}\boxtimes\chi_2)$ itself. Both row refinements are trivial ($1=1$), so $A_1=E_{\chi_1}$ and $A_2=\chi_2$. The finite support set $T\subset\mathrm{IrrCl}(\mathrm{GL}_1(F))^2$ of Theorem 7.3z consists of the single pair $s=(\chi_1,\chi_2)$, with row-multiplicity product
$$
m(\chi_1,E_{\chi_1})\,m(\chi_2,\chi_2)=2\cdot 1=2 .
$$
The single column induction is the normalized parabolic product $\chi_1\times\chi_2=i_B^G(\chi_1\boxtimes\chi_2)$. Specialize first to the reducible point $\chi_1=\chi|\cdot|^{1/2}$, $\chi_2=\chi|\cdot|^{-1/2}$ for a smooth character $\chi$. By Proposition 1.11(b) of Zelevinsky (1980, p. 175), $\chi|\cdot|^{1/2}\times\chi|\cdot|^{-1/2}$ has length $2$: its unique proper subrepresentation is the twisted Steinberg representation $\chi\,\mathrm{St}_2$, with $r_B(\chi\,\mathrm{St}_2)=\chi|\cdot|^{1/2}\boxtimes\chi|\cdot|^{-1/2}$, and its quotient is the determinant character $\chi\circ\det$, with $r_B(\chi\circ\det)=\chi|\cdot|^{-1/2}\boxtimes\chi|\cdot|^{1/2}$ (`nonempty_jac_det_equiv`, `ExistsCellOfIsSubquotient.lean:321`). In the column factor $\chi_1\times\chi_2$, both $\chi\,\mathrm{St}_2$ and $\chi\circ\det$ therefore have multiplicity $1$, and every other irreducible $\tau$ of $\mathrm{GL}_2(F)$ has multiplicity $0$. Multiplying by the row product $2$ gives all constituent multiplicities of the infinite-dimensional representation $i_B^G(E_{\chi|\cdot|^{1/2}}\boxtimes\chi|\cdot|^{-1/2})$:
$$
m\bigl(\chi\,\mathrm{St}_2,\,i_B^G\sigma\bigr)=2\cdot 1=2,\qquad
m\bigl(\chi\circ\det,\,i_B^G\sigma\bigr)=2\cdot 1=2,
$$
and $m(\tau,i_B^G\sigma)=0$ for every other irreducible $\tau$ of $\mathrm{GL}_2(F)$, of total length $4$. When instead $\chi_1\chi_2^{-1}\ne|\cdot|^{\pm 1}$, the product $\chi_1\times\chi_2$ is irreducible, so $m(\chi_1\times\chi_2,i_B^G\sigma)=2\cdot 1=2$ and $m(\tau,i_B^G\sigma)=0$ for all $\tau\not\simeq\chi_1\times\chi_2$.

*(b) Two target blocks, $Q=B$ (open and closed cells).* Now $L=T$ and `SizeMatrix((1,1),(1,1))` consists of $b_{\mathrm{op}}=\begin{pmatrix}0&1\\1&0\end{pmatrix}$ ($w=(12)$) and $b_{\mathrm{id}}=\begin{pmatrix}1&0\\0&1\end{pmatrix}$ ($w=1$). On $b_{\mathrm{op}}$, the row refinements $(0,1)$ and $(1,0)$ give $A_1\simeq\mathbf{1}_0\boxtimes E_{\chi_1}$ and $A_2\simeq\chi_2\boxtimes\mathbf{1}_0$; the support $T_{\mathrm{op}}$ has the single $2\times 2$ array $s_{\mathrm{op}}=\begin{pmatrix}\mathbf{1}_0&\chi_1\\ \chi_2&\mathbf{1}_0\end{pmatrix}$ with row-multiplicity product $2\cdot 1=2$, and the two size-$1$ column inductions produce $\chi_2\boxtimes\chi_1$, so the open cell contributes $2$ to $\chi_2\boxtimes\chi_1$ and $0$ to every other character of $T$ (indeed the open-cell module is $\chi_2\boxtimes E_{\chi_1}$). On $b_{\mathrm{id}}$, the support $T_{\mathrm{id}}$ has the single array $s_{\mathrm{id}}=\begin{pmatrix}\chi_1&\mathbf{1}_0\\ \mathbf{1}_0&\chi_2\end{pmatrix}$ with row product $2\cdot 1=2$ and column product $\chi_1\boxtimes\chi_2$, contributing $2$ to $\chi_1\boxtimes\chi_2$ and $0$ elsewhere (the closed-cell module is $E_{\chi_1}\boxtimes\chi_2$). Summing over the two cells by Theorem 7.3r: if $\chi_1\ne\chi_2$, then
$$
m\bigl(\chi_2\boxtimes\chi_1,\,r_B(i_B\sigma)\bigr)=2+0=2,\qquad
m\bigl(\chi_1\boxtimes\chi_2,\,r_B(i_B\sigma)\bigr)=0+2=2,
$$
and $m(\tau,r_B(i_B\sigma))=0$ for all other $\tau\in\mathrm{Irr}(T)$—which at $\chi_1=\chi|\cdot|^{1/2}$, $\chi_2=\chi|\cdot|^{-1/2}$ matches applying the exact functor $r_B$ to $2[\chi\,\mathrm{St}_2]+2[\chi\circ\det]$ from (a). If $\chi_1=\chi_2=\chi$, the two cells land on the same character and add: $m(\chi\boxtimes\chi,r_B(i_B(E_\chi\boxtimes\chi)))=2+2=4$, with $0$ for every $\tau\ne\chi\boxtimes\chi$.

**Example 11 (type $(2,1)$ in $\mathrm{GL}_3$: an infinite-dimensional non-semisimple input).** Let $P=Q$ be the standard upper parabolic of type $(2,1)$ in $\mathrm{GL}_3(F)$, so $M=L=\mathrm{GL}_2(F)\times\mathrm{GL}_1(F)$, as in Examples 2, 4 and 9. Fix a smooth character $\chi$ of $F^\times$, let
$$
\pi_+=\chi|\cdot|^{1/2}\times\chi|\cdot|^{-1/2}=i_{B_2}^{\mathrm{GL}_2}\bigl(\chi|\cdot|^{1/2}\boxtimes\chi|\cdot|^{-1/2}\bigr)
$$
be the reducible length-$2$ representation $0\to\chi\,\mathrm{St}_2\to\pi_+\to\chi\circ\det\to 0$ on $\mathrm{GL}_2(F)$, and set $\sigma=\pi_+\boxtimes\eta$ on $M$ with $\eta=\chi|\cdot|^e$ ($e\in\mathbb Q$). Unlike $\chi\circ\det\boxtimes\eta$ in Example 2, $\sigma$ is infinite-dimensional and non-semisimple of length $2$, so vector-space dimension is infinite on almost every piece; Theorems 7.3r and 7.3z track the exact constituent multiplicities on $L=\mathrm{GL}_2(F)\times\mathrm{GL}_1(F)$ across the two matrices of `SizeMatrix((2,1),(2,1))`.

*Closed cell $b_{\mathrm{id}}=\begin{pmatrix}2&0\\0&1\end{pmatrix}$ ($w=1$).* Neither block is refined: $A_1\simeq\pi_+\boxtimes\mathbf{1}_0$ on $\mathrm{GL}_2\times\mathrm{GL}_0$ has the two constituents $(\chi\,\mathrm{St}_2)\boxtimes\mathbf{1}_0$ (multiplicity $1$) and $(\chi\circ\det)\boxtimes\mathbf{1}_0$ (multiplicity $1$), and $A_2\simeq\mathbf{1}_0\boxtimes\eta$ has the single constituent $\mathbf{1}_0\boxtimes\eta$ (multiplicity $1$). Thus $T_{\mathrm{id}}$ consists of the two $2\times 2$ arrays
$$
s_{\mathrm{id}}^{(1)}=\begin{pmatrix}\chi\,\mathrm{St}_2&\mathbf{1}_0\\ \mathbf{1}_0&\eta\end{pmatrix},\qquad
s_{\mathrm{id}}^{(2)}=\begin{pmatrix}\chi\circ\det&\mathbf{1}_0\\ \mathbf{1}_0&\eta\end{pmatrix},
$$
each with row-multiplicity product $1\cdot 1=1$. Both column inductions are trivial ($2+0=2$ and $0+1=1$), so the closed cell contributes multiplicity $1$ to $(\chi\,\mathrm{St}_2)\boxtimes\eta$, multiplicity $1$ to $(\chi\circ\det)\boxtimes\eta$, and $0$ to every other irreducible of $L$.

*Open cell $b_{\mathrm{op}}=\begin{pmatrix}1&1\\1&0\end{pmatrix}$ ($w=(23)$).* Row $1$ refines $\mathrm{GL}_2$ into $(1,1)$, so $A_1=r_{B_2}(\pi_+)$. By Example 6 (§7.4.3.4), $r_{B_2}(\pi_+)$ has length $2$ with constituents $\chi|\cdot|^{1/2}\boxtimes\chi|\cdot|^{-1/2}$ and $\chi|\cdot|^{-1/2}\boxtimes\chi|\cdot|^{1/2}$, each of row multiplicity $1$. Row $2$ refines $\mathrm{GL}_1$ into $(1,0)$, so $A_2\simeq\eta\boxtimes\mathbf{1}_0$ with row multiplicity $1$. Hence $T_{\mathrm{op}}$ consists of two $2\times 2$ arrays,
$$
s_{\mathrm{op}}^{(1)}=\begin{pmatrix}\chi|\cdot|^{1/2}&\chi|\cdot|^{-1/2}\\ \eta&\mathbf{1}_0\end{pmatrix},\qquad
s_{\mathrm{op}}^{(2)}=\begin{pmatrix}\chi|\cdot|^{-1/2}&\chi|\cdot|^{1/2}\\ \eta&\mathbf{1}_0\end{pmatrix},
$$
each with row-multiplicity product $1\cdot 1=1$. Reading down the columns, $s_{\mathrm{op}}^{(1)}$ induces to $(\chi|\cdot|^{1/2}\times\eta)\boxtimes\chi|\cdot|^{-1/2}$ on $\mathrm{GL}_2\times\mathrm{GL}_1$, and $s_{\mathrm{op}}^{(2)}$ induces to $(\chi|\cdot|^{-1/2}\times\eta)\boxtimes\chi|\cdot|^{1/2}$. Whether these column products reduce, and whether they collide with $b_{\mathrm{id}}$, depends on $e$:

1. *Linked exponent $\eta=\chi|\cdot|^{3/2}$ ($e=3/2$).* In $s_{\mathrm{op}}^{(1)}$, $\chi|\cdot|^{1/2}\times\chi|\cdot|^{3/2}$ has exponent difference $-1$, so by Proposition 1.11(b) of Zelevinsky (1980) it has length $2$ with subrepresentation $(\chi|\cdot|)\circ\det$ (column multiplicity $1$) and quotient $\chi|\cdot|\,\mathrm{St}_2$ (column multiplicity $1$). In $s_{\mathrm{op}}^{(2)}$, $\chi|\cdot|^{-1/2}\times\chi|\cdot|^{3/2}$ has exponent difference $-2\ne\pm 1$, so it is an irreducible principal series (column multiplicity $1$). Adding the closed cell gives five distinct irreducible constituents of $r_Q(i_P(\pi_+\boxtimes\chi|\cdot|^{3/2}))$, each with multiplicity $1$ and all others $0$ (total length $5$): $\bigl((\chi|\cdot|)\circ\det\bigr)\boxtimes\chi|\cdot|^{-1/2}$, $\bigl(\chi|\cdot|\,\mathrm{St}_2\bigr)\boxtimes\chi|\cdot|^{-1/2}$ and $\bigl(\chi|\cdot|^{-1/2}\times\chi|\cdot|^{3/2}\bigr)\boxtimes\chi|\cdot|^{1/2}$ from $b_{\mathrm{op}}$, together with $(\chi\,\mathrm{St}_2)\boxtimes\chi|\cdot|^{3/2}$ and $(\chi\circ\det)\boxtimes\chi|\cdot|^{3/2}$ from $b_{\mathrm{id}}$.
2. *Resonant exponent $\eta=\chi|\cdot|^{1/2}$ ($e=1/2$, cross-cell collision).* Now $s_{\mathrm{op}}^{(1)}$ forms $(\chi|\cdot|^{1/2}\times\chi|\cdot|^{1/2})\boxtimes\chi|\cdot|^{-1/2}$; the exponent difference is $0\ne\pm 1$, so $\chi|\cdot|^{1/2}\times\chi|\cdot|^{1/2}$ is irreducible and contributes multiplicity $1$. Meanwhile $s_{\mathrm{op}}^{(2)}$ forms $(\chi|\cdot|^{-1/2}\times\chi|\cdot|^{1/2})\boxtimes\chi|\cdot|^{1/2}$, whose first factor has exponent difference $-1$ and splits in multiplicity into $\chi\circ\det$ (subrepresentation, multiplicity $1$) and $\chi\,\mathrm{St}_2$ (quotient, multiplicity $1$)—the same two $\mathrm{GL}_2\times\mathrm{GL}_1$ irreducibles contributed by $b_{\mathrm{id}}$ at $\eta=\chi|\cdot|^{1/2}$. Adding the two cells gives three constituent classes of total length $5$:
   $$
   \begin{aligned}
   m\bigl((\chi\,\mathrm{St}_2)\boxtimes\chi|\cdot|^{1/2},\,r_Q(i_P\sigma)\bigr)&=1+1=2,\\
   m\bigl((\chi\circ\det)\boxtimes\chi|\cdot|^{1/2},\,r_Q(i_P\sigma)\bigr)&=1+1=2,\\
   m\bigl((\chi|\cdot|^{1/2}\times\chi|\cdot|^{1/2})\boxtimes\chi|\cdot|^{-1/2},\,r_Q(i_P\sigma)\bigr)&=1+0=1,
   \end{aligned}
   $$
   and $m(\tau,r_Q(i_P\sigma))=0$ for every other irreducible $\tau$ of $L$. (For $|e|\notin\{1/2,3/2\}$, such as $e=5/2$, both open-cell column products are irreducible and $r_Q(i_P\sigma)$ has length $4$, with four distinct constituents of multiplicity $1$.)

*Transitivity check.* Applying the exact functor $r_{B_2\times\mathrm{GL}_1}$ to the constituent multiset of $r_Q(i_P\sigma)$ must recover $r_B(i_P\sigma)=r_B(i_B(\chi|\cdot|^{1/2}\boxtimes\chi|\cdot|^{-1/2}\boxtimes\chi|\cdot|^e))$, whose constituent multiset consists of the six permutations of $(1/2,-1/2,e)$. At $e=3/2$, the five constituents yield $(1/2,3/2,-1/2)$, $(3/2,1/2,-1/2)$, $(-1/2,3/2,1/2)+(3/2,-1/2,1/2)$, $(1/2,-1/2,3/2)$ and $(-1/2,1/2,3/2)$, each once ($1+1+2+1+1=6$). At $e=1/2$, $(\chi\,\mathrm{St}_2)\boxtimes\chi|\cdot|^{1/2}$ (multiplicity $2$) gives $2\cdot(1/2,-1/2,1/2)$, $(\chi\circ\det)\boxtimes\chi|\cdot|^{1/2}$ (multiplicity $2$) gives $2\cdot(-1/2,1/2,1/2)$, and $(\chi|\cdot|^{1/2}\times\chi|\cdot|^{1/2})\boxtimes\chi|\cdot|^{-1/2}$ (multiplicity $1$, with $r_{B_2}$ equal to $2\cdot(1/2,1/2)$) gives $2\cdot(1/2,1/2,-1/2)$.

**Definitions.** Let $\Gamma$ be a group and let $\tau,\rho$ be complex representations of $\Gamma$ on $W,V$. For an integer $r\ge 0$, say that $\tau$ *occurs $r$ times* in $\rho$ (`OccursTimes τ ρ r`, `IsUnitarisableOfCharIff.lean:124`) if there exist $\Gamma$-subrepresentations $T_0,S_0,\dots,T_{r-1},S_{r-1}$ of $\rho$ satisfying
$$
T_0\le S_0\le T_1\le S_1\le\dots\le T_{r-1}\le S_{r-1}\qquad\text{and}\qquad S_i/T_i\simeq\tau\quad(0\le i<r).
$$
The *extended multiplicity* of $\tau$ in $\rho$ (`jhMult τ ρ`, `:128`) is the supremum
$$
m(\tau,\rho)=\sup\bigl\{r\in\mathbb N_\infty:\ \tau\text{ occurs }r\text{ times in }\rho\bigr\}\in\mathbb N_\infty,
$$
where $\mathbb N_\infty=\mathbb N\cup\{\infty\}$ (`ENat = WithTop ℕ`) carries the standard order and semiring operations: $a+\infty=\infty+a=\infty$, $0\cdot\infty=\infty\cdot 0=0$, and $a\cdot\infty=\infty\cdot a=\infty$ for $1\le a\le\infty$. The empty chain always witnesses $r=0$ (`occurs_zero`), so $m(\tau,\rho)$ is defined for every pair $(\tau,\rho)$. Say that $\tau$ is a *subquotient* of $\rho$ (`IsSubquotient τ ρ`, `:60`) if some subrepresentation $S\le\rho$ admits a surjective $\Gamma$-intertwining map onto $\tau$, and say that $\rho$ has *finite length* (`HasFiniteLength ρ`, `:117`) if $V$ is of finite length as a $\mathbb C[\Gamma]$-module, that is, both Noetherian and Artinian on $\Gamma$-subrepresentations (`hasFiniteLength_iff_wellFounded`, `HasFiniteLengthOfIsIrreducible.lean:62`). When $\Gamma$ is a topological group, `SmRep Γ` (`SmRep.lean:10`) packages a smooth complex representation of $\Gamma$, `IrrRep Γ` (`NontrivialOfIrreducible.lean:163`) packages a smooth irreducible one, and `IrrCl Γ` (`:183`) is the set of equivariant isomorphism classes of `IrrRep Γ`, with a chosen representative $c.\mathrm{rep}$ in each class $c$.

Now let $F$ be a nonarchimedean local field with integer ring $\mathcal O$ (written `k` and `KO k` in the `SmGL` files). Fix finite linearly ordered block index sets $\alpha,\beta$, finite coordinate sets $m_i$ ($i\in\alpha$), $m'_j$ ($j\in\beta$) and $c_{ij}$, and block decompositions $f_i:\bigsqcup_{j\in\beta}c_{ij}\xrightarrow{\sim}m_i$ and $g_j:\bigsqcup_{i\in\alpha}c_{ij}\xrightarrow{\sim}m'_j$, and write $\operatorname{Levi}_F(m)=\prod_{i\in\alpha}\mathrm{GL}_{m_i}(F)$. On the refined product $\prod_{i\in\alpha}\prod_{j\in\beta}\mathrm{GL}_{c_{ij}}(F)$, $\operatorname{relJac}_f(\sigma)$ (`ExistsCellOfIsSubquotient.lean:57`) is the coinvariant space of $\sigma$ for the product of row unipotent radicals $\prod_i U_{f_i}$, twisted by $\prod_i\delta_{f_i}^{-1/2}$. The homomorphism $\mathrm{swap}_c:\prod_{j\in\beta}\prod_{i\in\alpha}\mathrm{GL}_{c_{ij}}(F)\xrightarrow{\sim}\prod_{i\in\alpha}\prod_{j\in\beta}\mathrm{GL}_{c_{ij}}(F)$ (`:49`) exchanges coordinates by $(\mathrm{swap}_c(g))_{ij}=g_{ji}$. For a representation $\pi$ of $\prod_{j\in\beta}\operatorname{Levi}_F(c_{\bullet j})$, the *normalized column induction* $\operatorname{relInd}_g(\pi)$ (`:61`) twists $\pi$ by $\delta_{\mathrm{rel},g}^{1/2}=\prod_j\delta_{g_j}^{1/2}$, inflates along the Levi projection $\mathrm{relProj}_g$ of the product parabolic $P_{\mathrm{col}}=\prod_{j\in\beta}P_{g_j}\subset\operatorname{Levi}_F(m')$, and takes the smooth vectors under right translation by $\operatorname{Levi}_F(m')$. The block cell module is $\operatorname{cellFunctor}_{f,g}(\sigma)=\operatorname{relInd}_g(\operatorname{relJac}_f(\sigma)\circ\mathrm{swap}_c)$ (`:83`), and for column $j\in\beta$ and block representations $\sigma_{ij}$ of $\mathrm{GL}_{c_{ij}}(F)$, $\operatorname{multiProd}_{g_j}(( \sigma_{ij})_{i\in\alpha})=\operatorname{parInd}_{g_j}\bigl(\bigotimes_{i\in\alpha}\sigma_{ij}\bigr)$ (`IsSubquotientDetRepParInd.lean:321`) is the normalized parabolic induction on $\mathrm{GL}_{m'_j}(F)$.

**Lemma 7.3w (extended multiplicity in $\mathbb N_\infty$ and degeneration to $\mathbb N$).** Let $\Gamma$ be a group and let $\tau$ be an irreducible complex representation of $\Gamma$.

1. For every $\rho$, $m(\tau,\rho)\ne 0$ if and only if $\tau$ is a subquotient of $\rho$, and $m(\tau,\rho)$ is invariant under equivariant isomorphisms in either variable. If $\rho=0$, then $m(\tau,\rho)=0$. If $\tau'$ is irreducible, then $m(\tau,\tau')=1$ when $\tau\simeq\tau'$ and $0$ otherwise.
2. *(Exact additivity.)* For every short exact sequence $0\to\rho_1\xrightarrow{\iota}\rho\xrightarrow{p}\rho_2\to 0$ of complex $\Gamma$-representations (with no finite-length hypothesis),
   $$
   m(\tau,\rho)=m(\tau,\rho_1)+m(\tau,\rho_2)\qquad\text{in }\mathbb N_\infty .
   $$
3. *(Filtrations.)* For every finite filtration $0=S_0\le S_1\le\dots\le S_N=\rho$ by subrepresentations, $m(\tau,\rho)=\sum_{t=0}^{N-1}m(\tau,S_{t+1}/S_t)$ in $\mathbb N_\infty$.
4. *(Infinite multiplicity.)* On the countable direct sum $\rho=\bigoplus_{n=1}^\infty\tau$ (which is smooth whenever $\tau$ is smooth, for example $\tau=\mathbf{1}$ on $\mathrm{GL}_1(F)$), $\rho$ has no finite composition series and $m(\tau,\rho)=\infty$.
5. *(Degeneration under finite length.)* If $\rho$ has finite length $\ell(\rho)<\infty$, then $m(\tau,\rho)\le\ell(\rho)<\infty$; in particular $m(\tau,\rho)\in\mathbb N$, and it equals the number of factors isomorphic to $\tau$ in every composition series of $\rho$.
6. *(Finite support.)* If $\Gamma$ is a topological group and $\rho$ has finite length, then $\{c\in\mathrm{IrrCl}(\Gamma):m(c.\mathrm{rep},\rho)\ne 0\}$ is finite.

*Proof.* (1) An irreducible representation has $\bot\ne\top$ on subrepresentations, so its underlying space $W$ is nonzero (`nontrivial_of_irreducible`, `NontrivialOfIrreducible.lean:35`). If $m(\tau,\rho)\ne 0$, some $r\ge 1$ occurs, and $S_0\twoheadrightarrow S_0/T_0\simeq\tau$ exhibits $\tau$ as a subquotient; conversely, if $f:S\twoheadrightarrow\tau$ is a surjective intertwiner from $S\le\rho$, the single pair $T_0=\ker f\le S_0=S$ witnesses $r=1$, so $m(\tau,\rho)\ge 1$ (`jhMult_ne_zero_iff`, `JhMultSubAddQuot.lean:269`). Transporting chains along isomorphisms gives invariance (`jhMult_congr_left`, `jhMult_congr_right`), and $W\ne 0$ rules out surjections from $0$ (`jhMult_of_subsingleton`, `NontrivialOfIrreducible.lean:122`). If $\tau'$ is irreducible, any subquotient map from $S\le\tau'$ onto $\tau\ne 0$ forces $S=\tau'$ and has trivial kernel, so $\tau\not\simeq\tau'$ gives $m(\tau,\tau')=0$; for $\tau'=\tau$, any step $T_i\le S_i$ with $S_i/T_i\simeq\tau$ has $T_i\ne S_i$ because $W\ne 0$ (`Step.not_le`, `JhMultSubAddQuot.lean:242`), forcing $T_0=0$ and $S_0=\tau$, so no chain can have $r\ge 2$ and $m(\tau,\tau)=1$ (`jhMult_self`, `jhMult_rep_rep`).

(2) A subquotient isomorphism $S/T\simeq\tau$ on $T\le S\le\rho$ is equivalent, by $\mathbb C$-linear extension from $S$ to $V$, to a $\mathbb C$-linear map $f:V\to W$ that maps $S$ onto $W$, satisfies $f(\rho(g)v)=\tau(g)f(v)$ for $v\in S$, and has $\{v\in S:f(v)=0\}=T$ (`step_iff`, `JhMultSubAddQuot.lean:49`). Given such a step, consider $R=f(\iota(\iota^{-1}(S)))\subset W$. Equivariance of $\iota$ and of $f|_S$ makes $R$ a $\Gamma$-subrepresentation of $\tau$. Since $\tau$ is irreducible, either $R=W$ or $R=0$ (`step_dichotomy`, `:93`). If $R=W$, then $f\circ\iota$ witnesses $\iota^{-1}(S)/\iota^{-1}(T)\simeq\tau$ in $\rho_1$. If $R=0$, then any $v\in S$ with $p(v)=0$ equals $\iota(u)$ for some $u\in\iota^{-1}(S)$ by exactness $\ker p\subset\operatorname{im}\iota$, whence $f(v)=f(\iota(u))\in R=0$; thus $f|_S$ vanishes on $\ker(p|_S)$, extends linearly from $p(S)$ to $V_2$ (`exists_factor`, `:13`), and witnesses $p(S)/p(T)\simeq\tau$ in $\rho_2$. Now let $T_0\le S_0\le\dots\le T_{r-1}\le S_{r-1}$ witness $r$ occurrences of $\tau$ in $\rho$. Partition $\{0,\dots,r-1\}$ into the subset $A$ of indices where $\iota^{-1}(S_i)/\iota^{-1}(T_i)\simeq\tau$ and its complement $A^c$, whose indices satisfy $p(S_i)/p(T_i)\simeq\tau$ by the dichotomy. Since both $\iota^{-1}$ and $p$ preserve inclusion, $A$ and $A^c$ witness $|A|$ occurrences in $\rho_1$ and $|A^c|$ occurrences in $\rho_2$ (`occurs_of_finset`, `:77`), giving $r=|A|+|A^c|\le m(\tau,\rho_1)+m(\tau,\rho_2)$ and hence $m(\tau,\rho)\le m(\tau,\rho_1)+m(\tau,\rho_2)$. Conversely, given $a$ occurrences $(S_i,T_i)$ in $\rho_1$ and $b$ occurrences $(S'_j,T'_j)$ in $\rho_2$, injectivity of $\iota$ carries $(S_i,T_i)$ to steps $(\iota(S_i),\iota(T_i))$ inside $\operatorname{im}\iota=\ker p$ (`step_map`, `:132`), surjectivity of $p$ pulls $(S'_j,T'_j)$ back to steps $(p^{-1}(S'_j),p^{-1}(T'_j))$ containing $\ker p$ (`step_comap`, `:152`), and $\iota(S_{a-1})\le\ker p\le p^{-1}(T'_0)$ allows the two chains to be concatenated into $a+b$ occurrences in $\rho$ (`occurs_add`, `:162`). Taking the supremum over $a$ and $b$ gives $m(\tau,\rho_1)+m(\tau,\rho_2)\le m(\tau,\rho)$ in $\mathbb N_\infty$ (`jhMult_exact`, `:203`).

(3) Applying (2) to $0\to T\to S\to S/T\to 0$ gives $m(\tau,S)=m(\tau,T)+m(\tau,S/T)$ (`jhMult_of_le`, `NontrivialOfIrreducible.lean:109`), and induction on $N$ from $S_0=0$ gives the filtration sum (`jhMult_filtration`, `:129`).

(4) In $\rho=\bigoplus_{n=1}^\infty\tau$, the partial sums $T_i=\bigoplus_{n=1}^i\tau$ and $S_i=\bigoplus_{n=1}^{i+1}\tau$ ($0\le i<r$) satisfy $S_i/T_i\simeq\tau$ for every $r\ge 1$, so $m(\tau,\rho)=\infty$, while the strictly ascending chain $S_0<S_1<\dots$ prevents finite length.

(5) In the archive's `jhMult_ne_top` (`JhMultSubAddQuot.lean:250`), any $r=n+1\ge 1$ occurrences satisfy $T_j<S_j$ for each $j$, so $S_0<S_1<\dots<S_n$ is a strictly increasing chain of length $n$ in the $\mathbb C[\Gamma]$-submodule lattice of $\rho$, giving $n\le\ell(\rho)$ (`LTSeries.length_le_krullDim`) and $m(\tau,\rho)\le\ell(\rho)+1<\infty$. More sharply, $\rho$ admits a composition series $0=S_0\lessdot S_1\lessdot\dots\lessdot S_\ell=\rho$ with $\ell=\ell(\rho)$ irreducible quotients $S_{t+1}/S_t$ (`isIrreducible_subQuot`, `NontrivialOfIrreducible.lean:78`); applying (3) and the last assertion of (1) gives $m(\tau,\rho)=\sum_{t=0}^{\ell-1}m(\tau,S_{t+1}/S_t)\le\ell(\rho)$, equal to the number of composition factors isomorphic to $\tau$.

(6) Since $\rho$ is Artinian on subrepresentations, we argue by well-founded induction on $S\le\rho$ (`finite_constituents`, `NontrivialOfIrreducible.lean:212`). For $S=0$ the set is empty by (1). For $S\ne 0$, Noetherianity (`exists_le_covBy_of_lt`) provides a maximal proper subrepresentation $T\lessdot S$, so $S/T$ is irreducible (`isIrreducible_subQuot`). By (1), $m(c.\mathrm{rep},S/T)\ne 0$ holds for at most one class $c\in\mathrm{IrrCl}(\Gamma)$, and by (3), $m(c.\mathrm{rep},S)=m(c.\mathrm{rep},T)+m(c.\mathrm{rep},S/T)$, so the support for $S$ is contained in the union of that for $T$ with at most one class. $\square$

**Lemma 7.3x (factorwise tensor exactness, block swapping, and exactness of column induction).**

1. *(Factorwise exterior tensor exactness.)* Let $\alpha$ be finite, let $B_a$ ($a\in\alpha$) be smooth representations of topological groups $\Gamma_a$, and at one index $i\in\alpha$ let $0\to C_1\xrightarrow{\iota}C\xrightarrow{p}C_2\to 0$ be an exact sequence in $\mathrm{SmRep}(\Gamma_i)$. Updating $B$ at $i$ by $C_1,C,C_2$ and taking exterior tensor products over $a\in\alpha$ yields an exact sequence of $\prod_{a\in\alpha}\Gamma_a$-representations
   $$
   0\longrightarrow\bigotimes_{a\in\alpha}B[i\mapsto C_1]_a\xrightarrow{\;\iota'\;}\bigotimes_{a\in\alpha}B[i\mapsto C]_a\xrightarrow{\;p'\;}\bigotimes_{a\in\alpha}B[i\mapsto C_2]_a\longrightarrow 0 .
   $$
2. *(Block swap.)* For finite index sets $\alpha,\beta$ and representations $\sigma_{ij}$ of $\mathrm{GL}_{c_{ij}}(F)$, there is an equivariant isomorphism of $\prod_{j\in\beta}\prod_{i\in\alpha}\mathrm{GL}_{c_{ij}}(F)$-representations
   $$
   \Bigl(\bigotimes_{i\in\alpha}\bigotimes_{j\in\beta}\sigma_{ij}\Bigr)\circ\mathrm{swap}_c\;\xrightarrow{\;\sim\;}\;\bigotimes_{j\in\beta}\bigotimes_{i\in\alpha}\sigma_{ij}
   $$
   sending $\bigotimes_i\bigl(\bigotimes_j x_{ij}\bigr)$ to $\bigotimes_j\bigl(\bigotimes_i x_{ij}\bigr)$.
3. *(Column-induction exactness.)* Let $0\to\pi_1\xrightarrow{\iota}\pi\xrightarrow{p}\pi_2\to 0$ be an exact sequence of representations of $\prod_{j\in\beta}\operatorname{Levi}_F(c_{\bullet j})$ with $\pi$ smooth. Assuming the Iwasawa decomposition and parabolic closedness from `levi_integral_facts` together with Mathlib's open-normal-subgroup supply for profinite groups, the induced sequence $0\to\operatorname{relInd}_g(\pi_1)\xrightarrow{\iota_*}\operatorname{relInd}_g(\pi)\xrightarrow{p_*}\operatorname{relInd}_g(\pi_2)\to 0$ is exact; hence for every irreducible representation $\tau$ of $\operatorname{Levi}_F(m')$,
   $$
   m\bigl(\tau,\,\operatorname{relInd}_g(\pi)\bigr)=m\bigl(\tau,\,\operatorname{relInd}_g(\pi_1)\bigr)+m\bigl(\tau,\,\operatorname{relInd}_g(\pi_2)\bigr)\qquad\text{in }\mathbb N_\infty .
   $$

*Proof.* (1) Choose $\mathbb C$-linear maps $t:V_{C_2}\to V_C$ with $p\circ t=\mathrm{id}$ and $s_0:V_C\to V_{C_1}$ with $s_0\circ\iota=\mathrm{id}$, and set $s=s_0\circ(\mathrm{id}-t\circ p)$ (`piTensor_exact_position`, `PiTensorSmoothRepsExactEachFactor.lean:43–114`). Neither $s$ nor $t$ need be $\Gamma_i$-equivariant. Still, $s\circ\iota=\mathrm{id}$ because $p\circ\iota=0$, and for every $y\in V_C$ one has $p(y-t(p(y)))=0$, so $y-t(p(y))=\iota(u)$ for some $u\in V_{C_1}$ by exactness, whence $\iota(s(y))=\iota(s_0(\iota(u)))=\iota(u)=y-t(p(y))$, or $\iota\circ s+t\circ p=\mathrm{id}_{V_C}$. Put $f_i=\iota$, $g_i=p$, $s_i=s$, $t_i=t$, and take all four maps to be the identity at $a\ne i$. Then $\iota'=\bigotimes_a f_a$ and $p'=\bigotimes_a g_a$ are $\prod_a\Gamma_a$-intertwining maps (`piTensorHom`, `:12`), while the $\mathbb C$-linear maps $S=\bigotimes_a s_a$ and $T=\bigotimes_a t_a$ satisfy $S\circ\iota'=\mathrm{id}$ (so $\iota'$ is injective), $p'\circ T=\mathrm{id}$ (so $p'$ is surjective), and $p'\circ\iota'=0$ (the $i$-th factor of $(g_a\circ f_a)$ vanishes on every pure tensor). Moreover, because $f_a\circ s_a=\mathrm{id}=t_a\circ g_a$ for $a\ne i$ and $(f_i\circ s_i)+(t_i\circ g_i)=\mathrm{id}$, multilinearity in the single $i$-th coordinate gives $\iota'\circ S+T\circ p'=\mathrm{id}$ on pure tensors and hence on the whole tensor product (`piTensorMap_add_eq_id`, `:24`). Thus $p'(v)=0$ implies $v=\iota'(S(v))+T(0)=\iota'(S(v))$, proving $\ker p'\subset\operatorname{im}\iota'$.

(2) Choosing $\mathbb C$-bases in each $Y_{ij}$ identifies the flattened tensor product $\bigotimes_{(i,j)\in\alpha\times\beta}Y_{ij}$ linearly with $\bigotimes_{i\in\alpha}\bigotimes_{j\in\beta}Y_{ij}$ via the universal lift of the nested multilinear map (`sigmaCurry`, `sigmaCurry_tprod`, `PiExteriorTensorFlattenedIndexEquivNested.lean:41–76`). Reindexing the flattened product along $(i,j)\leftrightarrow(j,i)$ (`sigmaPairSwap`) and currying in the opposite order produces a linear equivalence sending $\bigotimes_i(\bigotimes_j x_{ij})$ to $\bigotimes_j(\bigotimes_i x_{ij})$ (`exists_pairCurrySwap`, `PiTensorDoublyIndexedSwapBlocksEquiv.lean:40–47`). On such a pure tensor, both actions apply $\sigma_{ij}(g_{ji})$ to $x_{ij}$ at every $(i,j)$, and linearity extends equivariance to the whole tensor space (`piTensor_swapBlocks_equiv`, `:50–87`).

(3) Twisting by the smooth character $\delta_{\mathrm{rel},g}^{1/2}$ (`isSmoothChar_relDeltaHalf`, `JordanHolderMultNormalisedInductionExact.lean:63`) and composing with the continuous Levi projection $\mathrm{relProj}_g$ (`LeviIntegralFacts.lean:78–90`) turns $(\iota,p)$ into an exact sequence $0\to\sigma_1\xrightarrow{\hat\iota}\sigma_0\xrightarrow{\hat p}\sigma_2\to 0$ of representations of $P_{\mathrm{col}}\subset L=\operatorname{Levi}_F(m')$, with $\sigma_0$ smooth. Composition of sections with $\hat\iota$ is injective by pointwise evaluation (`smIndMap_injective`, `JordanHolderMultNormalisedInductionExact.lean:21`), and $p_*\circ\iota_*=0$ holds pointwise. If $F\in\operatorname{relInd}_g(\pi)$ satisfies $p_*(F)=0$, then $\hat p(F(x))=0$ for every $x\in L$; exactness selects $u(x)$ with $\hat\iota(u(x))=F(x)$, and injectivity of $\hat\iota$ transfers both left $P_{\mathrm{col}}$-covariance ($\hat\iota(u(hx))=F(hx)=\sigma_0(h)F(x)=\hat\iota(\sigma_1(h)u(x))$) and right invariance under the open stabilizer of $F$ directly to $u$, so $u\in\operatorname{relInd}_g(\pi_1)$ with $\iota_*(u)=F$ without needing a separate smoothness assumption on $\pi_1$ (`exists_smIndMap_eq`, `:26–36`).

It remains to show that $p_*$ is surjective (`relInd_surjective`, `:69–95`, which projects only the first conjunct `.1` of `smInd_coinvariants`, `SmIndCoinvariants.lean:65–80`). Set $K_L=\prod_{j\in\beta}\mathrm{GL}_{m'_j}(\mathcal O)\subset L$. By `levi_integral_facts` (`LeviIntegralFacts.lean:44,91–118`), $P_{\mathrm{col}}$ is closed in $L$, $K_L$ is compact, and $L=P_{\mathrm{col}}K_L$ coordinatewise. Each factor $\mathrm{GL}_{m'_j}(\mathcal O)$ is compact and totally disconnected, so Mathlib's `ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one` supplies open subgroups of $K_L$ normalized by $K_L$ inside any identity neighborhood of $L$ (`exists_open_normalised_subgroup_subset`, `ExistsOpenNormalisedSubgroupSubset.lean:12–45`; `exists_normalised_pi`, `JordanHolderMultNormalisedInductionExact.lean:38–51`). Let $f\in\operatorname{relInd}_g(\pi_2)$, and choose such an open subgroup $J\le K_L$ fixing $f$ on the right. The tube $P_{\mathrm{col}}J$ is open in $L$, so $H_K=\{z\in K_L:z\in P_{\mathrm{col}}J\}$ is an open subgroup of the compact group $K_L$, of finite index. Because $K_L$ normalizes $J$, for each $z\in K_L$ the vector $w_z=f(z^{-1})$ is fixed by $P_{\mathrm{col}}\cap J$: if $h\in P_{\mathrm{col}}\cap J$, then $zhz^{-1}\in J$ fixes $f$ on the right, so $\sigma_2(h)f(z^{-1})=f(hz^{-1})=f(z^{-1}(zhz^{-1}))=f(z^{-1})$. Summing the right $z$-translates of the covariant tube bumps supported on $P_{\mathrm{col}}J$ with values $w_z$ over representatives $z$ of $K_L/H_K$ reproduces $f$, because any $x=pz'$ ($p\in P_{\mathrm{col}}$, $z'\in K_L$) hits exactly the coset of $z'^{-1}$ (`mem_span_bump`, `InductionContragredient.lean:123–168`). Thus it suffices to lift one bump at a time (`mem_of_bump`, `SmIndCoinvariants.lean:23–35`). Since $P_{\mathrm{col}}$ is closed and $J\le K_L$ is closed in compact $K_L$, the intersection $P_{\mathrm{col}}\cap J$ is compact (`:67–69`). Given a $(P_{\mathrm{col}}\cap J)$-fixed vector $w$ of $\sigma_2$, pick any $x$ with $\hat p(x)=w$. Smoothness of $\sigma_0$ makes $h\mapsto\sigma_0(h)x$ locally constant, so its image $S=\{\sigma_0(h)x:h\in P_{\mathrm{col}}\cap J\}$ on the compact group $P_{\mathrm{col}}\cap J$ is finite and nonempty (`exists_fixed_map_eq`, `IwahoriProjSurjective.lean:16–50`). Left multiplication by any $h\in P_{\mathrm{col}}\cap J$ permutes $S$, so the equal-weight arithmetic mean $v=|S|^{-1}\sum_{u'\in S}u'$ is fixed by $P_{\mathrm{col}}\cap J$, and since $\hat p(\sigma_0(h)x)=\sigma_2(h)w=w$ on all of $S$, one has $\hat p(v)=w$. Then $p_*$ maps the $v$-bump on $P_{\mathrm{col}}J$ to the $w$-bump (`smIndMap_bump`, `SmIndCoinvariants.lean:14–21`). Lemma 7.3w(2) now gives the multiplicity identity. $\square$

**Proposition 7.3y (constituent expansion of an additive family functional).** Let $\alpha$ be a finite index set, let $\Gamma_i$ ($i\in\alpha$) be topological groups, and let $\Phi:\bigl(\prod_{i\in\alpha}\mathrm{SmRep}(\Gamma_i)\bigr)\to\mathbb N_\infty$ satisfy:

1. if $B_i=0$ for some $i\in\alpha$, then $\Phi(B)=0$;
2. for every $i\in\alpha$, every tuple $B$, and every short exact sequence $0\to C_1\to C\to C_2\to 0$ in $\mathrm{SmRep}(\Gamma_i)$, $\Phi(B[i\mapsto C])=\Phi(B[i\mapsto C_1])+\Phi(B[i\mapsto C_2])$ in $\mathbb N_\infty$.

Then for every tuple $A=(A_i)_{i\in\alpha}$ in which each $A_i$ has finite length, and every finite set $T\subset\prod_{i\in\alpha}\mathrm{IrrCl}(\Gamma_i)$ such that every $t\notin T$ satisfies $m(t_i.\mathrm{rep},A_i)=0$ for at least one $i\in\alpha$,
$$
\Phi(A)=\sum_{t\in T}\Biggl(\prod_{i\in\alpha}m\bigl(t_i.\mathrm{rep},\,A_i\bigr)\Biggr)\Phi\bigl((t_i.\mathrm{rep})_{i\in\alpha}\bigr)\qquad\text{in }\mathbb N_\infty .
$$

*Proof.* First consider a single topological group $\Gamma$ and $\varphi:\mathrm{SmRep}(\Gamma)\to\mathbb N_\infty$ vanishing on zero spaces and additive on short exact sequences (`AdditiveExpand`, `AdditiveFamilyFunctionDeterminedConstituents.lean:26–99`). Applying additivity to $0\to 0\to B\xrightarrow{\sim}B'\to 0$ gives $\varphi(B)=0+\varphi(B')=\varphi(B')$, so $\varphi$ is invariant under equivariant isomorphism (`congr_equiv`, `:43`). If $B$ has finite length and $T_0\subset\mathrm{IrrCl}(\Gamma)$ is a finite set outside which $m(c.\mathrm{rep},B)=0$, well-founded induction on subrepresentations $S\le B$ shows $\varphi(S)=\sum_{c\in T_0}m(c.\mathrm{rep},S)\varphi(c.\mathrm{rep})$ (`one_coord₂`, `:53–98`): for $S=0$ both sides vanish by (1) and Lemma 7.3w(1); for $S\ne 0$, Noetherianity supplies a maximal proper subrepresentation $R\lessdot S$, so $S/R$ is smooth (`IsSubquotient.isSmooth`) and irreducible (`isIrreducible_subQuot`), representing some class $c_0\in\mathrm{IrrCl}(\Gamma)$. By Lemma 7.3w(1) and (3), $m(c.\mathrm{rep},S)=m(c.\mathrm{rep},R)+\delta_{c,c_0}$; hence $c_0\in T_0$ (whenever $m(c.\mathrm{rep},S)=0$ outside $T_0$), $\varphi(S)=\varphi(R)+\varphi(c_0.\mathrm{rep})$ by additivity on $0\to R\to S\to S/R\to 0$ and isomorphism invariance, and the induction hypothesis on $R<S$ together with $(a+b)x=ax+bx$ in $\mathbb N_\infty$ closes the step; $S=\top\simeq B$ gives the one-variable expansion.

For the general tuple, we prove the formula by induction on a finite subset $s\subset\alpha$ under the hypothesis that for every $j\notin s$ one already has $A_j=c_j.\mathrm{rep}$ for some $c_j\in\mathrm{IrrCl}(\Gamma_j)$ (`additive_family_expand`, `:103–176`). If $s=\emptyset$, then $A=(c_j.\mathrm{rep})_{j\in\alpha}$; by Lemma 7.3w(1), $\prod_i m(t_i.\mathrm{rep},c_i.\mathrm{rep})=\prod_i\delta_{t_i,c_i}=\delta_{t,c}$, and the support assumption forces $c\in T$ (otherwise $1=m(c_i.\mathrm{rep},c_i.\mathrm{rep})=0$ for some $i$), leaving the single term $\Phi((c_i.\mathrm{rep}))=\Phi(A)$. For the inductive step $s=\{i\}\cup s'$ with $i\notin s'$, let $T_i\subset\mathrm{IrrCl}(\Gamma_i)$ be the finite support of $A_i$ from Lemma 7.3w(6). Applying the one-variable expansion to $C\mapsto\Phi(A[i\mapsto C])$ gives
$$
\Phi(A)=\sum_{c\in T_i}m(c.\mathrm{rep},A_i)\,\Phi\bigl(A[i\mapsto c.\mathrm{rep}]\bigr).
$$
For each $c\in T_i$, the updated tuple $A'=A[i\mapsto c.\mathrm{rep}]$ has $A'_j$ of the form $c_j.\mathrm{rep}$ for all $j\notin s'$, still has finite-length entries (`IrrRep.hasFiniteLength`), and still has support inside $T$: if $t\notin T$ had $m(t_j.\mathrm{rep},A_j)=0$ for some $j\ne i$, that coordinate is unchanged; if $j=i$, then $m(t_i.\mathrm{rep},A_i)=0\ne m(c.\mathrm{rep},A_i)$ forces $t_i\ne c$, so $m(t_i.\mathrm{rep},c.\mathrm{rep})=0$. The induction hypothesis on $s'$ therefore expands $\Phi(A[i\mapsto c.\mathrm{rep}])$ over $t\in T$ with $i$-th factor $\delta_{t_i,c}$. Substituting, distributing $m(c.\mathrm{rep},A_i)$ into the sum over $t\in T$, and interchanging $\sum_{c\in T_i}$ with $\sum_{t\in T}$ yields, for each $t\in T$, an inner sum over $c\in T_i$: when $t_i\in T_i$, only $c=t_i$ survives and associative multiplication in $\mathbb N_\infty$ reassembles $\prod_{j\in\alpha}m(t_j.\mathrm{rep},A_j)\Phi((t_j.\mathrm{rep}))$; when $t_i\notin T_i$, the inner sum is empty and $m(t_i.\mathrm{rep},A_i)=0$, so $0\cdot\Phi((t_j.\mathrm{rep}))=0$ in $\mathbb N_\infty$ agrees as well. Taking $s=\alpha$ proves the proposition. $\square$

**Theorem 7.3z (cell constituent multiplicity formula, conditional form).** Let $F$ be a nonarchimedean local field, let $\alpha,\beta$ be finite linearly ordered block index sets, let $f_i:\bigsqcup_{j\in\beta}c_{ij}\xrightarrow{\sim}m_i$ and $g_j:\bigsqcup_{i\in\alpha}c_{ij}\xrightarrow{\sim}m'_j$ be row and column refinements, and let $\rho_i$ ($i\in\alpha$) be smooth representations of $\mathrm{GL}_{m_i}(F)$ of finite length. Conditional on the named Bernstein–Zelevinsky finiteness, exterior-tensor classification, factorwise Jacquet/induction commutation, and local Iwasawa/profinite inputs listed after the proof:

1. *(Finite support.)* There exists a finite subset $T\subset\prod_{i\in\alpha}\prod_{j\in\beta}\mathrm{IrrCl}(\mathrm{GL}_{c_{ij}}(F))$ such that for every $s\notin T$ there is $i\in\alpha$ with $m\bigl(\bigotimes_{j\in\beta}s_{ij}.\mathrm{rep},\,r_{f_i}(\rho_i)\bigr)=0$.
2. *(Product-and-sum formula in $\mathbb N_\infty$.)* For every smooth irreducible representation $\tau$ of $L=\prod_{j\in\beta}\mathrm{GL}_{m'_j}(F)$,
   $$
   \begin{aligned}
   m\Bigl(\tau,\,\operatorname{cellFunctor}_{f,g}\Bigl(\bigotimes_{i\in\alpha}\rho_i\Bigr)\Bigr)
   &=\sum_{s\in T}\Biggl(\prod_{i\in\alpha}m\Bigl(\bigotimes_{j\in\beta}s_{ij}.\mathrm{rep},\,r_{f_i}(\rho_i)\Bigr)\Biggr)\\
   &\qquad\times m\Bigl(\tau,\,\bigotimes_{j\in\beta}\operatorname{multiProd}_{g_j}\bigl((s_{ij}.\mathrm{rep})_{i\in\alpha}\bigr)\Bigr)
   \end{aligned}
   $$
   in $\mathbb N_\infty$, where every row factor $m\bigl(\bigotimes_j s_{ij}.\mathrm{rep},\,r_{f_i}(\rho_i)\bigr)$ is a finite natural number in $\mathbb N$.
3. *(Degeneration to $\mathbb N$ and subquotient extraction.)* Under the induction-finiteness clause of `BernsteinZelevinskyFiniteness`, each column factor—and hence the cell multiplicity above and, combined with Theorem 7.3r, the full Jacquet multiplicity $m\bigl(\tau,r_Q(i_P(\bigotimes_i\rho_i))\bigr)$ summed over `SizeMatrix m m'`—is a finite natural number in $\mathbb N$ equal to the Jordan–Hölder multiplicity in any composition series. Moreover (`exists_cell_of_isSubquotient`), $\tau$ is a subquotient of $r_Q(i_P(\bigotimes_i\rho_i))$ if and only if for some size matrix $b$ and some family $s_{ij}\in\mathrm{IrrRep}(\mathrm{GL}_{b_{ij}}(F))$ on the blocks of $b$, each $\bigotimes_j s_{ij}$ is a subquotient of $r_{f_i}(\rho_i)$ and $\tau$ is a subquotient of $\bigotimes_j\operatorname{multiProd}_{g_j}((s_{ij})_{i\in\alpha})$.

*Proof.* *Step 1 (row finiteness and coordinatewise exactness).* Put $A_i=r_{f_i}(\rho_i)\in\mathrm{SmRep}(\operatorname{Levi}_F(c_{i\bullet}))$ (`isSmooth_jac`), which has finite length by the `JacquetFiniteLength` clause `(hBZ F).2.1` of `BernsteinZelevinskyFiniteness` (`GeometricLemmaCellSemisimplificationGL.lean:62–64`). Fix $\tau\in\mathrm{IrrRep}(L)$ and define $\Phi_\tau:\bigl(\prod_{i\in\alpha}\mathrm{SmRep}(\operatorname{Levi}_F(c_{i\bullet}))\bigr)\to\mathbb N_\infty$ by $\Phi_\tau(B)=m\bigl(\tau,\operatorname{relInd}_g((\bigotimes_i B_i)\circ\mathrm{swap}_c)\bigr)$ (`:65–66`). If $B_i=0$, every pure tensor in $\bigotimes_a B_a$ has zero $i$-th coordinate and vanishes (`subsingleton_piTensor`, `:46–55`), so $\operatorname{relInd}_g$ acts on a zero space and $\Phi_\tau(B)=0$ by Lemma 7.3w(1) (`jhMult_relInd_of_subsingleton`, `:36–45, 70–73`). Since $\mathrm{swap}_c$ is continuous (`:67–69`), $(\bigotimes_a B_a)\circ\mathrm{swap}_c$ is smooth (`isSmooth_piTensor`, `isSmooth_comp`), and combining Lemma 7.3x(1) with Lemma 7.3x(3) shows that $\Phi_\tau$ is additive on short exact sequences in each coordinate $B_i$ (`:74–81`).

*Step 2 (finite support and block-Levi reindexing).* By Lemma 7.3w(5) and (6), each $A_i$ has finite row multiplicities in $\mathbb N$ supported on a finite set $T'_i\subset\mathrm{IrrCl}(\operatorname{Levi}_F(c_{i\bullet}))$; set $T'=\prod_{i\in\alpha}T'_i$ (`Fintype.piFinset`, `:82–89`). For each $i\in\alpha$ and $s_i\in\prod_{j\in\beta}\mathrm{IrrCl}(\mathrm{GL}_{c_{ij}}(F))$, the exterior tensor product $P_i(s_i)=\bigotimes_{j\in\beta}s_{ij}.\mathrm{rep}$ is smooth and irreducible by `piExteriorTensor_smoothIrreducible_isIrreducible` (`:90–92`). Define $\Theta:\bigl(\prod_{i,j}\mathrm{IrrCl}(\mathrm{GL}_{c_{ij}}(F))\bigr)\to\prod_i\mathrm{IrrCl}(\operatorname{Levi}_F(c_{i\bullet}))$ by $\Theta(s)_i=[P_i(s_i)]$ (`:93`). Then $\Theta$ is injective by `tensor_product_determines_factor_classes` (`:94–99`) and surjective by `exists_equiv_piExteriorTensor_blockLevi` (`:100–106`). Pulling $T'$ back along $\Theta$ gives a finite set $T=\Theta^{-1}(T')$ satisfying (1) (`:107–110`).

*Step 3 (factorwise Jacquet, additive expansion, and column identification).* Composing the isomorphism $\operatorname{relJac}_f(\bigotimes_i\rho_i)\simeq\bigotimes_i A_i$ of `relative_jacquet_functor_piTensor_equiv` with $\mathrm{swap}_c$ and transporting through $\operatorname{relInd}_g$ (`relIndEquiv`, `:25–34, 111–112`) identifies $\operatorname{cellFunctor}_{f,g}(\bigotimes_i\rho_i)$ with $\operatorname{relInd}_g((\bigotimes_i A_i)\circ\mathrm{swap}_c)$, so the left-hand side of (2) equals $\Phi_\tau(A)$. Proposition 7.3y expands $\Phi_\tau(A)$ over $t\in T'$, and bijectivity of $\Theta$ reindexes the sum over $s\in T$ (`Finset.sum_preimage`, `:113–114`), replacing $t_i.\mathrm{rep}$ by $P_i(s_i)$ in each row multiplicity (`:116–117`). Inside $\Phi_\tau((P_i(s_i))_{i\in\alpha})$, Lemma 7.3x(2) identifies $(\bigotimes_i\bigotimes_j s_{ij}.\mathrm{rep})\circ\mathrm{swap}_c$ with $\bigotimes_j\bigotimes_i s_{ij}.\mathrm{rep}$, and `normalised_induction_product_parabolic_piTensor` identifies $\operatorname{relInd}_g(\bigotimes_j\bigotimes_i s_{ij}.\mathrm{rep})$ with $\bigotimes_{j\in\beta}\operatorname{multiProd}_{g_j}((s_{ij}.\mathrm{rep})_{i\in\alpha})$ (`:118–122`), proving (2).

*Step 4 (degeneration to $\mathbb N$ and subquotient extraction).* Every $s_{ij}.\mathrm{rep}$ has finite length $1$ (`IrrRep.hasFiniteLength`). Repeatedly filtering one tensor factor along a composition series via Lemma 7.3x(1) and using `piExteriorTensor_smoothIrreducible_isIrreducible` on the irreducible quotients shows that any finite exterior tensor product of smooth finite-length representations of $\mathrm{GL}$ blocks has finite length. Thus each $\bigotimes_{i\in\alpha}s_{ij}.\mathrm{rep}$ has finite length, `(hBZ F).2.2.1` (`InductionFiniteLength`) gives finite length of each column induction $\operatorname{multiProd}_{g_j}((s_{ij}.\mathrm{rep})_i)$, the same tensor-filtration step gives finite length of $\bigotimes_{j\in\beta}\operatorname{multiProd}_{g_j}((s_{ij}.\mathrm{rep})_i)$, and Lemma 7.3w(5) places every multiplicity in $\mathbb N$. Finally, combining Theorem 7.3r (`jhMult_eq`) with (2) and Lemma 7.3w(1) (`jhMult_ne_zero_iff`) extracts a cell $b$ and a tuple $s\in T$ with nonzero row and column factors whenever $m(\tau,r_Q(i_P(\bigotimes_i\rho_i)))\ne 0$, and conversely (`exists_cell_of_isSubquotient`, `ExistsCellOfIsSubquotient.lean:249–270`). $\square$

The inputs of Lemma 7.3x(3) and Theorem 7.3z include the following supplies, with cross-references to the later proof readings. These are the published-layer bundle `BernsteinZelevinskyFiniteness` (`HasFiniteLengthOfIsIrreducible.lean:49–53`, of which `cellSemisimplification` uses `(hBZ k).2.1 : JacquetFiniteLength` directly and passes `hBZ` to two exterior-tensor suppliers, while [§7.4.3.19](#74319-why-normalized-jacquet-modules-have-finite-length) reads the assembly and the production of its Jacquet field); the three exterior-tensor classification statements `piExteriorTensor_smoothIrreducible_isIrreducible`, `exists_equiv_piExteriorTensor_blockLevi` and `tensor_product_determines_factor_classes` (`PiExteriorTensorSmoothIrreducibleIsIrreducibleStatement.lean:9`, `ExistsEquivPiExteriorTensorBlockLeviStatement.lean:9`, `TensorProductDeterminesFactorClassesStatement.lean:9`, classically irreducibility, exhaustion and factor-uniqueness of exterior tensor products over product groups; opened in [§7.4.3.7](#7437-exterior-tensor-classification-on-a-block-levi)); the two factorwise-commutation statements `relative_jacquet_functor_piTensor_equiv` and `normalised_induction_product_parabolic_piTensor` (`RelativeJacquetFunctorPiTensorEquivStatement.lean:9`, `NormalisedInductionProductParabolicPiTensorStatement.lean:9`, read in [§7.4.3.8](#7438-jacquet-modules-and-induction-of-exterior-tensors)); the local Iwasawa and compact-open interfaces `UnitInd.exists_iwasawa`, `UnitInd.unip_mul_levi_mem_KO`, `exists_levi_mul_unip`, `UnitInd.isLocallyConstant_modulus`, `SplitFlip.isCompact_KO`, `SplitFlip.isOpen_KO`, `SplitFlip.isEmbedding_val_GL`, `SplitWeil.Model.secondCountable_and_t2_local_field` and `SplitWeil.exists_cball_subset` called by `LeviIntegralFacts.lean` and `ExistsOpenNormalisedSubgroupSubset.lean` (see [§7.4.3.10](#74310-local-iwasawa-decomposition-for-normalized-induction) for the cited Iwasawa and compact-open production ranges); and Mathlib's `ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one` (`Mathlib/Topology/Algebra/ClopenNhdofOne.lean:48` at pin `0df444a3`, read in [§7.4.3.9](#7439-open-normal-levels-in-compact-groups)). In the corollary combining Theorem 7.3z with Theorem 7.3r, the filtration inputs of §7.4.3.4 are inherited unchanged except that `jhMult_of_le` is now read in full in Lemma 7.3w(3).

**Notes on the proofs and their use.** *Why the archive works in $\mathbb N_\infty$ before passing to Grothendieck groups.* Notice that `CellSemis.cellSemisimplification` never calls `(hBZ k).2.2.1` (`InductionFiniteLength`). Because `jhMult` takes values in $\mathbb N_\infty$, satisfies $0\cdot\infty=0$, and distributes addition over multiplication without finiteness hypotheses, Proposition 7.3y expands $\Phi_\tau(A)$ using finiteness of the row Jacquet modules $A_i$ alone; absent row constituents contribute $0\cdot\Phi_\tau(\dots)=0$ whether or not the column-induced representation has already been shown to have finite length. By contrast, the archive's Grothendieck group `Groth G = IrrCl G →₀ ℤ` (`NontrivialOfIrreducible.lean:185, 239–264`) applies `.toNat` to `jhMult` via `jhMult_ne_top`, so its exactness lemma `cls_exact` requires `HasFiniteLength` on all three terms in advance. Similarly, in Lemma 7.3x(3), `relInd_surjective` projects only the surjectivity half `.1` of `smInd_coinvariants` (leaving the coinvariant-kernel half `.2` and its invariant-functional supplier `DualAverage.exists_invariant_form` unused on this path) and lifts $(P_{\mathrm{col}}\cap J)$-fixed vectors by averaging over the finite orbit $S\subset V_{\sigma_0}$ rather than integrating against a Haar measure on $P_{\mathrm{col}}\cap J$.

*Comparison with the classical proofs.* Bernstein and Zelevinsky define the finite composition multiset $\mathrm{JH}^0(\pi)$ in 1.2 (p. 443) and gluing in 1.11 (p. 445), classify irreducible admissible representations of $G_1\times G_2$ as exterior tensor products in 1.6 (p. 443), prove exactness of induction and Jacquet functors and their commutation with exterior tensor products in Proposition 1.9(a), (g) and Proposition 2.3(a) (pp. 445–446), and deduce admissibility of irreducibles and finite length of cuspidal inductions in Theorems 2.5 and 2.8 (pp. 447–448). [Paper] [Bernstein–Zelevinsky 1977, pp. 443, 445–448](https://www.numdam.org/item/ASENS_1977_4_10_4_441_0/) Zelevinsky's §0 Example (p. 169) states additivity of $\mathrm{JH}^0$ under gluing; Proposition 1.4 (p. 171) shows that $i_{\alpha,\beta}$ and $r_{\beta,\alpha}$ preserve finite length; 1.5 (p. 171) gives the exterior-tensor bijection onto $\mathrm{Irr}\,G_\alpha$ and factorwise commutation of $r$ and $i$; 1.6 (pp. 171–172) deduces that for irreducible $\rho=\rho_1\otimes\dots\otimes\rho_r$ the cell module $F_w(\rho)$ is glued from the column-induced products $\sigma(k_1,\dots,k_r)$ indexed by composition series of each $r_{\beta_i,(n_i)}(\rho_i)$, noting that this computes composition factors for any finite-length $\rho\in\mathrm{Alg}\,G_\beta$; and Proposition 1.7 (pp. 172–173) condenses 1.2 and 1.6 into the graded bialgebra homomorphism $c(\pi_1\times\pi_2)=c(\pi_1)\times c(\pi_2)$ on $R=\bigoplus_{n\ge 0}R(G_n)$ (with length-$2$ cuspidal products classified in Proposition 1.11, p. 175). [Paper] [Zelevinsky 1980, pp. 169, 171–173, 175](https://www.numdam.org/item/ASENS_1980_4_13_2_165_0/) Rather than constructing a multi-index gluing filtration on $F_w(\rho)$ itself, the archive applies `additive_family_expand` directly to the $\mathbb N_\infty$-multiplicity functional $\Phi_\tau$.

*Use in the split theta argument and attribution.* `geometricLemma_of_filtration` (`GeometricLemmaOfFiltration.lean:8–12`) pairs `geometricLemmaFiltration_unconditional` (§7.4.3.4) with `geometricLemma_cell_semisimplification_GL` (`GeometricLemmaCellSemisimplificationGLStatement.lean:7`, forwarding `CellSemis.cellSemisimplification`), and `ThetaLiftGlOfZelevinskyClassification.lean:12` hands the combined `GeometricLemma` package $h_G$ to `Mix.top`. Inside `Mix.cellone` (`MCellone.lean:22–109`), `jacquet_multiplicity_single_cell` expands $m(x_0\boxtimes x_1,r_e(x_0\times x_1))$ over $2\times 2$ size matrices $b$ via `(hG k).1.jhMult_eq` (Theorem 7.3r); on the diagonal matrix $b_0=\operatorname{diag}(d_0,d_1)$, `cell_diag` (`IsSubquotientCompMulSingle.lean:18–107`) proves $\operatorname{cellFunctor}(x_0\boxtimes x_1)\simeq x_0\boxtimes x_1$, giving multiplicity $1$ (`jhMult_self`), while on any $b\ne b_0$ row and column sums force $b_{10}>0$, and `cellone_offdiag` calls `exists_of_cell` (`IsSubquotientCompMulSingle.lean:119–135`, a direct wrapper around `(hG k).2`, Theorem 7.3z) to produce block irreducibles $s_{ij}$ with $s_{10}$ of positive rank occurring in a Jacquet module of $x_1$ and $x_0$ occurring in $s_{00}\times s_{10}$, contradicting the `nolow` callback of `Mix.top`. The companion theorems `offdiag_eq_zero` and `jhMult_jac_multiProd` (`IsSubquotientCompMulSingle.lean:137–218`) apply the same `exists_of_cell` and `cell_diag` pair under disjoint cuspidal supports, and `InducedCellSemisimplification.lean:6–7` instantiates `cellSemisimplification` unconditionally with `bernstein_zelevinsky_finiteness` on the global spectrum branch. The formal proofs are the archive authors' (Alpöge with Claude), with the profinite open-normal-subgroup lemma from Mathlib (Nailin Guan, Yi Song, Xuchun Li, Bryan Wang). The statements, the textbook proofs, the $\mathbb N_\infty$ degeneration analysis, Examples 10 and 11 and the classical comparison are this book's. The read tags are recorded in §7.6.1 under the [cell-constituent supply](#cell-constituent-supply-for-theorem-73z).

#### 7.4.3.7 Exterior-tensor classification on a block Levi

Step 2 of Theorem 7.3z reindexes the finite constituent support of each row Jacquet module $A_i=r_{f_i}(\rho_i)$ on the block-Levi subgroup $\operatorname{Levi}_F(c_{i\bullet})=\prod_{j\in\beta}\mathrm{GL}_{c_{ij}}(F)$ along the map $\Theta_c:\prod_{j\in\beta}\mathrm{IrrCl}(\mathrm{GL}_{c_j}(F))\to\mathrm{IrrCl}(\operatorname{Levi}_F(c))$ sending a tuple of block classes $(s_j)_{j\in\beta}$ to the isomorphism class of $\bigotimes_{j\in\beta}s_j.\mathrm{rep}$, and Step 4 uses irreducibility of exterior tensors again to deduce finite length of block products. Three separate representation-theoretic statements carry that bijection, read here in full from `PiExteriorTensorSmoothIrreducibleIsIrreducible.lean`, `TensorProductDeterminesFactorClasses.lean` and `ExistsEquivPiExteriorTensorBlockLevi.lean` together with their direct suppliers `SchurAdmissible.lean`, `ParabolicInductionTensorProductHasFiniteLength.lean`, `ContractMultilinearApply.lean`, `ExistsIsLocCompAndIsLocLoc.lean`, `NonemptyEquivOfRangeEq.lean`, `InjectiveTensorLiftEquivariantMapsOfIrreducible.lean`, `ExistsEquivExteriorTensorOfIrreducibleProdRep.lean` and `ExistsIrreducibleSmoothQuotient.lean`:

1. an exterior tensor product $\bigotimes_{j\in\beta}\sigma_j$ of smooth irreducible complex representations of $\mathrm{GL}_{c_j}(F)$ is irreducible, so $\Theta_c$ lands in $\mathrm{IrrCl}(\operatorname{Levi}_F(c))$;
2. an equivariant isomorphism $\bigotimes_{j\in\beta}\sigma_j\simeq\bigotimes_{j\in\beta}\sigma'_j$ determines each factor class $[\sigma_j]=[\sigma'_j]$, so $\Theta_c$ is injective;
3. every smooth irreducible complex representation $\tau$ of $\operatorname{Levi}_F(c)$ is equivariantly isomorphic to $\bigotimes_{j\in\beta}\sigma_j$ for smooth irreducibles $\sigma_j$ of $\mathrm{GL}_{c_j}(F)$, so $\Theta_c$ is surjective.

In finite dimensions over $\mathbb C$, Burnside's theorem gives all three at once. On $p$-adic general linear groups the representations are typically infinite-dimensional, and **Schur's scalar lemma does not hold unconditionally for infinite-dimensional irreducible representations**—neither over non-algebraically closed scalar fields, nor over $\mathbb C$ without a finiteness condition such as admissibility or countable dimension. Reading the proof bodies shows that the archive's three theorems rest on sharply different hypotheses. Factor uniqueness (`cl_eq_of_piTensor_equiv`) uses only vector-space bases over $\mathbb C$ and the elementary lattice dichotomy for homomorphisms between irreducible modules, with no admissibility, compact open subgroup, or scalar-endomorphism input at all. Irreducibility (`piTensor_isIrreducible`) requires the scalar-endomorphism property $\operatorname{End}_{\mathrm{GL}_{c_j}(F)}(\sigma_j)=\mathbb C\cdot\mathrm{id}$ in order to invoke Jacobson's density theorem; `schur_admissible` derives this from complex scalars (`IsAlgClosed ℂ`), the compact open subgroup $\mathrm{GL}_{c_j}(\mathcal O)$, and the `IrreducibleAdmissible` clause `(hBZ F).1` of `BernsteinZelevinskyFiniteness`. Exhaustion (`exists_equiv_piTensor_levi`) requires in addition the `InductionFiniteLength` clause `(hBZ F).2.2.1`: because `(hBZ F).1` gives admissibility only on a single $\mathrm{GL}_n(F)$ and not directly on the product group $\operatorname{Levi}_F(c)$, `finFixed_levi` induces $\tau$ parabolically to $\mathrm{GL}_{\Sigma_j c_j}(F)$, bounds invariant subspaces of finite-length representations there by Noetherian–Artinian induction, and embeds $\tau^K$ into $(\operatorname{parInd}_e\tau)^J$ via single-tube extension before splitting off one block factor at a time by finite-coset idempotent projections and multiplicity spaces.

**Example 12 ($\mathrm{GL}_1(F)\times\mathrm{GL}_1(F)$: single-tube fixed-space transfer, multiplicity lines, and $\Theta_{(1,1)}$).** Let $F$ be a nonarchimedean local field with integer ring $\mathcal O$, uniformizer $\varpi$, maximal ideal $\mathfrak p=\varpi\mathcal O$, and residue cardinality $q=|\mathcal O/\mathfrak p|$. Take two $1\times 1$ blocks ($c_1=c_2=1$), so $\operatorname{Levi}_F(c)=T=F^\times\times F^\times\subset\mathrm{GL}_2(F)$ with upper Borel $B_2=TU_2$ and maximal compact open factor $C=\mathrm{GL}_1(\mathcal O)=\mathcal O^\times$.

1. *Single-tube bound (`finFixed_levi`) before knowing $\dim_{\mathbb C}\tau=1$.* Let $(\tau,V)$ be any smooth irreducible complex representation of $T$, and let $K=U_r\times U_r\le T$ ($r\ge 1$), where $U_r=1+\mathfrak p^r\le\mathcal O^\times$. The normalized modulus $\delta_{B_2}^{1/2}(\operatorname{diag}(a_1,a_2))=|a_1a_2^{-1}|_F^{1/2}$ is trivial on $\mathcal O^\times\times\mathcal O^\times$, so on the principal congruence subgroup $J=K_2(r)=I_2+M_2(\mathfrak p^r)\trianglelefteq\mathrm{GL}_2(\mathcal O)$ every $p=\begin{pmatrix}a_1&b\\0&a_2\end{pmatrix}\in B_2\cap K_2(r)$ has $(a_1,a_2)\in K\cap\ker\delta_{B_2}^{1/2}$. For each $u\in V^K$, the single-tube section
   $$
   F_u(g)=\begin{cases}|a_1a_2^{-1}|_F^{1/2}\,\tau(a_1,a_2)u,&g=\begin{pmatrix}a_1&b\\0&a_2\end{pmatrix}k\in B_2K_2(r),\\ 0,&g\notin B_2K_2(r),\end{cases}
   $$
   is well defined on $B_2K_2(r)$, right $K_2(r)$-invariant, and satisfies $F_u(I_2)=u$, embedding $V^K$ linearly into $\bigl(i_{B_2}^{\mathrm{GL}_2}\tau\bigr)^{K_2(r)}$. Under `(hBZ F).1` and `(hBZ F).2.2.1`, $i_{B_2}^{\mathrm{GL}_2}\tau$ has finite length and hence finite-dimensional $K_2(r)$-fixed space (once $\tau\simeq\chi_1\boxtimes\chi_2$ is identified as $1$-dimensional and $\chi_1,\chi_2$ are trivial on $U_r$, $\dim_{\mathbb C}(i_{B_2}^{\mathrm{GL}_2}\tau)^{K_2(r)}=|\mathbb P^1(\mathcal O/\mathfrak p^r)|=(q+1)q^{r-1}$, e.g. $q+1$ at $r=1$), forcing $\dim_{\mathbb C}V^K<\infty$.
2. *Factorization (`exists_extTensor`) and uniqueness (`cl_eq_of_piTensor_equiv`).* Pick $0\ne x\in V$, smooth at some level $U_r\times U_r$. On the second factor $H=F^\times$, $K_c=\operatorname{stab}_r(x)\cap\mathcal O^\times\supseteq U_r$ is compact open, the finite-coset projector $e_{K_c}(v)=[K_c:U_s]^{-1}\sum_{h\in K_c/U_s}\tau(1,h)v$ ($v\in V^{1\times U_s}$, $s\ge r$) splits $V=V^{1\times K_c}\oplus V(1\times K_c)$, and $x\notin V(1\times K_c)$ forces the $H$-null part $\mathcal N(r,K_c)$ to vanish. Minimizing $\dim_{\mathbb C}(W\cap V^{1\times K_c})\ge 1$ among nonzero $H$-stable subspaces $W\subseteq U=V^{\operatorname{stab}_l(x)\times 1}$ extracts an admissible irreducible $F^\times$-subrepresentation $\pi\le\tau|_{1\times F^\times}$. Because $F^\times$ is abelian, every $\pi(b)$ ($b\in F^\times$) belongs to $\operatorname{End}_{F^\times}(\pi)=\mathbb C\cdot\mathrm{id}_{V_\pi}$ by `schur_admissible`, so $\pi=\chi_2$ is $1$-dimensional for a smooth character $\chi_2:F^\times\to\mathbb C^\times$. The multiplicity space $W=\operatorname{Hom}_{F^\times}(\chi_2,\tau|_{1\times F^\times})\cong\{v\in V:\forall b\in F^\times,\,\tau(1,b)v=\chi_2(b)v\}$ then carries a smooth irreducible $F^\times$-representation $\sigma=\chi_1$, likewise $1$-dimensional, and evaluation $\varphi\otimes z\mapsto z\varphi(1)$ gives $\chi_1\boxtimes\chi_2\xrightarrow{\sim}\tau$. Conversely, if $\varphi:\chi_1\boxtimes\chi_2\xrightarrow{\sim}\chi'_1\boxtimes\chi'_2$ sends $1\otimes 1\mapsto\lambda(1\otimes 1)$ ($\lambda\in\mathbb C^\times$), slicing at $(1,1)$ and contracting with $l=(\mathrm{id}_{\mathbb C},\mathrm{id}_{\mathbb C})$ gives $\psi_1(v)=\lambda v$ intertwining $(a,1)$ ($\chi_1=\chi'_1$) and $\psi_2(w)=\lambda w$ intertwining $(1,b)$ ($\chi_2=\chi'_2$). Thus $\Theta_{(1,1)}:\mathrm{IrrCl}(\mathrm{GL}_1(F))^2\xrightarrow{\sim}\mathrm{IrrCl}(T)$ is a bijection, separating the open-cell class $[\chi_2\boxtimes\chi_1]=\Theta_{(1,1)}(\chi_2,\chi_1)$ from the closed-cell class $[\chi_1\boxtimes\chi_2]=\Theta_{(1,1)}(\chi_1,\chi_2)$ whenever $\chi_1\ne\chi_2$ in Example 10(b).

**Example 13 ($\mathrm{GL}_2(F)\times\mathrm{GL}_1(F)$: the infinite-dimensional Steinberg block $\chi\,\mathrm{St}_2\boxtimes\eta$).** Let $L=\mathrm{GL}_2(F)\times\mathrm{GL}_1(F)$ be the $(2,1)$ block-Levi of $\mathrm{GL}_3(F)$ from Examples 2, 4, 9 and 11. Fix unramified smooth characters $\chi,\eta:F^\times\to\mathbb C^\times$ ($\chi|_{\mathcal O^\times}=\eta|_{\mathcal O^\times}=1$), and take $\pi_1=\chi\,\mathrm{St}_2$ on $\mathrm{GL}_2(F)$ and $\pi_2=\eta$ on $\mathrm{GL}_1(F)$ ($V_2=\mathbb C$). Realize $\pi_1$ on the quotient of locally constant functions on the right row-projective line $\mathbb P^1(F)=B_2(F)\setminus\mathrm{GL}_2(F)$ modulo constants,
$$
V_1=C^\infty\bigl(\mathbb P^1(F)\bigr)/\mathbb C\mathbf{1},\qquad \bigl(\pi_1(g)[\phi]\bigr)(x)=\chi(\det g)\,\bigl[\phi(xg)\bigr].
$$
Identify $\mathbb P^1(F)=F\cup\{\infty\}$ by sending $z\in F$ to $B_2(F)\begin{pmatrix}1&0\\z&1\end{pmatrix}$ and $\infty$ to $B_2(F)w_0$, where $w_0=\begin{pmatrix}0&1\\1&0\end{pmatrix}$, so $\begin{pmatrix}a&b\\c&d\end{pmatrix}$ acts by $z\mapsto(az+c)/(bz+d)$.

1. *Admissibility and `schur_admissible` on infinite-dimensional $V_1$.* Under $K_0=\mathrm{GL}_2(\mathcal O)$, $\mathbb P^1(F)$ is a single orbit with $\det(K_0)=\mathcal O^\times\subseteq\ker\chi$; exactness of $K$-invariants in characteristic $0$ (`isCompl_fixed_twKer`) gives $\dim_{\mathbb C}V_1^{K_0}=1-1=0$. Under the principal congruence subgroup $K_2(m)=I_2+M_2(\mathfrak p^m)$ ($m\ge 1$), the orbits on $\mathbb P^1(F)$ correspond to $\mathbb P^1(\mathcal O/\mathfrak p^m)$ of cardinality $(q+1)q^{m-1}$, so
   $$
   \dim_{\mathbb C}V_1^{K_2(m)}=(q+1)q^{m-1}-1\qquad(m\ge 1),
   $$
   which is finite for each $m$ (for $q=2,m=2$, $\dim_{\mathbb C}V_1^{K_2(2)}=5$; for $q=3,m=2$, $\dim_{\mathbb C}V_1^{K_2(2)}=11$) and grows without bound as $m\to\infty$, confirming that $\pi_1$ is infinite-dimensional and admissible. Under the upper Iwahori subgroup $I=\left\{\begin{pmatrix}\mathcal O^\times&\mathcal O\\\mathfrak p&\mathcal O^\times\end{pmatrix}\right\}\le K_0$, $\mathbb P^1(F)$ decomposes into the two orbits $\mathfrak p$ and $\mathbb P^1(F)\setminus\mathfrak p$, so $\dim_{\mathbb C}V_1^I=2-1=1$, spanned by $v_0=[\mathbf{1}_{\mathfrak p}]\ne 0$. Running `schur_admissible` at $v_0$ and $K=K_0$: a matrix $k\in K_0$ fixes $[\mathbf{1}_{\mathfrak p}]$ iff $\mathbf{1}_{\mathfrak p}(xk)-\mathbf{1}_{\mathfrak p}(x)=c$ is constant on the $q+1$ cosets of $\mathbb P^1(\mathbb F_q)$, summing to $(q+1)c=0$, hence $k\in I$. Thus $K_0\cap\operatorname{stab}_{\pi_1}(v_0)=I$, any $\varphi\in\operatorname{End}_{\mathrm{GL}_2(F)}(\pi_1)$ preserves the $1$-dimensional space $V_1^I=\mathbb C v_0$, so $\varphi(v_0)=cv_0$ for a unique $c\in\mathbb C$, and irreducibility of $\pi_1$ forces $\varphi=c\,\mathrm{id}_{V_1}$.
2. *Explicit Jacobson-density projector (`exists_mem_adjoin_eq` and `piTensor_isIrreducible_of_schur`).* Set $u_1=[\mathbf{1}_{\mathcal O}]\in V_1$. On the three nonempty regions $\mathfrak p$, $\mathcal O^\times=\mathcal O\setminus\mathfrak p$ and $\mathbb P^1(F)\setminus\mathcal O$, the pair $(\mathbf{1}_{\mathfrak p},\mathbf{1}_{\mathcal O})$ takes the values $(1,1)$, $(0,1)$ and $(0,0)$, so $v_0$ and $u_1$ are $\mathbb C$-linearly independent in $V_1$. Since $z\mapsto 1/z$ exchanges $\mathfrak p$ with $\mathbb P^1(F)\setminus\mathcal O$ and $\mathcal O$ with $\mathbb P^1(F)\setminus\mathfrak p$, while $[\mathbf{1}_{\mathbb P^1(F)\setminus X}]=-[\mathbf{1}_X]$ in $V_1$ and $\chi(\det w_0)=\chi(-1)=1$, the involution $-\pi_1(w_0)$ swaps $v_0\leftrightarrow u_1$. Choose a set $R_q\subset\mathcal O$ of $q$ coset representatives for $\mathcal O/\mathfrak p$ and form the finite group-algebra averages
   $$
   P_{\mathcal O}=\frac{1}{q}\sum_{c\in R_q}\pi_1\begin{pmatrix}1&0\\c&1\end{pmatrix},\qquad Q_{\mathcal O}=\pi_1(w_0)P_{\mathcal O}\pi_1(w_0)\;\in\;\mathbb C\bigl[\pi_1(\mathrm{GL}_2(F))\bigr].
   $$
   Because $\bigsqcup_{c\in R_q}(-c+\mathfrak p)=\mathcal O$ while $\mathcal O-c=\mathcal O$, one has $P_{\mathcal O}(v_0)=\frac{1}{q}u_1$ and $P_{\mathcal O}(u_1)=u_1$; conjugating by $-\pi_1(w_0)$ gives $Q_{\mathcal O}(v_0)=v_0$ and $Q_{\mathcal O}(u_1)=\frac{1}{q}v_0$. Because $q\ge 2$, the explicit element
   $$
   T_0=\frac{q^2}{q^2-1}\,Q_{\mathcal O}\bigl(\mathrm{id}_{V_1}-P_{\mathcal O}\bigr)\in\mathbb C\bigl[\pi_1(\mathrm{GL}_2(F))\bigr]
   $$
   satisfies $T_0(u_1)=0$ and $T_0(v_0)=\frac{q^2}{q^2-1}\bigl(v_0-\frac{1}{q^2}v_0\bigr)=v_0$. Left-multiplying $T_0$ by any $A\in\mathbb C[\pi_1(\mathrm{GL}_2(F))]$ sending $v_0$ to a prescribed target vector $w\in V_1$ produces an operator in $\mathbb C[\pi_1(\mathrm{GL}_2(F))]$ mapping $v_0\mapsto w$ and $u_1\mapsto 0$, which on any two-term tensor $v_0\otimes y_0+u_1\otimes y_1$ isolates $w\otimes y_0$. On $\pi_1\boxtimes\eta$, any nonzero $L$-subrepresentation $U\le V_1\otimes_{\mathbb C}\mathbb C$ contains some $v\otimes 1\ne 0$, and $(\mathbb C[\pi_1(\mathrm{GL}_2(F))]\otimes\mathrm{id}_{\mathbb C})(v\otimes 1)=V_1\otimes_{\mathbb C}\mathbb C$, so $\pi_1\boxtimes\eta$ is irreducible.
3. *Recovery of factors and $\Theta_{(2,1)}$ in Example 11.* Starting from $\tau=(\chi\,\mathrm{St}_2)\boxtimes\eta$ on $L$ and the nonzero vector $x=v_0\otimes 1$, `finFixed_levi` induces $\tau$ to $\Pi=(\chi\,\mathrm{St}_2)\times\eta$ on $\mathrm{GL}_3(F)$ (of finite length $1$ when $\eta\ne\chi|\cdot|^{\pm 3/2}$ and $2$ when $\eta=\chi|\cdot|^{\pm 3/2}$) and embeds $\tau^{K_2(1)\times U_1}$ ($\dim_{\mathbb C}=q$) into $\Pi^{K_3(1)}$ via $P_{(2,1)}K_3(1)$-tube sections. In `exists_extTensor`, $K_c=\operatorname{stab}_r(x)\cap\mathcal O^\times=\mathcal O^\times$ and $U=V_\tau^{\operatorname{stab}_l(x)\times 1}\subseteq V_\tau^{I\times 1}=\mathbb C(v_0\otimes 1)$ already has dimension $1$, so `exists_irred` immediately selects $X=\mathbb C(v_0\otimes 1)$ with $r|_X\simeq\eta$, while the multiplicity space $W=\operatorname{Hom}_{F^\times}(\eta,\tau|_{1\times F^\times})=\{\varphi_v:c\mapsto v\otimes c\mid v\in V_1\}$ has smooth stabilizer $\operatorname{stab}_{\mathrm{GL}_2(F)}(\varphi_v)=\operatorname{stab}_{\pi_1}(v)$ (detected by evaluating at $y_0=1$ via `homRep_eq_of_apply_eq`) and carries $\sigma\simeq\chi\,\mathrm{St}_2$. By `cl_eq_of_piTensor_equiv`, $\Theta_{(2,1)}$ is injective and surjective; in Example 11 at the resonant exponent $\eta=\chi|\cdot|^{1/2}$, it keeps the three $L$-constituent classes $[(\chi\,\mathrm{St}_2)\boxtimes\chi|\cdot|^{1/2}]$, $[(\chi\circ\det)\boxtimes\chi|\cdot|^{1/2}]$ and $[(\chi|\cdot|^{1/2}\times\chi|\cdot|^{1/2})\boxtimes\chi|\cdot|^{-1/2}]$ distinct because their $\mathrm{GL}_2$-factors have non-isomorphic Borel Jacquet modules ($\chi|\cdot|^{1/2}\boxtimes\chi|\cdot|^{-1/2}$, $\chi|\cdot|^{-1/2}\boxtimes\chi|\cdot|^{1/2}$, and length-$2$ self-resonant, respectively).

**Example 14 (boundary and dropped-hypothesis counterexamples: scalar field and admissibility).** We test what breaks when the scalar-field or admissibility hypotheses of `schur_admissible`, `piTensor_isIrreducible`, or `exists_equiv_piTensor_levi` are removed.

1. *Dropping algebraically closed scalars ($\mathbb C$ replaced by $\mathbb R$ on $\mathrm{GL}_1(\mathbb Q_p)\times\mathrm{GL}_1(\mathbb Q_p)$).* Define $\rho:\mathbb Q_p^\times\to\mathrm{GL}_2(\mathbb R)$ trivial on the compact open subgroup $\mathbb Z_p^\times$ and sending $p\mapsto J=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$, so $\rho(p^m u)=J^m$ ($m\in\mathbb Z$, $u\in\mathbb Z_p^\times$). Then $\rho$ is smooth, admissible ($\dim_{\mathbb R}(\mathbb R^2)^K\le 2<\infty$ for every open $K$), and irreducible over $\mathbb R$ because $\det(XI_2-J)=X^2+1$ has no real root. Yet `exists_eigenvalue` fails on $(\mathbb R^2)^{\mathbb Z_p^\times}=\mathbb R^2$: $\operatorname{End}_{\mathbb R[\mathbb Q_p^\times]}(\rho)=\mathbb R[J]\cong\mathbb C\supsetneq\mathbb R\cdot I_2$. Both classification halves fail over $\mathbb R$:
   - *Irreducibility fails:* in the $4$-dimensional exterior tensor product $\rho\boxtimes_{\mathbb R}\rho$ on $\mathbb Q_p^\times\times\mathbb Q_p^\times$, with basis $e_{ab}=e_a\otimes e_b$, the two $2$-dimensional subspaces
     $$
     U_+=\operatorname{span}_{\mathbb R}\{e_{11}+e_{22},\,e_{12}-e_{21}\},\qquad U_-=\operatorname{span}_{\mathbb R}\{e_{11}-e_{22},\,e_{12}+e_{21}\}
     $$
     are both $(\mathbb Q_p^\times\times\mathbb Q_p^\times)$-invariant ($J\otimes I_2$ sends $e_{11}+e_{22}\mapsto-(e_{12}-e_{21})$ and $e_{12}-e_{21}\mapsto e_{11}+e_{22}$, while $I_2\otimes J$ sends $e_{11}+e_{22}\mapsto e_{12}-e_{21}$ and $e_{12}-e_{21}\mapsto-(e_{11}+e_{22})$, and similarly on $U_-$), splitting $\rho\boxtimes_{\mathbb R}\rho=U_+\oplus U_-$.
   - *Exhaustion fails:* $U_+$ is smooth, admissible, and $\mathbb R$-irreducible on $\mathbb Q_p^\times\times\mathbb Q_p^\times$, yet $U_+\not\simeq\sigma_1\boxtimes_{\mathbb R}\sigma_2$ for any $\mathbb R$-representations $\sigma_1,\sigma_2$ of $\mathbb Q_p^\times$: since $\dim_{\mathbb R}U_+=2$ is prime, one factor $\sigma_i$ would have $\dim_{\mathbb R}\sigma_i=1$, forcing either $(p,1)$ or $(1,p)$ to act on $U_+$ by a real scalar, whereas both $(J\otimes I_2)|_{U_+}$ and $(I_2\otimes J)|_{U_+}$ have characteristic polynomial $X^2+1$.
   - *Factor uniqueness survives:* the proof of `cl_eq_of_piTensor_equiv` uses only field bases and `bijective_or_eq_zero`, so $\sigma_1\boxtimes_{\mathbb R}\sigma_2\simeq\sigma'_1\boxtimes_{\mathbb R}\sigma'_2$ for irreducible $\mathbb R$-representations still forces $\sigma_1\simeq\sigma'_1$ and $\sigma_2\simeq\sigma'_2$.
   (Likewise, over a field of positive characteristic $\ell$ dividing $[K_c:U]$, the coset average `idem_eq_cosetSum` cannot invert $|K_c/U|=0$, breaking `isCompl_fixed_twKer`.)
2. *Dropping admissibility over $\mathbb C$ (locally profinite counterexample vs. $\mathrm{GL}_n(F)$ scope boundary).* Let $K=\mathbb C(t)$ be the rational function field in one indeterminate, give $K^\times$ the discrete topology, and form the locally profinite group $G=K^\times\times\mathbb Z_p^\times$, which possesses the compact open subgroup $C=\{1\}\times\mathbb Z_p^\times$. Let $\pi$ be the complex representation of $G$ on $V=\mathbb C(t)$ given by $\pi(a,u)f=af$. Every vector of $V$ is fixed by the open subgroup $C$, so $\pi$ is smooth, and for any $0\ne f\in V$ and $h\in V\setminus\{0\}$ one has $\pi(h/f,1)f=h$, so $\pi$ has no proper nonzero $G$-subrepresentation and is irreducible over $\mathbb C$. However, $\dim_{\mathbb C}V^C=\dim_{\mathbb C}\mathbb C(t)=\infty$, so $\pi$ is **not admissible** (and $G$ is not $\sigma$-compact, escaping Dixmier's countable-dimension lemma). Here all three admissibility-dependent conclusions fail over $\mathbb C$:
   - *Schur's scalar lemma fails:* multiplication by $t$ lies in $\operatorname{End}_G(\pi)\cong\mathbb C(t)\supsetneq\mathbb C$ and has no complex eigenvalue ($tf=cf$ forces $(t-c)f=0$ in $\mathbb C(t)$, hence $f=0$).
   - *Exterior-tensor irreducibility fails:* the $\mathbb C$-bilinear multiplication map $\mu:\mathbb C(t)\otimes_{\mathbb C}\mathbb C(t)\to\mathbb C(t)$, $\mu(\sum_k f_k\otimes h_k)=\sum_k f_kh_k$, is nonzero ($\mu(1\otimes 1)=1$), has $0\ne t\otimes 1-1\otimes t\in\ker\mu$ because $1,t$ are $\mathbb C$-linearly independent, and $\ker\mu$ is $(G\times G)$-invariant because $\sum_k(a_1f_k)(a_2h_k)=a_1a_2\sum_k f_kh_k=0$ whenever $\sum_k f_kh_k=0$; thus $0\subsetneq\ker\mu\subsetneq V\otimes_{\mathbb C}V$ is a proper nonzero subrepresentation of $\pi\boxtimes_{\mathbb C}\pi$.
   - *Exhaustion fails:* the quotient $\tau=(V\otimes_{\mathbb C}V)/\ker\mu\cong\mathbb C(t)$, with smooth irreducible $(G\times G)$-action $\tau((a_1,u_1),(a_2,u_2))h=a_1a_2h$, is not isomorphic to $\sigma_1\boxtimes_{\mathbb C}\sigma_2$ for any irreducible complex representations $\sigma_1,\sigma_2$ of $G$: on $\tau$, every anti-diagonal element $(g,g^{-1})$ acts as $\mathrm{id}$, which on $\sigma_1\boxtimes_{\mathbb C}\sigma_2$ forces $\sigma_1(g)\otimes\sigma_2(g^{-1})=\mathrm{id}$; contracting the second factor with a dual functional $l\in V_{\sigma_2}^*$ ($l(y)=1$) yields $\sigma_1(g)=l(\sigma_2(g^{-1})y)^{-1}\,\mathrm{id}_{V_{\sigma_1}}\in\mathbb C\cdot\mathrm{id}_{V_{\sigma_1}}$ for all $g\in G$ and symmetrically $\sigma_2(g)\in\mathbb C\cdot\mathrm{id}_{V_{\sigma_2}}$, forcing $\dim_{\mathbb C}\sigma_1=\dim_{\mathbb C}\sigma_2=1$ by irreducibility, against $\dim_{\mathbb C}\tau=\infty$.
   On $\mathrm{GL}_n(F)$ itself, $\sigma$-compactness makes every smooth irreducible representation countably generated over $\mathbb C$, and `(hBZ F).1` asserts that non-admissible smooth irreducibles do not exist; nevertheless, without supplying `(hBZ F).1` and `(hBZ F).2.2.1`, the proof terms `schur_admissible` and `exists_irred` do not cover smooth representations whose open-fixed subspaces can be infinite-dimensional (as already occurs for reducible smooth representations such as $\bigoplus_{n=1}^\infty\mathbf{1}$ of Lemma 7.3w(4), where $V^{\mathcal O^\times}$ is infinite-dimensional and `FinFixed` fails).

**Definitions.** Recall from `SmoothPartStable.lean:19–26, 73–76` and `IsUnitarisableOfCharIff.lean:131–149` that for a complex representation $\rho$ of a topological group $\Gamma$ on $V$ and a subgroup $H\le\Gamma$, the *fixed subspace* is $V^H=\operatorname{fixed}(\rho,H)=\{v\in V:\forall h\in H,\,\rho(h)v=v\}$, the *untwisted coinvariant kernel* is $V(H)=\operatorname{twKer}(\rho,H,1)=\operatorname{span}_{\mathbb C}\{\rho(h)v-v:h\in H,\,v\in V\}$, $\rho$ is *smooth* (`IsSmooth ρ`) if $\operatorname{stab}_\rho(v)=\{g\in\Gamma:\rho(g)v=v\}$ is open in $\Gamma$ for every $v\in V$, and $\rho$ is *admissible* (`IsAdmissible ρ`) if $\rho$ is smooth and $\dim_{\mathbb C}V^K<\infty$ for every open compact subgroup $K\le\Gamma$. Stronger on non-compact open subgroups in appearance, `FinFixed ρ` (`ExistsEquivPiExteriorTensorBlockLevi.lean:26`) is the predicate that $\dim_{\mathbb C}V^K<\infty$ for *every* open subgroup $K\le\Gamma$. For two representations $(\sigma,X)$ of $G$ and $(\rho,Y)$ of $H$, $\sigma\boxtimes\rho=\operatorname{extTensor}(\sigma,\rho)$ (`IsUnitarisableOfCharIff.lean:131`) is the representation of $G\times H$ on $X\otimes_{\mathbb C}Y$ with $(\sigma\boxtimes\rho)(g,h)(x\otimes y)=\sigma(g)x\otimes\rho(h)y$, and for a family $(\rho_a,X_a)_{a\in\alpha}$ of representations of groups $\Gamma_a$, $\bigotimes_{a\in\alpha}\rho_a=\operatorname{piTensor}(\rho)$ (`:139`) is the representation of $\prod_{a\in\alpha}\Gamma_a$ on $\bigotimes_{a\in\alpha}X_a$ (`PiTensorProduct ℂ X`) sending $\bigotimes_a x_a$ to $\bigotimes_a\rho_a(g_a)x_a$. For a subgroup $K\le H$, the *$H$-null part* of a representation $r$ of $H$ on $V$ (`LocEx.nullPart r K`, `ExistsIsLocCompAndIsLocLoc.lean:35`) is
$$
\mathcal N(r,K)=\bigcap_{h\in H}r(h)^{-1}\bigl(V(K)\bigr)=\bigl\{v\in V:\forall h\in H,\ r(h)v\in V(K)\bigr\}.
$$
For representations $\tau$ of $G\times H$ on $X$ and $\rho$ of $H$ on $Y$, the *multiplicity space* $\operatorname{homSpace}(\tau,\rho)=\operatorname{Hom}_H(\rho,\tau|_{1\times H})\subseteq\operatorname{Hom}_{\mathbb C}(Y,X)$ (`ExistsEquivExteriorTensorOfIrreducibleProdRep.lean:18–26`) consists of $\mathbb C$-linear maps $\varphi:Y\to X$ satisfying $\varphi(\rho(h)y)=\tau(1,h)(\varphi(y))$ for all $h\in H,y\in Y$; it carries the $G$-representation $\operatorname{homRep}(\tau,\rho)$ defined by $(\operatorname{homRep}(\tau,\rho)(g)\varphi)(y)=\tau(g,1)(\varphi(y))$ (`:36–54`), together with the $(G\times H)$-intertwining evaluation map $\operatorname{ev}_{\tau,\rho}:\operatorname{homRep}(\tau,\rho)\boxtimes\rho\to\tau$, $\varphi\otimes y\mapsto\varphi(y)$ (`evMap`, `:56–67`). Finally, for a finite index set $\beta$, $\mathbb C$-vector spaces $X_a$ ($a\in\beta$), linear functionals $l_a\in X_a^*$, and $j\in\beta$, the *off-$j$ multilinear contraction* $\operatorname{contr}_{l,j}:\bigotimes_{a\in\beta}X_a\to X_j$ (`TensorProductDeterminesFactorClasses.lean:19–23`; `ContractMultilinearApply.lean:21–64`) is the unique $\mathbb C$-linear lift satisfying
$$
\operatorname{contr}_{l,j}\Bigl(\bigotimes_{a\in\beta}x_a\Bigr)=\Biggl(\prod_{i\in\beta\setminus\{j\}}l_i(x_i)\Biggr)x_j .
$$

**Lemma 7.3aa (admissible Schur's lemma and Jacobson-density irreducibility of exterior tensors).**

1. *(Admissible Schur's lemma over $\mathbb C$.)* Let $G$ be a topological group possessing at least one open compact subgroup $K\le G$, and let $(\pi,N)$ be an irreducible admissible complex representation of $G$. Every $G$-equivariant $\mathbb C$-linear endomorphism $\varphi:N\to N$ is scalar: there exists $c\in\mathbb C$ such that $\varphi=c\cdot\mathrm{id}_N$.
2. *(Algebraic exterior-tensor irreducibility under scalar endomorphisms.)* Let $\alpha$ be a finite index set, let $\Gamma_a$ ($a\in\alpha$) be groups, and let $(\rho_a,X_a)$ be irreducible complex representations of $\Gamma_a$ such that for every $a\in\alpha$, every $\Gamma_a$-equivariant $\mathbb C$-linear endomorphism of $X_a$ has the form $c\cdot\mathrm{id}_{X_a}$ ($c\in\mathbb C$). Then the exterior tensor product $\bigotimes_{a\in\alpha}\rho_a$ is an irreducible complex representation of $\prod_{a\in\alpha}\Gamma_a$.
3. *(Block-Levi specialization.)* Let $F$ be a nonarchimedean local field, let $\beta$ be a finite index set, let $c_j$ ($j\in\beta$) be finite decidable coordinate sets, and let $s_j\in\mathrm{IrrRep}(\mathrm{GL}_{c_j}(F))$. Conditional on the `IrreducibleAdmissible` clause `(hBZ F).1` of `BernsteinZelevinskyFiniteness` and openness and compactness of $\mathrm{GL}_{c_j}(\mathcal O)$ (`SplitFlip.isOpen_KO`, `SplitFlip.isCompact_KO`), the exterior tensor product $\bigotimes_{j\in\beta}s_j.\rho$ is smooth and irreducible on $\operatorname{Levi}_F(c)=\prod_{j\in\beta}\mathrm{GL}_{c_j}(F)$.

*Proof.* (1) (`SchurAdmissibility.schur_admissible`, `SchurAdmissible.lean:7–69`, forwarded by `SchurAdm.schur_admissible`, `SchurAdmissibleAlt.lean:17–18`.) Irreducibility gives $N\ne 0$ (the proof term also handles $N=0$ directly with $c=0$, `:13–14`); pick $0\ne v\in N$. Because $\pi$ is smooth (`hadm.1`), the stabilizer $S=\operatorname{stab}_\pi(v)\le G$ is an open subgroup of $G$ (`:17–29`), hence also closed (`S.isClosed_of_isOpen`, `:30`). Intersecting with the open compact subgroup $K$ produces a subgroup $L=K\cap S\le G$ that is both open (`hKo.inter hSo`, `:31–32`) and compact, as a closed subset of compact $K$ (`hKc.inter_right hSc`, `:33–34`). Admissibility (`hadm.2`) therefore makes the fixed subspace $N^L$ finite-dimensional over $\mathbb C$ (`:35`), and $0\ne v\in N^L$ makes $N^L$ nontrivial (`:41–43`). Because $\varphi$ commutes with $\pi(G)$, $\varphi(N^L)\subseteq N^L$ (`:44–48`). Because $\mathbb C$ is algebraically closed (`IsAlgClosed ℂ`) and $0<\dim_{\mathbb C}N^L<\infty$, Mathlib's `Module.End.exists_eigenvalue` (`Mathlib/LinearAlgebra/Eigenspace/Triangularizable.lean:63–66`) supplies an eigenvalue $c\in\mathbb C$ and a nonzero eigenvector $w\in N^L\subseteq N$ with $\varphi(w)=cw$ (`:49–52`). In the full space $N$, the eigenspace $U=\ker(\varphi-c\cdot\mathrm{id}_N)$ is $G$-invariant because $\varphi(\pi(g)x)=\pi(g)\varphi(x)=c\,\pi(g)x$ for $x\in U$ (`:53–58`), and $U\ne 0$ because $0\ne w\in U$. Since $\pi$ is irreducible, $U=N$, so $\varphi=c\cdot\mathrm{id}_N$ (`:60–68`).

(2) (`ProdFiniteLength.exists_mem_adjoin_eq` and `piTensor_isIrreducible_of_schur`, `ParabolicInductionTensorProductHasFiniteLength.lean:39–208`.) First fix one factor $(G,V,\pi)$ satisfying irreducibility and the scalar-endomorphism hypothesis, and let $A=\mathbb C[\pi(G)]\subseteq\operatorname{End}_{\mathbb C}(V)$ be the $\mathbb C$-subalgebra generated by $\pi(G)$ (`:45–46`). Since $\pi$ is $G$-irreducible, $V\ne 0$ and the $A$-submodules of $V$ coincide with the $G$-subrepresentations of $\pi$, so $V$ is a simple $A$-module (`IsSimpleModule A V`, `:48–80`). Any $A$-linear endomorphism $\psi\in\operatorname{End}_A(V)$ is $\mathbb C$-linear and $G$-equivariant, hence equals $c\cdot\mathrm{id}_V$ for some $c\in\mathbb C$ (`:80–83`). Consequently, any $\mathbb C$-linear operator $f\in\operatorname{End}_{\mathbb C}(V)$ commutes with $\operatorname{End}_A(V)$ (`:84–89`), and Mathlib's Jacobson density theorem (`jacobson_density`, `Mathlib/RingTheory/SimpleModule/Basic.lean:568–577`—proved by projecting $V^s$ onto the cyclic $A$-submodule $A\cdot(m)_{m\in s}$ along a semisimple complement and commuting the diagonal action of $f$ through that projection) yields $T\in A=\mathbb C[\pi(G)]$ with $T(y)=f(y)$ for every $y$ in any given finite subset $s\subset V$ (`exists_mem_adjoin_eq`, `:90–91`).

Now return to the finite family $(\rho_a,X_a)_{a\in\alpha}$. Each $X_a$ is nontrivial (`:101–108`); picking $0\ne x_a\in X_a$ and $l_a\in X_a^*$ with $l_a(x_a)=1$ (`Module.Projective.exists_dual_eq_one ℂ`), the product multilinear form sends $\bigotimes_a x_a$ to $\prod_a 1=1\ne 0$, so $\bigotimes_{a\in\alpha}X_a$ is nontrivial (`ProdSupport.nontrivial_piTensor`, `ExistsInSupportOfMultiProd.lean:32–42`; `:109–120`). Let $U\le\bigotimes_{a\in\alpha}\rho_a$ be a $\prod_a\Gamma_a$-subrepresentation and suppose $U\ne 0$, witnessed by $0\ne x\in U$ (`:121–128`). For each $i\in\alpha$, the set $A_{\mathrm{sub}}(i)$ of $T\in\operatorname{End}_{\mathbb C}(X_i)$ such that $\mathrm{PiTensorProduct.map}(\mathrm{id}[i\mapsto T])(U)\subseteq U$ is a $\mathbb C$-subalgebra of $\operatorname{End}_{\mathbb C}(X_i)$ (`:130–149`). Since $\bigotimes_a\rho_a$ acts at $\mathrm{mulSingle}(i,g)$ as $\mathrm{PiTensorProduct.map}(\mathrm{id}[i\mapsto\rho_i(g)])$ (`piTensor_mulSingle_eq_map`, `:25–37`), $U$-invariance gives $\mathbb C[\rho_i(\Gamma_i)]\subseteq A_{\mathrm{sub}}(i)$ (`:150–154`), and induction on finite subsets of $\alpha$ shows that $\mathrm{PiTensorProduct.map}((T_a)_{a\in\alpha})(U)\subseteq U$ whenever $T_a\in A_{\mathrm{sub}}(a)$ for all $a\in\alpha$ (`:155–173`). Choose a $\mathbb C$-basis $b_a$ of each $X_a$, inducing the tensor basis $B_q=\bigotimes_a b_a(q_a)$ of $\bigotimes_a X_a$ (`Basis.piTensorProduct`, `Mathlib/LinearAlgebra/PiTensorProduct/Basis.lean:33–55`; `:177–178`). Since $x\ne 0$, pick an index tuple $p$ in the finite support $\operatorname{supp}(x)$ of $B.\mathrm{repr}(x)$ with coefficient $c_p=B.\mathrm{repr}(x)(p)\ne 0$ (`:179–182`). Given any pure tensor $\bigotimes_a v_a$, define $f_a\in\operatorname{End}_{\mathbb C}(X_a)$ by $f_a(w)=b_a.\mathrm{coord}(p_a)(w)\,v_a$ (`:183`). On the finite subset $S_a=\{b_a(q_a):q\in\operatorname{supp}(x)\}\subset X_a$, Jacobson density supplies $T_a\in\mathbb C[\rho_a(\Gamma_a)]\subseteq A_{\mathrm{sub}}(a)$ agreeing with $f_a$ on $S_a$ (`:184–189`). Expanding $x=\sum_{q\in\operatorname{supp}(x)}c_q B_q$ shows
$$
\mathrm{PiTensorProduct.map}(T)(x)=\mathrm{PiTensorProduct.map}(f)(x)=c_p\bigotimes_{a\in\alpha}v_a\;\in\;U
$$
(`:190–204`). Since $c_p\ne 0$, $\bigotimes_a v_a\in U$ (`:205`), and since pure tensors span $\bigotimes_a X_a$, $U=\top$ (`:175, 206–207`).

(3) (`ExtTensorIrr.piTensor_isIrreducible`, `PiExteriorTensorSmoothIrreducibleIsIrreducible.lean:15–25`, wrapped at `PiExteriorTensorSmoothIrreducibleIsIrreducibleStatement.lean:9–10`.) Smoothness of $\bigotimes_j s_j.\rho$ is `isSmooth_piTensor` (`IsUnitarisableOfCharIff.lean:267`). Projecting `(hBZ F).1 : IrreducibleAdmissible F` (`:20`) makes each $s_j.\rho$ admissible on $\mathrm{GL}_{c_j}(F)$; applying (1) with $K=\mathrm{GL}_{c_j}(\mathcal O)$ (`SplitFlip.isOpen_KO`, `SplitFlip.isCompact_KO`) supplies the scalar-endomorphism hypothesis of (2) at every $j\in\beta$ (`:21–24`). $\square$

**Lemma 7.3ab (multilinear contraction and unconditional factor-class uniqueness).** Let $\beta$ be a finite index set and let $\Gamma_j$ ($j\in\beta$) be groups equipped with topologies.

1. *(Separation by coordinate contractions.)* For $\mathbb C$-vector spaces $X_a$ ($a\in\beta$), every $j\in\beta$, and every nonzero tensor $0\ne y\in\bigotimes_{a\in\beta}X_a$, there exist $\mathbb C$-linear functionals $l_a\in X_a^*$ ($a\in\beta$) such that $\operatorname{contr}_{l,j}(y)\ne 0$.
2. *(Single-factor equivariance.)* For complex representations $(\rho_a,X_a)$ of $\Gamma_a$, functionals $l_a\in X_a^*$, $j\in\beta$, $g\in\Gamma_j$, $x\in\prod_{a\in\beta}X_a$, $v\in X_j$, and $y\in\bigotimes_{a\in\beta}X_a$,
   $$
   \bigotimes_{a\in\beta}x[j\mapsto\rho_j(g)v]_a=\Bigl(\bigotimes_{a\in\beta}\rho_a\Bigr)\bigl(\mathrm{mulSingle}(j,g)\bigr)\Bigl(\bigotimes_{a\in\beta}x[j\mapsto v]_a\Bigr)
   $$
   and $\operatorname{contr}_{l,j}\bigl((\bigotimes_a\rho_a)(\mathrm{mulSingle}(j,g))y\bigr)=\rho_j(g)\bigl(\operatorname{contr}_{l,j}(y)\bigr)$.
3. *(Factor-class determination, with no admissibility or Schur-scalar hypothesis.)* For tuples $s,s'\in\prod_{j\in\beta}\mathrm{IrrRep}(\Gamma_j)$, if $\bigotimes_{j\in\beta}s_j.\rho\simeq\bigotimes_{j\in\beta}s'_j.\rho$ as representations of $\prod_{j\in\beta}\Gamma_j$, then $s_j.\mathrm{cl}=s'_j.\mathrm{cl}$ (that is, $s_j.\rho\simeq s'_j.\rho$) for every $j\in\beta$.

*Proof.* (1) (`TensorFactorUnique.exists_contr_ne_zero`, `TensorProductDeterminesFactorClasses.lean:25–42`.) Choose a $\mathbb C$-basis $b_a$ of each $X_a$, with tensor basis $B_p=\bigotimes_{a\in\beta}b_a(p_a)$. Since $y\ne 0$, there is a multi-index $p$ with $B.\mathrm{repr}(y)(p)\ne 0$ (`:29–32`). Set $l_a=b_a.\mathrm{coord}(p_a)\in X_a^*$. On any pure tensor $\bigotimes_a w_a$, one has $b_j.\mathrm{coord}(p_j)\bigl(\operatorname{contr}_{l,j}(\bigotimes_a w_a)\bigr)=\bigl(\prod_{i\ne j}l_i(w_i)\bigr)l_j(w_j)=\prod_{a\in\beta}l_a(w_a)=B.\mathrm{coord}(p)(\bigotimes_a w_a)$ (`Finset.prod_erase_mul`, `:34–38`), so $b_j.\mathrm{coord}(p_j)\circ\operatorname{contr}_{l,j}=B.\mathrm{coord}(p)$ on all of $\bigotimes_a X_a$. Evaluating at $y$ gives $b_j.\mathrm{coord}(p_j)(\operatorname{contr}_{l,j}(y))=B.\mathrm{repr}(y)(p)\ne 0$, whence $\operatorname{contr}_{l,j}(y)\ne 0$ (`:39–41`).

(2) (`tprod_update_mulSingle` and `contr_mulSingle`, `:45–68`.) Because $\mathrm{mulSingle}(j,g)$ equals $g$ at $j$ and $1$ at every $a\ne j$, where $\rho_a(1)=\mathrm{id}_{X_a}$, the update identity holds coordinatewise on pure tensors (`:58–67`), and the contraction identity holds on scalar multiples of pure tensors—since the scalar product $\prod_{i\ne j}l_i(\rho_i(1)x_i)=\prod_{i\ne j}l_i(x_i)$ is unchanged while the $j$-th slot becomes $\rho_j(g)x_j$—and extends by linearity (`:48–55`).

(3) (`cl_eq_of_piTensor_equiv`, `:69–98`, wrapped at `TensorProductDeterminesFactorClassesStatement.lean:9–10`.) Let $\varphi:\bigotimes_a s_a.\rho\xrightarrow{\sim}\bigotimes_a s'_a.\rho$ be an equivariant isomorphism and fix $j\in\beta$. Each $s_a.\rho$ is irreducible, so its space $V_a$ is nontrivial (`nontrivial_of_irreducible`, `:72`); choose a $\mathbb C$-basis $b_a$ of $V_a$, pick one basis index $p_a$ in each coordinate, and set $x_a=b_a(p_a)\in V_a$ (`:73–75`). The basis element $x_\otimes=\bigotimes_a x_a=B_p$ is nonzero (`:76–78`), and injectivity of $\varphi$ gives $y=\varphi(x_\otimes)\ne 0$ (`:79`). Choose functionals $l_a\in(V'_a)^*$ with $\operatorname{contr}_{l,j}(y)\ne 0$ by (1) (`:80`), and define $\psi_j:V_j\to V'_j$ by
$$
\psi_j(v)=\operatorname{contr}_{l,j}\Bigl(\varphi\Bigl(\bigotimes_{a\in\beta}x[j\mapsto v]_a\Bigr)\Bigr)
$$
(`:81–82`). By (2) and $\mathrm{mulSingle}(j,g)$-equivariance of $\varphi$, $\psi_j(s_j.\rho(g)v)=s'_j.\rho(g)(\psi_j(v))$, so $\psi_j$ is a $\Gamma_j$-intertwining map (`:83–88`). Evaluating at $v=x_j$ gives $x[j\mapsto x_j]=x$, hence $\psi_j(x_j)=\operatorname{contr}_{l,j}(\varphi(x_\otimes))=\operatorname{contr}_{l,j}(y)\ne 0$, so $\psi_j\ne 0$ (`:89–93`). Because $s_j.\rho$ and $s'_j.\rho$ are both irreducible, any intertwining map between them is either bijective or zero (`Representation.IsIrreducible.bijective_or_eq_zero`, `:96`: $\ker\psi_j\ne\top\implies\ker\psi_j=\bot$ and $\operatorname{im}\psi_j\ne\bot\implies\operatorname{im}\psi_j=\top$). Thus $\psi_j$ is bijective and defines an equivariant isomorphism $s_j.\rho\xrightarrow{\sim}s'_j.\rho$, proving $s_j.\mathrm{cl}=s'_j.\mathrm{cl}$ (`IrrRep.cl_eq_iff`, `:97`). $\square$

**Proposition 7.3ac (idempotent null parts, minimal fixed-rank extraction, and exterior-tensor exhaustion on finite products).**

1. *(Compact-subgroup idempotent splitting and null part.)* Let $H$ be a topological group, let $(r,V)$ be a smooth complex representation of $H$, and let $K\le H$ be a compact subgroup. Then $V=V^K\oplus V(K)$ (`LocGL.isCompl_fixed_twKer`), with projection $e_K:V\to V^K$ along $V(K)$ given on any $v\in V^U$ ($U\trianglelefteq K$ open normal of finite index) by the finite coset average $e_K(v)=|K/U|^{-1}\sum_{q\in K/U}r(q.\mathrm{out})v$. Consequently, the $H$-null part $\mathcal N(r,K)$ is $H$-invariant, is stable under every $\mathbb C$-linear endomorphism of $V$ commuting with $r(H)$, satisfies $V^K\cap\mathcal N(r,K)=0$, and contains every $H$-invariant subspace $W\subseteq V$ with $W\cap V^K=0$.
2. *(Minimal fixed-rank irreducible extraction.)* Let $H$ be a topological group, let $(r,V)$ be a smooth complex representation of $H$, and let $K\le H$ be an open subgroup such that every $H$-invariant subspace $W\subseteq V$ with $W\cap V^K=0$ vanishes. If $U\subseteq V$ is a nonzero $H$-invariant subspace satisfying $\dim_{\mathbb C}(U\cap V^{K'})<\infty$ for every open subgroup $K'\le H$, then $U$ contains a smooth irreducible admissible $H$-subrepresentation $\pi$ (`LocEx.exists_irred`).
3. *(Multiplicity-space evaluation isomorphism.)* Let $G,H$ be topological groups, let $(\tau,X)$ be a smooth irreducible complex representation of $G\times H$, and let $(\rho,Y)$ be an irreducible complex representation of $H$ satisfying $\operatorname{End}_H(\rho)=\mathbb C\cdot\mathrm{id}_Y$ and $\operatorname{Hom}_H(\rho,\tau|_{1\times H})\ne 0$. Then the evaluation map $\operatorname{ev}_{\tau,\rho}:\operatorname{homRep}(\tau,\rho)\boxtimes\rho\to\tau$ is a $(G\times H)$-equivariant isomorphism, and $\sigma=\operatorname{homRep}(\tau,\rho)$ is smooth and irreducible on $G$.
4. *(Finite-product exhaustion under `FinFixed`.)* Let $\beta$ be a finite index set and let $\Gamma_j$ ($j\in\beta$) be topological groups, each possessing an open compact subgroup $C_j\le\Gamma_j$. Every smooth irreducible complex representation $(\tau,V)$ of $\prod_{j\in\beta}\Gamma_j$ satisfying `FinFixed τ` ($\dim_{\mathbb C}V^K<\infty$ for every open subgroup $K\le\prod_{j\in\beta}\Gamma_j$) is equivariantly isomorphic to $\bigotimes_{j\in\beta}s_j.\rho$ for some tuple $s\in\prod_{j\in\beta}\mathrm{IrrRep}(\Gamma_j)$ (`LeviFactor.exists_piTensor`).

*Proof.* (1) (`LocGL.exists_normal_fix`, `isCompl_fixed_twKer`, `idem`, `idem_eq_cosetSum` in `NonemptyEquivOfRangeEq.lean:328–423`; `LocEx.nullPart`, `nullPart_act`, `nullPart_comm`, `le_nullPart`, `eq_zero_of_mem_nullPart` in `ExistsIsLocCompAndIsLocLoc.lean:35–73`.) For any $v\in V$, smoothness makes $\operatorname{stab}_K(v)$ open in compact $K$, hence of finite index, so its normal core $U\trianglelefteq K$ has finite index and fixes $v$ (`:328–344`). On any generator $r(n)u-u$ of $V(K)$ with $u\in V^{U_0}$, right multiplication by $n$ permutes $K/U$ for every finite-index normal $U\le U_0$, so $\sum_{q\in K/U}r(q.\mathrm{out})(r(n)u-u)=0$ (`:353–361`); intersecting normal subgroups across finite linear combinations shows that every $v\in V^K\cap V(K)$ satisfies $|K/U|\cdot v=0$ for a finite-index normal $U\trianglelefteq K$, forcing $v=0$ because $|K/U|\ne 0$ in $\mathbb C$ (`:371–377`). Conversely, for any $v\in V^U$, left multiplication on $K/U$ puts $\Sigma_U(v)=\sum_{q\in K/U}r(q.\mathrm{out})v\in V^K$, while $\Sigma_U(v)-|K/U|\cdot v=\sum_{q\in K/U}(r(q.\mathrm{out})v-v)\in V(K)$; dividing by $|K/U|\in\mathbb C^\times$ decomposes $v=e_K(v)+(v-e_K(v))\in V^K\oplus V(K)$ (`:378–423`). Next, $r(h)\mathcal N(r,K)\subseteq\mathcal N(r,K)$ follows from $r(h')r(h)=r(h'h)$ (`nullPart_act`, `ExistsIsLocCompAndIsLocLoc.lean:37–42`), and any $T\in\operatorname{End}_{\mathbb C}(V)$ commuting with $r(H)$ maps $V(K)$ into $V(K)$ on generators $T(r(k)v-v)=r(k)(Tv)-Tv$ and commutes with $r(h)$, preserving $\mathcal N(r,K)$ (`nullPart_comm`, `:44–52`). Evaluating at $h=1$ puts $V^K\cap\mathcal N(r,K)\subseteq V^K\cap V(K)=0$ (`eq_zero_of_mem_nullPart`, `:68–73`). Finally, if $W\subseteq V$ is $H$-invariant with $W\cap V^K=0$, then for every $x\in W$ and $h\in H$ the coset average $e_K(r(h)x)$ belongs to both $W$ (as a $\mathbb C$-linear combination of $H$-translates of $x$) and $V^K$, hence equals $0$, which means $r(h)x\in\ker e_K=V(K)$, i.e. $x\in\mathcal N(r,K)$ (`le_nullPart`, `:56–66`).

(2) (`LocEx.exists_irred`, `ExistsIsLocCompAndIsLocLoc.lean:76–113`.) Among all nonzero $H$-invariant subspaces $W\subseteq U$, select one minimizing the nonnegative integer $\dim_{\mathbb C}(W\cap V^K)$ (`wf.has_min`, `:81–83`). Let $X\subseteq W$ be the $H$-subrepresentation generated by $W\cap V^K$, defined as the intersection of all $H$-invariant subspaces containing $W\cap V^K$ (`:84–87`). Since $W\ne 0$, the hypothesis forces $W\cap V^K\ne 0$, so $X\ne 0$ (`:88`). Restricting smooth $r$ to $X$ preserves open stabilizers, so $\pi=r|_X$ is smooth (`:89–93`), and for every open $K'\le H$ the inclusion $X^{K'}\hookrightarrow U\cap V^{K'}$ gives $\dim_{\mathbb C}X^{K'}<\infty$, proving admissibility (`:109–112`). If $0\ne Y\subseteq X$ is an $H$-invariant subspace, then $Y\subseteq X\subseteq W\subseteq U$ belongs to the minimizing family, so $\dim_{\mathbb C}(Y\cap V^K)\ge\dim_{\mathbb C}(W\cap V^K)$. Because $Y\cap V^K\subseteq W\cap V^K$ and $\dim_{\mathbb C}(W\cap V^K)\le\dim_{\mathbb C}(U\cap V^K)<\infty$, equality of finite dimensions forces $Y\cap V^K=W\cap V^K$ (`Submodule.eq_of_le_of_finrank_le`, `:103–105`). Thus $Y$ is an $H$-invariant subspace containing $W\cap V^K$, whence $X\subseteq Y$ by definition of $X$ and $Y=X$ (`:106–107`).

(3) (`EvalInj.lift_subtype_injective`, `InjectiveTensorLiftEquivariantMapsOfIrreducible.lean:12–121`; `TensorFactor.exists_equiv_extTensor`, `ExistsEquivExteriorTensorOfIrreducibleProdRep.lean:76–176`.) Set $M=\operatorname{Hom}_H(\rho,\tau|_{1\times H})$. We first show that $\operatorname{ev}_{\tau,\rho}:M\otimes_{\mathbb C}Y\to X$ is injective. Any $t\in\ker(\operatorname{ev}_{\tau,\rho})$ lies in $M'\otimes_{\mathbb C}Y$ for a finite-dimensional subspace $M'\subseteq M$ (`exists_finite_submodule_left_of_setFinite`, `InjectiveTensorLiftEquivariantMapsOfIrreducible.lean:98–100`). Choosing a finite basis $\varphi_0,\dots,\varphi_{m-1}$ of $M'$ expands $t=\sum_{i=0}^{m-1}\varphi_i\otimes y_i$ with $\sum_{i=0}^{m-1}\varphi_i(y_i)=0$ (`:102–116`). We prove by induction on $m$ (`eq_zero_of_sum_intertwining_apply_eq_zero`, `:12–86`) that if $\varphi_0,\dots,\varphi_{m-1}\in M$ are $\mathbb C$-linearly independent and $\sum_{i=0}^{m-1}\varphi_i(y_i)=0$, then $y_0=\dots=y_{m-1}=0$. The case $m=0$ is vacuous. For $m+1$, let $\Phi:Y^{m+1}\to X$ be $\Phi(w_0,\dots,w_m)=\sum_{i=0}^m\varphi_i(w_i)$; its kernel $S=\ker\Phi$ is invariant under the diagonal $H$-action because each $\varphi_i$ is $H$-equivariant (`:23–30`). Let $p:S\to Y$ be projection onto the last coordinate $w_m$. If $w\in S$ satisfies $w_m=0$, then $\sum_{i=0}^{m-1}\varphi_i(w_i)=0$, so the induction hypothesis gives $w_0=\dots=w_{m-1}=0$; hence $p$ is injective (`:31–46`). Since $p(S)\le\rho$ and $\rho$ is irreducible, either $p(S)=0$—in which case injectivity of $p$ gives $S=0$ and $y=0$ (`:52–58`)—or $p(S)=Y$, so $p:S\xrightarrow{\sim}Y$ is a linear isomorphism satisfying $p^{-1}(\rho(h)v)=(\rho(h)(p^{-1}(v))_i)_{i=0}^m$ (`:59–70`). In the latter case, for each $0\le j<m$ the map $T_j=\mathrm{proj}_j\circ p^{-1}\in\operatorname{End}_H(\rho)$ equals $c_j\cdot\mathrm{id}_Y$ by the scalar-endomorphism hypothesis (`:71–77`), so $(c_0 v,\dots,c_{m-1}v,v)=p^{-1}(v)\in\ker\Phi$ for all $v\in Y$, i.e. $\sum_{j=0}^{m-1}c_j\varphi_j+1\cdot\varphi_m=0$ in $M$, contradicting linear independence (`:78–85`). Thus $\operatorname{ev}_{\tau,\rho}$ is injective (`ExistsEquivExteriorTensorOfIrreducibleProdRep.lean:104`).

Now pick $0\ne\iota\in M$ and $y_0\in Y$ with $\iota(y_0)\ne 0$ (hence $y_0\ne 0$, `:105–110`). Then $\operatorname{ev}_{\tau,\rho}(\iota\otimes y_0)=\iota(y_0)\ne 0$, so the $(G\times H)$-intertwiner $\operatorname{ev}_{\tau,\rho}$ onto irreducible $\tau$ is nonzero, hence surjective (`surjective_or_eq_zero`, `:111–113`), and therefore an equivariant isomorphism (`:114–115`). For smoothness of $\sigma=\operatorname{homRep}(\tau,\rho)$ (`:116–122`), let $\varphi\in M$. Smoothness of $\tau$ gives an open neighborhood $U_\varphi$ of $1$ in $G$ fixing $\varphi(y_0)$ under $g\mapsto\tau(g,1)$. For $g\in U_\varphi$, the difference $\delta_{g,\varphi}=\sigma(g)\varphi-\varphi:Y\to X$ (`diffMap`, `:76–84`) is an $H$-intertwining map out of irreducible $\rho$ vanishing at $y_0\ne 0$, so `injective_or_eq_zero` forces $\delta_{g,\varphi}=0$, i.e. $\sigma(g)\varphi=\varphi$ (`homRep_eq_of_apply_eq`, `:85–94`). For irreducibility of $\sigma$ (`:123–176`), $0\ne\iota\in M$ gives $\bot\ne\top$. Given a $G$-subrepresentation $S\le\sigma$, its image $U_S=\operatorname{ev}_{\tau,\rho}(S\otimes_{\mathbb C}Y)\subseteq X$ is $(G\times H)$-invariant (`:129–143`), so $U_S=0$ or $U_S=X$ by irreducibility of $\tau$. If $U_S=0$, then $\psi(z)=\operatorname{ev}_{\tau,\rho}(\psi\otimes z)=0$ for all $\psi\in S,z\in Y$, so $S=0$ (`:145–153`). If $U_S=X$, choose $l\in Y^*$ with $l(y_0)=1$ and set $P=\mathrm{id}_M\otimes l:M\otimes_{\mathbb C}Y\to M$, which maps $S\otimes_{\mathbb C}Y$ into $S$ (`:157–167`). For any $\varphi\in M$, $\operatorname{ev}_{\tau,\rho}(\varphi\otimes y_0)\in U_S$ equals $\operatorname{ev}_{\tau,\rho}(t)$ for some $t\in S\otimes_{\mathbb C}Y$; injectivity of $\operatorname{ev}_{\tau,\rho}$ forces $t=\varphi\otimes y_0$ in $M\otimes_{\mathbb C}Y$, whence $\varphi=P(\varphi\otimes y_0)=P(t)\in S$, giving $S=\top$ (`:168–176`).

(4) (`LeviFactor.exists_extTensor`, `exists_piTensor_fin`, `exists_piTensor`, `ExistsEquivPiExteriorTensorBlockLevi.lean:144–302`.) First consider a two-factor product $G\times H$ with compact open $C\le H$ and $(\tau,V)$ smooth, irreducible and satisfying `FinFixed τ` (`exists_extTensor`, `:144–208`). Pick $0\ne x\in V$, write $l=\tau|_{G\times 1}$ and $r=\tau|_{1\times H}$ (both smooth), and set $K_c=\operatorname{stab}_r(x)\cap C\le H$, which is open and compact with $x\in V^{K_c}$ (`:147–157`). Since $(g,1)$ commutes with $(1,h)$, part (1) makes $\mathcal N(r,K_c)$ a $(G\times H)$-subrepresentation of irreducible $\tau$ disjoint from $V^{K_c}\ni x\ne 0$, so $\mathcal N(r,K_c)=0$, and every $H$-invariant $Y\subseteq V$ with $Y\cap V^{K_c}=0$ vanishes (`:158–167`). Put $L=\operatorname{stab}_l(x)\le G$ (open) and $U=V^{L\times 1}\ni x\ne 0$, which is $H$-invariant (`:168–176`); for every open $K'\le H$, $L\times K'$ is open in $G\times H$ and $U\cap V^{1\times K'}=V^{L\times K'}$ is finite-dimensional by `FinFixed τ` (`:177–185`). Part (2) therefore produces a smooth irreducible admissible $H$-subrepresentation $\pi\le r$ with nonzero inclusion $f\in\operatorname{Hom}_H(\pi,r)$ (`:186`). Lemma 7.3aa(1) (with compact open $C\le H$) gives $\operatorname{End}_H(\pi)=\mathbb C\cdot\mathrm{id}$ (`:187–190`), and part (3) yields a smooth irreducible $G$-representation $(\sigma,X)$ and an isomorphism $e:\tau\xrightarrow{\sim}\sigma\boxtimes\pi$ (`:191–193`). Moreover, $\sigma$ inherits `FinFixed`: picking $0\ne y\in V_\pi$ and $l^*\in V_\pi^*$ with $l^*(y)=1$, for any open $K\le G$ the map $w\mapsto e^{-1}(w\otimes y)$ embeds $X^K$ injectively (with left inverse $(\mathrm{id}_X\otimes l^*)\circ e$) into $V^{K\times\operatorname{stab}_\pi(y)}$, which is finite-dimensional because $K\times\operatorname{stab}_\pi(y)$ is open (`:194–207`).

Now induct on $n\in\mathbb N$ for $\beta=\mathrm{Fin}\,n$ (`exists_piTensor_fin`, `:211–270`). At $n=0$, $\prod_{j\in\mathrm{Fin}\,0}\Gamma_j=\{1\}$ acts trivially, so irreducibility of $\tau$ means $V$ is a simple $\mathbb C$-module, hence $\dim_{\mathbb C}V=1$ (`isSimpleModule_iff_finrank_eq_one`, `Mathlib/RingTheory/SimpleModule/Rank.lean:17–21`), equivariantly isomorphic to $\mathbb C\simeq\bigotimes_{j\in\mathrm{Fin}\,0}X_j$ (`PiTensorProduct.isEmptyEquiv`, `:220–231`). From $n$ to $n+1$, the homeomorphic group isomorphism $\varphi:\bigl(\prod_{j\in\mathrm{Fin}\,n}\Gamma_{j+1}\bigr)\times\Gamma_0\xrightarrow{\sim}\prod_{j\in\mathrm{Fin}(n+1)}\Gamma_j$ (`Fin.cons`, `:234–247`) is continuous, surjective and an open map, so pulling $\tau$ back along $\varphi$ preserves smoothness, irreducibility (`MultiIrr.isIrreducible_iff_of_linearEquiv`, `IsIrreducibleIffOfLinearEquiv.lean:19–38`) and `FinFixed` (`FinFixed.comp`, `ExistsEquivPiExteriorTensorBlockLevi.lean:31–38`; `:249–251`). Splitting off $\rho_0\in\mathrm{IrrRep}(\Gamma_0)$ by the two-factor step with $C_0\le\Gamma_0$, applying the induction hypothesis to $\sigma$ on $\prod_{j\in\mathrm{Fin}\,n}\Gamma_{j+1}$, and reassociating $\bigl(\bigotimes_{j\in\mathrm{Fin}\,n}V_{j+1}\bigr)\otimes_{\mathbb C}V_0\xrightarrow{\sim}\bigotimes_{j\in\mathrm{Fin}(n+1)}V_j$ via `OneFunctional.exists_piTensor_succ_equiv_map` (`ContractsTensorProductChain.lean:44–58`) completes the step (`:252–270`). Finally, for an arbitrary finite index set $\beta$, choosing `ε : β ≃ Fin |β|` (`Fintype.equivFin β`) and transporting along `Homeomorph.piCongrLeft` and `PiTensorProduct.reindex` yields `exists_piTensor` (`:271–302`). $\square$

**Theorem 7.3ad (exterior-tensor classification bijection $\Theta$ on block-Levi subgroups and supply to Theorem 7.3z).** Let $F$ be a nonarchimedean local field. Conditional on the `IrreducibleAdmissible` and `InductionFiniteLength` clauses `(hBZ F).1` and `(hBZ F).2.2.1` of `BernsteinZelevinskyFiniteness`, together with the named local compact-open, modulus-smoothness and profinite open-normal-subgroup inputs listed after the proof:

1. *(Finite-length fixed-space bound and block-Levi `FinFixed`.)* For every smooth finite-length complex representation $\rho$ of $\mathrm{GL}_n(F)$ and every open compact subgroup $J\le\mathrm{GL}_n(F)$, $\dim_{\mathbb C}\rho^J<\infty$ (`finiteDimensional_fixed_of_hasFiniteLength`). Consequently, for every finite block decomposition $c=(c_j)_{j\in\beta}$ and every $\tau\in\mathrm{IrrRep}(\operatorname{Levi}_F(c))$, `FinFixed τ.ρ` holds (`finFixed_levi`), and $\tau.\rho\simeq\bigotimes_{j\in\beta}s_j.\rho$ for some tuple $s\in\prod_{j\in\beta}\mathrm{IrrRep}(\mathrm{GL}_{c_j}(F))$ (`exists_equiv_piTensor_levi`).
2. *(Classification bijection $\Theta_c$.)* For every finite index set $\beta$ and finite decidable coordinate sets $c_j$ ($j\in\beta$), the map
   $$
   \Theta_c:\prod_{j\in\beta}\mathrm{IrrCl}\bigl(\mathrm{GL}_{c_j}(F)\bigr)\;\xrightarrow{\;\sim\;}\;\mathrm{IrrCl}\bigl(\operatorname{Levi}_F(c)\bigr),\qquad (s_j)_{j\in\beta}\longmapsto\Bigl[\bigotimes_{j\in\beta}s_j.\mathrm{rep}\Bigr],
   $$
   is well defined and bijective, and independent of the chosen class representatives (`LocGL.piTensorEquiv`).
3. *(Exact supply to Theorem 7.3z.)* For row refinements $f_i:\bigsqcup_{j\in\beta}c_{ij}\xrightarrow{\sim}m_i$ ($i\in\alpha$), the rowwise product map
   $$
   \Theta:\Bigl(\prod_{i\in\alpha}\prod_{j\in\beta}\mathrm{IrrCl}\bigl(\mathrm{GL}_{c_{ij}}(F)\bigr)\Bigr)\;\xrightarrow{\;\sim\;}\;\prod_{i\in\alpha}\mathrm{IrrCl}\bigl(\operatorname{Levi}_F(c_{i\bullet})\bigr),\qquad \Theta(s)_i=\Theta_{c_{i\bullet}}(s_{i\bullet}),
   $$
   is a bijection (`GeometricLemmaCellSemisimplificationGL.lean:90–106`): Lemma 7.3aa(3) constructs the row-Levi irreducibles $P_i(s_i)=\bigotimes_{j\in\beta}s_{ij}.\mathrm{rep}$, Lemma 7.3ab(3) gives injectivity `hΘi` so that $T=\Theta^{-1}(T')$ is a duplicate-free `Finset` preimage of $T'=\prod_i\operatorname{supp}(r_{f_i}(\rho_i))$, and part (1) gives surjectivity `hΘs` so that `Finset.sum_preimage` reindexes the Proposition 7.3y expansion over $T'$ onto $T$ without omitting any constituent of $r_{f_i}(\rho_i)$ (`:107–117`), discharging the three exterior-tensor classification inputs of Theorem 7.3z.

*Proof.* (1) (`finiteDimensional_fixed_of_hasFiniteLength`, `exists_fixed_smInd_apply_one`, `finFixed_levi`, `exists_equiv_piTensor_levi` in `ExistsEquivPiExteriorTensorBlockLevi.lean:39–143, 304–339`, with `IrrQuot.exists_irreducible_smooth_quotient` in `ExistsIrreducibleSmoothQuotient.lean:16–95`.) First let $\rho$ be a smooth finite-length representation of $G=\mathrm{GL}_n(F)$ and $J\le G$ open compact. By `hasFiniteLength_iff_wellFounded` (§7.4.3.6), the subrepresentation lattice of $\rho$ is both Noetherian (`WellFoundedGT`) and Artinian (`WellFoundedLT`, `:44`). We prove $\dim_{\mathbb C}S^J<\infty$ by well-founded induction on $S\le\rho$ (`:45–84`). For $S=0$ the claim is immediate (`:49–50`). If $S\ne 0$, then $S$ is smooth and of finite length (`:51–56`). Noetherianity of $S$ supplies a maximal proper subrepresentation $M\lessdot S$ (`IsCoatomic.eq_top_or_exists_le_coatom`), so the quotient $\tau_0=S/M$ with projection $q:S\twoheadrightarrow\tau_0$ is smooth (stabilizers can only grow under $q$) and irreducible (`IrrQuot.exists_irreducible_smooth_quotient`, `ExistsIrreducibleSmoothQuotient.lean:28–95`; `:57`). By `(hBZ F).1` (`IrreducibleAdmissible`), $\dim_{\mathbb C}\tau_0^J<\infty$ (`:58`). Set $T=\ker q\le S$; since $\tau_0\ne 0$ and $q$ is surjective, $T<S$ strictly (`:59–68`), so $\dim_{\mathbb C}T^J<\infty$ by the induction hypothesis (`:69`). Restricting $q$ to $S^J$ gives a linear map $f:S^J\to\tau_0^J$ whose kernel embeds into $T^J$ (`:70–81`), and exactness of $0\to\ker f\to S^J\to\operatorname{im}f\to 0$ gives $\dim_{\mathbb C}S^J<\infty$ (`Module.Finite.of_exact`, `:82–84`); taking $S=\top$ proves $\dim_{\mathbb C}\rho^J<\infty$ (`:85–90`).

Now let $\tau\in\mathrm{IrrRep}(\operatorname{Levi}_F(c))$ and let $K\le\operatorname{Levi}_F(c)$ be any open subgroup (`finFixed_levi`, `:304–332`). Order $\beta$ via `Fintype.equivFin β` and take $e=\mathrm{id}_{\Sigma_j c_j}$ (`:308–310`). Because $\tau$ is irreducible, $\tau$ has finite length (`hasFiniteLength_of_isIrreducible`), so `(hBZ F).2.2.1` (`InductionFiniteLength`) gives finite length of $\Pi=\operatorname{parInd}_e(\tau.\rho)$ on $G=\mathrm{GL}_{\Sigma_j c_j}(F)$ (`:311–312`). Since $K$ is open, $\delta_e^{1/2}$ has open kernel (`isSmoothChar_deltaHalf`), and $\mathrm{leviProj}_e$ is continuous (`ProdIrr.continuous_leviProj`, `IsIrreducibleSecondFactorOfIrreducibleProduct.lean:82–94`), $\mathrm{leviProj}_e^{-1}(K\cap\ker\delta_e^{1/2})$ is an open neighborhood of $1$ in $P_e=\operatorname{parab}_F(e)$, hence contains $P_e\cap N$ for some $N\in\mathcal N(1)$ in $G$ (`:313–316`). Applying `exists_open_normalised_subgroup_subset` (`ExistsOpenNormalisedSubgroupSubset.lean:12–45`, §7.4.3.6) supplies an open subgroup $J\le\mathrm{GL}_{\Sigma_j c_j}(\mathcal O)$ inside $N$, which is compact as a closed subset of $\mathrm{GL}_{\Sigma_j c_j}(\mathcal O)$ (`SplitFlip.isCompact_KO`, `:317–319`), so $\dim_{\mathbb C}\Pi^J<\infty$ by the preceding paragraph (`:320`). For every $u\in V_\tau^K$ and every $p\in P_e\cap J\subseteq P_e\cap N$, one has $\mathrm{leviProj}_e(p)\in K\cap\ker\delta_e^{1/2}$, so $(\delta_e^{1/2}\otimes\tau.\rho)(\mathrm{leviProj}_e(p))u=u$ (`:327–331`). Extending $u$ by left $P_e$-covariance and right $J$-invariance on the open tube $P_eJ$ and by $0$ off $P_eJ$ (`exists_fixed_smInd_apply_one`, `:92–143`) produces $F_u\in\Pi^J$ with $F_u(1)=u$ (`:326–332`). Hence $V_\tau^K$ lies in the image of $\operatorname{ev}_1:\Pi^J\to V_\tau$ and is finite-dimensional (`:321–325`). Passing $C_j=\mathrm{GL}_{c_j}(\mathcal O)$ (`SplitFlip.isOpen_KO`, `SplitFlip.isCompact_KO`) and `finFixed_levi` into Proposition 7.3ac(4) yields `exists_equiv_piTensor_levi` (`:334–339`, wrapped at `ExistsEquivPiExteriorTensorBlockLeviStatement.lean:9–10`).

(2)–(3) Well-definedness of $\Theta_c$ and $P_i(s_i)$ is Lemma 7.3aa(3) (`GeometricLemmaCellSemisimplificationGL.lean:90–93`); representative independence follows from `LocGL.piTensorEquiv` (`NonemptyEquivOfRangeEq.lean:45–49`). Injectivity of $\Theta_c$ and $\Theta$ follows directly from Lemma 7.3ab(3) and `IrrCl.cl_rep` (`GeometricLemmaCellSemisimplificationGL.lean:94–99`). For surjectivity (`:100–106`), given $t_i\in\mathrm{IrrCl}(\operatorname{Levi}_F(c_{i\bullet}))$, part (1) produces $\widetilde s_{ij}\in\mathrm{IrrRep}(\mathrm{GL}_{c_{ij}}(F))$ with $t_i.\mathrm{rep}\simeq\bigotimes_j\widetilde s_{ij}$; setting $s_{ij}=\widetilde s_{ij}.\mathrm{cl}$, the canonical equivalences $s_{ij}.\mathrm{rep}\simeq\widetilde s_{ij}$ (`nonempty_equiv_rep`) assemble via `piTensorEquiv` into $\bigotimes_j s_{ij}.\mathrm{rep}\simeq\bigotimes_j\widetilde s_{ij}\simeq t_i.\mathrm{rep}$, so $\Theta(s)=t$. Substituting $\Theta_c$ and $\Theta$ into Step 2, Step 3 and Step 4 of Theorem 7.3z discharges `piExteriorTensor_smoothIrreducible_isIrreducible`, `tensor_product_determines_factor_classes` and `exists_equiv_piExteriorTensor_blockLevi`. $\square$

The inputs used at interface level in §7.4.3.7 include the following supplies. These are the upstream proof `bernstein_zelevinsky_finiteness` of `BernsteinZelevinskyFiniteness` (`HasFiniteLengthOfIsIrreducible.lean:49–53`, of which Lemma 7.3aa(3) projects only `IrreducibleAdmissible`, Lemma 7.3ab projects none, and Theorem 7.3ad(1) projects `IrreducibleAdmissible` and `InductionFiniteLength`); the two factorwise-commutation statements `relative_jacquet_functor_piTensor_equiv` and `normalised_induction_product_parabolic_piTensor` from Theorem 7.3z (see [§7.4.3.8](#7438-jacquet-modules-and-induction-of-exterior-tensors)); the local compact-open and smoothness leaf lemmas `SplitFlip.isOpen_KO`, `SplitFlip.isCompact_KO`, `isSmoothChar_deltaHalf` and `isSmooth_parInd` (together with `SplitFlip.isEmbedding_val_GL`, `SplitWeil.Model.secondCountable_and_t2_local_field` and `SplitWeil.exists_cball_subset` inherited through `exists_open_normalised_subgroup_subset`); and Mathlib's `ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one` (`Mathlib/Topology/Algebra/ClopenNhdofOne.lean:48`, read in [§7.4.3.9](#7439-open-normal-levels-in-compact-groups)) and `spectrum.nonempty_of_isAlgClosed_of_finiteDimensional` (called inside `Module.End.exists_eigenvalue`).

**Notes on the proofs and their use.** *Asymmetry of hypotheses and refinement of the `hBZ` ledger.* Comparing the three proof bodies clarifies both where each hypothesis enters and how `BernsteinZelevinskyFiniteness` is spent in Theorem 7.3z. Lemma 7.3ab (`cl_eq_of_piTensor_equiv`) needs neither admissibility nor an algebraically closed scalar field. Lemma 7.3aa (`piTensor_isIrreducible`) needs `IrreducibleAdmissible` and `IsAlgClosed ℂ` (via `schur_admissible`) to turn $\operatorname{End}_A(X_a)$ into $\mathbb C$ for Jacobson density. Proposition 7.3ac and Theorem 7.3ad (`exists_equiv_piTensor_levi`) need $\operatorname{char}(\mathbb C)=0$ in `idem_eq_cosetSum`, `IsAlgClosed ℂ` in both `schur_admissible` and the $n=0$ base case `isSimpleModule_iff_finrank_eq_one`, and **both** `IrreducibleAdmissible` and `InductionFiniteLength` inside `finFixed_levi`. Thus, while `CellSemis.cellSemisimplification` (§7.4.3.6) never projects `InductionFiniteLength` at its own top level—allowing Proposition 7.3y to expand $\Phi_\tau(A)$ in $\mathbb N_\infty$ before proving finite length of the column inductions—its Step 2 call to `exists_equiv_piExteriorTensor_blockLevi` already consumes `(hBZ k).2.2.1` (`InductionFiniteLength`) to deduce `FinFixed` on row-Levi irreducibles by inducing them up to $\mathrm{GL}_{m_i}(F)$.

*Comparison with the classical proofs.* In §2.11 of their 1976 treatise (p. 22 of the Russian original), Bernstein and Zelevinsky prove Schur's scalar lemma for smooth irreducible representations of $\sigma$-compact $l$-groups by Dixmier's countable-dimension resolvent argument, adding in a remark that for admissible representations $\sigma$-compactness is unnecessary—the exact form formalized in `schur_admissible`. In §2.10 and §2.16 (pp. 21–22, 24; summarized in 1977, §1.6, p. 443, and applied to block-Levi subgroups in Zelevinsky 1980, §1.5, p. 171), they deduce irreducibility, exhaustion and factor uniqueness on $\prod_i G_i$ by passing to finite-dimensional modules $E^{N_1\times N_2}=E_1^{N_1}\otimes E_2^{N_2}$ over idempotented convolution Hecke algebras $\mathcal H_{N_1\times N_2}\cong\mathcal H_{N_1}\otimes\mathcal H_{N_2}$ (the same Hecke-algebra route taken by Flath 1979, pp. 179–183, for restricted tensor products, and by Casselman's notes, §2.6, Propositions 2.6.3–2.6.4, pp. 29–31, which already form the multiplicity space $\operatorname{Hom}_{G_2}(V_2,V)$ and check its smoothness by evaluating at a single nonzero vector $v_2\in V_2$). [Paper] [Bernstein–Zelevinsky 1976, pp. 21–22, 24](https://doi.org/10.1070/RM1976v031n03ABEH001532); [Bernstein–Zelevinsky 1977, p. 443](https://www.numdam.org/item/ASENS_1977_4_10_4_441_0/); [Zelevinsky 1980, p. 171](https://www.numdam.org/item/ASENS_1980_4_13_2_165_0/); [Flath 1979, pp. 179–183](https://www.ams.org/books/pspum/033.1/); [Jacobson 1945, pp. 228–245](https://doi.org/10.1090/S0002-9947-1945-0011680-8) The archive bypasses convolution Hecke algebras and Haar measures altogether: it applies Jacobson's density theorem (1945) directly to $\mathbb C[\rho_a(\Gamma_a)]$, proves factor uniqueness by multilinear coordinate contraction, replaces Hecke idempotents in $\mathcal N(r,K_c)$ by unweighted coset sums over $K_c/U$, selects $\pi\le r$ by minimizing $\dim_{\mathbb C}(W\cap V^{K_c})$ without Zorn's lemma, and derives block-Levi admissibility from ambient parabolic induction via `finFixed_levi`.

*Downstream consumers beyond Theorem 7.3z and attribution.* Alongside `CellSemis.cellSemisimplification` (`GeometricLemmaCellSemisimplificationGL.lean:92, 97, 102`), the same exterior-tensor files feed four further places in the archive: `multiProd_hasFiniteLength` (`ParabolicInductionTensorProductHasFiniteLength.lean:209–222`) combines `piTensor_isIrreducible_of_schur` and `schur_admissible` with `(hBZ k).2.2.1` to prove finite length of parabolic products of irreducible representations; `exists_extTensor_equiv_of_quotient_jac₂` (`ExistsBijectiveOfIsSubquotient.lean:94–106, 176–196`) and `exists_isSubquotient_jac_of_hasSupport` (`ExistsSubquotientJacquetModuleOfSupercuspidalSup.lean:100–106`) invoke `piTensor_isIrreducible_of_schur` with `schur_admissible` to upgrade Jacquet subquotient inclusions into equivalences; `isSemisimple_restrict_mid` (`CuspidalBlockLeviSemisimple.lean:10–57`) calls `exists_equiv_piTensor_levi` on a three-block Levi to show that restricting an irreducible smooth representation to the middle $\mathrm{GL}$-block is semisimple; and `UpperTheory.TNZ.Grp.step_tensor_alt` (`TypesNZeroPTensor.lean:22–55`, on the `P12` modularity threshold path) calls `exists_equiv_piTensor_levi` to factor an irreducible Levi representation carrying a $\mathrm{GL}(\mathcal O)$-determinant type vector into block irreducibles carrying factorwise type vectors. The formal proofs in the archive are Alpöge and Claude's; `jacobson_density` (`Mathlib/RingTheory/SimpleModule/Basic.lean:568`, Aaron Anderson et al.), `exists_eigenvalue` (`Mathlib/LinearAlgebra/Eigenspace/Triangularizable.lean:63`, Alexander Bentkamp), `Basis.piTensorProduct` (`Mathlib/LinearAlgebra/PiTensorProduct/Basis.lean:33`, Daniel Morrison and Sophie Morel) and `isSimpleModule_iff_finrank_eq_one` (`Mathlib/RingTheory/SimpleModule/Rank.lean:17`, Junyan Xu) come from Mathlib at pin `0df444a3`. The textbook statements and proofs, the hypothesis-asymmetry and `hBZ` analysis, Examples 12–14 and the classical comparison are this book's. The read tags are recorded in §7.6.1 under the [exterior-tensor classification supply](#exterior-tensor-classification-supply-for-theorem-73ad).

#### 7.4.3.8 Jacquet modules and induction of exterior tensors

The cell functor of [§7.4.3.6](#7436-composition-factors-of-a-cell-module) takes Jacquet modules in rows, transposes the smaller blocks, and induces in columns. The first exchange is about relations in a quotient. The last is about functions: its inverse must turn a single smooth product section into a finite sum of products of sections. The modulus character determines which actions the two maps intertwine.

**Example 15 (two tori).** Let $F$ have uniformizer $\varpi$, normalized valuation $v$ and residue cardinality $q$, and set $\nu(x)=q^{-v(x)}$. Take $G_i=P_i=F^\times$ for $i=1,2$. On $V_1=\mathbb C e_0\oplus\mathbb C e_1$, put $D e_1=e_0$, $D e_0=0$ and $\rho_1(x)=\nu(x)(1+v(x)D)$. On $V_2=\mathbb C u$ let $\rho_2(y)u=\nu(y)^2u$. The representation law follows from $D^2=0$ and additivity of $v$. The units fix every vector. The first representation is a nonsplit self-extension of $\nu$ since its uniformizer matrix has just one eigenline.

Each radical is trivial and its determinant is the empty product $1$. Both quotients therefore have basis $E_j=e_j\otimes u$, with the Jacquet map sending $[E_j]$ to $[e_j]\otimes[u]$ and the inverse sending it back. The matrix on either side is $\nu(x)\nu(y)^2\begin{pmatrix}1&v(x)\\0&1\end{pmatrix}$. Induction from each whole group has sections $s_j(x)=\rho_1(x)e_j$ and $t(y)=\nu(y)^2u$. A product section with value $\lambda E_0+\mu E_1$ at $(1,1)$ has inverse $\lambda s_0\otimes t+\mu s_1\otimes t$: covariance forces exactly its evaluation everywhere. The image of $s_1\otimes t$ at $(\varpi^a,\varpi^b)$ is $q^{-a-2b}(E_1+aE_0)$. Right translation gives the same matrix by evaluating at the identity. Omitting normalization gives the very same actions because both half-characters are $1$. Any parabolic of these tori has this limitation.

**Example 16 (a proper parabolic of $\mathrm{GL}_2(F)\times F^\times$).** Take $P=B_2\times F^\times$ with $B_2$ upper triangular. Conjugation by $\operatorname{diag}(a,d)$ scales the upper-right entry of $n(t)$ by $a/d$. Thus $\delta_P^{1/2}(a,d,b)=\nu(a/d)^{1/2}$. Take unramified characters $\chi,\eta$ and use $(\chi\circ\det)\operatorname{St}_2\boxtimes\eta$. In the model $\operatorname{St}_2=C^\infty(\mathbb P^1(F))/\mathbb C$ with $g h(z)=h(g^{-1}z)$, subtracting the value at $\infty$ identifies the quotient with $C_c^\infty(F)$. The support is compact because the original function is constant near $\infty$. The radical acts by translations $h(z-t)$, and the diagonal acts before twisting by $h(dz/a)$.

Use additive Haar measure with $\operatorname{vol}(\mathcal O)=1$. Integration kills translation differences. A compactly supported locally constant function is a finite linear combination of indicators of cosets of one $\varpi^r\mathcal O$ (take a finite cover by constancy balls and refine to the smallest radius). Each indicator differs from $\mathbf 1_{\varpi^r\mathcal O}$ by a translation difference. Its integral is $q^{-r}$, so a zero integral implies zero class. The quotient is therefore the integral line, with unit class $[\mathbf 1_{\mathcal O}]$. Tensoring with the generator of $\eta$ gives the product line and its inverse under exchange by the same class. Changing variables gives the unnormalized character $\chi(ad)\nu(a/d)\eta(b)$ and the normalized character $\chi(ad)\nu(a/d)^{1/2}\eta(b)$. At $(\varpi,1,1)$ they take values $\chi(\varpi)q^{-1}$ and $\chi(\varpi)q^{-1/2}$. Thus the two lines are inequivalent.

For induction take the coefficient $\sigma(a,d,b)=\chi(ad)\nu(a/d)^{-1/2}\eta(b)$. The positive half-power cancels the negative one. The resulting sections are
$F(g,y)=\chi(\det g)\eta(y)h(g^{-1}\infty)$
for locally constant $h$ on $\mathbb P^1(F)$. Indeed the map $B_2\setminus\mathrm{GL}_2(F)\to\mathbb P^1(F)$ so defined is a bijection by transitivity and the stabilizer of $\infty$. It is a homeomorphism since the compact group $\mathrm{GL}_2(\mathcal O)$ acts transitively on lines (extend a primitive integral vector to an integral basis). Locally constant functions on this compact space have open stabilizer: their fibers are finitely many clopen sets, and continuity of the action and compactness give a common identity neighborhood preserving every fiber. The inverse takes $F$ to $F(-,1)\otimes\eta$, and evaluation returns $F$ by covariance in $y$. Conversely every section of the second inducing space is a scalar multiple of $\eta$, which proves the other composition directly. Indicators of arbitrarily many disjoint clopen balls give arbitrarily large independent sets in this infinite-dimensional module.

At the first principal congruence subgroup $J$ of $K=\mathrm{GL}_2(\mathcal O)$, reduction of $K$ is onto $\mathrm{GL}_2(\mathbb F_q)$ with kernel $J$. The image of $B_2\cap K$ is the stabilizer of a line, giving $q+1$ classes in $B_2\setminus\mathrm{GL}_2(F)/J$. The $q+1$ residue-line indicators multiplied by $\chi(\det g)\eta(y)$ give a basis at level $J\times\mathcal O^\times$: each has value $1$ on its chosen integral representative and $0$ on the others. Under the inverse each indicator section splits off the factor $\eta$. Their sum is the determinant-character section. At the same coefficient $\sigma$, unnormalized covariance would instead require its value at $(\operatorname{diag}(\varpi,1),1)$ to be $\chi(\varpi)q^{1/2}$ times its identity value. Any such eigenvector for right translation by the determinant character times $\eta$ has all values determined by its identity value, so this character line is absent from unnormalized induction. Consistently unnormalized functors still commute with exterior tensors. The failure is in substituting them into a normalized formula with its inputs held fixed.

**Definitions.** Let $I$ be finite, $G_i=\mathrm{GL}_{n_i}(F)$, and $P_i=M_iN_i$ an ordered upper block parabolic with Levi projection $p\mapsto m(p)$. A zero-size block contributes a trivial group and determinant $1$. The archive transports this matrix model along bijections from the disjoint union of the block indices to the ambient indices. Write $G,P,M,N$ for the corresponding products. Exterior tensors are algebraic complex tensors with coordinatewise actions. The empty tensor is $\mathbb C$. For a representation $X$, put $D_N(X)=\operatorname{span}\{nx-x:n\in N,\ x\in X\}$ and $X_N=X/D_N(X)$. Write $r_P X$ for the normalized quotient with action $m[x]=\delta_P(m)^{-1/2}[mx]$. For a $P$-action $\tau$ on $Z$, let $S(P,\tau)$ consist of functions $s:G\to Z$ satisfying $s(px)=\tau(p)s(x)$ and fixed by an open subgroup for right translation $R_gs(x)=s(xg)$. The subgroup may depend on $s$. For normalized induction $i_P^G\sigma$, use $\tau(p)=\delta_P(m(p))^{1/2}\sigma(m(p))$.

**Lemma 7.3ae (Jacquet exchange and modulus).** For arbitrary complex representations $X_i$ of the $G_i$ there is an equivalence $r_P(\boxtimes_i X_i)\simeq\boxtimes_i r_{P_i}X_i$ given by $[\bigotimes_i x_i]\mapsto\bigotimes_i[x_i]$. If the $X_i$ are smooth, both sides are smooth.

*Proof.* The tensor of the quotient maps makes the action of $(n_i)_i$ trivial on every pure tensor, so it kills $D_N$ and descends. For the inverse, a tensor with a slot containing $n_i u-u$ vanishes in the product quotient because the element supported in slot $i$ lies in $N$. By linearity that slot may contain any element of $D_{N_i}$. Replacing representatives one at a time shows independence of lifts. The descended map is multilinear because sums and scalar multiples of representatives lift the corresponding combinations of classes. It therefore induces the inverse linear map. Both compositions fix the respective spanning classes of pure tensors. This argument works for arbitrary finite products of groups and subgroups, with equivariance under the product of their normalizers: such elements preserve the difference spans and act on representatives. The production declarations `qf_update`, `twKer_le_ker` and `jacEquiv` implement these two directions. The direct supplier `descend` constructs the multilinear map by choosing representatives and checking each linearity relation modulo the slot's difference span.

On the upper off-diagonal block $(a,b)$ the Levi action is $T\mapsto m_a T m_b^{-1}$. On $d_a$ by $d_b$ matrices its determinant is $(\det m_a)^{d_b}(\det m_b)^{-d_a}$, by acting separately on columns and rows. The absolute product over $a<b$ has exponent $\sum_{b>a}d_b-\sum_{b<a}d_b$ on $|\det m_a|_F$, as in the archive modulus. The product conjugation action is a direct sum, so its positive square root is $\delta_P^{1/2}((m_i)_i)=\prod_i\delta_{P_i}^{1/2}(m_i)$. The inverse half-powers multiply as well. Multilinearity moves this product of scalars to the slots and gives the normalized equivariance in relJac_piTensor. The characters are locally constant by the determinant formula. A finite tensor sum of smooth vectors has an open stabilizer by finite intersections. A quotient class inherits the stabilizer of a representative restricted to the Levi, intersected with the kernel of the twist. The quotient uses an algebraic span, with no closure or topology on the vector space.

**Lemma 7.3af (product induction).** For finite $I$, suppose $P_i$ is closed in the Hausdorff topological group $G_i$, $\tau_i$ is smooth, and $G_i=P_iK_i$ for a compact subgroup $K_i$. Suppose also that the open subgroups of $G_i$ contained and normal in $K_i$ form an identity neighborhood basis. Then
$T:\bigotimes_i S(P_i,\tau_i)\longrightarrow S(P,\boxtimes_i\tau_i)$,
given by $T(\bigotimes_i s_i)((x_i)_i)=\bigotimes_i s_i(x_i)$, is a $G$-equivariant isomorphism.

*Proof of the map.* Covariance and right translation commute with coordinatewise evaluation. A pure tensor gives a section fixed by a product of open subgroups, and a finite sum has a common such subgroup by taking intersections. Multilinearity then defines $T$. To prove injectivity, choose finite-dimensional spaces $W_i$ spanned by the entries of a particular tensor expression for $t$. Scalar evaluations $s\mapsto\lambda(s(x))$, for $x\in G_i$ and $\lambda\in Z_i^\vee$, separate $W_i$. They span $W_i^\vee$ by finite-dimensional duality. If $Tt=0$, products of these scalar evaluations kill $t$, so all tensor basis coordinates in $\bigotimes_i W_i$ vanish. The proof `eq_zero_of_map` uses product-form separation on the full spaces, replacing one scalar evaluation at a time by an arbitrary linear form via contraction.

*Proof of the inverse.* Let $s$ be fixed on the right by $J=\prod_i J_i$, chosen in its stabilizer from the given bases. Each $J_i$ is closed as an open subgroup, so $H_i=P_i\cap J_i$ is compact. Compactness of $K_i$ gives finitely many cosets of $J_i$. The factorization $G_i=P_iK_i$ then gives finitely many double cosets $P_i x_i J_i$ with representatives $x_i\in K_i$. The tuples $x$ represent the product double cosets. For $w_x=s(x)$, the equality $P\cap xJx^{-1}=\prod_i H_i$ shows that $w_x$ is fixed by the product of the $H_i$: the two ways of evaluating $s(hx)=s(x(x^{-1}hx))$ give this claim.

Each smooth $H_i$-orbit is finite since the stabilizer is open and $H_i$ is compact. Uniform orbit averaging gives a projection $A_i$ onto the fixed space. For any finite list of vectors one can average over a single finite quotient: take the core of the intersection of their open stabilizers, which is open since that intersection has finite index and hence finitely many conjugates. Each orbit average agrees with the quotient average, proving linearity. Averaging $w_x$ one slot at a time fixes it, so $(\bigotimes_i A_i)w_x=w_x$. Thus $w_x=\sum_\ell\bigotimes_i u_{x,\ell,i}$ is a finite sum with entries fixed by $H_i$. The Lean proof `mem_span_of_fixed` instead separates a vector outside the proposed span by a scalar functional and averages that functional over the compact product. In `exists_invariant_form`, the scalar integrand is a locally constant orbit evaluation, and left invariance plus division by the finite positive total mass give an invariant form with the original values on fixed vectors. For a pure tensor, its restriction to each slot is invariant under that coordinate group. The finite orbit average of `exists_fixed_map_eq` then replaces the entry in that slot by a fixed vector without changing the value of the form. After every slot has been replaced, the form vanishes on the tensor because it vanishes on the span of fixed-slot tensors, hence vanishes identically, contradicting its nonzero value on the proposed fixed vector.

Let $b_{x_i,u}$ be $\tau_i(p_i)u$ at $p_i x_i j_i$ and zero off $P_i x_i J_i$, for $u\in Z_i^{H_i}$. This is well defined since two decompositions differ in $P_i\cap x_iJ_i x_i^{-1}=H_i$. It is covariant and right $J_i$-invariant. Normality gives $b_{x_i,u}=R_{x_i^{-1}}b_{1,u}$. Set
$S(s)=\sum_x\sum_\ell\bigotimes_i b_{x_i,u_{x,\ell,i}}$.
At $p x j$, every other tuple of cosets contributes zero in at least one slot. The terms indexed by $x$ give $(\boxtimes_i\tau_i)(p)w_x=s(p x j)$. This proves $TS=1$. Injectivity of $T$ proves independence of level, representatives and decompositions, and also gives $ST=1$, linearity and equivariance. In the production proof, `mem_span_bump` supplies the finite expansion and `tensorMap_bump` verifies the product of bumps on and off their support. The declaration `relInd_piTensor` packages the inverse of the bijective evaluation map.

**Theorem 7.3ag (normalized induction exchange).** For smooth complex $M_i$-representations $\sigma_i$, the inverse of evaluation gives $i_P^G(\boxtimes_i\sigma_i)\simeq\boxtimes_i i_{P_i}^{G_i}\sigma_i$.

*Proof.* Use $K_i=\mathrm{GL}_{n_i}(\mathcal O)$ and block Iwasawa $G_i=P_iK_i$. Indeed, intersect a flag of the prescribed block dimensions with $\mathcal O^{n_i}$. This gives a chain of saturated submodules, each quotient of successive terms torsion-free and hence free over the discrete valuation ring. Splitting each free quotient extends a basis along the chain and gives an integral change of basis carrying the standard flag to the given flag. Thus $K_i$ acts transitively on the flag space, giving $G_i=K_iP_i$ and, by inversion, $G_i=P_iK_i$. The principal congruence subgroups are normal as reduction kernels and form an identity basis by entrywise convergence. Parabolics are closed by the block-zero equations and the Levi projection is continuous by entrywise extraction. Inflation and multiplication by the locally constant positive half-character give smooth $\tau_i$. Multiplicativity of the half-character and the coordinatewise projection identify the normalized product action with $\boxtimes_i\tau_i$, so Lemma 7.3af applies. A trivial ambient factor causes no change in the hypotheses, and the empty product has one coset with values in the tensor unit.

**Support and a deleted hypothesis.** The function space is the smooth part for right translation of the covariant function space. In the inverse, finitely many double cosets at a common level and finitely many pure tensors in each value are separate finiteness conditions. A section can have infinitely many nonzero values. Iwasawa makes the quotient by $P$ compact, so compact support modulo $P$ adds no restriction. If one drops compactness of the quotient, take $G_i=\mathbb Z$ discrete and $P_i=1$ with trivial scalar coefficients. All functions are smooth, but $F(m,n)=1$ for $m=n$ and $0$ otherwise is outside the evaluation image. A sum of $r$ products has rows in an at most $r$-dimensional span, while the rows of $F$ are infinitely many independent delta functions. For compact induction in this discrete example, finitely supported functions do split into finite sums of products of delta functions.

**The fields in Theorem 7.3z.** The cell functor is $\operatorname{relInd}_g\circ\operatorname{swapBlocks}^*\circ\operatorname{relJac}_f$, with row identifications $f$ and column identifications $g$. In `GeometricLemmaCellSemisimplification.lean` the fields are supplied as follows.

1. The finite support set is the preimage under $\Theta$ of the product of the constituent sets of the row modules $A_i=r_{P_{f_i}}X_i$. The Jacquet finite-length field `(hBZ k).2.1` gives `hA` at lines 62–64, with classification supplying the bijection at lines 90–106.
2. Outside that set hT' supplies a row with zero multiplicity, and `jhMult_congr_left` moves it to the chosen row exterior tensor (lines 107–110). These two fields use the inherited classification and finite constituent support.
3. For each target irreducible $\tau$, the left-hand identity `hLHS` at lines 111–112 first replaces the relative Jacquet module by $\boxtimes_i A_i$ using Lemma 7.3ae. Pull back along swapBlocks and apply `relIndEquiv`, which transports the coefficient equivalence and its inverse pointwise through induction. The resulting multiplicity is $\Phi_\tau(A)$. The inherited additive expansion and reindexing at lines 113–117 give the products of row multiplicities and the weights $\Phi_\tau$ on representatives. At lines 118–120, replace each row representative by $\boxtimes_j s_{ij}$ and apply the inherited transposition to get column inputs $\boxtimes_i s_{ij}$. Transport through column induction using relIndEquiv. At lines 121–122 use Theorem 7.3ag with outer index $j$, the transposed block array and the smoothness of each column tensor. This identifies the representation whose multiplicity is taken with $\boxtimes_j i_{P_{g_j}}^{G'_j}(\boxtimes_i s_{ij})$. The congruence preserves the value of the weight in $\mathbb N_\infty$.

**Notes on sources and scope.** Zelevinsky states the coordinate identities together and refers to the functor rules of Bernstein–Zelevinsky. Casselman's induction model uses the compact quotient and the same positive half-power in covariance. [Paper] [Zelevinsky 1980, §1.1, p. 170, and §§1.5–1.6, pp. 171–172](https://www.numdam.org/item/ASENS_1980_4_13_2_165_0/); [Bernstein–Zelevinsky 1977, §1.9, pp. 444–445](https://www.numdam.org/item/ASENS_1977_4_10_4_441_0/); [Casselman 1995 draft, §§2.4 and 3.1, pp. 26–27 and 32–33](https://personal.math.ubc.ca/~cass/research/pdf/p-adic-book.pdf).

The [factorwise exchange supply](#factorwise-exchange-supply-for-theorem-73ag) has local R3 status. The exchange itself takes no BZ bundle. The open-normal basis and the local Iwasawa and compactness inputs are traced in [§7.4.3.9](#7439-open-normal-levels-in-compact-groups) and [§7.4.3.10](#74310-local-iwasawa-decomposition-for-normalized-induction). The upstream inhabitation `bernstein_zelevinsky_finiteness` and the Mathlib leaves for tensor extensionality, dual separation and Haar integration retain the scope specified in the source ledger. [Lean, read]

#### 7.4.3.9 Open normal levels in compact groups

In [§7.4.3.8](#7438-jacquet-modules-and-induction-of-exterior-tensors), a smooth induced section supplies an open right stabilizer. A smaller level inside the compact group must work at every integral double-coset representative. Normality gives this uniformity. A second use of compactness occurs in the coefficient representation, where a compact subgroup permutes the finitely many vectors of a smooth orbit.

**Example 17 (additive $p$-adic integers).** View $\mathbb Z_p$ as the compatible sequences of residues modulo $p^r$, $r\ge1$. This is a closed subset of the compact Hausdorff product of finite discrete groups, and two distinct sequences are separated by clopen coordinate fibers. Each coordinate is onto since every residue has an integer lift. Its kernel is $p^r\mathbb Z_p$: a sequence vanishing modulo $p^r$ can be divided by $p^r$ by dividing its coordinate modulo $p^{r+s}$ to obtain the quotient coordinate modulo $p^s$. These kernels form a basis since a finite list of coordinate constraints is implied by the condition at its largest index.

At $p=3$ impose $x\bmod9\in\{0,1\}$ and $x\bmod27\in\{0,9\}$. The intersection consists of the residues $0,9$ modulo $27$. The largest subgroup it contains is $J=27\mathbb Z_3$, since doubling an element of residue $9$ gives residue $18$. The quotient has the $27$ representatives $0,\ldots,26$. Let $x$ act on basis vectors $e_t$ indexed modulo $9$ by $e_t\mapsto e_{t+x\bmod9}$. The group law follows by addition of residues. The orbit of $e_0$ contains the nine basis vectors. The mean over the quotient of order $27$ is $\frac{1}{27}\sum_{a=0}^{26}e_{a\bmod9}=\frac{1}{9}\sum_{t=0}^{8}e_t$ because every residue occurs three times. The sum-of-coefficients map sends the mean to $1$, the image of the original vector.

**Example 18 (a nonabelian normal core).** Let $K$ be the upper unitriangular $3$ by $3$ group over $\mathbb Z_2$. With coordinates $(a,b,c)$ in positions $(1,2),(2,3),(1,3)$, matrix multiplication and inversion give $(a,b,c)(a',b',c')=(a+a',b+b',c+c'+ab')$ and $(a,b,c)^{-1}=(-a,-b,-c+ab)$. Its space is $\mathbb Z_2^3$, so it is compact Hausdorff and totally disconnected. The first two coordinate generators have commutator $(0,0,1)$.

Impose $a,b$ even and $c$ divisible by $4$. Their intersection $H$ is a clopen subgroup since the cross term $ab'$ is divisible by $4$. Conjugation by $(u,v,w)$ sends $(a,b,c)$ to $(a,b,c+ub-av)$. In particular $(2,0,0)$ conjugated by $(0,1,0)$ leaves $H$. Testing $(u,v)=(0,1),(1,0)$ forces $4\mid a,b$ for any element that stays in $H$ under all conjugations. The formula shows sufficiency. Thus the largest normal subgroup contained in $H$ is the reduction kernel $J$ modulo $4$. Every residue triple lifts, so $K/J$ has $64$ elements and $H/J$ consists of the four triples in $\{0,2\}^2\times\{0\}$.

Explicit left coset representatives for $K/H$ are $(i,j,k)$ with $i,j\in\{0,1\}$ and $0\le k<4$. For $(a,b,c)H$, choose $i,j$ by parity and $k\equiv c-i(b-j)\pmod4$. Multiplication on the right by $(a-i,b-j,c-k-i(b-j))\in H$ produces $(a,b,c)$, and the same equations force the representative. On the permutation representation on $K/H$, the orbit of the basis vector $e_H$ has sixteen elements. Each occurs four times in the quotient sum over $K/J$, giving the mean $\frac{1}{16}\sum_{xH}e_{xH}$. Again the sum-of-coefficients map takes the mean to $1$.

**Definitions.** A profinite group here is a compact Hausdorff totally disconnected topological group. A level in $K$ is an open normal subgroup. The core $\operatorname{core}_K(H)=\bigcap_{g\in K}gHg^{-1}$ is the largest normal subgroup contained in $H$. For open $H$, the coset space $K/H$ is discrete since the cosets are open and compact as a continuous image of $K$, hence finite. It is a quotient group when $H$ is normal.

**Lemma (identity neighborhoods and common levels).** For every profinite group $K$ and every finite family of identity neighborhoods $U_i$, there is a level $J$ contained in every $U_i$. The empty family permits $J=K$. The canonical map $K\to\varprojlim_J K/J$ over all levels, with transition maps $K/L\to K/J$ when $L\subseteq J$, is an isomorphism of topological groups.

*Proof.* In $K$, let $Q$ be the intersection of all clopen neighborhoods of a point $x$. Every open set containing $Q$ contains a finite intersection of those clopens, by covering its compact complement with their complements. If $Q$ were disconnected it would split into two disjoint nonempty compact sets. Choose disjoint open neighborhoods $A,B$ of the two parts, with $x\in A$, by normality of compact Hausdorff spaces. Take a clopen neighborhood $C$ of $x$ inside $A\cup B$ by the finite-intersection argument. Then $C\cap A$ is clopen, with complement $(K\setminus C)\cup(C\cap B)$. It contains $x$ and misses the second part of $Q$, a contradiction. Thus $Q$ is connected and equals $\{x\}$ by total disconnectedness. Apply the same finite-intersection argument to the interior of an identity neighborhood to get a clopen $W$ containing $1$ inside it.

For each $w\in W$, continuity of multiplication gives open neighborhoods $A_w$ of $w$ and $B_w$ of $1$ with $A_wB_w\subseteq W$. Choose finitely many $A_w$ covering the compact set $W$. Intersect the corresponding $B_w$ and their inverses to get an open symmetric identity neighborhood $V$ with $WV\subseteq W$. The union $H=\bigcup_{n\ge1}V^n$ is a subgroup by concatenation and symmetry. Each $V^n$ is open as a union of translates of $V$. Induction gives $WV^n\subseteq W$, hence $V^n\subseteq W$ by $1\in W$. Thus $H$ is open and contained in $W$.

The core of $H$ is the kernel of left translation on $K/H$. The intersection defining it needs only one conjugate per left coset of $H$, so it is open. Mathlib instead shows the core closed by intersection of closed conjugates and of finite index by the finite permutation action. A closed finite-index subgroup is open since its complement is a finite union of closed cosets. This gives a level inside $W$. Apply the construction to the finite intersection of the $U_i$, or intersect finitely many separately chosen levels.

The canonical homomorphism sends $x$ to $(xJ)_J$ and is continuous in the product topology. The intersection of all levels is $\{1\}$ since $K$ is Hausdorff and the levels form a basis. A compatible tuple specifies closed cosets in $K$. Every finite list has nonempty intersection because the coset specified at the intersection of the corresponding levels is contained in each. Compactness gives a common point. The resulting continuous bijection from a compact space to the Hausdorff limit is a homeomorphism.

**Induction at a common level.** Let $G$ be Hausdorff, $P$ a closed subgroup, $K$ an open profinite subgroup and $G=PK$. Given finitely many smooth induced sections, restrict their open right stabilizers to $K$ and apply the lemma. One can include any further finite list of identity neighborhoods by restriction to $K$. The resulting $J$ is open in $G$. The finite coset space $K/J$ surjects onto $P\backslash G/J$, so choose representatives $x\in K$. For each $x$, normality gives $P\cap xJx^{-1}=P\cap J=:H$. For the normalized coefficient action $\tau=\delta_P^{1/2}\sigma$ inflated from the Levi, the equality $hx=x(x^{-1}hx)$ gives $\tau(h)s(x)=s(x)$ for every $h\in H$ and right-$J$-fixed section $s$. These values are the inputs of the translated bumps of §§7.4.3.6 and 7.4.3.8.

For an equivariant coefficient surjection $\alpha$, choose a lift $u$ of an $H$-fixed value $w$. The group $H$ is closed in $K$, hence compact. Smoothness makes the stabilizer of $u$ in $H$ open, so the orbit is finite. The inherited finite-orbit mean produces an $H$-fixed lift because each orbit vector maps to $w$. The inherited bump extends the lift on its double coset. For a common quotient for finitely many such averages, apply the lemma inside $H$ to the stabilizers. A level $L$ there fixes each lift, and each orbit element occurs $[\operatorname{Stab}_H(u):L]$ times in the sum over $H/L$. Dividing by $[H:L]$ yields the orbit mean. The archive's finite-orbit lemma sums distinct orbit vectors directly. In product induction the same average preserves the evaluation of an invariant scalar form when a tensor entry is replaced by a fixed vector. The scalar Haar step that supplies the form is inherited.

**Remarks.** Removing total disconnectedness breaks the neighborhood conclusion even for compact Hausdorff groups. In the circle take $U=\{z:\operatorname{Re}(z)>0\}$. An open subgroup is clopen since every coset is open. The circle is connected as the image of $[0,2\pi]$ under $t\mapsto e^{it}$, so the whole circle is its only open subgroup. It contains $-1\notin U$. The finite-family hypothesis also matters: in $\mathbb Z_p$ the neighborhoods $p^r\mathbb Z_p$ for all $r\ge1$ intersect in $\{0\}$, which is not open since every basis kernel contains the nonzero integer $p^r$.

**[Lean, read]** At Mathlib pin 0df444a360eaa60ab8c11dca51a86af692955474, Mathlib/Topology/Algebra/ClopenNhdofOne.lean:30–54 takes a clopen neighborhood, calls the subgroup construction and passes to its core. The declaration uses compactness and total disconnectedness, with Hausdorff separation available through instances. In archive A2 (SHA-256 9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc), lean/src/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOpenNormalisedSubgroupSubset.lean:12–44 applies this to the preimage of $\operatorname{int}(U)$ in the integral subgroup, maps the result into the ambient group, and transports openness and normalization from the subtype. The integral subgroup and Iwasawa inputs are traced in [§7.4.3.10](#74310-local-iwasawa-decomposition-for-normalized-induction). The Mathlib valuation-topology leaves and the archive's small-ball topology supply retain their interface status. [Pinned Mathlib proof](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/Algebra/ClopenNhdofOne.lean#L30-L54) · [Source map](../sources/SOURCES.md#chapter-7-7439--open-normal-levels-in-compact-groups)

**[Expository]** The inverse-limit proof, finite-family formulation, computations and hypothesis boundaries are the book's exposition. The archive callback supplies levels to normalized induction, and the inverse-limit description follows separately from the basis property.

#### 7.4.3.10 Local Iwasawa decomposition for normalized induction

A smooth induced section is determined on a compact subgroup once each group element can be moved there by left multiplication by the parabolic. At a prescribed right level this can turn a function on the entire group into a finite list of values. To obtain that list in matrix coordinates, use column operations that preserve the integral lattice and keep track of the diagonal blocks that enter covariance. A basis adapted to a lattice flag gives an abstract proof of the factorization. The production proof of `UnitInd.exists_iwasawa` uses valuation elimination, which we follow here.

**Example (two one-dimensional blocks over $\mathbb Q_3$).** Let $P=B$ be upper triangular, $K=\mathrm{GL}_2(\mathbb Z_3)$, and $E_{ij}$ the matrix unit in row $i$, column $j$. Start with $x=\begin{pmatrix}0&3\\1&3\end{pmatrix}$. The last row has valuations $0,1$. Right multiplication by $U=1+E_{12}$ adds column 1 to column 2, giving last row $(1,4)$. The pivot $4$ is a unit. With $T=1-E_{21}/4$, column 1 becomes column 1 minus one quarter of column 2. Thus $b=xUT=\begin{pmatrix}-3/4&3\\0&4\end{pmatrix}$ and
$k=T^{-1}U^{-1}=\begin{pmatrix}1&-1\\1/4&3/4\end{pmatrix}$.
Both operations and their inverses are integral. Multiplication gives $bk=x$ and $\det k=1$. The Levi is $m=\operatorname{diag}(-3/4,4)$ and $b=nm$ with $n=1+(3/4)E_{12}$. The radical coordinate is multiplied by $(-3/4)/4=-3/16$ under conjugation by $m$. Hence $\delta_B(b)=1/3$. For trivial Levi coefficients, the right $K$-fixed section with value $1$ at the identity has value $1/\sqrt 3$ at $x$, using the positive square root. The inverse half-power at this same Levi element, used by the normalized Jacquet twist, is $\sqrt 3$.

**Example (a $(2,1)$ parabolic over $\mathbb Q_3$).** Take
$x=\begin{pmatrix}0&0&9\\0&1&0\\1&3&3\end{pmatrix}$,
with determinant $-9$. In the last row the valuations are $0,1,1$. Multiply by $U=1+E_{13}$ to obtain $(1,3,4)$. Multiply next by $T=1-E_{31}/4-3E_{32}/4$, clearing both entries to the left of $4$. The complementary block already satisfies the required block conditions, and its second row $(0,1)$ would also require no further elimination. The resulting factors are
$b=\begin{pmatrix}-9/4&-27/4&9\\0&1&0\\0&0&4\end{pmatrix}$ and
$k=T^{-1}U^{-1}=\begin{pmatrix}1&0&-1\\0&1&0\\1/4&3/4&3/4\end{pmatrix}$.
The inverse of $k$ is $UT$, with integral entries, and multiplying $b$ by $k$ restores each row of $x$. The first diagonal block is $A=\begin{pmatrix}-9/4&-27/4\\0&1\end{pmatrix}$ and the second is $d=4$. The unipotent factor in $b=nm$ is $n=1+(9/4)E_{13}$. Conjugation on the two-entry column of the radical is $Y\mapsto AY/4$, of determinant $\det(A)/4^2=-9/64$. Therefore $\delta_P(b)=1/9$. The normalized spherical section for trivial coefficients has value $1/3$ at $x$, and the Jacquet twist at $m$ is $3$.

**Definitions.** Let $F$ be a nonarchimedean local field with discrete valuation $v$, ring of integers $\mathcal O$, uniformizer $\varpi$, and residue cardinality $q$. Normalize $|t|_F=q^{-v(t)}$ for $t\ne0$. Let $I$ be a finite coordinate set and $\ell:I\to A$ a map to a finite linearly ordered set. Write $I_a=\ell^{-1}(a)$, $d_a=|I_a|$, $G=\mathrm{GL}_I(F)$ and $K=\mathrm{GL}_I(\mathcal O)$. The block upper subgroup $P$ consists of matrices with $x_{ij}=0$ if $\ell(i)>\ell(j)$. Its diagonal blocks define $m:P\to M=\prod_a\mathrm{GL}_{I_a}(F)$, and $N$ is the kernel of $m$. Write $L(m)$ for the block diagonal embedding. Empty blocks have determinant $1$.

**Lemma (integral elimination).** Every invertible matrix over a valued field can be made block upper triangular for the specified labels by right multiplication by an integral invertible matrix.

**Theorem (local Iwasawa and its compact model).** For each such choice of $F,I,\ell$ and every $x\in G$, there exist $n\in N$, $m_0\in M$ and $k\in K$ with $x=nL(m_0)k$. The subgroup $K$ is compact open, $P$ is closed, and $m$ is continuous. The space $P\setminus G$ of left $P$-orbits is compact Hausdorff and is homeomorphic to $(P\cap K)\setminus K$. The conjugation modulus on $N$ is the locally constant character
$\delta_P(p)=\prod_a|\det m(p)_a|_F^{\sum_{b>a}d_b-\sum_{b<a}d_b}$.
It equals $1$ on $P\cap K$. For every smooth complex $M$-representation $\sigma$, restriction identifies normalized induction with the right-smooth functions $h:K\to V_\sigma$ satisfying $h(tk)=\sigma(m(t))h(k)$ for $t\in P\cap K$. All the structural assertions hold factorwise for finite products.

**Proof of the lemma and factorization.** Right multiplication by $1+S$ with integral $S$ and $S^2=0$ lies in $K$ because its inverse is $1-S$. Induct on $|I|$, starting with the unique empty matrix. Choose $i_0$ of maximal block label. Row $i_0$ is nonzero by invertibility. Choose an entry of largest absolute value in that row, say in column $j_0$. If the diagonal entry already has that value in absolute value, take $U=1$. Otherwise take $U=1+E_{j_0 i_0}$. The ultrametric equality for a sum of unequal absolute values gives a nonzero pivot $c=(xU)_{i_0 i_0}$ of largest absolute value. This describes the archive's maximal multiplicative valuation in absolute-value notation.

Put $S=-\sum_{j\ne i_0}(xU)_{i_0 j}E_{i_0 j}/c$. The coefficients are integral by maximality of $|c|_F$, and $S^2=0$ since all the summands have row $i_0$ and different column from $i_0$. With $T=1+S$, the row $i_0$ of $xUT$ is zero except for its entry $c$. Expansion along that row gives $\det(xUT)=c\det A_0$ for the submatrix $A_0$ on the complementary indices. In particular $A_0$ is invertible. Equivalently the corresponding complementary submatrix of $(xUT)^{-1}$ is its inverse, as in the Lean proof.

By induction $A_0=b_0k_0$ for the restricted block labels. Extend $k_0^{-1}$ on the complement by the identity at $i_0$, with zero cross terms, to obtain $V\in K$. In $b=xUTV$, the complementary submatrix is $b_0$ and row $i_0$ still has only its diagonal entry. A forbidden entry cannot have column $i_0$, by maximality of $\ell(i_0)$. Every other forbidden entry vanishes in the cleared row or in $b_0$. Hence $b\in P$ and $x=bV^{-1}T^{-1}U^{-1}$. The subgroups and their inverse conditions arise from actual changes of integral basis of $\mathcal O^I$.

For an invertible block upper matrix the product of diagonal-block determinants is nonzero, by the determinant formula for block triangular matrices. Diagonal extraction respects multiplication and inverses. If $m_0=m(b)$, then $u=L(m_0)^{-1}b$ has identity diagonal blocks and belongs to $N$. Moving $L(m_0)$ to the right gives $n=L(m_0)uL(m_0)^{-1}$. In the archive the bijection $e:(\coprod_a I_a)\simeq I$ supplies $\ell$, and the order-equivalence of the block labels with their ranks supplies the natural-number labels used by elimination. This yields the order $N M K$ used at the production call site. [Lean, read]

**Proof of the topological assertions.** Invertible matrices and their inverses depend continuously on their entries, by the adjugate and nonzero determinant formula. Thus the topology of the group of units agrees with the topology of its image in the matrix space. In the archive $K$ is the image of the units over $\mathcal O$. It consists exactly of the matrices for which both $g$ and $g^{-1}$ have entries in $\mathcal O$: the two integral matrices then multiply in either order to the identity over $\mathcal O$. Since $\mathcal O$ is open, these two finite sets of conditions define an open subgroup. The graph $g\mapsto (g,g^{-1})$ identifies $K$ with the closed subset of the compact product $\operatorname{Mat}_I(\mathcal O)^2$ cut out by the two inverse equations. This is the compactness argument of `SplitFlip.isCompact_KO`. The block-zero equations are closed in $G$. The identity diagonal conditions further cut out the closed subgroup $N$. The entries of $m(p)$ and its inverse are extracted from $p$ and $p^{-1}$, so $m$ is continuous. [Lean, read]

For the quotient, the map $G\to P\setminus G$ is open since saturation of an open set under $P$ is open. If $Pg_1\ne Pg_2$, then $g_2g_1^{-1}\notin P$. Closedness and continuity give neighborhoods of $g_1,g_2$ whose pairwise products in this order avoid $P$. Their images separate the two cosets. Restricting the quotient map to $K$ gives a continuous surjection by the factorization, and the exact fibers are left cosets of $P\cap K$. The resulting continuous bijection from a compact space to a Hausdorff space is a homeomorphism. If $J\le K$ is open, the open cosets of $J$ cover $K$ and compactness makes $K/J$ finite. Therefore $P\setminus G/J$ has a finite set of representatives in $K$. If $J$ is normal in $K$, their stabilizers for left $P$-covariance are all $P\cap J$, a closed subgroup of $K$. Principal congruence kernels give a neighborhood basis of such $J$ because the entrywise congruence conditions form a basis. These consequences identify precisely where compactness and openness enter.

**Proof of the modulus and restriction assertions.** Use one additive Haar measure in each upper off-diagonal coordinate of $N$. In those coordinates a translation by a fixed radical element acts by successive translations: an entry in block $(a,b)$ changes by a constant and terms involving entries of smaller distance between block labels. Fubini in decreasing distance shows that the product measure is translation invariant. Conjugation by $L(m_0)$ acts on block $(a,b)$ by $Y\mapsto (m_0)_aY(m_0)_b^{-1}$. The two operations have determinants $(\det(m_0)_a)^{d_b}$ and $(\det(m_0)_b)^{-d_a}$ by acting on columns and rows. Linear changes scale Haar volumes by the absolute determinant, which follows by elementary elimination into coordinate dilations, permutations and shears. In one coordinate $\varpi\mathcal O$ has index $q$ in $\mathcal O$, and a unit preserves $\mathcal O$, giving exactly the normalization $|\cdot|_F$. Thus the displayed formula gives $\operatorname{vol}(pEp^{-1})=\delta_P(p)\operatorname{vol}(E)$ on the radical. Conjugation by an element of $N$ has factor one by left and right translation invariance. This is the convention in which induction uses the positive half-power and the normalized Jacquet module uses the inverse half-power. The determinant formula is multiplicative and locally constant, since absolute value is constant on each nonzero valuation shell. For $p\in P\cap K$, its diagonal blocks and their inverses are integral, so each block determinant is a unit. In fact $nL(m_0)\in K$ precisely when $n\in K$ and all $(m_0)_a$ are integral units. For the forward implication extract both diagonal parts as above and divide by the resulting $L(m_0)\in K$. The reverse implication is closure under multiplication.

For the compact model, induction has covariance with $\tau(p)=\delta_P(p)^{1/2}\sigma(m(p))$ and right action $R_g f(x)=f(xg)$. Since $\delta_P=1$ on $P\cap K$, restriction has the stated covariance. Conversely define $f(pk)=\tau(p)h(k)$. If $pk=p'k'$, then $t=p'^{-1}p=k'k^{-1}\in P\cap K$ and $h(k')=\tau(t)h(k)$, proving independence. An open right stabilizer of $h$ in $K$ is open in $G$ and fixes $f$. Thus these maps are inverse. The support of a smooth function is its nonzero locus, which is closed because its zero locus is open. Covariance makes it left $P$-saturated, so its image is closed in the compact quotient. For a finite product, take products of the factors, compact subgroups and parabolics. Conjugation on the product radical multiplies moduli and their positive square roots. A missing factor or a zero-dimensional block introduces only a trivial group.

**Which hypotheses travel to a split unitary group?** The algebraic elimination uses only a field with a valuation ring: the largest of finitely many multiplicative valuations exists, the chosen ratios are integral, and the unequal-valuation sum rule supplies the pivot. The compact-open argument and the normalization by $q$ use the local field hypotheses. For transport, let the quadratic algebra at the place be $F\times F$ with the swapping involution. A nondegenerate Hermitian space then consists of two summands in perfect duality; in dual bases an isometry is $(g,(g^{-1})^{\mathsf T})$. Indeed preservation of the pairing forces the second matrix to be inverse transpose, and every first matrix gives such an isometry. Projection and inverse transpose are continuous in these coordinates. The parabolic must correspond to a flag in the first space, together with the dual constraints in the second. For the chosen compact subgroup to transport to $\mathrm{GL}_I(\mathcal O)$ in the same coordinates, take the first integral lattice spanned by a basis adapted to the flag and the second to be its dual. Then preserving both is equivalent to $g,g^{-1}$ being integral. The transported conjugation modulus agrees because a group isomorphism transports Haar measure on the radical and its scaling factor. A different frame transports the compact subgroup as well as the parabolic. These conditions are the split construction used to interpret matrix models. An involution on a quadratic field extension gives a different unitary group and the projection argument does not apply.

The archive consumers below work directly with $G_i=\mathrm{GL}_{m_i}(F)$, $P_i=\operatorname{parab}(F,f_i)$ and $K_i=\mathrm{KO}(F,m_i)$ for each block bijection $f_i:\coprod_j c_{ij}\simeq m_i$. The ambient relative group is the product $\operatorname{Levi}(F,m)=\prod_iG_i$. Accordingly these calls require a nonarchimedean local field and the finite ordered block data. No separate hypothesis about a unitary frame enters them. The split unitary argument above explains a possible transport to this matrix setting.

**Where normalized induction uses the supply.**

| Archive consumer | Input from this subsection | Outcome at the call |
|---|---|---|
| `levi_integral_facts` | $G=PK$, closed $P,N$, continuous $m$, and modulus trivial on integral Levi blocks | Passes the structural hypotheses to the relative functors. |
| `relInd_piTensor` | Each $G_i=P_iK_i$, $K_i$ compact and $P_i$ closed, continuous projection and smooth half-power | Uses the open normal levels and inherited finite bump expansion to prove surjectivity of product evaluation. The covariance identity uses the product half-power. |
| `relInd_surjective` | Product $G=PK$, closed $P$, compact $K$, continuous product projection and smooth half-power | Supplies these to `smInd_coinvariants`. The inherited lift of a fixed coefficient value uses compact $P\cap J$. |
| `parInd`, `relInd` and the corresponding Jacquet functors | Positive half-power after Levi projection for covariance; inverse half-power on coinvariants | Fixes the conventions of [§7.4.3.1](#7431-spherical-transfer-at-a-split-place) and the cell multiplicity formula of [§7.4.3.6](#7436-composition-factors-of-a-cell-module). |

**Boundary and sources.** In $\mathrm{GL}_2(\mathbb Q_3)$, the open noncompact subgroup $K'=\mathbb Q_3^\times K$ (scalars times $K$) still satisfies $G=BK'$. But $K'/K$ has infinitely many cosets represented by $3^j 1$ for $j\in\mathbb Z$. Indeed a scalar matrix belongs to $K$ exactly when the scalar has valuation zero. Also $B\cap K'$ is noncompact: the continuous determinant valuation has unbounded image there. Thus the two compactness deductions for a proposed compact tail, finite index of an open level and compactness of the parabolic intersection, can both fail. Here the original $B\setminus G$ is still compact because the correct $K$ exists. A noncompact substitute can even destroy the factorization: taking the diagonal torus for the right subgroup gives only $B$, and the matrix $\begin{pmatrix}0&1\\1&0\end{pmatrix}$ lies outside it.

The compact restriction model and the positive half-power appear in Casselman's §3.1. Bernstein and Zelevinsky give the covariant-function and localization conventions together. The elimination and integral-subgroup arguments above follow the Alpöge–Claude archive at the pinned ranges in the source ledger. The compact quotient, split transport and hand calculations are textbook derivations. The [exterior-tensor maps](#7438-jacquet-modules-and-induction-of-exterior-tensors), [open normal levels](#7439-open-normal-levels-in-compact-groups), compact averages and bumps are used as established above. The separate GroundTheory block-Iwasawa argument and the Mathlib valuation-topology leaves retain their interface status in this subsection. [Casselman, 1995 draft, §3.1, pp. 32–33](https://personal.math.ubc.ca/~cass/research/pdf/p-adic-book.pdf) · [Bernstein–Zelevinsky, 1977, §§1.7–1.9, pp. 444–445](https://www.numdam.org/item/ASENS_1977_4_10_4_441_0/) · [Source ledger](../sources/SOURCES.md#chapter-7-74310-local-iwasawa-supply)

**From the cell filtration to the later local arguments.** The filtration in
[§7.4.3.4](#7434-from-one-cell-to-the-full-bruhat-filtration) identifies the
successive quotients. The exchanges of [§7.4.3.8](#7438-jacquet-modules-and-induction-of-exterior-tensors) identify their
row and column factors in Theorem 7.3z, with common normal levels and integral
Iwasawa supplying its compact induction argument. The proof of the row
finite-length input is traced separately in [§7.4.3.19](#74319-why-normalized-jacquet-modules-have-finite-length).
For the derivative route, [§7.4.3.17](#74317-separating-mirabolic-vectors-by-small-box-averages) gives small-box
separation, [§7.4.3.18](#74318-from-successive-mirabolic-quotients-to-one-grouped-derivative) compares the resulting successive
quotients with the grouped derivative, and [§7.4.3.20](#74320-from-positive-semidefinite-forms-to-the-strict-lower-derivative-bound) uses
the grouped quotient and its stated positivity inputs for the strict lower
bound. The latter argument retains its named measure and unitary-form
supplies. The two assembly fields at `geometricLemma_of_filtration` feed the
local `Mix.top` call with the other stated hypotheses. The remaining
structure fields and transitive main-theorem dependencies have their own
reading status.

#### 7.4.3.11 The compact integral and unitarisability of normalized induction

The compact model evaluates sections on $K=\mathrm{GL}_n(\mathcal O)$. A right translate evaluates a section on $Kg$, which can leave $K$. The square of the normalization factor compensates for the change of volume when the translated argument is brought back to $K$.

**Two computations over $\mathbb Q_3$.** For blocks $(r,1)$ let $g=\operatorname{diag}(3I_r,1)$ and $k(x)=\begin{pmatrix}I_r&0\\x&1\end{pmatrix}$ for a row $x$. The parabolic fixes the projective class of the last row under left multiplication. On the chart in which its last coordinate is nonzero, divide by that coordinate to obtain $(x,1)$. Take the trivial Levi representation on $\mathbb C$. On $K$, take the indicator of the compact open chart subset $x\in3\mathbb Z_3^r$, with value zero elsewhere. Extend to a normalized section by $G=PK$ and the covariance defined below. The extension is well-defined because the modulus on $P\cap K$ is one. The restriction is fixed by the first principal congruence subgroup, as its support is a condition on reduction modulo $3$, so the extension is smooth. Its support modulo $P$ is compact.

With $\mu(K)=1$, reduction gives uniform probability on $\mathrm{GL}_{r+1}(\mathbb F_3)$ by surjectivity and equal coset masses. Right multiplication acts transitively on nonzero last rows, so each row has equal probability. For a bottom row $(a,b)$ of $k\in K$, the initial support means $b$ is a unit and $a$ reduces to zero. After translation the last row is $(3a,b)$, which lies in the chart support precisely when $b\ne0$ and $a/b$ is integral. Primitivity of $(a,b)$ makes this equivalent to $b$ being a unit. On this set write $k=p\,k(a/b)$ with $p=k\,k(a/b)^{-1}\in P\cap K$. The identity $k(x)g=gk(3x)$ gives the translated amplitude $\delta_P(g)^{1/2}$.

- For $\mathrm{GL}_2$ the initial and translated support masses are $2/8=1/4$ and $6/8=3/4$. The one-dimensional conjugation multiplies the coordinate by $3$, so the amplitude is $1/\sqrt{3}$ and the translated squared norm is $(1/3)(3/4)=1/4$. With unnormalized covariance the translated squared norm is $3/4$. For a radical test with additive Haar mass one on $\mathbb Z_3$, right multiplication by $1+(1/3)E_{12}$ changes $x$ to $x+1/3$. The translate of the indicator of $\mathbb Z_3$ has support $-1/3+\mathbb Z_3$ and still has integral one.
- For $\mathrm{GL}_3$ with blocks $(2,1)$ the support masses are $2/26=1/13$ and $18/26=9/13$. Both radical coordinates scale by $3$ under conjugation, so the translated amplitude is $1/3$ and the squared norm is $(1/9)(9/13)=1/13$. With unnormalized covariance the squared norm is $9/13$. Write $u(x,y)=1+xE_{13}+yE_{23}$. Right multiplication by $u(1/3,2)$ sends $(x,y)$ to $(x+1/3,y+2)$. The indicator of $3\mathbb Z_3\times(1+\mathbb Z_3)$ translates to the indicator of $(-1/3+3\mathbb Z_3)\times(-1+\mathbb Z_3)$. Each has integral $1/3$ with $\mathbb Z_3^2$ of mass one.

**Definitions and standing inputs.** Let $F$ be any nonarchimedean local field with ring of integers $\mathcal O$ and absolute value normalized by the residue cardinality. Fix any finite ordered set of blocks and finite coordinate sets $I_a$ with a bijection from their disjoint union to the matrix index set. Let $G$ be the general linear group, $P$ the upper block parabolic, $N$ its unipotent radical, $M$ the block diagonal Levi, $m:P\to M$ its projection, and $K$ the integral general linear group. Use Borel structures throughout, and write $\delta(s)$ for the conjugation modulus on $N$ of $s\in M$, with $\delta_P=\delta\circ m$. From [§7.4.3.10](#74310-local-iwasawa-decomposition-for-normalized-induction) we use the local Iwasawa supplies $G=NMK$, compactness and openness of $K$, and $vs\in K$ if and only if $v\in N_0=N\cap K$ and $s\in M_0=M\cap K$ for $v\in N,\ s\in M$. We use the inherited algebraic formula for the positive locally constant character $\delta$. Empty products have determinant and mass one. [Lean]

**Lemma (coordinate Haar measure).** For every additive Haar measure $\lambda$ on $F$, transport the product of its copies on $J=\prod_{a<b}\operatorname{Mat}_{I_a,I_b}(F)$ by $X\mapsto 1+X$. The resulting measure $\nu$ on $N$ is Haar and right invariant. For Borel $E\subset N$ and $s\in M$, it satisfies $\nu(sEs^{-1})=\delta(s)\nu(E)$.

**Proof.** The coordinate map is a homeomorphism by entry extraction and the finite nilpotent inverse polynomial. Right multiplication by $1+U$ induces $X\mapsto U+X+XU$. For output block $(a,b)$ the additional linear term is $\sum_{a<c<b}X_{ac}U_{cb}$. Ordering the coordinates by column-block label gives a triangular matrix with identity diagonal blocks and determinant one. For left multiplication the extra term $UX$ depends on later row blocks, so the row-block ordering gives determinant one as well. Conjugation induces $X\mapsto sXs^{-1}$, whose absolute determinant gives the inherited character formula.

All these changes are Borel. For an invertible linear map $T$ of a finite coordinate space, the image of a Borel set has measure scaled by $|\det T|_F$. For diagonal scaling this follows on rectangles from one-dimensional Haar scaling. For a shear, hold the unchanged coordinates fixed and use translation invariance on the changed coordinate, then Tonelli. Permuting coordinates preserves the product of equal measures. Elimination into these operations proves the assertion for $T$. Additive translation also preserves the product. Thus both affine group translations preserve $\nu$. The product measure is finite on compacts and positive on nonempty open sets, and the homeomorphism transfers these properties. Conjugation scales images by $\delta(s)$, so its pushforward has the inverse factor. Haar uniqueness transfers the same image identity to any Haar measure on $N$, with the same scalar on both sides. [Lean, read]

**Proposition (right translation of a covariant integral).** For every Haar measure $\mu$ on $G$, Borel function $\phi:G\to[0,\infty]$ satisfying $\phi(px)=\delta_P(p)\phi(x)$ for every $p\in P$ and $x\in G$, and $g\in G$, one has $\int_K\phi(xg)\,d\mu(x)=\int_K\phi(x)\,d\mu(x)$ as an extended nonnegative integral.

**Proof.** Haar on $G$ is two-sided. Its positive modular character is trivial on central elements since their right and left translations agree. The scalar equality is evaluated on $K$ and cancelled using $0<\mu(K)<\infty$. A positive character is constant on conjugacy classes. Permute an invertible diagonal matrix in every possible way and multiply the results. The product is central because each diagonal entry occurs equally often in each position. Thus the character value on the original diagonal matrix to the power given by the number of permutations is one. Each transvection is conjugate to its inverse by a diagonal sign change, so its positive character value has square one, including in characteristic two. Diagonal matrices and transvections generate by elimination. The trivial group is immediate. The same argument applies to each Levi factor.

Let $\tau$ be the product of Haar measures on the Levi factors and put $j(s,v)=vs$ on $M\times N$. Set $c=\nu(N_0)\tau(M_0)$. These subgroups are compact and open: $N$ is closed by the block equations, and $M_0$ is a finite product of integral general linear groups. Both contain the identity, hence $0<c<\infty$. All groups involved are second-countable, locally compact and Hausdorff, so Haar and the finite product measures are sigma-finite. Multiplication, inversion, $j$ and the positive real character $\delta$ are continuous. The indicators, their compositions and the products with $\phi$ below are jointly measurable. Extended nonnegative products use $0\cdot\infty=0$.

Fix any $x=utw$ with $u\in N,\ t\in M,\ w\in K$. The condition $j(s,v)x\in K$ is equivalent to $v(sus^{-1})\in N_0$ and $st\in M_0$. For each $s$ the first condition has $\nu$-mass $\nu(N_0)$ by right invariance. The second has $\tau$-mass $\tau(M_0)$ by right invariance on $M$. Thus the integral of $1_K(j(s,v)x)$ over $M\times N$ is $c$ for every $x$.

For the inverse condition use $j(s,v)^{-1}x=(s^{-1}v^{-1}us)(s^{-1}t)w$. Inverting within the two compact subgroups shows that membership in $K$ is equivalent to $u^{-1}v\in sN_0s^{-1}$ and $t^{-1}s\in M_0$. The first condition has $\nu$-mass $\delta(s)\nu(N_0)$ by left invariance and conjugation scaling. Multiplication by $\delta(s^{-1})$ gives $\nu(N_0)$. The second condition has mass $\tau(M_0)$ by left invariance. Therefore the integral of $1_K(j(s,v)^{-1}x)\delta(s^{-1})$ over $M\times N$ is also $c$ for every $x$.

Let $L=Kg=\{x:xg^{-1}\in K\}$. The first identity applied to $xg^{-1}$ gives the same value $c$ for the integral of $1_L(j(s,v)x)$. Now integrate $1_K(x)\phi(x)1_L(j(s,v)x)$ on $G\times(M\times N)$ with $\mu$ and $\tau\times\nu$. Integrating first in $(s,v)$ gives $c\int_K\phi\,d\mu$. By Tonelli we can first integrate in $x$. For fixed $(s,v)$ substitute $x=j(s,v)^{-1}z$ by left Haar invariance. Covariance inserts $\delta(s^{-1})$, giving the integrand $1_L(z)\phi(z)1_K(j(s,v)^{-1}z)\delta(s^{-1})$. The second fiber identity now gives $c\int_L\phi\,d\mu$. Cancel by the positive finite inverse of $c$, which works also for zero and infinite integral values. With $c=0$ all products would be zero, and with $c=\infty$ all positive integral values would give the same product. Finally use right Haar invariance to write $\int_L\phi\,d\mu=\int_K\phi(xg)\,d\mu(x)$. Both integrals use the same $\mu$, and a positive finite rescaling multiplies both by the same scalar. [Lean, read]

**Theorem (induced inner product).** For any complex representation $\rho$ of $M$ with invariant positive definite Hermitian form $B$ on $W$, set $I(\rho)$ to be the smooth space of functions $f:G\to W$ satisfying $f(px)=\delta_P(p)^{1/2}\rho(m(p))f(x)$ for every $p,x$. Here smoothness means an open stabilizer for the right action $(R_g f)(x)=f(xg)$. With $B$ linear in the first argument, the form $C(f,h)=\int_K B(f(x),h(x))\,d\mu(x)$ is invariant and positive definite.

**Proof.** Each section is constant on the neighborhoods $xU$ for its open stabilizer $U$. The scalar coefficients are locally constant and thus Borel and continuous, independently of any topology on $W$. They are bounded on $K$ and integrable since $\mu(K)<\infty$. This also holds for right-translated sections, which are smooth. Integral linearity and conjugation prove sesquilinearity and symmetry. For $f\ne0$, take a point $x=utw$ where $f(x)\ne0$. Covariance implies $f(w)\ne0$. On an open subset of $K$ around $w$ the diagonal coefficient is a strictly positive constant, and this set has positive Haar mass. Thus $C(f,f)>0$.

The function $\phi_f$ obtained by viewing $B(f(x),f(x))$ as a nonnegative real and then an extended nonnegative real satisfies the scalar law in the proposition. The two positive square roots multiply to $\delta_P(p)$ and $\rho(m(p))$ preserves $B$. This scalar law supplies $\delta(s^{-1})$ in the fiber average, which cancels the volume factor $\delta(s)$. The proposition gives equality of diagonal coefficients of the forms after integration. Both integrals are finite before conversion to real values. Set $D(f,h)=C(R_g f,R_g h)-C(f,h)$. Expanding the zero diagonal at $f+h$ and $f+ih$ gives $D(f,h)+D(h,f)=0$ and $-iD(f,h)+iD(h,f)=0$. Therefore $D(f,h)=0$. [Lean, read]

**Notes.** The unnormalized sections above show strict failure of the same compact norm even with trivial unitary inducing data. Compactness alone gives no integrability for a general Borel function: $x\mapsto |x|_3^{-1}$ on $\mathbb Z_3\setminus\{0\}$, valued zero at zero, has integral $\sum_{j\ge0}3^j(3^{-j}-3^{-j-1})=\infty$. The extended nonnegative proposition allows infinite values. The complex pairing uses finite integrability before positive-minus-negative or real-part conversion.

The archive tensors invariant positive forms on the Levi factors using [§7.4.3.12](#74312-tensor-positive-forms-on-algebraic-levi-coefficients) and applies the theorem to its two-block and finite-block products. [§7.4.3.13](#74313-invariant-complements-of-admissible-smooth-representations) follows the induced form into the splitting arguments. This supplies the unitarisability input in product, complement and cosocle arguments with their own hypotheses. A parallel real and complex extension of the scalar integral supplies the invariant contragredient pairing and a fixed-line construction. The conclusion is smooth unitarisability in the sense of an invariant positive form.

Casselman’s draft, §3.1, Propositions 3.1.1–3.1.4, pp. 32–33, gives the classical compact model, pairing and preservation of unitarity. His locally compact nonarchimedean field is $F$, his connected reductive group here is general linear, and his good compact subgroup is $K$ with $G=PK$. His determinant on the radical Lie algebra defines $\delta_P$. The two positive half-powers in his pairing give $\delta_P$, and his unitarity proposition uses the invariant positive pairing on the Levi. The extended nonnegative comparison of the two fiber masses above follows the archive. [Casselman’s draft](https://personal.math.ubc.ca/~cass/research/pdf/p-adic-book.pdf)

Local R3, with same-source preliminary review of the selected measure and induction claims. [Source and declaration ledger](../sources/SOURCES.md#chapter-7-74311--compact-integration-and-normalized-induction).

#### 7.4.3.12 Tensor positive forms on algebraic Levi coefficients

In §7.4.3.11, normalized parabolic induction $I_P^G(\sigma)$ from a standard block-upper parabolic $P = MN \le G = \mathrm{GL}_n(F)$ inherited a $G$-invariant positive-definite Hermitian form
$$
C_{\mathrm{ind}}(f, h) = \int_K B_M\bigl(f(x), h(x)\bigr)\,d\mu(x)
$$
on the compact model $K = \mathrm{GL}_n(\mathcal O)$ as soon as the inducing representation $(\sigma, W)$ of the Levi subgroup $M \cong \prod_{a \in \alpha} \mathrm{GL}_{m_a}(F)$ carried an $M$-invariant positive-definite Hermitian form $B_M$ (`UnitInd.isUnitarisable_parInd`, `IsLocallyConstantModulus.lean:428–480`). Downstream in node `P17` and the local unitary-dual engine, however, parabolic induction is applied to **two-block products** $\pi_1 \times \pi_2 = \operatorname{prod}_2(\pi_1, \pi_2)$ and **finite-block products** $\operatorname{multiProd}_e((\pi_a)_{a \in \alpha})$, whose Levi representation is an **algebraic exterior tensor product** $V \otimes_{\mathbb C} W$ or $\bigotimes_{a \in \alpha} X_a$ of smooth factor representations $\pi_a$ (`IsSubquotientDetRepParInd.lean:321–323, 367–368`). Factor spaces $X_a$ can be infinite-dimensional over $\mathbb C$. The construction uses them as algebraic vector spaces.

Constructing $B_M$ on $V \otimes_{\mathbb C} W$ and $\bigotimes_{a \in \alpha} X_a$ in arbitrary dimension requires resolving two distinct algebraic issues before `isUnitarisable_parInd` can be called:

1. **Sesquilinear slot conventions and descent across tensor relations.** On pure tensors, one wants $B_\otimes(v_1 \otimes w_1, v_2 \otimes w_2) = B_1(v_1, v_2) B_2(w_1, w_2)$ and $C\bigl(\bigotimes_a x_a, \bigotimes_a y_a\bigr) = \prod_{a \in \alpha} B_a(x_a, y_a)$. Why does this product formula descend modulo all $\mathbb C$-balancing relations $(\lambda v) \otimes w = v \otimes (\lambda w)$ in *both* tensor slots, and how does the archive reconcile its convention—$\mathbb C$-linear in the first slot and conjugate-linear in the second (`IsUnitarisable`, `IsUnitarisableOfCharIff.lean:305–308`)—with Mathlib's `InnerProductSpace.Core ℂ`, which is conjugate-linear in the first slot and $\mathbb C$-linear in the second (`UnitInd.core`, `IsLocallyConstantModulus.lean:16–30`)?
2. **Strict positive definiteness on entangled sums without infinite-dimensional bases or completion.** A general nonzero element $z = \sum_{k=1}^N r_k\, v_k \otimes w_k \in V \otimes_{\mathbb C} W$ is a finite sum of pure tensors whose factor vectors $\{v_k\}$ and $\{w_k\}$ need not be orthogonal; in the expanded sum $B_\otimes(z, z) = \sum_{k,\ell=1}^N r_k \overline{r_\ell}\, B_1(v_k, v_\ell) B_2(w_k, w_\ell)$, individual off-diagonal terms can have negative real parts or nonzero imaginary parts. Instead of choosing Hamel bases of infinite-dimensional $V$ and $W$ or completing to a Hilbert space, both Mathlib's `TensorProduct.lean` (`:98–130`) and the archive's `isUnitarisable_piTensor` (`IsLocallyConstantModulus.lean:62–74, 118–144`) isolate a **finite-dimensional support subspace inside each factor for a single tensor $z$**, orthonormalize those finite-dimensional subspaces, and reduce $B_\otimes(z, z)$ to a finite Parseval sum of squared moduli.

---

**Worked Calculation 1 (Binary non-orthogonal Hermitian Gram matrices, an entangled rank-$2$ tensor, and $(G \times H)$-invariance).** Take $V = W = \mathbb C^2$ with standard basis $u_1 = (1, 0)^\top$, $u_2 = (0, 1)^\top$ of $V$ and $w_1 = (1, 0)^\top$, $w_2 = (0, 1)^\top$ of $W$ [Expository]. Under the archive's convention $B(x, y) = x^\top G \overline{y}$ ($\mathbb C$-linear in $x$, conjugate-linear in $y$), equip $V$ and $W$ with the non-orthogonal Hermitian Gram matrices
$$
G_1 = \begin{pmatrix} 1 & 1+i \\ 1-i & 3 \end{pmatrix}, \qquad G_2 = \begin{pmatrix} 4 & 2-2i \\ 2+2i & 3 \end{pmatrix}.
$$
Both matrices equal their conjugate transposes ($G_a^\top = \overline{G_a}$) and have strictly positive leading principal minors: $(G_1)_{11} = 1 \gt 0$, $\det G_1 = 3 - \lvert 1+i \rvert^2 = 1 \gt 0$, and $(G_2)_{11} = 4 \gt 0$, $\det G_2 = 12 - \lvert 2-2i \rvert^2 = 4 \gt 0$, so $B_1$ and $B_2$ are strictly positive definite despite $B_1(u_1, u_2) = 1+i \ne 0$ and $B_2(w_1, w_2) = 2-2i \ne 0$.

1. *Orthonormalization (`exists_orthonormal` and the `UnitInd.core` flip).* In `UnitInd.core`, the flipped inner product is $\langle v, v' \rangle_{\mathrm{core}} := B_1(v', v)$, which takes the exact same values on orthonormal pairs ($\delta_{ij} = \delta_{ji}$). Applying Gram–Schmidt to $(u_1, u_2)$ under $B_1$ gives $e_1 = u_1 = (1, 0)^\top$ ($B_1(e_1, e_1) = 1$) and projection scalar $B_1(u_2, e_1) = 1-i$, hence
   $$
   e_2 = u_2 - (1-i)e_1 = \begin{pmatrix} -1+i \\ 1 \end{pmatrix}, \qquad B_1(e_2, e_2) = \lvert -1+i \rvert^2 \cdot 1 + (-1+i)(1+i) + (1-i)(-1-i) + 3 = 2 - 2 - 2 + 3 = 1,
   $$
   so $(e_1, e_2)$ is $B_1$-orthonormal, with inverse expansion $u_1 = e_1$, $u_2 = (1-i)e_1 + e_2$. On $W$, $B_2(w_1, w_1) = 4$ gives $f_1 = \tfrac{1}{2} w_1 = (\tfrac{1}{2}, 0)^\top$ and projection scalar $B_2(w_2, f_1) = \tfrac{1}{2}(2+2i) = 1+i$, hence
   $$
   f_2 = w_2 - (1+i)f_1 = \begin{pmatrix} -\tfrac{1+i}{2} \\ 1 \end{pmatrix}, \qquad B_2(f_2, f_2) = \tfrac{1}{2}\cdot 4 + \bigl(-\tfrac{1+i}{2}\bigr)(2-2i) + (2+2i)\bigl(-\tfrac{1-i}{2}\bigr) + 3 = 2 - 2 - 2 + 3 = 1,
   $$
   so $(f_1, f_2)$ is $B_2$-orthonormal, with inverse expansion $w_1 = 2 f_1$, $w_2 = (1+i)f_1 + f_2$.
2. *Evaluating $B_\otimes$ on an entangled tensor both directly and via Parseval.* Consider
   $$
   z = u_1 \otimes w_2 - i\, u_2 \otimes w_1 \in V \otimes_{\mathbb C} W.
   $$
   In the basis $\{u_p \otimes w_q\}_{p,q \in \{1,2\}}$, the coefficient matrix of $z$ is $\begin{pmatrix} 0 & 1 \\ -i & 0 \end{pmatrix}$ of determinant $i \ne 0$ (Schmidt rank $2$), so $z$ is **not** a pure tensor. Expanding $B_\otimes(z, z)$ directly from pure-tensor bilinearity yields four terms, two of which are strictly negative:
   $$
   \begin{aligned}
   B_\otimes(z, z)
   &= B_1(u_1, u_1) B_2(w_2, w_2) + 1\cdot \overline{(-i)}\, B_1(u_1, u_2) B_2(w_2, w_1) \\
   &\quad + (-i)\cdot 1\, B_1(u_2, u_1) B_2(w_1, w_2) + \lvert -i \rvert^2 B_1(u_2, u_2) B_2(w_1, w_1) \\
   &= 1 \cdot 3 + i(1+i)(2+2i) + (-i)(1-i)(2-2i) + 1 \cdot 3 \cdot 4 \\
   &= 3 + i(4i) + (-i)(-4i) + 12 = 3 - 4 - 4 + 12 = 7 \gt 0.
   \end{aligned}
   $$
   Rewriting $z$ in the orthonormal product basis $\{e_p \otimes f_q\}_{p,q \in \{1,2\}}$ makes positivity manifest without cancellation:
   $$
   \begin{aligned}
   z &= e_1 \otimes \bigl((1+i)f_1 + f_2\bigr) - i\bigl((1-i)e_1 + e_2\bigr) \otimes (2 f_1) \\
   &= (-1-i)\, e_1 \otimes f_1 + 1\, e_1 \otimes f_2 - 2i\, e_2 \otimes f_1 + 0\, e_2 \otimes f_2,
   \end{aligned}
   $$
   whose Parseval norm square is $\lvert -1-i \rvert^2 + \lvert 1 \rvert^2 + \lvert -2i \rvert^2 + 0 = 2 + 1 + 4 = 7 = B_\otimes(z, z)$. Pairing $z$ against $z_0 = u_1 \otimes w_1 + u_2 \otimes w_2$ gives the complex off-diagonal value
   $$
   B_\otimes(z, z_0) = 1(2+2i) + (1+i)(3) - i(1-i)(4) - i(3)(2-2i) = (2+2i) + (3+3i) - (4+4i) - (6+6i) = -5 - 5i,
   $$
   with $B_\otimes(z_0, z) = -5 + 5i = \overline{B_\otimes(z, z_0)}$.
3. *Explicit $(G \times H)$-invariance.* Let $G = H = \mathbb Z$ act on $V$ and $W$ via powers of
   $$
   M_1 = \begin{pmatrix} -1+i & 3i \\ 1 & 1-i \end{pmatrix}, \qquad M_2 = \frac{1}{5}\begin{pmatrix} -1-4i & -2-4i \\ 8 & 7+4i \end{pmatrix}.
   $$
   Direct matrix multiplication checks $M_1^\top G_1 \overline{M_1} = G_1$ ($\det M_1 = -i$) and $M_2^\top G_2 \overline{M_2} = G_2$ ($\det M_2 = \frac{3-4i}{5}$). Under $M_1 \otimes M_2$, $z$ maps to $\frac{1}{5}\bigl((-1+i, 1)^\top \otimes (-2-4i, 7+4i)^\top - i(3i, 1-i)^\top \otimes (-1-4i, 8)^\top\bigr)$, and expanding the four rotated Gram pairings reproduces $B_\otimes\bigl((M_1 \otimes M_2)z, (M_1 \otimes M_2)z\bigr) = 7$ and $B_\otimes\bigl((M_1 \otimes M_2)z, (M_1 \otimes M_2)z_0\bigr) = -5 - 5i$.

---

**Worked Calculation 2 (Three-factor infinite-dimensional smooth Levi coefficient over $\mathbb Q_3$, single-tensor finite-support subspace, `tensorCons`, and translation out of the subspace).** Let $F = \mathbb Q_3$, $\mathcal O = \mathbb Z_3$, and consider the three-block $(2, 2, 1)$ Levi $M = \mathrm{GL}_2(\mathbb Q_3) \times \mathrm{GL}_2(\mathbb Q_3) \times \mathrm{GL}_1(\mathbb Q_3)$ of $\mathrm{GL}_5(\mathbb Q_3)$ indexed by $\alpha = \mathrm{Fin}\,3 = \{0, 1, 2\}$ [Expository]:

- For $a \in \{0, 1\}$, let $(X_a, \pi_a) = I_{B_2}^{\mathrm{GL}_2(\mathbb Q_3)}(\mathbf{1})$ be the smooth normalized unramified principal series of $\mathrm{GL}_2(\mathbb Q_3)$, equipped with the $\mathrm{GL}_2(\mathbb Q_3)$-invariant positive-definite Hermitian form $B_a(\phi, \psi) = \int_{K_2} \phi(k)\overline{\psi(k)}\,d\mu_2(k)$ ($K_2 = \mathrm{GL}_2(\mathbb Z_3)$, $\mu_2(K_2) = 1$) inherited from §7.4.3.11. Because smooth sections may vary on arbitrarily deep principal congruence subgroups $K_2(3^m) = I_2 + 3^m \operatorname{Mat}_2(\mathbb Z_3)$ ($m \ge 1$), **both $X_0$ and $X_1$ are infinite-dimensional over $\mathbb C$**.
- For $a = 2$, let $(X_2, \pi_2) = \operatorname{ofChar}(\chi)$ on $\mathbb C$, where $\chi : \mathbb Q_3^\times \to \mathbb C^\times$ is the unramified unitary character $\chi(3^m u) = i^m$ ($u \in \mathbb Z_3^\times$, $\chi(3) = i$), with invariant positive form $B_2(z, w) = z\overline{w}$ (`isUnitarisable_ofChar_iff`, `IsUnitarisableOfCharIff.lean:311–332`).

On $K_2 = \mathrm{GL}_2(\mathbb Z_3)$, reduction modulo $3$ maps $K_2$ surjectively onto $\mathrm{GL}_2(\mathbb F_3)$ (order $48$) with equal Haar coset masses, and the left Borel image $B_2(\mathbb F_3)$ has order $12$. Hence $K_2$ partitions into four clopen tubes $(C_\infty, C_0, C_1, C_2)$ indexed by the projective class $[c : d] \in \mathbb P^1(\mathbb F_3)$ of the bottom row $(c, d) \bmod 3$ ($[1:0], [0:1], [1:1], [2:1]$), each of exact Haar measure $\mu_2(C_s) = \tfrac{12}{48} = \tfrac{1}{4}$. On sections constant on each $C_s$, written as $4$-tuples $(\xi_\infty, \xi_0, \xi_1, \xi_2) \in \mathbb C^4 \subset X_a$, the compact integral restricts to $B_a(\xi, \eta) = \tfrac{1}{4}\sum_{s} \xi_s \overline{\eta_s}$.

Now fix inside the infinite-dimensional algebraic tensor product $\bigotimes_{a \in \mathrm{Fin}\,3} X_a$ the single non-simple tensor
$$
v = \phi_1 \otimes \psi_2 \otimes 1 - (1-i)\, \phi_2 \otimes \psi_1 \otimes i,
$$
where $\phi_1 = (2, 0, 0, 0)$, $\phi_2 = (2+2i, 2, 0, 0) \in X_0$ and $\psi_1 = (1, 1, 1, 1)$, $\psi_2 = (3, 3, 1, 1) \in X_1$.

1. *Finite-support subspaces and `exists_orthonormal` (`IsLocallyConstantModulus.lean:118–136`).* Although $\dim_{\mathbb C} X_0 = \dim_{\mathbb C} X_1 = \infty$, the single presentation of $v$ involves only $S_0 = \{\phi_1, \phi_2\} \subset X_0$, $S_1 = \{\psi_1, \psi_2\} \subset X_1$, and $S_2 = \{1, i\} \subset X_2$, whose spans $U_0 = \operatorname{span}_{\mathbb C}(S_0)$, $U_1 = \operatorname{span}_{\mathbb C}(S_1)$, and $U_2 = \mathbb C$ have finite dimensions $(d_0, d_1, d_2) = (2, 2, 1)$. Both spanning pairs are non-orthogonal:
   $$
   G^{(0)} = \bigl(B_0(\phi_p, \phi_q)\bigr) = \begin{pmatrix} 1 & 1-i \\ 1+i & 3 \end{pmatrix}, \qquad G^{(1)} = \bigl(B_1(\psi_p, \psi_q)\bigr) = \begin{pmatrix} 1 & 2 \\ 2 & 5 \end{pmatrix}.
   $$
   Orthonormalizing $U_0$, $U_1$, and $U_2$ yields
   $$
   b_{0,1} = (2, 0, 0, 0),\quad b_{0,2} = \phi_2 - (1+i)b_{0,1} = (0, 2, 0, 0), \qquad
   b_{1,1} = (1, 1, 1, 1),\quad b_{1,2} = \psi_2 - 2 b_{1,1} = (1, 1, -1, -1),
   $$
   and $b_{2,1} = 1$, satisfying $B_a(b_{a,p}, b_{a,q}) = \delta_{pq}$.
2. *Agreement of Parseval, `exists_piForm`, and head–tail `tensorCons`.* Substituting $\phi_1 = b_{0,1}$, $\phi_2 = (1+i)b_{0,1} + b_{0,2}$, $\psi_1 = b_{1,1}$, $\psi_2 = 2 b_{1,1} + b_{1,2}$, and $-(1-i)\, i = -1-i$ expands $v$ in the four orthonormal product tensors $E_{p,q,1} = b_{0,p} \otimes b_{1,q} \otimes 1$:
   $$
   \begin{aligned}
   v &= b_{0,1} \otimes (2 b_{1,1} + b_{1,2}) \otimes 1 + (-1-i)\bigl((1+i)b_{0,1} + b_{0,2}\bigr) \otimes b_{1,1} \otimes 1 \\
   &= (2 - 2i)\, E_{1,1,1} + 1\, E_{1,2,1} + (-1 - i)\, E_{2,1,1} + 0\, E_{2,2,1},
   \end{aligned}
   $$
   so Parseval gives
   $$
   C(v, v) = \lvert 2 - 2i \rvert^2 + \lvert 1 \rvert^2 + \lvert -1 - i \rvert^2 + 0 = 8 + 1 + 2 = 11 \gt 0.
   $$
   Evaluating `exists_piForm` directly on the two summands of $v$ gives the same value,
   $$
   C(v, v) = 1 \cdot 5 \cdot 1 + \overline{(-(1-i))}\, (1-i)(2)(-i) + (-(1-i))(1+i)(2)(i) + \lvert -(1-i) \rvert^2 \cdot 3 \cdot 1 \cdot \lvert i \rvert^2 = 5 + 4i - 4i + 6 = 11,
   $$
   and grouping `Fin 3` as head $0$ plus tail $\{1, 2\}$ via `MultiIrr.tensorCons` ($X_0 \otimes_{\mathbb C} (X_1 \otimes_{\mathbb C} X_2) \xrightarrow{\sim} \bigotimes_{a \in \mathrm{Fin}\,3} X_a$) pairs $\psi_2 \otimes 1$ and $\psi_1 \otimes i$ in $X_1 \otimes_{\mathbb C} X_2$ with Gram matrix $\begin{pmatrix} 5 & -2i \\ 2i & 1 \end{pmatrix}$, yielding $1\cdot 5 + (-1-i)(-2i)(1-i) + (-1+i)(2i)(1+i) + 2\cdot 3\cdot 1 = 5 + 4i - 4i + 6 = 11$.
3. *Why finite-support subspaces are chosen per vector rather than globally.* Act by $g = \bigl(\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}, \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}, 3\bigr) \in M$. Right multiplication on $[c : d] \in \mathbb P^1(\mathbb F_3)$ by $w_0 = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ swaps $C_\infty \leftrightarrow C_0$, while $k_1 = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$ sends $[c : d] \mapsto [c+d : d]$, fixing $C_\infty$ and cycling $C_0 \to C_1 \to C_2 \to C_0$. Thus $\pi_1(k_1)\psi_2$ has coset values $(\psi_2(C_\infty), \psi_2(C_1), \psi_2(C_2), \psi_2(C_0)) = (3, 1, 1, 3)$, which **leaves $U_1$** (every vector in $U_1 = \operatorname{span}\{\psi_1, \psi_2\}$ takes equal values on $C_\infty$ and $C_0$; acting instead by $\operatorname{diag}(3, 1) \in \mathrm{GL}_2(\mathbb Q_3)$ even leaves the level-$1$ space $\mathbb C^4$ for level $K_2(3)$). Nevertheless, factorwise invariance $B_0(\pi_0(w_0)\phi_p, \pi_0(w_0)\phi_q) = B_0(\phi_p, \phi_q)$, $B_1(\pi_1(k_1)\psi_p, \pi_1(k_1)\psi_q) = B_1(\psi_p, \psi_q)$, and $\lvert \chi(3) \rvert^2 = \lvert i \rvert^2 = 1$ preserve every pure-tensor factor product, so $C(\pi_\otimes(g)v, \pi_\otimes(g)v) = 11 = C(v, v)$.

---

**Definition 7.3ah (Algebraic unitarisability, the sesquilinear slot flip, and Levi exterior-tensor products).** Let $G, H$ be groups, let $\alpha$ be a finite index set (`[Fintype α]`), let $(\Gamma_a)_{a \in \alpha}$ be groups, and let $X, V, W, X_a$ ($a \in \alpha$) be arbitrary $\mathbb C$-vector spaces (carrying no topology or metric completeness) [Lean, read]:

1. *(Algebraic unitarisability, `IsUnitarisableOfCharIff.lean:305–310`.)* A $\mathbb C$-linear representation $\rho : G \to \mathrm{GL}_{\mathbb C}(X)$ is **unitarisable** (`GlobalTheory.SmGL.IsUnitarisable ρ`) if there exists a map $B : X \to_{\mathbb C} (X \to_{\overline{\mathbb C}} \mathbb C)$—$\mathbb C$-linear in its first argument ($B(c v_1 + v_2, w) = c B(v_1, w) + B(v_2, w)$) and conjugate-linear in its second ($B(v, c w_1 + w_2) = \overline{c}\, B(v, w_1) + B(v, w_2)$)—satisfying:
   - *(Hermitian conjugate symmetry `hs`)* $B(w, v) = \overline{B(v, w)}$ for all $v, w \in X$;
   - *(Strict positive definiteness `hp`)* $\operatorname{Re} B(v, v) \gt 0$ for all $v \in X \setminus \{0\}$ (note that `hs` at $w = v$ already forces $B(v, v) = \overline{B(v, v)} \in \mathbb R$, so `hp` is equivalent to $B(v, v) \in \mathbb R_{\gt 0}$ for all $v \ne 0$, while $B(0, 0) = 0$);
   - *(Group invariance `hi`)* $B(\rho(g)v, \rho(g)w) = B(v, w)$ for all $g \in G$ and $v, w \in X$.
   A multiplicative character $\chi : G \to \mathbb C^\times$ is **unitary** (`IsUnitaryChar χ`) if $\lvert \chi(g) \rvert = 1$ for every $g \in G$; on the one-dimensional representation $\operatorname{ofChar}(\chi)$ ($\rho_\chi(g)z = \chi(g)z$ on $\mathbb C$), $\operatorname{IsUnitarisable}(\operatorname{ofChar}(\chi)) \iff \operatorname{IsUnitaryChar}(\chi)$, witnessed by $B(z, w) = z\overline{w}$ (`isUnitarisable_ofChar_iff`, `:311–332`), and pulling $\rho$ back along any group homomorphism $s : H \to G$ preserves unitarisability with the identical form $B$ (`UnitInd.isUnitarisable_comp`, `IsLocallyConstantModulus.lean:33–36`).
2. *(The sesquilinear slot flip `UnitInd.core`, `IsLocallyConstantModulus.lean:16–30`.)* Mathlib's `InnerProductSpace.Core ℂ X` (`Mathlib/Analysis/InnerProductSpace/Defs.lean:137–156`) follows the functional-analytic convention: conjugate-linear in the first slot (`inner (r • x) y = star r * inner x y`) and $\mathbb C$-linear in the second (`innerₛₗ ℂ : X →ₗ⋆[ℂ] X →ₗ[ℂ] ℂ`). Given $(B, \mathrm{hs}, \mathrm{hp})$ as in (1), `UnitInd.core B hs hp` defines
   $$
   \langle v, w \rangle_{\mathrm{core}} := B(w, v),
   $$
   endowing $X$ via `Core.toNormedAddCommGroup` and `InnerProductSpace.ofCore` with an algebraic `InnerProductSpace ℂ X` structure and norm $\lVert v \rVert = \sqrt{\operatorname{Re} B(v, v)}$ (requiring no completeness on $X$). Flipping the two arguments of `innerₛₗ ℂ` back via $(\operatorname{innerₛₗ}\,\mathbb C).\mathrm{flip}$ recovers $(v, w) \mapsto \langle w, v \rangle_{\mathrm{core}} = B(v, w)$.
3. *(Exterior tensor representations and Levi parabolic products, `IsUnitarisableOfCharIff.lean:131–150`, `LeviEmbMemNormalizerLower.lean:487–559`, `IsSubquotientDetRepParInd.lean:321–323, 341–342, 367–368`.)*
   - For $\rho$ on $(G, V)$ and $\sigma$ on $(H, W)$, the **binary exterior tensor** $\operatorname{extTensor}(\rho, \sigma) = \rho \boxtimes \sigma$ acts on the algebraic tensor product $V \otimes_{\mathbb C} W$ by $(\rho \boxtimes \sigma)(g, h)(v \otimes w) = \rho(g)v \otimes \sigma(h)w$.
   - For $\rho_a$ on $(\Gamma_a, X_a)$ ($a \in \alpha$), the **finite-family exterior tensor** $\operatorname{piTensor}(\rho) = \bigotimes_{a \in \alpha} \rho_a$ acts on $\bigotimes_{a \in \alpha} X_a$ (`PiTensorProduct ℂ X`) by $\bigl(\bigotimes_a \rho_a\bigr)((g_a)_a)\bigl(\bigotimes_a x_a\bigr) = \bigotimes_{a \in \alpha} \rho_a(g_a)x_a$.
   - Over a nonarchimedean local field $k$, for a finite linearly ordered block set $\alpha$, finite decidable coordinate sets $m_a$, a bijection $e : \bigl(\sum_{a \in \alpha} m_a\bigr) \xrightarrow{\sim} n$, and representations $\pi_a$ of $\mathrm{GL}_{m_a}(k)$ on $X_a$, the **finite-block parabolic product** is $\operatorname{multiProd}(e, \pi) := \operatorname{parInd}_e(\operatorname{piTensor}(\pi))$. For two blocks $(r, t)$, letting $\operatorname{Two}(a, b) : \mathrm{Bool} \to \mathrm{Type}$ send $\mathrm{false} \mapsto a$, $\mathrm{true} \mapsto b$ with topological group isomorphism $\operatorname{leviTwo}_{k,a,b} : \mathrm{GL}_a(k) \times \mathrm{GL}_b(k) \xrightarrow{\sim} \operatorname{Levi}_k(\operatorname{Two}(a, b))$, the **two-block parabolic product** is
     $$
     \operatorname{prod}_2(\pi_1, \pi_2) := \operatorname{parInd}_{\operatorname{two}(\operatorname{stdSum})}\Bigl((\pi_1 \boxtimes \pi_2) \circ \operatorname{leviTwo}_{k,\mathrm{Fin}\,r,\mathrm{Fin}\,t}^{-1}\Bigr).
     $$

---

**Lemma 7.3ai (Well-definedness and uniqueness of binary and finite-family algebraic tensor Hermitian forms).**

1. *(Binary tensor sesquilinear lift, `Mathlib/Analysis/InnerProductSpace/TensorProduct.lean:61–75`.)* Let $V, W$ be $\mathbb C$-vector spaces equipped with sesquilinear forms $B_1 : V \to_{\mathbb C} (V \to_{\overline{\mathbb C}} \mathbb C)$ and $B_2 : W \to_{\mathbb C} (W \to_{\overline{\mathbb C}} \mathbb C)$. There exists a unique map $B_\otimes : (V \otimes_{\mathbb C} W) \to_{\mathbb C} \bigl((V \otimes_{\mathbb C} W) \to_{\overline{\mathbb C}} \mathbb C\bigr)$ satisfying
   $$
   B_\otimes(v_1 \otimes w_1, v_2 \otimes w_2) = B_1(v_1, v_2)\, B_2(w_1, w_2) \qquad \text{for all } v_1, v_2 \in V,\ w_1, w_2 \in W.
   $$
   If $B_1$ and $B_2$ are Hermitian conjugate-symmetric (`hs`), then so is $B_\otimes$.
2. *(Finite-family dual-lift construction `exists_piForm` from Hermitian symmetry alone, `IsLocallyConstantModulus.lean:77–93`.)* Let $\alpha$ be a finite set, let $(X_a)_{a \in \alpha}$ be $\mathbb C$-vector spaces, and let $B_a : X_a \to_{\mathbb C} (X_a \to_{\overline{\mathbb C}} \mathbb C)$ be sesquilinear forms satisfying Hermitian conjugate symmetry $B_a(w, v) = \overline{B_a(v, w)}$ for all $a \in \alpha$ and $v, w \in X_a$ (with **no** positivity hypothesis). Then there exists a unique map $C : \bigl(\bigotimes_{a \in \alpha} X_a\bigr) \to_{\mathbb C} \bigl(\bigotimes_{a \in \alpha} X_a \to_{\overline{\mathbb C}} \mathbb C\bigr)$ satisfying
   $$
   C\Bigl(\bigotimes_{a \in \alpha} x_a,\ \bigotimes_{a \in \alpha} y_a\Bigr) = \prod_{a \in \alpha} B_a(x_a, y_a) \qquad \text{for all } x, y \in \prod_{a \in \alpha} X_a,
   $$
   and $C(z', z) = \overline{C(z, z')}$ holds for all $z, z' \in \bigotimes_{a \in \alpha} X_a$. [Lean, read]

*Proof.* (1) Work in the flipped convention $\langle x, y \rangle_1 := B_1(y, x)$, $\langle w, w' \rangle_2 := B_2(w', w)$, so that $\phi_1 := \langle \cdot, \cdot \rangle_1 : V \to_{\overline{\mathbb C}} V^*$ and $\phi_2 := \langle \cdot, \cdot \rangle_2 : W \to_{\overline{\mathbb C}} W^*$ are both semilinear for the **same** ring endomorphism $\sigma = \mathrm{conj} : \mathbb C \to \mathbb C$, taking values in the $\mathbb C$-linear duals $V^* = \operatorname{Hom}_{\mathbb C}(V, \mathbb C)$ and $W^* = \operatorname{Hom}_{\mathbb C}(W, \mathbb C)$. Because $\phi_1$ and $\phi_2$ share the ring endomorphism $\sigma$, $(v, w) \mapsto \phi_1(v) \otimes \phi_2(w) \in V^* \otimes_{\mathbb C} W^*$ satisfies, for every $\lambda \in \mathbb C$,
$$
\phi_1(\lambda v) \otimes \phi_2(w) = \bigl(\overline{\lambda}\phi_1(v)\bigr) \otimes \phi_2(w) = \overline{\lambda}\bigl(\phi_1(v) \otimes \phi_2(w)\bigr) = \phi_1(v) \otimes \bigl(\overline{\lambda}\phi_2(w)\bigr) = \phi_1(v) \otimes \phi_2(\lambda w),
$$
and therefore descends to a conjugate-linear map $\Phi = \operatorname{TensorProduct.map}(\phi_1, \phi_2) : V \otimes_{\mathbb C} W \to_{\overline{\mathbb C}} V^* \otimes_{\mathbb C} W^*$ (`LinearAlgebra/TensorProduct/Map.lean:56–90`). Next, applying `mapBilinear` (`:165–183`) and scalar multiplication $\mu_{\mathbb C} : \mathbb C \otimes_{\mathbb C} \mathbb C \to_{\mathbb C} \mathbb C$ produces the canonical $\mathbb C$-linear pairing $\mathcal E : V^* \otimes_{\mathbb C} W^* \to_{\mathbb C} \operatorname{Hom}_{\mathbb C}(V \otimes_{\mathbb C} W, \mathbb C)$ characterized on pure tensors by $\mathcal E(\ell_1 \otimes \ell_2)(v_2 \otimes w_2) = \ell_1(v_2)\ell_2(w_2)$ (since $(v_2, w_2) \mapsto \ell_1(v_2)\ell_2(w_2)$ is $\mathbb C$-bilinear in $(v_2, w_2)$ and $(\ell_1, \ell_2) \mapsto \bigl(z_2 \mapsto (\ell_1 \otimes \ell_2)(z_2)\bigr)$ is $\mathbb C$-bilinear in $(\ell_1, \ell_2)$). Composing $\mathcal E \circ \Phi$ defines $\langle z_1, z_2 \rangle_\otimes := \mathcal E(\Phi(z_1))(z_2)$ (`TensorProduct.instInner`, `TensorProduct.lean:61–64`), which is conjugate-linear in $z_1$ and $\mathbb C$-linear in $z_2$, and setting $B_\otimes(z_1, z_2) := \langle z_2, z_1 \rangle_\otimes$ gives $B_\otimes(v_1 \otimes w_1, v_2 \otimes w_2) = \langle v_2 \otimes w_2, v_1 \otimes w_1 \rangle_\otimes = B_1(v_1, v_2) B_2(w_1, w_2)$ (`inner_tmul`, `:69–70`). Uniqueness holds because pure tensors span $V \otimes_{\mathbb C} W$; if `hs` holds for $B_1$ and $B_2$, then on pure tensors $\overline{B_\otimes(v_1 \otimes w_1, v_2 \otimes w_2)} = \overline{B_1(v_1, v_2)}\,\overline{B_2(w_1, w_2)} = B_1(v_2, v_1) B_2(w_2, w_1) = B_\otimes(v_2 \otimes w_2, v_1 \otimes w_1)$, which extends to all $z_1, z_2 \in V \otimes_{\mathbb C} W$ by bi-induction on sums.

(2) Following `UnitInd.exists_piForm` (`IsLocallyConstantModulus.lean:77–93`), fix a tuple $x = (x_a)_{a \in \alpha} \in \prod_{a \in \alpha} X_a$. For each $a \in \alpha$, the flipped evaluation $(B_a).\mathrm{flip}(x_a) : y_a \mapsto B_a(y_a, x_a)$ is **$\mathbb C$-linear** in $y_a$, because $x_a$ sits in the second slot and $y_a$ sits in the first ($\mathbb C$-linear) slot of $B_a$. Composing the algebra-multiplication multilinear form $\operatorname{mkPiAlgebra} : (a \mapsto c_a) \mapsto \prod_{a \in \alpha} c_a$ on $\mathbb C^\alpha$ with these $\mathbb C$-linear maps yields a $\mathbb C$-multilinear map $y \mapsto \prod_{a \in \alpha} B_a(y_a, x_a)$ on $\prod_{a \in \alpha} X_a$, which lifts by the universal property `PiTensorProduct.lift` (`PiTensorProduct/Basic.lean:160–215`) to a $\mathbb C$-linear map $\Lambda_x : \bigotimes_{a \in \alpha} X_a \to_{\mathbb C} \mathbb C$. Post-composing $\Lambda_x$ with complex conjugation (`starLinearEquiv ℂ`) produces a conjugate-linear functional
$$
F(x) := \overline{\Lambda_x(\,\cdot\,)} \in \Bigl(\bigotimes_{a \in \alpha} X_a \longrightarrow_{\overline{\mathbb C}} \mathbb C\Bigr)
$$
(`:80–82`). Evaluating $F(x)$ on any pure tensor $\bigotimes_{a \in \alpha} y_a$ and applying Hermitian conjugate symmetry `hs` factor by factor gives the key rewrite (`hF`, `:83–85`):
$$
F(x)\Bigl(\bigotimes_{a \in \alpha} y_a\Bigr) = \overline{\prod_{a \in \alpha} B_a(y_a, x_a)} = \prod_{a \in \alpha} \overline{B_a(y_a, x_a)} = \prod_{a \in \alpha} B_a(x_a, y_a).
$$
We claim that $x \mapsto F(x)$ is $\mathbb C$-multilinear from $\prod_{a \in \alpha} X_a$ into the $\mathbb C$-vector space $(\bigotimes_a X_a) \to_{\overline{\mathbb C}} \mathbb C$. Indeed, for any coordinate $i \in \alpha$, $u, v \in X_i$, and $c \in \mathbb C$, two conjugate-linear functionals into $\mathbb C$ agree on all of $\bigotimes_{a \in \alpha} X_a$ as soon as they agree on the spanning set of pure tensors (`LinearMap.ext_on_range PiTensorProduct.span_tprod_eq_top`, `:87, 89`). On any pure tensor $\bigotimes_a y_a$, the formula $F(x)(\bigotimes_a y_a) = \prod_{a \in \alpha} B_a(x_a, y_a)$ is $\mathbb C$-linear in $x_i$ because $B_i(\,\cdot\,, y_i)$ is $\mathbb C$-linear (`MultilinearMap.map_update_add` and `map_update_smul`, `:88, 90`), so $F(x[i \mapsto u + v]) = F(x[i \mapsto u]) + F(x[i \mapsto v])$ and $F(x[i \mapsto c u]) = c\, F(x[i \mapsto u])$ hold on all of $\bigotimes_a X_a$. Applying `PiTensorProduct.lift` a second time lifts $F$ to a $\mathbb C$-linear map $C : \bigl(\bigotimes_{a \in \alpha} X_a\bigr) \to_{\mathbb C} \bigl(\bigotimes_{a \in \alpha} X_a \to_{\overline{\mathbb C}} \mathbb C\bigr)$ satisfying $C(\bigotimes_a x_a, \bigotimes_a y_a) = F(x)(\bigotimes_a y_a) = \prod_{a \in \alpha} B_a(x_a, y_a)$ (`:91–92`). Uniqueness follows from `span_tprod_eq_top` in both arguments, and Hermitian symmetry $C(z', z) = \overline{C(z, z')}$ holds on pure tensors by `hs` and extends to all $z, z'$ by `PiTensorProduct.induction_on` (`ind`, `:99–117`). $\square$

---

**Lemma 7.3aj (Finite-support orthonormalization in arbitrary-dimensional pre-Hilbert spaces).** Let $V$ be any $\mathbb C$-vector space (finite- or infinite-dimensional, with no completeness assumption) equipped with a sesquilinear form $B : V \to_{\mathbb C} (V \to_{\overline{\mathbb C}} \mathbb C)$ satisfying `hs` and `hp`, and let $S \subseteq V$ be a finite subset. Then $U := \operatorname{span}_{\mathbb C}(S) \subseteq V$ has finite dimension $d = \dim_{\mathbb C} U \in \mathbb N$, and there exist $b_1, \dots, b_d \in U \subseteq V$ such that $B(b_i, b_j) = \delta_{ij}$ for all $1 \le i, j \le d$ and every $u \in U$ (in particular, every $v \in S$) expands uniquely as
$$
u = \sum_{i=1}^d B(u, b_i)\, b_i, \qquad B(u, u') = \sum_{i=1}^d B(u, b_i)\,\overline{B(u', b_i)} \qquad \text{for all } u, u' \in U
$$
(`UnitInd.exists_orthonormal`, `IsLocallyConstantModulus.lean:62–74`; `stdOrthonormalBasis`, `Mathlib/Analysis/InnerProductSpace/PiL2.lean:1034–1080` and `Projection/FiniteDimensional.lean:347–418`). [Lean, read]

*Proof.* Since $S$ is finite, $U = \operatorname{span}_{\mathbb C}(S)$ is finitely generated over the field $\mathbb C$, hence finite-dimensional of some dimension $d = \dim_{\mathbb C} U \in \mathbb N$ (`FiniteDimensional.span_of_finite`, `:69`). Restricting $B$ to $U \times U$ preserves `hs` and `hp` because $U \subseteq V$ is a subspace. We construct an orthonormal basis $b_1, \dots, b_d$ of $U$ by induction on $d \ge 0$. For $d = 0$, $U = \{0\}$ has the empty basis ($0 = \sum_{\emptyset}$). Suppose $d \ge 1$ and the claim holds in dimension $d - 1$. Pick any nonzero $v_0 \in U$. By `hs` and `hp`, $\beta_0 := B(v_0, v_0)$ is a strictly positive real number, so $b_1 := \beta_0^{-1/2} v_0 \in U$ satisfies $B(b_1, b_1) = (\beta_0^{-1/2})^2 B(v_0, v_0) = 1$. Consider the $\mathbb C$-linear functional $\lambda : U \to_{\mathbb C} \mathbb C$, $\lambda(u) := B(u, b_1)$, and set $U' := \ker \lambda = \{u \in U : B(u, b_1) = 0\}$. Because $\lambda(b_1) = 1 \ne 0$, $\lambda$ is surjective onto $\mathbb C$, so rank–nullity gives $\dim_{\mathbb C} U' = d - 1$; moreover, every $u \in U$ decomposes as $u = B(u, b_1) b_1 + \bigl(u - B(u, b_1) b_1\bigr) \in \mathbb C b_1 \oplus U'$. By the induction hypothesis applied to $(U', B|_{U' \times U'})$, $U'$ admits an orthonormal basis $b_2, \dots, b_d \in U'$. Since $b_j \in U'$ ($j \ge 2$) satisfies $B(b_j, b_1) = 0$ and hence $B(b_1, b_j) = \overline{B(b_j, b_1)} = 0$ by `hs`, the tuple $(b_1, b_2, \dots, b_d)$ spans $U$, has cardinality $d = \dim_{\mathbb C} U$, and satisfies $B(b_i, b_j) = \delta_{ij}$. Pairing $u = \sum_{j=1}^d c_j b_j$ against $b_i$ in the second slot gives $B(u, b_i) = \sum_{j=1}^d c_j \delta_{ji} = c_i$, and sesquilinearity gives $B(u, u') = \sum_{i,j=1}^d B(u, b_i)\overline{B(u', b_j)}\delta_{ij} = \sum_{i=1}^d B(u, b_i)\overline{B(u', b_i)}$. (In Lean, `exists_orthonormal` invokes `stdOrthonormalBasis ℂ (Submodule.span ℂ S)` under `UnitInd.core B hs hp`, where `PiL2.lean:759` uses `FiniteDimensional.complete` on the finite-dimensional subspace `span ℂ S`—never on the ambient space $V$—to upgrade `(span v)ᗮ = ⊥` into `span v = ⊤`, while `Projection/FiniteDimensional.lean:380–418` and `GramSchmidtOrtho.lean:64–205` give the inductive splitting and constructive Gram–Schmidt routes.) $\square$

---

**Theorem 7.3ak (Strict positive definiteness, group invariance, and multi-factor compatibility of algebraic tensor forms).**

1. *(Binary exterior-tensor unitarisability, `UnitInd.isUnitarisable_extTensor`, `IsLocallyConstantModulus.lean:38–61`; `TensorProduct.lean:77–130`.)* For any groups $G, H$, arbitrary $\mathbb C$-vector spaces $V, W$, and unitarisable representations $(\rho, V)$ of $G$ (with form $B_1$) and $(\sigma, W)$ of $H$ (with form $B_2$), the form $B_\otimes$ of Lemma 7.3ai(1) is Hermitian symmetric, strictly positive definite on all of $V \otimes_{\mathbb C} W$, and $(G \times H)$-invariant under $\rho \boxtimes \sigma$. In particular, $\operatorname{IsUnitarisable}(\rho \boxtimes \sigma)$ holds.
2. *(Finite-family exterior-tensor unitarisability, `UnitInd.isUnitarisable_piTensor`, `IsLocallyConstantModulus.lean:94–150`.)* For any finite index set $\alpha$, groups $(\Gamma_a)_{a \in \alpha}$, arbitrary $\mathbb C$-vector spaces $(X_a)_{a \in \alpha}$, and unitarisable representations $(\rho_a, X_a)$ of $\Gamma_a$ (with forms $B_a$), the form $C$ of Lemma 7.3ai(2) is Hermitian symmetric, strictly positive definite on all of $\bigotimes_{a \in \alpha} X_a$, and $\bigl(\prod_{a \in \alpha} \Gamma_a\bigr)$-invariant under $\bigotimes_{a \in \alpha} \rho_a$. In particular, $\operatorname{IsUnitarisable}\bigl(\bigotimes_{a \in \alpha} \rho_a\bigr)$ holds (including when $\alpha = \emptyset$, where $\bigotimes_{a \in \emptyset} X_a \cong \mathbb C$ carries $C(z, w) = z\overline{w}$).
3. *(Compatibility isometries between binary and finite-family tensor forms, `TensorProduct.lean:327–456`, `PiTensorProduct/Basic.lean:830–900`, `IsIrreducibleIffOfLinearEquiv.lean:326–355`.)*
   - *(Two-factor identification $\alpha = \mathrm{Bool}$.)* For $X_{\mathrm{false}} = V$ and $X_{\mathrm{true}} = W$, the canonical $(G \times H)$-equivariant $\mathbb C$-linear isomorphism $\Phi_2 : V \otimes_{\mathbb C} W \xrightarrow{\sim} \bigotimes_{b \in \mathrm{Bool}} X_b$, $\Phi_2(v \otimes w) = \operatorname{tprod}(b \mapsto \text{if } b \text{ then } w \text{ else } v)$, intertwines $B_\otimes$ and $C_{\mathrm{Bool}}$ identically: $C_{\mathrm{Bool}}(\Phi_2(z_1), \Phi_2(z_2)) = B_\otimes(z_1, z_2)$ for all $z_1, z_2 \in V \otimes_{\mathbb C} W$.
   - *(Associativity, symmetry, unit, and `Fin (n+1)` head–tail `tensorCons`.)* The canonical $\mathbb C$-linear equivalences $(E_1 \otimes_{\mathbb C} E_2) \otimes_{\mathbb C} E_3 \xrightarrow{\sim} E_1 \otimes_{\mathbb C} (E_2 \otimes_{\mathbb C} E_3)$ (`assocIsometry`), $E_1 \otimes_{\mathbb C} E_2 \xrightarrow{\sim} E_2 \otimes_{\mathbb C} E_1$ (`commIsometry`), $\mathbb C \otimes_{\mathbb C} E \xrightarrow{\sim} E$ (`lidIsometry`), and the head–tail splitting
     $$
     \operatorname{tensorCons} : X_0 \otimes_{\mathbb C} \Bigl(\bigotimes_{i \in \mathrm{Fin}\,n} X_{i+1}\Bigr) \xrightarrow{\;\sim\;} \bigotimes_{j \in \mathrm{Fin}(n+1)} X_j, \qquad x_0 \otimes \Bigl(\bigotimes_{i=0}^{n-1} x_{i+1}\Bigr) \longmapsto \bigotimes_{j=0}^n x_j,
     $$
     preserve the respective tensor Hermitian forms identically: $C_{n+1}(\operatorname{tensorCons}(z_1), \operatorname{tensorCons}(z_2)) = (B_0 \otimes C_{\mathrm{tail}})(z_1, z_2)$. [Lean, read]

*Proof.* We prove (2) first in full generality, then trace the parallel binary path (1) and the compatibility isometries (3).

*Proof of (2).* By Lemma 7.3ai(2), $C$ exists, satisfies $C(\bigotimes_a x_a, \bigotimes_a y_a) = \prod_{a \in \alpha} B_a(x_a, y_a)$, and is Hermitian conjugate-symmetric. For $\bigl(\prod_{a \in \alpha} \Gamma_a\bigr)$-invariance (`:144–149`), fix $g = (g_a)_{a \in \alpha} \in \prod_{a \in \alpha} \Gamma_a$. On any pair of pure tensors $\bigotimes_a x_a$ and $\bigotimes_a y_a$,
$$
C\Bigl(\bigl(\bigotimes_a \rho_a\bigr)(g)\Bigl(\bigotimes_a x_a\Bigr),\ \bigl(\bigotimes_a \rho_a\bigr)(g)\Bigl(\bigotimes_a y_a\Bigr)\Bigr) = C\Bigl(\bigotimes_a \rho_a(g_a)x_a,\ \bigotimes_a \rho_a(g_a)y_a\Bigr) = \prod_{a \in \alpha} B_a\bigl(\rho_a(g_a)x_a, \rho_a(g_a)y_a\bigr) = \prod_{a \in \alpha} B_a(x_a, y_a) = C\Bigl(\bigotimes_a x_a, \bigotimes_a y_a\Bigr),
$$
using factorwise invariance `hi` of each $B_a$. Since $\bigl(\bigotimes_a \rho_a\bigr)(g)$ is $\mathbb C$-linear and $C$ is sesquilinear, bi-induction on sums and scalar multiples of pure tensors (`ind`, `:99–110`) extends invariance to all $z, z' \in \bigotimes_{a \in \alpha} X_a$.

Now let $v \in \bigotimes_{a \in \alpha} X_a$ satisfy $v \ne 0$ (`:118–144`). Because pure tensors span $\bigotimes_{a \in \alpha} X_a$ (`PiTensorProduct.span_tprod_eq_top`), there exist $N \in \mathbb N$, scalars $r_1, \dots, r_N \in \mathbb C$, and tuples $y_1, \dots, y_N \in \prod_{a \in \alpha} X_a$ such that
$$
v = \sum_{k=1}^N r_k \bigotimes_{a \in \alpha} y_{k,a}
$$
(`:118–121`). For each coordinate $a \in \alpha$, the set $S_a := \{y_{1,a}, \dots, y_{N,a}\} \subseteq X_a$ is finite (`Set.finite_range`). Applying Lemma 7.3aj (`exists_orthonormal`, `:122–124`) to $(X_a, B_a, S_a)$ yields an integer $d_a \in \mathbb N$, vectors $b_{a,1}, \dots, b_{a,d_a} \in X_a$ satisfying $B_a(b_{a,p}, b_{a,q}) = \delta_{pq}$, and coefficients $c_{k,a,p} \in \mathbb C$ such that $y_{k,a} = \sum_{p=1}^{d_a} c_{k,a,p}\, b_{a,p}$ for every $1 \le k \le N$. For each multi-index $I = (I_a)_{a \in \alpha} \in \mathcal I := \prod_{a \in \alpha} \{1, \dots, d_a\}$ (a finite index set since $\alpha$ is finite; when $\alpha = \emptyset$, $\mathcal I$ is a singleton $\{!\}$ and $E_! = \operatorname{tprod}(\emptyset)$ spans $\mathbb C$), define the pure tensor
$$
E_I := \bigotimes_{a \in \alpha} b_{a, I_a} \in \bigotimes_{a \in \alpha} X_a
$$
(`:125`). Expanding each pure tensor $\bigotimes_{a \in \alpha} \bigl(\sum_{p=1}^{d_a} c_{k,a,p}\, b_{a,p}\bigr)$ by multilinearity across the finite set $\alpha$ (`MultilinearMap.map_sum` and `MultilinearMap.map_smul_univ`, `:126–133`) places $v$ inside $\operatorname{span}_{\mathbb C}\{E_I : I \in \mathcal I\}$:
$$
v = \sum_{I \in \mathcal I} t_I\, E_I, \qquad t_I := \sum_{k=1}^N r_k \prod_{a \in \alpha} c_{k,a,I_a} \in \mathbb C.
$$
For any two multi-indices $I, J \in \mathcal I$, Lemma 7.3ai(2) evaluates (`hE`, `:134–136`)
$$
C(E_I, E_J) = \prod_{a \in \alpha} B_a(b_{a, I_a}, b_{a, J_a}) = \prod_{a \in \alpha} \delta_{I_a, J_a} = \begin{cases} 1, & I = J, \\ 0, & I \ne J, \end{cases}
$$
because a finite product of $\{0, 1\}$-factors equals $1$ if and only if $I_a = J_a$ for every $a \in \alpha$ (`Finset.prod_ite_zero`, `funext_iff`). Sesquilinearity of $C$ therefore collapses the double sum for $C(v, v)$ to its diagonal (`h1`, `:137–139`):
$$
C(v, v) = \sum_{I, J \in \mathcal I} t_I \overline{t_J}\, C(E_I, E_J) = \sum_{I \in \mathcal I} \lvert t_I \rvert^2.
$$
Since $v \ne 0$, not all coefficients $t_I$ vanish—otherwise $v = \sum_{I \in \mathcal I} 0 \cdot E_I = 0$, a contradiction (`:140–142`). Choosing $I_0 \in \mathcal I$ with $t_{I_0} \ne 0$ gives $\lvert t_{I_0} \rvert^2 \gt 0$ while every summand $\lvert t_I \rvert^2 \ge 0$, whence $\operatorname{Re} C(v, v) = \sum_{I \in \mathcal I} \lvert t_I \rvert^2 \ge \lvert t_{I_0} \rvert^2 \gt 0$ (`Finset.sum_pos'`, `:143`).

*Proof of (1).* In `isUnitarisable_extTensor` (`IsLocallyConstantModulus.lean:38–61`), `UnitInd.core` equips $V$ and $W$ with Mathlib `InnerProductSpace ℂ` structures, and Mathlib's `TensorProduct.lean` (`:77–130`) proves positivity by the exact binary counterpart of the finite-support argument above: for a single $z \in V \otimes_{\mathbb C} W$, `exists_finite_submodule_of_setFinite {z}` (`LinearAlgebra/TensorProduct/Finiteness.lean:106–127`) writes $z$ as a finite sum $\sum_{k=1}^N v_k \otimes w_k$, sets $E' = \operatorname{span}_{\mathbb C}\{v_1, \dots, v_N\} \subseteq V$ and $F' = \operatorname{span}_{\mathbb C}\{w_1, \dots, w_N\} \subseteq W$ (both finite-dimensional), and lifts $z = \iota_{E', F'}(z_0)$ for $z_0 \in E' \otimes_{\mathbb C} F'$, where $\iota_{E', F'} = \operatorname{mapIncl}(E', F') : E' \otimes_{\mathbb C} F' \to V \otimes_{\mathbb C} W$. Over the field $\mathbb C$, every subspace admits a $\mathbb C$-linear retraction ($p_E \circ \iota_{E'} = \mathrm{id}_{E'}$, $p_F \circ \iota_{F'} = \mathrm{id}_{F'}$), so $(p_E \otimes p_F) \circ \iota_{E', F'} = \mathrm{id}_{E' \otimes F'}$ and $\iota_{E', F'}$ is injective; thus $z \ne 0 \implies z_0 \ne 0$. Checking pure tensors shows $B_\otimes(\iota_{E', F'}(x), \iota_{E', F'}(y)) = B_{\otimes, E', F'}(x, y)$ (`inner_mapIncl_mapIncl`, `:77–79`). Choosing orthonormal bases $(e_i)$ of $E'$ and $(f_j)$ of $F'$ by Lemma 7.3aj forms the basis $(e_i \otimes f_j)$ of $E' \otimes_{\mathbb C} F'$ (`Basis.tensorProduct`), in which $z_0 = \sum_{i,j} c_{ij}\, e_i \otimes f_j$ has $B_\otimes(z, z) = \sum_{i,j} \lvert c_{ij} \rvert^2 \gt 0$ (`re_inner_self_nonneg` and `inner_definite`, `:98–130`). Double `TensorProduct.induction_on` on $v$ and $w$ (`:50–60`) proves $B_\otimes((\rho \boxtimes \sigma)(g, h)v, (\rho \boxtimes \sigma)(g, h)w) = B_\otimes(v, w)$.

*Proof of (3).* Each listed map is a $\mathbb C$-linear isomorphism built from universal properties (`PiTensorProduct.lift` / `tmulEquivDep` / `Fin.consEquiv` in `IsIrreducibleIffOfLinearEquiv.lean:326–355`, and `TensorProduct.assoc` / `comm` / `lid` in `TensorProduct.lean:327–456`). Because pure tensors span the domain and sesquilinearity extends identities from pure tensors to arbitrary finite sums, it suffices to verify equality on pure tensors. For $\Phi_2$, $\prod_{b \in \mathrm{Bool}} B_b(x_b, y_b) = B_{\mathrm{false}}(v_1, v_2) B_{\mathrm{true}}(w_1, w_2) = B_1(v_1, v_2) B_2(w_1, w_2)$ (`Fintype.prod_bool`). For `assocIsometry` and `commIsometry`, $(b_1 b_2) b_3 = b_1 (b_2 b_3)$ and $b_1 b_2 = b_2 b_1$ in $\mathbb C$ (in Mathlib, verified on norms via `norm_tmul` and upgraded to inner products by polarization `isometry_of_inner`, `Defs.lean:505`). For `tensorCons`, on $z_1 = x_0 \otimes \bigotimes_{i=0}^{n-1} x_{i+1}$ and $z_2 = y_0 \otimes \bigotimes_{i=0}^{n-1} y_{i+1}$,
$$
C_{n+1}\bigl(\operatorname{tensorCons}(z_1), \operatorname{tensorCons}(z_2)\bigr) = \prod_{j=0}^n B_j(x_j, y_j) = B_0(x_0, y_0) \prod_{i=0}^{n-1} B_{i+1}(x_{i+1}, y_{i+1}) = (B_0 \otimes C_{\mathrm{tail}})(z_1, z_2)
$$
by `Fin.prod_univ_succ`. $\square$

---

**Corollary 7.3al (Unitarisability of two-block `prod₂`, finite-block `multiProd`, and equivariant transport).** Let $k$ be a nonarchimedean local field (`IsLocallyConstantModulus.lean:482–490`, `NormEqOneOfUnitarisable.lean:37–45`) [Lean, read]:

1. *(Two-block normalized induction `isUnitarisable_prod₂`, `:482–485`.)* For any $r, t \in \mathbb N$ and unitarisable representations $(\pi_1, V)$ of $\mathrm{GL}_r(k)$ and $(\pi_2, W)$ of $\mathrm{GL}_t(k)$, the normalized parabolic product $\operatorname{prod}_2(\pi_1, \pi_2)$ on $\mathrm{GL}_{r+t}(k)$ is smooth and unitarisable.
2. *(Finite-block normalized induction `isUnitarisable_multiProd`, `:487–490`.)* For any finite linearly ordered index set $\alpha$, finite decidable coordinate sets $(m_a)_{a \in \alpha}$, bijection $e : \bigl(\sum_{a \in \alpha} m_a\bigr) \xrightarrow{\sim} n$, and unitarisable representations $(\pi_a, X_a)$ of $\mathrm{GL}_{m_a}(k)$, the normalized parabolic product $\operatorname{multiProd}(e, \pi)$ on $\mathrm{GL}_n(k)$ is smooth and unitarisable.
3. *(Transport across equivariant isomorphisms `isUnitarisable_of_equiv`, `NormEqOneOfUnitarisable.lean:37–45`.)* If $\rho$ and $\sigma$ are $\mathbb C$-representations of a group $G$ connected by a $G$-equivariant $\mathbb C$-linear isomorphism $e : \rho \xrightarrow{\sim} \sigma$, then $\operatorname{IsUnitarisable}(\sigma) \implies \operatorname{IsUnitarisable}(\rho)$ via $B_\rho(v, w) := B_\sigma(ev, ew)$.

*Proof.* (1) Theorem 7.3ak(1) produces `IsUnitarisable (extTensor π₁ π₂)` on $V \otimes_{\mathbb C} W$ for $\mathrm{GL}_r(k) \times \mathrm{GL}_t(k)$. Pulling back along the group homomorphism $\operatorname{leviTwo}_{k,\mathrm{Fin}\,r,\mathrm{Fin}\,t}^{-1} : \operatorname{Levi}_k(\operatorname{Two}(\mathrm{Fin}\,r, \mathrm{Fin}\,t)) \to \mathrm{GL}_r(k) \times \mathrm{GL}_t(k)$ via `isUnitarisable_comp` (`:33–36`) yields an invariant positive-definite Hermitian form on the two-block Levi representation, and passing that form into the single-Levi compact-integral theorem `isUnitarisable_parInd` of §7.4.3.11 (`:428–480`) proves `IsUnitarisable (prod₂ π₁ π₂)`; smoothness is `isSmooth_prod₂` (`IsSubquotientDetRepParInd.lean:370–371`).

(2) Theorem 7.3ak(2) produces `IsUnitarisable (piTensor π)` directly on $\bigotimes_{a \in \alpha} X_a$ for $\operatorname{Levi}_k(m) = \prod_{a \in \alpha} \mathrm{GL}_{m_a}(k)$, and `isUnitarisable_parInd e` (§7.4.3.11) integrates that tensor form over $K = \mathrm{GL}_n(\mathcal O_k)$ to yield `IsUnitarisable (multiProd e π)`.

(3) Since $e : V_\rho \to W_\sigma$ is $\mathbb C$-linear and injective ($v \ne 0 \implies ev \ne 0$) and $e(\rho(g)v)=\sigma(g)(ev)$, pulling $B_\sigma$ back along $e$ in both slots preserves sesquilinearity, `hs`, `hp`, and `hi`. $\square$

---

**Remarks, failure boundaries, and formalization notes.**

1. *Strict failure counterexamples when positivity or conjugation hypotheses are dropped* [Expository]. Every hypothesis in Lemma 7.3ai and Theorem 7.3ak is load-bearing:
   - *(Merely positive semidefinite factor $\implies$ nonzero radical tensor.)* On $V = W = \mathbb C^2$, replace $G_1$ in Worked Calculation 1 by the singular Hermitian positive-semidefinite matrix
     $$
     G_1^{\mathrm{psd}} = \begin{pmatrix} 1 & 1+i \\ 1-i & 2 \end{pmatrix}, \qquad B_1^{\mathrm{psd}}(x, x) = \bigl\lvert x_1 + (1-i)x_2 \bigr\rvert^2 \ge 0 \quad (\det G_1^{\mathrm{psd}} = 2 - 2 = 0),
     $$
     while keeping $(W, B_2)$ strictly positive definite ($B_2(w_1, w_1) = 4 \gt 0$). For $v_{\mathrm{rad}} = (-1+i, 1)^\top \ne 0$ in $V$, the pure tensor $z_{\mathrm{rad}} = v_{\mathrm{rad}} \otimes w_1$ is **nonzero** in $V \otimes_{\mathbb C} W$ (over the field $\mathbb C$, $v \otimes w = 0 \iff v = 0 \text{ or } w = 0$), yet
     $$
     B_\otimes^{\mathrm{psd}}(z_{\mathrm{rad}}, z_{\mathrm{rad}}) = B_1^{\mathrm{psd}}(v_{\mathrm{rad}}, v_{\mathrm{rad}})\, B_2(w_1, w_1) = \lvert (-1+i) + (1-i) \rvert^2 \cdot 4 = 0 \cdot 4 = 0,
     $$
     so $B_\otimes^{\mathrm{psd}}$ fails strict positive definiteness. (Compare Bernstein 1984, §7.1 Remark, p. 81, separating *semiunitarizable* from *unitarizable* modules.)
   - *(Dropping Hermitian conjugate symmetry `hs` $\implies$ both `exists_piForm` and real diagonals fail.)* On $X_0 = X_1 = \mathbb C^2$, keep $H_1(w, w') = w_1\overline{w'_1} + w_2\overline{w'_2}$ Hermitian on $X_1$, but equip $X_0$ with the sesquilinear form $H_0(x, y) = x^\top \begin{pmatrix} 1 & 2 \\ 0 & 1 \end{pmatrix} \overline{y} = x_1\overline{y_1} + 2 x_1\overline{y_2} + x_2\overline{y_2}$, which satisfies $H_0(u, u) = \lvert u_1 \rvert^2 + \lvert u_2 \rvert^2 \gt 0$ on standard basis vectors $u_1, u_2$ yet violates `hs` ($H_0(u_2, u_1) = 0 \ne 2 = \overline{H_0(u_1, u_2)}$). First, at $v = (1, i)^\top \otimes (1, 0)^\top \ne 0$, the diagonal value is non-real: $(H_0 \otimes H_1)(v, v) = (1 + 2(-i) + 1)\cdot 1 = 2 - 2i \notin \mathbb R$. Second, tracing the double-lift formula $F(x)(\bigotimes_a y_a) = \overline{\prod_a H_a(y_a, x_a)}$ inside `exists_piForm` (`:80–86`) at $x = (u_1, w_1)$ and $y = (u_2, w_1)$ produces
     $$
     C_{\mathrm{lift}}(u_1 \otimes w_1, u_2 \otimes w_1) = \overline{H_0(u_2, u_1) H_1(w_1, w_1)} = \overline{0 \cdot 1} = 0 \;\ne\; 2 = H_0(u_1, u_2) H_1(w_1, w_1),
     $$
     because without `hs` the step $\overline{H_0(y_0, x_0)} = H_0(x_0, y_0)$ (`:85`) fails and `exists_piForm` constructs the conjugated transpose $\prod_a \overline{H_a(y_a, x_a)}$ rather than $\prod_a H_a(x_a, y_a)$.
   - *(Dropping conjugate-linearity on one or both factors $\implies$ non-descent or nonzero isotropic tensors.)* If $B_1(z, z') = z\overline{z'}$ is conjugate-linear in slot $2$ on $\mathbb C$ while $B_2(w, w') = w w'$ is $\mathbb C$-bilinear on $\mathbb C$, then the two equal elements $(i \cdot 1) \otimes 1 = 1 \otimes (i \cdot 1)$ of $\mathbb C \otimes_{\mathbb C} \mathbb C$ would pair in the second slot against $1 \otimes 1$ to $B_1(1, i) B_2(1, 1) = -i$ versus $B_1(1, 1) B_2(1, i) = +i \ne -i$; thus $B_1 \cdot B_2$ does not even descend to $\mathbb C \otimes_{\mathbb C} \mathbb C$ (reflecting why `TensorProduct.map` requires the *same* ring endomorphism $\sigma$ on both factors). Even if *both* factors are $\mathbb C$-bilinear symmetric ($\sigma = \mathrm{id}_{\mathbb C}$, e.g. $Q_a(x, y) = x_1 y_1 + x_2 y_2$ on $\mathbb C^2$, which *does* descend to $V \otimes_{\mathbb C} W$), the nonzero isotropic vector $v_{\mathrm{iso}} = (1, i)^\top \in \mathbb C^2$ satisfies $Q_1(v_{\mathrm{iso}}, v_{\mathrm{iso}}) = 1^2 + i^2 = 0$, giving $(Q_1 \otimes Q_2)(v_{\mathrm{iso}} \otimes w_1, v_{\mathrm{iso}} \otimes w_1) = 0$ on $v_{\mathrm{iso}} \otimes w_1 \ne 0$.

2. *Algebraic tensor product $V \otimes_{\mathbb C} W$ versus Hilbert completed tensor product $V \widehat{\otimes}_2 W$* [Expository]. What is the exact metric boundary of Theorem 7.3ak when $\dim_{\mathbb C} V = \dim_{\mathbb C} W = \infty$?
   - **Proposition 7.3am (Completeness dichotomy for algebraic tensor inner-product spaces).** *Let $(V, B_1)$ and $(W, B_2)$ be nonzero complex pre-Hilbert spaces equipped with the induced norm $\lVert z \rVert_\otimes = \sqrt{B_\otimes(z, z)}$ on the algebraic tensor product $V \otimes_{\mathbb C} W$.*
     1. *If $\dim_{\mathbb C} V = d \lt \infty$ and $(W, B_2)$ is complete (a Hilbert space), then $(V \otimes_{\mathbb C} W, B_\otimes)$ is already complete, so $V \otimes_{\mathbb C} W = V \widehat{\otimes}_2 W$.*
     2. *If $\dim_{\mathbb C} V = \infty$ and $\dim_{\mathbb C} W = \infty$—**even when both $(V, B_1)$ and $(W, B_2)$ are complete Hilbert spaces**—the algebraic tensor product $(V \otimes_{\mathbb C} W, B_\otimes)$ is **incomplete**, and is a proper dense subspace of its metric completion $V \widehat{\otimes}_2 W$.*
   - *Proof.* (1) Choose an orthonormal basis $e_1, \dots, e_d$ of $V$ by Lemma 7.3aj. Every $z \in V \otimes_{\mathbb C} W$ writes uniquely as $z = \sum_{i=1}^d e_i \otimes w_i$ ($w_i \in W$) with $\lVert z \rVert_\otimes^2 = \sum_{i=1}^d B_2(w_i, w_i) = \sum_{i=1}^d \lVert w_i \rVert_W^2$, giving an isometric isomorphism $V \otimes_{\mathbb C} W \cong W^{\oplus d}$, which is complete because $W$ is complete.
     (2) Assume $\dim_{\mathbb C} V = \dim_{\mathbb C} W = \infty$. Choosing linearly independent sequences in $V$ and $W$ and orthonormalizing finite prefixes by Lemma 7.3aj produces countable orthonormal sequences $(e_n)_{n \ge 1}$ in $V$ and $(f_n)_{n \ge 1}$ in $W$. Define the sequence of algebraic tensors
     $$
     z_N := \sum_{n=1}^N \frac{1}{n}\, e_n \otimes f_n \in V \otimes_{\mathbb C} W \qquad (N \ge 1).
     $$
     For $M \gt N$, orthonormality of $\{e_n \otimes f_m\}$ gives $\lVert z_M - z_N \rVert_\otimes^2 = \sum_{n=N+1}^M \frac{1}{n^2} \le \sum_{n=N+1}^\infty \frac{1}{n(n-1)} = \frac{1}{N} \to 0$ as $N \to \infty$, so $(z_N)_{N \ge 1}$ is Cauchy in $(V \otimes_{\mathbb C} W, \lVert \cdot \rVert_\otimes)$. Suppose for contradiction that $\lVert z_N - z \rVert_\otimes \to 0$ for some $z \in V \otimes_{\mathbb C} W$. By definition of the algebraic tensor product, $z = \sum_{k=1}^r u_k \otimes w_k$ for some finite integer $r \ge 0$ and vectors $u_k \in V$, $w_k \in W$. By Cauchy–Schwarz (`Core.norm_inner_le_norm`, `Defs.lean:254`), for every $n, m \ge 1$, $\lvert B_\otimes(z - z_N, e_n \otimes f_m) \rvert \le \lVert z - z_N \rVert_\otimes \cdot 1 \to 0$, so
     $$
     B_\otimes(z, e_n \otimes f_m) = \lim_{N \to \infty} B_\otimes(z_N, e_n \otimes f_m) = \frac{1}{n}\,\delta_{nm} \qquad \text{for all } n, m \ge 1.
     $$
     Consider the $(r+1) \times (r+1)$ matrix $A = (A_{n,m})_{1 \le n, m \le r+1}$ with entries $A_{n,m} := B_\otimes(z, e_n \otimes f_m)$. Substituting $z = \sum_{k=1}^r u_k \otimes w_k$ factors $A = P Q$, where $P \in \mathbb C^{(r+1) \times r}$ has entries $P_{n,k} = B_1(u_k, e_n)$ and $Q \in \mathbb C^{r \times (r+1)}$ has entries $Q_{k,m} = B_2(w_k, f_m)$. Hence $\operatorname{rank}(A) \le r \lt r + 1$, forcing $\det(A) = 0$. Yet $A = \operatorname{diag}\bigl(1, \tfrac{1}{2}, \dots, \tfrac{1}{r+1}\bigr)$ has $\det(A) = \frac{1}{(r+1)!} \ne 0$ (for example $\frac{1}{24} \ne 0$ when $r = 3$), a contradiction! $\square$
   - *Compact restriction in `isUnitarisable_parInd`.* In Corollary 7.3al, each smooth section restricts to a locally constant function on $K=\mathrm{GL}_n(\mathcal O_k)$ (`isLocallyConstant_indSp`, `IsLocallyConstantModulus.lean:424–426`). Compactness gives finitely many values in the algebraic coefficient tensor, so the inner product is a finite step-function integral. The [completion theorem below](#smooth-vectors-in-the-hilbert-completion) determines when the induced module recovers all smooth vectors of its completion.

3. *Downstream consumer contract and attribution.* Together with §7.4.3.11, the declarations of `IsLocallyConstantModulus.lean:16–150, 482–490` discharge four families of consumers across the archive (tabulated with exact line ranges and file hashes in the [source ledger](../sources/SOURCES.md#chapter-7-74312--positive-forms-on-algebraic-exterior-tensors)) [Lean, read]:
   - `UnitInd.core` is called directly by `norm_trace_le_dim` (`NormLeCard.lean:18–32`) and `bounded_of_unitarisable` (`ExistsSatakeParametersBoundedEigenfunction.lean:54–58`) to apply Cauchy–Schwarz (`norm_inner_le_norm`) on arbitrary unitarisable representations;
   - `isUnitarisable_multiProd` feeds the inductive step of `MultiIrr.isIrreducible_multiProd` (`IsIrreducibleIffOfLinearEquiv.lean:484–518`, splitting off one head block via `tensorCons` and passing tail unitarisability into the explicit binary hypothesis `BernsteinUnitaryProductIrreducible`), `Multi.multiProd_at` (`MultiAt.lean:52–64`), admissible complementation and semisimple embeddings in `ExistsComplOfAdmissible.lean:185–203`, `FSsEmb.lean:120–143`, and `TCosocleUnit.lean:141–151`, with the complement and cosocle arguments explained in [§7.4.3.13](#74313-invariant-complements-of-admissible-smooth-representations);
   - `isUnitarisable_prod₂` and `isUnitarisable_extTensor`, combined with `isUnitarisable_of_equiv` (`NormEqOneOfUnitarisable.lean:37–45`, `IsUnitaryCharInv.lean:15–21`), supply the two-block degenerate series (`IsUnitarisableDegenerateSeries.lean:13–25`, via `isUnitarisable_prod₂` at line 19), the binary Satake lift step (`IsUnitaryCharInv.lean:46–56`) and the parameter-zero base point of the complementary-series families (`SomeRed.lean:75–91, 125–141` and `ArchimedeanJacquetSegments/SomeRed.lean:127–142`).
   In every one of these callers, Bernstein–Zelevinsky finiteness, Bernstein's irreducibility of unitary parabolic products, the hypotheses of the admissible complement theorem, smooth-dual bijectivity, and complementary-series continuation remain separate hypotheses at their existing grades (`[Lean]`). Classically, smooth pre-unitarizability on algebraic $G$-modules and Levi parabolic products on $\mathrm{GL}_n(F)$ are formulated in Bernstein (1984, §0.2 Corollary p. 51, §§5.2–5.4 pp. 74–75, §§7.1–7.4 pp. 81–83, §8.2 p. 88; [author PDF](https://www.math.tau.ac.il/~bernstei/Publication_list/publication_texts/Bernstein-P-invar-SLN.pdf)) and Casselman (1995 draft, §3.1, Propositions 3.1.1–3.1.4, pp. 32–33; [UBC PDF](https://personal.math.ubc.ca/~cass/research/pdf/p-adic-book.pdf)). In pinned Mathlib (`0df444a3`), `Analysis/InnerProductSpace/TensorProduct.lean` is due to Monica Omar (2025), `Defs.lean`/`Basic.lean`/`Orthonormal.lean` to Zhouhang Zhou, Sébastien Gouëzel, and Frédéric Dupuis, `PiL2.lean` and `Projection/FiniteDimensional.lean` to Joseph Myers, Sébastien Gouëzel, Frédéric Dupuis, and Heather Macbeth, `LinearAlgebra/TensorProduct/Finiteness.lean` to Jz Pan, `TensorProduct/Basic.lean` and `Map.lean` to Kenny Lau and Mario Carneiro, and `PiTensorProduct/Basic.lean` to Frédéric Dupuis and Eric Wieser; `IsLocallyConstantModulus.lean` in archive A2 is due to Levent Alpöge with Claude; and Worked Calculations 1–2, the dropped-hypothesis counterexamples, and Proposition 7.3am are this book's exposition.

Author-level local R3. [Source and declaration ledger](../sources/SOURCES.md#chapter-7-74312--positive-forms-on-algebraic-exterior-tensors).

##### Smooth vectors in the Hilbert completion

**Motivation.** A positive invariant form on a normalized smooth induction gives a Hilbert space by completion. The original smooth induction is dense by construction. To identify all smooth vectors in that Hilbert space, first fix a compact open subgroup and ask which limits remain fixed by it.

**Example 1 (the paired sign action).** Let $G=\prod_{j\ge1}\{1,-1\}$ with the product topology and $J_m=\{g:g_1=\cdots=g_m=1\}$, with $J_0=G$. Use the paired model of §7.4.3.13, with the norm squared of a vector equal to the sum of the squared moduli of its coefficients. The algebraic space $V=\bigoplus_{j\ge1}(\mathbb C e_j\oplus\mathbb C f_j)$ is orthonormal in these coordinates, and $g$ acts on pair $j$ by $g_j$. Its completion $H$ consists of square-summable pairs. Coordinate truncations show that $V$ is dense. Every open subgroup contains some $J_m$, and each flip at $j>m$ forces the two coordinates at $j$ of a $J_m$-fixed vector to vanish. Thus $H^{J_m}=V^{J_m}=\bigoplus_{j=1}^m(\mathbb C e_j\oplus\mathbb C f_j)$ has dimension $2m$. For an arbitrary compact open $J$, choose $J_m\subset J$. Then $H^J\subset H^{J_m}\subset V$, giving $H^J=V^J$ and finite dimension. The smooth vectors of $H$ are exactly the finite-support pairs. In particular $V$ is infinite-dimensional and admissible.

For $u=\sum_{j\ge1}2^{-j}(e_j+f_j)$ the $J_m$-average keeps the first $m$ pairs, since each later sign has mean zero. The squared norm of $u$ is $2/3$ and the squared error after averaging is $(2/3)4^{-m}$. At $m=2$ the average is $(e_1+f_1)/2+(e_2+f_2)/4$, of squared norm $5/8$, with squared error $1/24$. Every $J_m$ moves $u$ by a flip at $m+1$, so $u$ is outside the smooth vectors even though it is a norm limit of smooth vectors.

**Definitions.** Let $G$ be a Hausdorff topological group with a basis of compact open subgroups at the identity. For a representation on $X$, write $X^J$ for the vectors fixed by every element of $J$ and $X^{\mathrm{sm}}$ for the vectors with open stabilizer in $G$. The basis assumption gives $X^{\mathrm{sm}}=\bigcup_J X^J$, with $J$ running over compact open subgroups. A smooth complex representation $V$ is admissible if every such $V^J$ is finite-dimensional. Fix a positive-definite $G$-invariant Hermitian inner product $B$ on $V$ and identify $V$ with its isometric image in the Hilbert completion $H$ for the norm $\sqrt{B(v,v)}$.

**Lemma (compact averaging in the completion) [Expository].** For every smooth $V$ with this inner product, its action extends uniquely to a strongly continuous unitary action on $H$. For every compact open $J$ the probability Haar average extends to a contraction $A_J$ on $H$ and
$A_J(V)=V^J,\quad A_J(H)=H^J=\overline{V^J}^{\,H}$.

**Proof.** Each action operator on $V$ preserves the norm, so it extends uniquely to an isometry on $H$. Its inverse and the representation law follow by equality on the dense subspace. For $x\in H$ and $v\in V$, on the open stabilizer of $v$ the displacement satisfies $\|\rho(g)x-x\|\le 2\|x-v\|$. Approximating $x$ arbitrarily closely gives continuity at the identity, and the isometries transport this to every $g$.

On $V$, integrate $\rho(j)v$ against Haar measure of total mass one on $J$. The subgroup $J\cap\operatorname{Stab}_G(v)$ is open in $J$. Its cosets cover the compact group, so there are finitely many of them and each has the same mass. Thus the integral is the finite mean of the orbit vectors, belongs to $V$, and is linear by integration of finite step functions. Left translation permutes the cosets, so the result is $J$-fixed. For a $J$-fixed vector the mean is the vector itself. The triangle inequality and the isometric action give $\|A_Jv\|\le\|v\|$.

The contraction extends uniquely by density, and it agrees with the Haar integral of the continuous orbit map on $H$. Indeed, for $v_n\to x$, the maps $j\mapsto\rho(j)v_n$ converge uniformly to $j\mapsto\rho(j)x$, with norm error $\|v_n-x\|$. Since $H^J$ is the intersection of the closed kernels of $\rho(j)-1$, every limit of averaged vectors is fixed. For $x\in H^J$ the orbit map is constant, so $A_Jx=x$. In particular for any sequence $v_n\in V$ converging to such an $x$,
$\|A_Jv_n-x\|\le\|v_n-x\|$.
This gives approximation by vectors of $V^J$ and proves the closure formula.

**Proposition (recovery of the smooth representation) [Expository].** For every smooth admissible complex representation $V$ with the fixed positive invariant form above, $H^J=V^J$ inside $H$ for every compact open $J$, and $H^{\mathrm{sm}}=V$ as $G$-representations.

**Proof.** Admissibility makes $V^J$ finite-dimensional. Its inherited inner product makes it complete, by taking coordinates in a finite orthonormal basis, so it is closed in $H$. The lemma gives $H^J=V^J$. Taking the union over compact open $J$ gives the smooth-vector equality because $V$ is smooth. For a single $J$ the proof uses only closedness of that fixed space. Admissibility supplies closedness at every $J$.

**Example 2 (delete admissibility).** Take $G=\mathrm{GL}_2(\mathbb Q_3)$, $P$ its upper triangular parabolic with diagonal Levi $M$, and $K=\mathrm{GL}_2(\mathbb Z_3)$. Give $U=\mathbb C^{(\mathbb N)}$ the trivial Levi action and its usual inner product. Its fixed space under every compact open of $M$ is $U$, of infinite dimension. Let $V=I_P^G(U)$ be normalized smooth induction, equipped with the positive form from the compact model, with Haar mass one on $K$. Write $H$ for this norm completion. For $a\in U$ define $f_a(pk)=\delta_P(p)^{1/2}a$. The Iwasawa decomposition $G=PK$ and triviality of $\delta_P$ on $P\cap K$ make this well-defined. It has the required covariance and is right $K$-fixed. Conversely any $K$-fixed section has one value on $K$ and is determined by it, so $V^K$ is precisely the set of $f_a$. The compact norm is given by $\|f\|^2=\int_K \|f(k)\|^2\,dk$, so $\|f_a\|=\|a\|_{\ell^2}$.

Put $w=(2^{-j})_{j\ge1}$ and let $w^{(m)}$ be its first $m$ coordinates with zero tail. The Cauchy sequence $f_{w^{(m)}}$ converges to a vector $h$ in $H$, with squared norm $1/3$ and squared error $4^{-m}/3$. At $m=2$ the squared norm of the approximant is $5/16$ and the squared error is $1/48$. The lemma identifies $H^K$ with the closure of these constant-on-$K$ sections for all $a\in U$, isometric to $\ell^2$. Under this identification $h$ corresponds to $w$, which has infinite support. Thus $h\in H^K$ and $h\notin V^K$. If $h$ belonged to $V$, equivariance and injectivity of $V\hookrightarrow H$ would force it to belong to $V^K$. Equivalently, in the compact $L^2(K,\ell^2)$ model the constant representative with value $w$ cannot agree almost everywhere with a $K$-fixed section valued in $U$. The original space $V$ is dense, yet $V\subsetneq H^{\mathrm{sm}}$, since $K$ is open. Here averaging fixes the approximants and their limit, and finite-dimensional closedness is the step that fails.

**Normalized induction and its consumers.** Write $P=MN$ for a block parabolic of a nonarchimedean general linear group. For $V=I_P^G(\bigotimes_a\pi_a)$, Corollary 7.3al supplies the invariant positive form from the given forms on the factors. Applying the proposition requires admissibility of $V$. Admissible factors give an admissible algebraic exterior tensor on $M$ by `ContraProd.isAdmissible_piTensor`. Then `Props1.isAdmissible_parInd_of` gives admissibility of $V$. Its finite fixed-space bound evaluates a section at finitely many double-coset representatives and takes values in finite-dimensional fixed spaces of the inducing module. These are the admissibility inputs for the completion statement. In `prod_irreducible` the factors are smooth and irreducible. The call uses `irrSmoothAdmissible_holds` for each factor, `admissibleProd_holds` for their product, and pulls both admissibility and the positive form back along the equivalence from the derivative product model to the two-block model. The admissibility and unitarisability witnesses then enter the algebraic complement call. The finite-block consumers `Mix.ss`, `Full.ssEmb` and `Cas.cosocleUnit` also have smooth irreducible factors and the irreducible-admissible input from the BZ bundle. For the source induction carrying their positive form, this gives the same admissibility chain. Their splitting arguments use an admissible irreducible submodule and the indicated finite-length input. The embedding target of `Full.ssEmb` plays a separate role in the multiplicity bound. [Archive declaration map](https://li-hongmin.github.io/amazing-riemann-hypothesis/sources/SOURCES.html#chapter-7-smooth-vectors-in-the-hilbert-completion)

**Source and scope.** Casselman's §2.1 gives finite compact-open orbits and the algebraic Haar projector [Paper]. His Theorem 2.4.1(d) and §3.1 use compactness of the parabolic quotient and admissibility of the inducing representation to obtain admissibility, and Propositions 3.1.3–3.1.4 supply the compact pairing and invariant positive form. The Hilbert closure step above is the book's classical argument [Expository]. [Casselman, pp. 19–20, 26–27 and 32–33](https://personal.math.ubc.ca/~cass/research/pdf/p-adic-book.pdf)

In A2, `DualAverage.exists_invariant_form` averages a scalar linear functional and preserves its restriction to compact fixed vectors. `IwahoriOnto.exists_fixed_map_eq` averages a finite orbit to preserve a prescribed linear image, and `iwahoriProj_surjective` applies the algebraic lifting through the Jacquet quotient. `unitaryAdmissibleComplement_at` produces an algebraic invariant complement, which `prod_irreducible` consumes. These local bodies and calls are [Lean, read]. Their conclusions concern the original smooth representations. The fixed-space equality in a Hilbert completion is the [Expository] proposition above. [Pinned ranges and reading scope](https://li-hongmin.github.io/amazing-riemann-hypothesis/sources/SOURCES.html#chapter-7-smooth-vectors-in-the-hilbert-completion)

#### 7.4.3.13 Invariant complements of admissible smooth representations

A nonzero submodule of an induced representation can contribute an irreducible constituent to a Jacquet module. To turn a multiplicity-one bound into irreducibility, one needs a second contribution whenever the original submodule is proper. An invariant complement provides that second submodule. The positive form supplied by normalized induction in §§7.4.3.11–12 gives orthogonality. Finite-dimensional fixed spaces ensure that the orthogonal projection lands in the original smooth module.

**Example 1. A compact open subgroup that moves vectors of the submodule.** Give $G=S_3$ the discrete topology. It acts on $V=\mathbb C^3$ by permuting coordinates and preserves the standard Hermitian form. Take $K=\langle(12)\rangle$ and $W=\{(x,y,z):x+y+z=0\}$. Then $V^K=\{(a,a,b):a,b\in\mathbb C\}$ and $W^K=\mathbb C(1,1,-2)$. For $v=(2,2,-1)$ and $b=(1,1,-2)$, the projection coefficient is $B(v,b)/B(b,b)=6/6=1$. Hence $v=b+(1,1,1)$. The vector $y=(1,0,-1)$ is in $W$ and is moved by $K$. Its orbit sum is $y+(12)y=(1,1,-2)$. The residual pairs equally with both orbit vectors, so the zero pairing with their sum gives the zero pairing with $y$. For any $v=(x_1,x_2,x_3)$, the complementary component is $((x_1+x_2+x_3)/3)(1,1,1)$. This formula is equivariant even under $(23)$, which does not normalize $K$.

**Example 2. An infinite-dimensional smooth model.** Let $G=\prod_{j\ge1}\{1,-1\}$ with the product topology and $K_m=\{g:g_1=\cdots=g_m=1\}$, where $K_0=G$. Take the algebraic direct sum of two-dimensional spaces with orthonormal vectors $e_j,f_j$, and let $g$ act on both vectors of the $j$th pair by $g_j$. Every vector has finite support and is fixed by some $K_m$. Every open subgroup contains a $K_m$, and $V^{K_m}$ consists of the first $m$ pairs. Indeed flipping coordinate $j>m$ forces both coefficients at $j$ to vanish. Thus $V$ is admissible. Set $W=\bigoplus_{j\ge1}\mathbb C(e_j+f_j)$. At level $K_m$ the projection of $v=\sum_{j\le m}(a_je_j+b_jf_j)$ is $\sum_{j\le m}(a_j+b_j)(e_j+f_j)/2$. Its residual is $\sum_{j\le m}(a_j-b_j)(e_j-f_j)/2$. At level $K_3$, for $v=2e_1+f_1+e_3-3f_3$, these are $\tfrac32(e_1+f_1)-(e_3+f_3)$ and $\tfrac12(e_1-f_1)+2(e_3-f_3)$. The squared norms are $13/2$ and $17/2$, which add to $15=B(v,v)$. An orbit of $e_4+f_4$ at this level is the pair of its two signs, with sum zero. In the Hilbert completion, $\sum_{j\ge1}2^{-j}(e_j+f_j)$ lies in the closure of $W$. It has squared norm $2/3$ by the geometric series and is moved by a sign flip in every $K_m$. In this model the smooth vectors in the completion are precisely the finite-support vectors. To see that admissibility of the submodule is a weaker hypothesis, enlarge the ambient module by an infinite-dimensional trivial summand with the orthogonal sum form. Every compact-open fixed space of the enlarged module contains that summand, while the same $W$ remains admissible. Its projection formula is unchanged on the paired coordinates and kills the trivial summand.

**Definitions.** Let $G$ be a topological group with a basis of compact open subgroups at the identity. A complex representation is smooth if every vector has open stabilizer. Write $V^K=\{v:\rho(k)v=v\text{ for every }k\in K\}$. A smooth representation is admissible if $\dim_{\mathbb C}V^K<\infty$ for every compact open $K$. It is unitarisable if it carries an invariant positive-definite Hermitian form $B$, taken linear in the first variable. Fix such a form and write $W^{\perp_B}=\{u\in V:B(u,y)=0\text{ for every }y\in W\}$.

**Lemma (projection on a fixed layer).** For any finite-dimensional subspace $M$ of a complex space with such a positive form, every $v$ has a unique $w\in M$ with $B(v-w,M)=0$. For a basis $b_1,\ldots,b_d$ of $M$, the linear map $M\to\mathbb C^d$ given by $w\mapsto (B(w,b_i))_i$ is injective. If the coordinate pairings vanish then $B(w,w)=0$ by conjugate linearity, so $w=0$. Equal dimensions give surjectivity, and the coordinates $(B(v,b_i))_i$ give the required projection. For $d=0$, $w=0$. Equivalently, one can adjoin generators one at a time. For a previous projection $p$ and a new generator $a$, set $x=a-p(a)$ and $u=v-p(v)$. If $x=0$, the span is unchanged. Otherwise the correction is $B(u,x)x/B(x,x)$. Both $x$ and $u$ are orthogonal to the previous span, and the correction makes the new residual orthogonal to $x$.

**Theorem (smooth orthogonal splitting).** For every $G$ as above, every smooth unitarisable complex representation $V$, every choice of invariant positive-definite $B$, and every admissible $G$-stable subspace $W\subseteq V$, there is an algebraic decomposition $V=W\oplus W^{\perp_B}$ by $G$-subrepresentations. For every compact open $K$ and every $v\in V^K$, the $W$-component is the projection onto $W^K=W\cap V^K$. The projection to $W$ is an equivariant linear idempotent, and $V/W\simeq W^{\perp_B}$ equivariantly. If $V$ itself is admissible, the conclusion holds for every $G$-stable subspace $W$.

**Proof.** The inclusion of $W$ identifies its fixed vectors with $W\cap V^K$ because the restricted action is the ambient action on the same vectors. Linearity makes $W^{\perp_B}$ a subspace. For $g\in G$, $u\in W^{\perp_B}$ and $y\in W$, invariance gives $B(\rho(g)u,y)=B(u,\rho(g^{-1})y)=0$, since $W$ is stable. Positivity gives $W\cap W^{\perp_B}=0$.

Fix $v\in V$. Its open stabilizer contains a compact open $K$. Project $v$ onto the finite-dimensional $W^K$ by the lemma, obtaining $w\in W^K$. The residual $u=v-w$ is $K$-fixed. For any $y\in W$, the left translates in $K$ of $K\cap\operatorname{Stab}_G(y)$ form an open cover of $K$. Compactness gives finitely many cosets, so the orbit $O=Ky$ is finite. It is nonempty since it contains $y$. The orbit sum $s=\sum_{z\in O}z$ belongs to $W^K$: its summands are in $W$ and $K$ permutes them. Invariance and the fixedness of $u$ give $B(u,\rho(k)y)=B(u,y)$ for all $k\in K$. Consequently $0=B(u,s)=|O|B(u,y)$, and the nonzero integer $|O|$ is invertible in $\mathbb C$. Thus $u\in W^{\perp_B}$, proving existence for every $v$.

The trivial intersection proves uniqueness, so projections computed at different fixing subgroups agree. Taking sums and scalar multiples of the two components gives linearity, and applying $\rho(g)$ to both components gives equivariance by uniqueness. The projection is the identity on $W$, hence idempotent. The quotient map restricts to a bijective intertwiner on $W^{\perp_B}$. Finally, if $V$ is admissible, every stable subspace is smooth and its fixed spaces are subspaces of the finite-dimensional $V^K$. This proves the ambient version.

**Distinct roles of the assumptions.** Smoothness supplies an open stabilizer for the vector being decomposed and for the test vectors in $W$. Compactness turns the test-vector orbits into finite sums. Admissibility is used to project onto $W^K$ and the dimension of $V^K$ can be infinite in the submodule version. Invariance transports pairings around orbits and gives $G$-stability of the complement. Positivity is used in the finite-dimensional projection and the zero intersection. These arguments also show that the restriction of the splitting to any fixed layer is a direct sum of the two fixed spaces.

**Completion.** Embed $V$ in its Hilbert completion $H$ and let $\overline W$ be the norm closure of $W$ there. The isometries extend to $H$. They act continuously on orbit maps because each vector of $H$ can be approximated by a vector of $V$ with open stabilizer, and near the identity the displacement of the approximated vector is bounded by twice the norm error. By continuity of the pairing, $V\cap(\overline W)^\perp=W^{\perp_B}$. The theorem further implies $V\cap\overline W=W$: if $v=w+u$ lies in the closure, then $u$ lies in the closure and is orthogonal to it, hence vanishes. The Hilbert projection onto $\overline W$ therefore agrees on $V$ with the algebraic projection. The algebraic proof supplies the needed preservation of $V$.

**Failure boundaries.**

- *Delete admissibility.* Let the discrete group $\mathbb Z$ act by bilateral shift on $V=\mathbb C^{(\mathbb Z)}$ with its standard positive form. This action is smooth and $\{0\}$ is compact open. The augmentation $v\mapsto\sum_n v_n$ is equivariant to the trivial representation and surjective, with kernel $W$. A complement would give a fixed lift of $1$. A shift-fixed sequence of finite support is zero, so there is no invariant complement. In fact $e_i-e_j\in W$ forces a vector in $W^{\perp_B}$ to have constant coordinates, hence $W^{\perp_B}=0$. The partial averages $N^{-1}\sum_{j=1}^Ne_j$ have augmentation one and squared norm $1/N$, so $W$ is dense in the Hilbert completion. To see density at every $v$, subtract its augmentation times this average and let $N\to\infty$.
- *Delete invariance of the form, or weaken positivity to semidefiniteness.* Let the generator of discrete $\mathbb Z$ act on $\mathbb C^2$ by $(x,y)\mapsto(x+y,y)$ and take $W=\mathbb C(1,0)$. All fixed layers are finite-dimensional. The standard positive form is available but fails invariance. The form $B((x,y),(x',y'))=y\overline{y'}$ is invariant and positive semidefinite. Any invariant complement would map bijectively onto the trivial quotient, so its generator with second coordinate one would have to be fixed. All fixed vectors lie in $W$, a contradiction.
- *Delete the compact-open basis.* Let $G=\mathbb R\times\mathbb Z$ and let it act through the discrete shift factor of the augmentation example. The action is smooth because the kernel contains the open factor $\mathbb R\times\{0\}$. There are no compact open subgroups: their projections to $\mathbb R$ would be compact open subgroups, whereas every open subgroup of $\mathbb R$ is all of $\mathbb R$. The fixed-space finiteness condition is vacuous, and the same fixed-lift obstruction rules out a complement.
- *Drop smoothness of the ambient space while retaining an admissible smooth subspace.* Use the Hilbert space of Example 2 as an algebraic representation with the same action and take the same finite-support $W$. Its fixed layers are still finite-dimensional, but the infinite series displayed above belongs to the closure and lies outside $W$. It cannot be expressed as $w+u$ with $w\in W$ and $u\perp_B W$, since then $u$ would lie in both the closure and its orthogonal complement. In fact there is no equivariant retraction onto $W$. If $P$ were one and $s_j$ flipped only coordinate $j$, then $(1-\rho(s_j))P(v)=P((1-\rho(s_j))v)$ for the displayed infinite series $v$. The vector $(1-\rho(s_j))v=2^{1-j}(e_j+f_j)$ already lies in $W$, so every paired coordinate of $P(v)$ must equal that of $v$. This contradicts the finite support of $P(v)$.

**Classical comparison and source.** Casselman states the ambient-admissible splitting for a $p$-adic reductive group in Proposition 2.1.5, p. 20 of his 1 May 1995 draft. His smoothness and compact-open hypotheses on pp. 18–20 give the finite orbit of Proposition 2.1.2. His unitary Hermitian form supplies the invariant positive form, and his ambient admissibility supplies finiteness for every fixed layer of a stable subspace. The algebraic direct sum here specializes to his conclusion. The finite-span projection and finite orbit lifting above explain the pinned proofs by Alpöge with Claude. The examples and the weaker submodule-admissible formulation's explanation are this book's. [Casselman's draft](https://personal.math.ubc.ca/~cass/research/pdf/p-adic-book.pdf)

**From splitting to irreducibility.** Suppose $V\ne0$ is a smooth finite-length unitarisable representation of $\mathrm{GL}_N(F)$ over a nonarchimedean local field $F$, and its irreducible submodules are admissible. Fix a standard parabolic with Levi $M$, write $r$ for its normalized Jacquet functor, and fix an irreducible $M$-module $\tau$. Suppose every nonzero subrepresentation $S$ of $V$ satisfies $m(\tau,rS)\ge1$, and $m(\tau,rV)\le1$, where $m$ is the extended Jordan–Hölder multiplicity of §7.4.3.6. Then $V$ is irreducible. Indeed finite length and nonzero $V$ give a minimal nonzero submodule $A$. If $A$ were proper, its admissibility would give a nonzero complement $T$. The inclusion of $A$ and projection onto $T$ give a short exact sequence. Jacquet exactness and multiplicity additivity give $m(\tau,rV)=m(\tau,rA)+m(\tau,rT)\ge2$, a contradiction. The bound is meaningful even if extended multiplicities elsewhere are infinite.

In `Mix.ss`, the chosen $V$ is the normalized induction of the exterior tensor of the two factors. The already established Levi irreducibility interface supplies irreducibility of that tensor. The Bernstein–Zelevinsky finiteness bundle supplies finite length and admissibility of the irreducible submodule. For each nonzero submodule, evaluation at the identity after a suitable right translate gives a nonzero map from its Jacquet module onto the inducing irreducible. In `Full.ssEmb`, an injection into another normalized induction gives the lower bound using its inducing irreducible instead. There the complement injects into the quotient by $A$, so the quotient contributes at least one by Jacquet injectivity and multiplicity monotonicity. Additivity for the quotient sequence gives the same contradiction. Both wrappers take their upper multiplicity bound as input.

**From splitting to a cosocle isomorphism.** In the archive, `IsCosocle` specifies an irreducible target $Q$, a surjection $f:V\twoheadrightarrow Q$, and the condition that every maximal proper submodule of $V$ equals $\ker f$. For a smooth finite-length unitarisable $V$ with admissible irreducible submodules, this implies $f$ is an isomorphism. If its kernel were nonzero, finite length would give an irreducible $A\subseteq\ker f$. Split off $A$ with complement $T$. Since $V/T\simeq A$ is irreducible, $T$ is maximal proper. The kernel condition then gives $T=\ker f$, contradicting $0\ne A\subseteq T$ and $A\cap T=0$. The theorem `Cas.cosocleUnit` invokes this argument for the finite-block induced module. This is a maximal-submodule argument about a quotient of a representation.

**The highest-derivative call.** At `NormEqOneOfUnitarisable.lean:281–282`, the equivalence transports the invariant form from the normalized two-block product. The separately supplied admissibility at lines 277–280 and this unitarisability enter `PositivityTheory.PfBern.Props2.unitaryAdmissibleComplement_at` at line 283. Its output gives a stable complement for every submodule of the two-block product. In `exists_irreducible_le`, take a nonzero vector in a given nonzero submodule and choose a compact open $K$ fixing it. Among submodules with nonzero $K$-invariants, minimize their positive fixed-space dimension. Generate a submodule $A$ by the minimizing fixed space. It has that same fixed space because it lies inside the minimizing submodule and contains its fixed space. If $A=S\oplus T$ with both summands nonzero, at least one summand has nonzero $K$-invariants. By minimality that summand has all of $A^K$, so it contains the generators of $A$, a contradiction. This proves that $A$ is irreducible, and the requisite splitting of a submodule inside $A$ follows by intersecting an ambient complement with $A$.

The same complement hypothesis makes the highest-derivative inclusions split. At the chosen degree, the argument needs a nonzero derivative for every nonzero submodule. If the full derivative is irreducible and a proper nonzero submodule had a complement, both summands would have nonzero derivative there. The induced projection onto the derivative of the complement kills the first summand and is the identity on the second. This gives a nonzero proper invariant subspace of the full derivative, a contradiction. The rank argument uses `DerivTop`, `PosProdD`, `TopProdD`, the continuous nontrivial additive character and the rank-zero product case. The reading of [§§7.4.3.17–20](#74317-separating-mirabolic-vectors-by-small-box-averages) records related local supplies and their scope. In particular the general binary parabolic-product irreducibility statement `BernsteinUnitaryProductIrreducible` remains a named input when used in the finite-block induction of §7.4.3.12.

Bernstein's 1984 paper gives the binary result for irreducible unitarisable smooth factors under normalized parabolic multiplication in §8.2, Corollary (a), p. 89. The introduction, p. 51, credits Jacquet with a proof through restriction and Mackey theory and points to §8.2 for Bernstein's derivative proof. The binary result requires more than the splitting proved here. [Bernstein's paper](https://www.math.tau.ac.il/~bernstei/Publication_list/publication_texts/Bernstein-P-invar-SLN.pdf)

In the tempered-product application, `Cas.temperedProduct` supplies `Cas.cosocleUnit` with square-integrable factors whose unitarisability is obtained from square-integrable coefficients. The quotient has the archive's unique maximal-kernel property from the Langlands-order input. The resulting equivalence identifies that tempered representation with the whole induced product. See `GlnTemp.lean:22–38`.

**Lean correspondence.** The submodule theorem is `exists_compl_of_admissible` in `ExistsComplOfAdmissible.lean:13–62`, with private copies in `FSsEmb.lean:13–47` and `TCosocleUnit.lean:13–51`. The helper `AdmissibleUnitarySemisimple.lean:12–123` builds projections by adjoining generators and lifts orthogonality by an orbit sum. Its ambient version is `:125–155`. The derivative call uses `UnitaryAdmissibleComplementHolds.lean:42–72`, with the basis-pairing system of `ExistsOrthogonalProjectionFinite.lean:7–44` and the finite-orbit argument of `ExistsIrreducibleSubrepFixedOfUnitary.lean:34–95`. This path flips the slots to match the supplier's convention. The producer bodies and these local supplies are [Lean, read]. The larger derivative argument retains the named inputs described above. The archive's final packaging is `BernAll.lean:23–27`, which calls the full derivative and positivity supply.

Local R3, with same-source preliminary review of the selected splitting and consumer claims. [Source and declaration ledger](../sources/SOURCES.md#chapter-7-74313--invariant-complements-of-admissible-submodules).

#### 7.4.3.14 Central eigenvalues of the highest derivative

The complement argument in [§7.4.3.13](#74313-invariant-complements-of-admissible-smooth-representations) needs every nonzero submodule of an induced product to have a nonzero derivative at **the same order**. A submodule can have a highest derivative of its own. To compare the two orders, evaluate the action of a scalar matrix at an element of absolute value less than one. The highest derivative of a unitarisable irreducible has a precise eigenvalue modulus after undoing its shift. The [strict lower-order estimate for the product](#74315-strict-spectral-bounds-below-the-highest-product-derivative) excludes that modulus. This section proves the equality and explains how it enters the comparison.

**A calculation on a surviving line.** Write $G_m=\mathrm{GL}_m(F)$ over a nonarchimedean local field $F$, with $G_0=\{1\}$. Use the absolute value normalized by the additive Haar scaling law $\mu(xA)=|x|_F\mu(A)$. Over $\mathbb Q_2$, the two cosets of $2\mathbb Z_2$ in $\mathbb Z_2$ give $|2|_F=1/2$. Let $\eta(x)=i^{\operatorname{ord}_2(x)}$ and take $\pi(g)=\eta(\det g)$ on $\mathbb C$ for $G_2$. It is a smooth irreducible unitary character. Its order-one derivative is the $G_1$ line with character $\eta$, since the last-column unipotent group acts trivially on the line and the embedding of $G_1$ is $a\mapsto\operatorname{diag}(a,1)$. Its order-two derivative is zero because the first twisted quotient imposes $w=\psi(u)w$ for all $u\in F$ and a nontrivial additive character $\psi:F\to S^1$. For example, the character given by the dyadic fractional part, followed by $y\mapsto e^{2\pi i y}$, takes $1/2$ to $-1$. Thus the highest order is $j=1$. The shift is $(1-j)/2=0$. At $x=2$ its determinant character is $(1/2)^0=1$ and the eigenvalue is $i$, of modulus $1$. On the derivative line choose $B(v,w)=v\overline w$. The vector $3+4i$ has squared norm $25$ and normalizes to $(3+4i)/5$. The action of $2$ sends this vector to $(-4+3i)/5$, again of squared norm $1$. The same character on the ambient $G_1$ also has a nonzero first derivative, now a line for $G_0$. The surviving $G_1$ in the $G_2$ example makes the scalar action visible.

**Conventions.** The mirabolic subgroup of $G_m$ has last row $(0,\ldots,0,1)$. Its last-column unipotent subgroup is a copy of $F^{m-1}$. For a subgroup $U$ acting on $V$ and a character $\theta$, the twisted coinvariant space is the quotient by the span of $\rho(u)v-\theta(u)v$. For order $j\ge1$ the archive's derivative $D_j(\pi)$ restricts to the mirabolic, takes $j-1$ successive last-column coinvariants with character $u\mapsto\psi(u_{m-1})$ at the current size $m$, and finally takes ordinary last-column coinvariants. The last coordinate character is fixed by the smaller mirabolic acting on the column. The final ordinary quotient carries the action of $G_{N-j}$ from its upper-left embedding. These actions use the embeddings on the quotients. Here $D_0(\pi)=\pi$ and $N$ is the original size. A **highest order** $j$ means $D_j(\pi)\ne0$ and $D_{j'}(\pi)=0$ for every $j'>j$ with $j'\le N$. In Lean this is `Prod.IsTopD`, which quantifies over every larger order with a remaining size and an equality of sizes.

For $g\in G_n$ and real $s$ put $d_s(g)=|\det g|_F^s$. The twist $A\otimes d_s$ acts on the underlying space of $A$ by $g\mapsto d_s(g)A(g)$. Write $z_n(x)=xI_n$ for $x\in F^\times$. This matrix is central, and the empty determinant at $n=0$ equals $1$. The form witnessing unitarisability is Hermitian, linear in its first slot, conjugate-linear in its second, positive definite and invariant under the group.

**Lemma 7.3an (An eigenvalue of an isometry and the determinant shift) [Lean, read].** Let $\rho$ be a complex representation of any group with a positive definite invariant Hermitian form. If $v\ne0$ and $\rho(g)v=cv$, then $|c|=1$. For every $n\ge0$, real $s$ and $x\in F^\times$ one has
$$
|d_s(z_n(x))|=(|x|_F^n)^s=|x|_F^{ns}.
$$

*Proof.* Invariance and sesquilinearity give
$$
 B(v,v)=B(\rho(g)v,\rho(g)v)=B(cv,cv)=c\overline c\,B(v,v).
$$
The real part of $B(v,v)$ is strictly positive, so one may cancel $B(v,v)$. Since $|c|^2=c\overline c$ and $|c|\ge0$, the result follows. For the second identity, $\det(xI_n)=x^n$ and $|\cdot|_F$ is multiplicative. The determinant power is positive real under the embedding into $\mathbb C$, so its complex modulus is its real value. For $a=|x|_F>0$, $(a^n)^s=\exp(sn\log a)$, which also covers $n=0$, negative $s$ and $a=1$. These are `norm_eq_one_of_unitarisable` and `norm_dpow_sc` in `NormEqOneOfUnitarisable.lean:47–67,141–148`. $\square$

**Lemma 7.3ao (Central scalars) [Lean, read].** In a nonzero smooth irreducible complex representation of a separable topological group, every central element acts by a scalar on the entire space.

*Proof.* Choose a nonzero $v_0$. Its orbit spans by irreducibility, and the left cosets of its open stabilizer meet a countable dense subset. Thus the orbit contains at most countably many distinct vectors and the space has at most countable dimension. An intertwiner $T$ that is nonzero has zero kernel and full image by irreducibility. In particular every nonscalar intertwiner would have $T-aI$ invertible for all $a\in\mathbb C$. Every nonzero polynomial $P(T)$ would be invertible as well, by factorization over $\mathbb C$. For each $a$ let $w_a=(T-aI)^{-1}v_0$. Given a relation $\sum_{a\in S}\lambda_a w_a=0$ with $S$ finite, apply $\prod_{b\in S}(T-bI)$ to it. This gives $P(T)v_0=0$, where
$$
P(X)=\sum_{a\in S}\lambda_a\prod_{b\in S\setminus\{a\}}(X-b).
$$
Invertibility of nonzero $P(T)$ forces $P=0$. Evaluation at each $a\in S$ gives $\lambda_a=0$. The $w_a$ would form an uncountable linearly independent family, a contradiction. Centrality makes the action of the given element an intertwiner. This is the countable-rank proof behind `SmoothRepSchur.lean:24–131,141–187`. The archive proves separately that an algebraic intertwiner is scalar by factoring its annihilating polynomial and cancelling injective nonscalar factors. The factorization argument above combines those two steps in the nonscalar case. For $G_n$ the separability comes from the second countability of a local field and the finite matrix description of $G_n$. $\square$

**Theorem 7.3ap (Modulus at highest order) [Lean, read].** Assume `DerivTop F` as defined below. Let $\psi:F\to S^1$ be continuous and nontrivial, let $n\ge0$, $j\ge1$, and let $\pi$ be smooth, irreducible and unitarisable on $G_{n+j}$. If $j$ is highest for $\pi$, then for every $x\in F^\times$ there are $v\in D_j(\pi)$ and $c\in\mathbb C$ with
$$
 v\ne0,\qquad D_j(\pi)(z_n(x))v=cv,\qquad
 |c|=|x|_F^{n(j-1)/2}.
$$

The interface `DerivTop F` takes all the stated hypotheses on $\psi,n,j,\pi$ and both clauses of highest order. Its output is irreducibility and unitarisability of $A=D_j(\pi)\otimes d_{(1-j)/2}$. Smoothness of $D_j(\pi)$ is supplied independently. Restriction to the mirabolic preserves smoothness by continuity of the inclusion. The two quotient functors preserve smoothness by the named smoothness results for the mirabolic coinvariants. Iterating the twisted functor and then applying the ordinary one gives the smoothness of $D_j(\pi)$ used in the proof. The determinant twist is smooth because the determinant is continuous and the power of the field absolute value is trivial on the open subgroup $\mathcal O_F^\times$. The intersection of a vector stabilizer with the character kernel fixes that vector in the twist.

*Proof.* Set $s=(1-j)/2$. Apply Lemma 7.3ao to the smooth irreducible $A$ and $z_n(x)$. It gives a scalar $c'$ acting on the whole space. The nonzero clause of highest order supplies a nonzero vector $v$ there because the twist uses the same vector space. Apply Lemma 7.3an using the positive invariant form of $A$ to obtain $|c'|=1$. The defining twist relation gives
$$
 c'v=A(z_n(x))v=d_s(z_n(x))D_j(\pi)(z_n(x))v.
$$
Put $d=d_s(z_n(x))\ne0$. Then $c=d^{-1}c'$ gives the required eigenvector equation, and
$$
 |c|=|d|^{-1}|c'|=|x|_F^{-ns}=|x|_F^{n(j-1)/2}.
$$
This is `exists_eig_top` in `NormEqOneOfUnitarisable.lean:150–177`. Here $v$ need only be nonzero. Choosing it to have unit $B$-norm is optional, and all form calculations use the form on $A$. $\square$

**Reading the exponent.** When $n>0$ and $0<|x|_F<1$, a nonzero scalar value $c$ determines a real exponent $E=\log|c|/\log|x|_F$. The equality gives $E=n(j-1)/2$, or $(j-1)/2$ when expressed per determinant rank. One can choose the same nonzero vector for every $x$ in the paper argument, since each scalar acts on the entire space. The stated Lean conclusion quantifies over $x$ before choosing $v,c$. At $|x|_F=1$ the modulus reads $1$ for every exponent, and at $n=0$ the scalar matrix is the identity. When $0<|x|_F<1$, strict decrease of $E\mapsto |x|_F^E$ turns a **smaller** modulus into a **larger** real exponent. Twisting by a real determinant power shifts that scalar exponent by $ns$.

**A two-block calculation with a nonzero shift.** Work again over $\mathbb Q_2$. For $a=i$ and $b=(3+4i)/5$, let $\eta_a(x)=a^{\operatorname{ord}_2(x)}$ and $\eta_b(x)=b^{\operatorname{ord}_2(x)}$. Take the normalized $(2,2)$ parabolic product $X=(\eta_a\circ\det)\times(\eta_b\circ\det)$ on $G_4$. Both factors are smooth irreducible unitary lines. Use the binary irreducibility result as a named input and the invariant pairing from [§7.4.3.11](#74311-the-compact-integral-and-unitarisability-of-normalized-induction) and [§7.4.3.12](#74312-tensor-positive-forms-on-algebraic-levi-coefficients) for unitarisability. Each factor has highest order one by the calculation above. The named ordered Leibniz filtration `LeibnizOrd` has possible terms indexed by orders $(i,\ell-i)$ at order $\ell$. For $\ell>2$, either an index lies outside its block size or at least one actual factor derivative vanishes. The finite filtration then gives $D_\ell(X)=0$. For $\ell=2$, the sole surviving term is $(1,1)$, with the two determinant powers $+1/2,+1/2$ from the filtration. Hence
$$
D_2(X)\simeq (\eta_a|\cdot|_F^{1/2})\times(\eta_b|\cdot|_F^{1/2})
$$
on $G_2$. This term is nonzero. In the normalized induction model for the upper triangular Borel $B_2$, take the function with $f(k)=1$ for $k\in K=\mathrm{GL}_2(\mathbb Z_2)$. Extend by $f(pk)=\delta_{B_2}(p)^{1/2}\eta_a(u)\eta_b(w)|uw|_F^{1/2}$ for $p\in B_2$ with diagonal $(u,w)$. The Iwasawa decomposition supplies every $pk$ and the multiplier is trivial on $B_2\cap K$, so the extension is well defined and right $K$-fixed. In particular $f(1)=1$. A fixed choice of the filtration isomorphism yields a nonzero vector in $D_2(X)$ above this section.

At $z_2(2)=\operatorname{diag}(2,2)$ the Borel modulus is $|2/2|_F=1$. Right translation moves this central matrix to the left of the argument, giving
$$
 c=ab\,|2\cdot2|_F^{1/2}=\frac{-4+3i}{10},\qquad
 |c|^2=\frac{16+9}{100}=\frac14.
$$
The archive shift is $s=-1/2$ at $j=2$. Its value at this scalar is $d=(1/4)^{-1/2}=2$, so $c'=dc=(-4+3i)/5$ and $|c'|^2=1$. For a vector norm calculation, use the shifted induction model with section $g\mapsto |\det g|_F^{-1/2}f(g)$. This multiplication converts the covariance to that of the unitary pair $\eta_a,\eta_b$ and intertwines the shifted right action. On $K$ the determinant power equals $1$. With Haar probability on $K$, the shifted section has norm squared $\int_K1\,dk=1$ in the inherited compact pairing. Taking the section scaled by $3+4i$ gives squared norm $25$ and division by $5$ makes it a unit vector. Its image under the shifted scalar still has squared norm $|c'|^2=1$. On the same carrier with this norm the unshifted scalar has squared norm ratio $|c|^2=1/4$. The observed exponent is $2(2-1)/2=1$. This example uses the cited binary irreducibility and Leibniz results for the ambient product and the identification of its derivative. The scalar and vector computations take place in the exhibited induced model.

**Why the diagonal of the form matters.** On $\mathbb C^2$ let $\mathbb Q_2^\times$ act by $\operatorname{diag}(|x|_F^{-1},|x|_F)$ and take the Hermitian form
$$
 B(v,w)=v_1\overline{w_2}+v_2\overline{w_1}.
$$
It is nondegenerate, and invariance follows because each cross term has the factor $|x|_F^{-1}|x|_F=1$. The form takes values $2$ and $-2$ on the diagonals of $(1,1)$ and $(1,-1)$ respectively. For $v=(1,0)$, $B(v,v)=0$ and $x=2$ acts on $v$ by $2$. Thus invariant nondegeneracy alone permits a non-unit modulus. The local cancellation only needs $B(v,v)\ne0$ on the chosen eigenline. If one allows $v=0$, even the trivial unitary line with its usual form satisfies $\rho(g)0=2\cdot0$ for every $g$. For the role of contraction, $x=1$ gives modulus $1$ for every real exponent. In all three cases the displayed equality identifies the precise step whose information is lost.

**Where the equality is used.** Let $X=\pi_1\times\pi_2$ on $G_N$, $N=r+t$, with smooth irreducible unitarisable factors. Assume $X$ is smooth and unitarisable and every submodule has a complement, as in the consumer `nd_of_irr`. Fix a highest order $h$ for $X$ and a nonzero irreducible submodule $S_0$. If $h=0$, $D_0(S_0)=S_0\ne0$. Suppose $h>0$. A nonzero smooth module of positive size has some positive order with nonzero derivative by the named mirabolic existence and comparison results. This applies to $S_0$. The admissible orders are bounded by $N$, so choose the largest $j$ for $S_0$. The restriction of the invariant form of $X$ to $S_0$ is positive and invariant. In every order the inclusion of $S_0$ induces an injection because its retraction also induces a map and their composite is the identity.

- If $j<h$, select $x$ with $0<|x|_F<1$. Apply the theorem to $S_0$ with remaining rank $n'=N-j$. The derivative injection carries its nonzero eigenvector to a nonzero eigenvector of $D_j(X)$ with the same $c$, by equivariance. The named `PosProdD` hypothesis says that **every** such pair at every lower order and every such $x$ satisfies $|c|<|x|_F^{n'(j-1)/2}$. The theorem gives equality with this same threshold, hence a contradiction.
- If $j=h$, the choice of $j$ gives $D_h(S_0)\ne0$.
- If $j>h$, the injection carries a nonzero space into $D_j(X)=0$, a contradiction.

These cases are exhaustive and pairwise disjoint. Here $j<h\le N$ ensures $n'>0$. The code compares equality and strict inequality directly, without logarithms. In particular it uses the order $j$ of $S_0$ in **both** exponents.

In `prod_irreducible`, the already established submodule extraction gives such an $S_0$ inside every nonzero submodule $S$. The split injection into $X$ factors through $D_h(S)$, so the latter cannot vanish. This supplies the common-order hypothesis of `irreducible_of_top`. Its other input is an equivalence of $D_h(X)$ with a character twist of an irreducible: `TopProdD` gives a twisted smaller product and induction on rank supplies the irreducibility of that smaller product. The shift may change scalar moduli, while twisting by an everywhere nonzero character preserves invariant subspaces. The split-inclusion and projection argument in §7.4.3.13 then gives irreducibility of $X$. The equality is used at `NormEqOneOfUnitarisable.lean:244–254`, its common-order output at `:285–289`, and the irreducibility criterion at `:183–217`. The deeper `DerivTop`, `DerivPos`, `PosProdD`, `TopProdD` and ordered Leibniz suppliers retain their named interfaces.

**Relation to the literature.** Bernstein defines depth, highest derivative and central exponent in §§7.2–7.3, pp. 81–82. The remark to §7.4, p. 83, attributes the highest-derivative result to Zelevinsky and states the irreducible unitarisable highest shifted derivative in Bernstein's convention. The criterion and binary corollary on pp. 88–89 use strict exponent comparisons and the highest shifted product. Bernstein's shift there is $|\det|_F^{1/2}$ applied to the derivatives defined with the Bernstein–Zelevinsky functors. To compare conventions at positive order, Bernstein–Zelevinsky §1.8(b), §3.2 and §3.5 insert the inverse square root of the conjugation modulus at each quotient step. The conjugation action of the upper-left matrix $g$ on the last column has modulus $|\det g|_F$. Restricted to the ultimate surviving $G_n$, each of the $j$ factors therefore contributes $|\det g|_F^{-1/2}$, since the intermediate embeddings append diagonal ones. The total factor $|\det g|_F^{-j/2}$ combines with Bernstein's $|\det g|_F^{1/2}$ to give the archive's $(1-j)/2$ shift. Zelevinsky's 1980 Theorem 8.1 proves irreducibility of the highest derivative of an irreducible. The positivity arguments of Bernstein and the named Lean interfaces require further input. Bernstein's introduction, p. 51, credits Jacquet with the restriction argument for irreducibility of unitary parabolic induction. These historical results are [Paper]. The local Lean production and its immediate proof correspondence are [Lean, read]. [Bernstein's author scan](https://www.math.tau.ac.il/~bernstei/Publication_list/publication_texts/Bernstein-P-invar-SLN.pdf) · [Bernstein–Zelevinsky I](https://www.numdam.org/item/10.24033/asens.1333/) · [Zelevinsky II](https://www.numdam.org/item/10.24033/asens.1379/) · [Archive provenance](../sources/SOURCES.md#1-the-lean-archive-primary-source)

#### 7.4.3.15 Strict spectral bounds below the highest product derivative

The highest-derivative comparison of [§7.4.3.14](#74314-central-eigenvalues-of-the-highest-derivative) uses a strict bound on the lower derivatives of a parabolic product. To prove that bound, fix a nonzero eigenvector in the product derivative. A filtration lets us follow its eigenvalue to a graded piece. The two factor eigenvalues can each attain their own bound, but if they do, neither factor can have a nonzero derivative at any higher order. This restriction on both orders is what makes the product bound strict.

For example, let the factors be unitary determinant characters in ranks two and three, and put $X=|x|_F$ with $0<X<1$. In the first derivative the two possible order pairs are $(0,1)$ and $(1,0)$. In the first pair, the rank-two factor stays at order zero and picks up the twist $|\det|_F^{1/2}$. Its scalar modulus changes from $1$ to $X$, while the second factor contributes modulus $1$. The other pair has modulus $X^{3/2}$. Both are strictly below the order-one threshold $1$. At order two there is a surviving pair $(1,1)$, with both factors at their own highest order. Its modulus attains the order-two threshold $X^{3/2}$. The computations below also treat an example where a **positive** factor order is below the highest one.

**Setup and named inputs.** Write $G_m=\mathrm{GL}_m(F)$ over a nonarchimedean local field $F$, with $G_0$ the trivial group. Fix a continuous nontrivial additive character $\psi:F\to S^1$. Use the archive's unnormalized $D_i$ from §7.4.3.14, so $D_0$ is the identity. For $i>0$, restrict to the mirabolic, take $i-1$ last-column coinvariants with the nontrivial character on the bottom coordinate of the column, and then take ordinary last-column coinvariants. We write $A(s)=A\otimes|\det|_F^s$, $z_m(x)=xI_m$ and $\pi_1\times\pi_2$ for normalized parabolic induction of the exterior tensor. A derivative has order $i$ on rank $r$ only for $0\le i\le r$. It is then a representation of $G_{r-i}$. An order $h$ is highest if $D_h$ is nonzero and every admissible order above $h$ has zero space.

The following statements are inputs throughout this section. They apply over the given field to their stated classes of representations.

- `DerivTop` says that for a smooth irreducible unitarisable $\pi$ and a positive highest order $i$, the shifted derivative $D_i(\pi)((1-i)/2)$ is irreducible and unitarisable. `DerivPos` takes such a $\pi$, a positive $i$ with some higher nonzero derivative, and a nonzero subquotient of $D_i(\pi)((1-i)/2)$ carrying a scalar central character $\omega:F^\times\to\mathbb C^\times$. It gives $|\omega(x)|<1$ at every $x$ with $|x|_F<1$.
- `LFDeriv` gives local finiteness for the scalar-matrix action on $D_i(\pi)$ when $\pi$ is smooth admissible. Here local finiteness means every vector belongs to a finite-dimensional subspace invariant under all $z_{r-i}(x)$. The input also applies at order zero. `CentralSub` takes a smooth module with this property and a nonzero eigenpair $(a,\lambda)$ for a fixed $z_m(x)$. It gives a nonzero subrepresentation carrying a scalar central character $\omega$ with $\omega(x)=\lambda$.
- `LeibnizOrd` takes two smooth factors of ranks $r,t$ and an order $\ell$ with $r+t=n+\ell$. It gives a descending filtration $Y=F_0\supseteq F_1\supseteq\cdots\supseteq F_{\ell+1}=0$ of $Y=D_\ell(\pi_1\times\pi_2)$. For $0\le i\le\ell$ write $k=\ell-i$. If $i\le r$ and $k\le t$, then $F_i/F_{i+1}$ is equivariantly isomorphic to
  $$
  D_i(\pi_1)(k/2)\times D_k(\pi_2)(i/2)
  $$
  on the identified rank $(r-i)+(t-k)=n$. Otherwise $F_i=F_{i+1}$.
- `EigFilt` takes any such finite descending invariant filtration of a complex $G_n$-module and a nonzero eigenvector for $z_n(x)$ in the module. It gives some $0\le i\le\ell$ and a nonzero eigenvector in $F_i/F_{i+1}$ for the same scalar. `EigProd` takes two smooth modules $A,B$ locally finite under scalar matrices and a nonzero eigenpair $(f,c)$ in their normalized parabolic product at $z_n(x)$. It gives nonzero factor eigenvectors at the corresponding scalar matrices and eigenvalues $c_A,c_B$ with $c=c_Ac_B$.

Smoothness passes to the [mirabolic derivatives](#74322-smooth-actions-on-twisted-jacquet-quotients) and to the real determinant twists. In the twist, the intersection of an open vector stabilizer with the open kernel of the determinant character fixes the vector. Local finiteness passes to the twist because scalar-matrix actions on any of the finite-dimensional invariant subspaces are multiplied by scalars. We also use admissibility of smooth irreducible $G_m$-representations as a named theorem.

**Lemma 7.3aq (A factor bound with its equality condition) [Lean, read].** Assume `DerivTop`, `DerivPos`, `CentralSub` and `LFDeriv`. Let $\pi$ be smooth, irreducible, unitarisable and admissible on $G_r$. Fix $0\le i\le r$, $s\in\mathbb R$ and $x\in F^\times$ with $X=|x|_F<1$. If a nonzero vector $a$ of $D_i(\pi)(s)$ has eigenvalue $c_A$ for $z_m(x)$, where $m=r-i$, then
$$
 |c_A|\le B_i(s),\qquad B_i(s)=X^{m(s+(i-1)/2)}.
$$
Equality implies $D_q(\pi)=0$ for every $q$ with $i<q\le r$.

*Proof.* The twist uses the same vector space and multiplies the action at $z_m(x)$ by $X^{ms}$, since $\det z_m(x)=x^m$. Thus $a$ in the unshifted derivative has eigenvalue $c_A X^{-ms}$. In the shifted derivative used by the positivity criteria it has eigenvalue
$$
 \lambda=X^{m(1-i)/2}c_A X^{-ms},\qquad
 |c_A|=|\lambda|B_i(s).
$$
These identities use $X>0$, so every real power is positive, also at rank zero.

1. If $i=0$, the unshifted representation is $\pi$. The unitary eigenvalue calculation of §7.4.3.14 gives $|c_A|=X^{rs}$. This is at most $X^{r(s-1/2)}$ because $X^u$ decreases strictly with $u$. If $r>0$, the two exponents differ by $r/2>0$, so the comparison is strict. Equality requires $r=0$, when there are no higher admissible orders.
2. Suppose $i>0$ and a higher derivative is nonzero. The shifted derivative is smooth and locally finite under scalar matrices by the preceding observations and `LFDeriv`. Apply `CentralSub` to the eigenpair $(a,\lambda)$. The resulting subrepresentation $W$ is nonzero because $W$ differs from the zero subspace. Its identity map exhibits $W$ as a quotient of the subrepresentation $W$ itself, so it qualifies as a nonzero subquotient in `DerivPos`. That theorem applied to its central character gives $|\lambda|<1$. Multiplication by $B_i(s)>0$ gives strictness.
3. Suppose $i>0$ and every higher derivative vanishes. Since $a\ne0$, the underlying derivative is nonzero and $i$ is highest. By `DerivTop` the shifted derivative is unitarisable. The same unitary eigenvalue calculation gives $|\lambda|=1$, hence equality. The higher-order vanishing here is the assumption of this case.

The cases exhaust the possibilities. The statement about all higher orders is unchanged by identifying equal ranks. In Lean, the nonexistence of a higher nontrivial carrier gives a subsingleton carrier for every admissible higher index, and two rank casts compose. $\square$

**Lemma 7.3ar (Factor eigenpairs from a product derivative) [Lean, read].** Assume `LeibnizOrd`, `LFDeriv`, `EigFilt` and `EigProd`. Let $\pi_1,\pi_2$ be smooth admissible on $G_r,G_t$. Fix $\ell,n\ge0$ with $r+t=n+\ell$. For any $x\in F^\times$ and any nonzero eigenpair $(v,c)$ of $z_n(x)$ in $D_\ell(\pi_1\times\pi_2)$, there is an $i$ with $i\le\ell$, $i\le r$ and $k=\ell-i\le t$. There are nonzero eigenvectors $a,b$ of the scalar matrices of ranks $r-i,t-k$ in $D_i(\pi_1)(k/2)$ and $D_k(\pi_2)(i/2)$ respectively, with eigenvalues $c_A,c_B$ satisfying $c=c_Ac_B$.

*Proof.* Apply `LeibnizOrd` and feed the given $(v,c)$ to `EigFilt`. The resulting nonzero class $w$ satisfies $z_n(x)w=cw$ in the selected quotient. Every class there is represented by some element of $F_i$. For an inadmissible pair of orders, $F_i=F_{i+1}$, so every representative lies in the space being divided out. All classes would then be zero, contradicting $w\ne0$. Thus the selected pair is admissible.

Let $E$ be the equivariant isomorphism from this quotient to the corresponding twisted product with rank identified as $n$. The vector $Ew$ is nonzero by injectivity and satisfies $z_n(x)Ew=E(z_n(x)w)=cEw$. Identifying the two equal ranks also identifies their scalar matrices and preserves this equation and nonvanishing. The two twisted factors are smooth and locally finite for the scalar matrices by the smoothness and local-finiteness inputs above. Apply `EigProd` to the transported $Ew$ with its original scalar $c$. This yields $a,b,c_A,c_B$ as asserted. The existence assertion uses a nonzero class and two nonzero factor vectors. It requires no splitting of the filtration or factorization of $v$ as a tensor. $\square$

**Theorem 7.3as (Strict lower-order bound for the product) [Lean, read].** Assume the seven named inputs above. For every continuous nontrivial $\psi$ as in the setup and every pair of smooth irreducible unitarisable factors $\pi_1,\pi_2$ on $G_r,G_t$, put $Y=\pi_1\times\pi_2$. Let $n,h\ge0$ satisfy $r+t=n+h$ and suppose $h$ is highest for $Y$. For every $j<h$, $n'\ge0$ with $r+t=n'+j$, $x\in F^\times$ with $X=|x|_F<1$, and $v\ne0,c\in\mathbb C$ with $D_j(Y)(z_{n'}(x))v=cv$, one has
$$
 |c|<X^{n'(j-1)/2}.
$$
Here $v$ belongs to the carrier of $D_j(Y)$ and $c$ is a complex scalar. This is the contract `PosProdD`.

*Proof.* The two factors are admissible by smooth irreducibility. Apply Lemma 7.3ar to the given pair in $D_j(Y)$. Write $k=j-i$, $m_1=r-i$ and $m_2=t-k$. Admissibility of the indices gives $i+k=j$ and $m_1+m_2=n'$. Apply Lemma 7.3aq to the two extracted pairs with twists $s_A=k/2$ and $s_B=i/2$. The exponent in their product bound is
$$
 \begin{aligned}
 m_1\big(k/2+(i-1)/2\big)+m_2\big(i/2+(k-1)/2\big)
 &=(m_1+m_2)(i+k-1)/2\\
 &=n'(j-1)/2.
 \end{aligned}
$$
In each summand the other factor's order in the twist completes the same expression $(j-1)/2$. This includes zero order, where the $(i-1)/2$ contribution may be negative. With $B_A,B_B$ the two positive thresholds, $|c|=|c_A||c_B|\le B_AB_B$. If $|c_A|<B_A$, then $|c|\le |c_A|B_B<B_AB_B$, and if $|c_B|<B_B$ use $|c|\le B_A|c_B|<B_AB_B$. Thus a failure of strictness forces equality in both factor bounds. Lemma 7.3aq then gives $D_q(\pi_1)=0$ at every admissible $q>i$ and $D_q(\pi_2)=0$ at every admissible $q>k$.

Choose a nonzero vector $v'$ in $D_h(Y)$. At $x=1$ the matrix $z_n(1)$ is the identity, so $(v',1)$ is a nonzero eigenpair, also when $n=0$. Lemma 7.3ar at order $h$ applies to this pair because it has no contraction hypothesis. It gives an admissible pair $(i',h-i')$ and nonzero vectors in the two corresponding factor derivatives, with twists leaving their carriers unchanged. If $i'>i$, the first vector contradicts the first vanishing conclusion. If $i'\le i$, then $h-i'\ge h-i>j-i=k$, so the second vector contradicts the second conclusion. Hence strictness holds.

The argument uses only $D_h(Y)\ne0$ from the highest-order premise. The Lean interface keeps both highest-order clauses and quantifies over the ranks and their identifying equalities. It requires smoothness, irreducibility and unitarisability of the factors. No irreducibility of $Y$ enters the proof. $\square$

**Working with the actual layers.** We now use $F=\mathbb Q_2$ and $x=4$, so $X=1/4$. Write $\nu(g)=|\det g|_F$, let $\eta_u(y)=u^{\operatorname{ord}_2(y)}$ for $|u|=1$, and let $L_m(u)=\eta_u\circ\det$ on $G_m$. At rank one write $\eta_u\nu^s$ for the line $y\mapsto\eta_u(y)|y|_F^s$. Choose the continuous additive character $\psi$ trivial on $\mathbb Z_2$ with $\psi(1/2)=-1$, for instance the exponential of $2\pi i$ times the finite negative-power part of a $2$-adic expansion. For $m=2,3$, the ordinary quotient in $D_1(L_m(u))$ is the whole line since last-column unipotents have determinant one. Its action on $G_{m-1}$ is $L_{m-1}(u)$. At order two or larger the first twisted quotient already kills the line. Its relation for a column with bottom coordinate $1/2$ is $v-\psi(1/2)v=2v$.

In each induction of unramified lines below, a nonzero section is obtained by taking value $1$ on the maximal compact $K_m=\mathrm{GL}_m(\mathbb Z_2)$. Extend it to $pk$ by multiplying by the normalized induction multiplier $\delta_P(p)^{1/2}$ and the two inducing characters on the diagonal blocks. The decomposition $G_m=PK_m$ from §7.4.3.10 supplies all arguments. The multiplier is trivial on $P\cap K_m$ because the diagonal blocks there have unit determinant, making the extension well defined and right $K_m$-fixed. The section takes value $1$ at the identity. At $z_m(x)$, right translation equals left translation by that matrix, whose parabolic modulus is $1$. The scalar action on the entire induced layer is therefore the product of the two block values. Induction with a rank-zero block identifies with the other representation.

For these examples we can also produce actual eigenvectors above the graded eigenvectors used below. If a central operator $T$ acts diagonally in each successive layer and the spectra of the nonzero layers are disjoint, a polynomial with simple roots obtained by taking all their eigenvalues kills the ambient carrier. Indeed, the annihilating polynomial of the first quotient maps the full space into the next subspace, and iteration ends at zero. For any nonzero graded eigenvector of eigenvalue $c$, lift it to the corresponding subspace and apply the polynomial $\prod_{d\ne c}(T-dI)/(c-d)$, where $d$ runs over the other roots. Its class remains the given eigenvector, and it is killed by $T-cI$. We use the same argument for a layer with two distinct rank-one constituent values at the chosen scalar.

**Example 1. Two determinant characters in ranks two and three.** Set $a=i$, $b=(3+4i)/5$, $A=a^2=-1$ and $B=b^2=(-7+24i)/25$. Take $Y=L_2(a)\times L_3(b)$ on $G_5$. Both factors are unitary lines. The following table lists every nonzero ordered layer and its scalar at $z_{5-\ell}(4)$.

| Order $\ell$ and pair $(i,k)$ | Layer | Scalar and modulus |
|---|---|---|
| $0:(0,0)$ | $L_2(a)\times L_3(b)$ | $A^2B^3$, modulus $1$ |
| $1:(0,1)$ | $L_2(a)(1/2)\times L_2(b)$ | $A^2B^2/4$, modulus $1/4$ |
| $1:(1,0)$ | $L_1(a)\times L_3(b)(1/2)$ | $AB^3/8$, modulus $1/8$ |
| $2:(1,1)$ | $L_1(a)(1/2)\times L_2(b)(1/2)$ | $AB^2/8$, modulus $1/8$ |

All omitted pairs fall outside the ranks or have an order at least two in one of the lines. Inducing with a zero carrier gives the zero representation, and a finite filtration with all zero quotients has zero ambient space. The sole nonzero order-two layer gives an isomorphism with $D_2(Y)$, so the section described above witnesses $h=2$. At order one, the surviving ranks in the first row of that order are $(2,2)$ and the cross twists are $(1/2,0)$. The factor moduli are $(1/4,1)$ against bounds $(1,1)$. In the second row the ranks are $(1,3)$ and the twists are $(0,1/2)$, giving $(1,1/8)$ against $(1,1)$. The first layer has strictness in its first block, the second in its second block. Both eigenvalues lift since their moduli are distinct. At order two the ranks are $(1,2)$, with twists $(1/2,1/2)$ and moduli $(1/2,1/4)$, equal to the two bounds. Their product is $1/8=X^{3/2}$. At order zero, $1<X^{-5/2}=32$.

**Example 2. A positive order that is below the highest factor order.** Take $\Pi=\eta_a\times\eta_b$ on $G_2$ with the same $a,b$, and $\tau=L_2(d)$ for $d=(5+12i)/13$. Put $C=d^2=(-119+120i)/169$. The two characters in $\Pi$ give unlinked singleton segments because $\eta_a/\eta_b$ is unitary and differs from both $|\cdot|_F$ and $|\cdot|_F^{-1}$. Zelevinsky's Theorem 4.2 gives irreducibility, and the normalized induction pairing of §§7.4.3.11–12 gives unitarisability. Apply the named ordered filtration first to $\Pi$. The only positive derivative of a rank-one character is its first, the line on $G_0$ obtained from the trivial last-column group. Hence $D_1(\Pi)$ has the two layers $\eta_a\nu^{1/2}$ and $\eta_b\nu^{1/2}$, with eigenvalues $A/2$ and $B/2$ at $4$. They are distinct. Their eigenspaces give a direct sum of the two lines as $G_1$-modules, because the scalar action commutes with $G_1$ and the lifts identify the eigenspaces with the lines. At order two only $(1,1)$ remains, yielding the trivial line on $G_0$ since all twists there are trivial. Thus $\Pi$ has highest order two and the positive order one is nonhighest. In $D_1(\Pi)$ the canonical shift is zero and the modulus is $1/2$, strictly below $1$.

For $Y=\Pi\times\tau$ on $G_4$, the full list is as follows. Write $U=A,B$ for the two alternatives in $D_1(\Pi)$.

| Order $\ell$ and pair $(i,k)$ | Layer | Scalar and modulus |
|---|---|---|
| $0:(0,0)$ | $\Pi\times L_2(d)$ | $ABC^2$, modulus $1$ |
| $1:(0,1)$ | $\Pi(1/2)\times L_1(d)$ | $ABC/4$, modulus $1/4$ |
| $1:(1,0)$ | $D_1(\Pi)\times L_2(d)(1/2)$ | $UC^2/8$, modulus $1/8$ |
| $2:(1,1)$ | $D_1(\Pi)(1/2)\times L_1(d)(1/2)$ | $UC/8$, modulus $1/8$ |
| $2:(2,0)$ | $D_2(\Pi)\times L_2(d)(1)$ | $C^2/16$, modulus $1/16$ |
| $3:(2,1)$ | $D_2(\Pi)(1/2)\times L_1(d)(1)$ | $C/4$, modulus $1/4$ |

The sums induced from $D_1(\Pi)$ are direct sums of the two indicated induced models, since the normalized covariance acts separately on the two coordinates. For a row with coefficient $\Pi$, use its own $K_2$-fixed section constructed above from $\eta_a,\eta_b$. Use that vector in place of the scalar $1$ on the ambient maximal compact. The normalized covariance gives a well-defined section by the same argument, since the inducing vector is fixed by the integral Levi. Its value at the identity is the chosen nonzero coefficient vector. The omitted legal pair $(0,2)$ at order two is zero, as is $(1,2)$ at order three, because $D_2(\tau)=0$. All other omitted pairs are outside the block ranks or contain $D_2(\tau)$. The sole nonzero layer at order three and vanishing at order four give $h=3$. At order one both moduli are below $1$. At order two the pair $(1,1)$ has surviving ranks $(1,1)$ and both cross twists are $1/2$. Its actual factor moduli are $(1/4,1/2)$ against thresholds $(1/2,1/2)$. The strict gap is on the positive nonhighest $\Pi$ side. For $(2,0)$ the first block is rank zero and contributes $1$. The rank-two second block contributes $|C^2|X^2=1/16$ against $X=1/4$. Thus both product moduli are strictly below $X=1/4$, as the theorem predicts. At orders one and two the distinct moduli of different layers guarantee that the displayed scalars occur on actual product derivative vectors. At order three the remaining rank is one and the modulus is $X^{(3-1)/2}=1/4$. At order zero the threshold is $X^{-2}=16$.

**What fails without nonvanishing.** Drop the condition $D_h(Y)\ne0$ but keep the vanishing above $h$. In Example 1 take the claimed order $h=3$, remaining rank $2$. All orders above $3$ vanish, and at $j=2<3$ the nonzero section has modulus $1/8$, exactly the threshold. This is a failure of the weakened statement for actual representations. The upper vanishing clause alone cannot supply the second eigenpair in the proof.

A zero quotient cannot be used as an eigenvalue witness. In Example 2, keep the zero layer $(0,2)$ formally at $j=2$. The quotient has only $w=0$, so its equation $z_2(4)w=cw$ holds even for $c=1/4$, the value excluded for every actual nonzero eigenvector of that derivative. If the quotient test admits zero vectors it can report this equality, and if the strict-bound statement itself admits $v=0$ then the same value gives a counterexample with the genuine $h=3$. A nonzero trivial representation at rank zero behaves differently. It supplies a genuine eigenvalue $1$ and a threshold $X^0=1$, as the rank-zero first factor does in the pair $(2,0)$. Equality in that factor is allowed and higher orders for that factor have no indices. The rank-two second factor still gives strictness. Finally at $x=1$ every genuine eigenpair in every nonzero lower derivative has scalar $1$ and the threshold is $1$. This is why the second application of the extraction lemma can use $1$ while the strict estimate requires contraction.

**Source correspondence and handoff.** The factor proof is `Pos.fac_bound` in `PosProdOf.lean:23–85`, with the real-power cancellations at `:12–21`. The quotient and eigenpair construction is `Pos.pipe` in `NontrivialOfNeBot.lean:102–141`; its subrepresentation, twist, finite-span and rank-transport supply is at `:17–100`. The exponent and the second application of the same construction are in `PosProdOf.lean:89–127`. The first call passes the given lower-order pair, while the second uses scalar $1$ at the identity and requires only nonvanishing at order $h$. In `BernOf.lean:14–17`, the strict-bound result fills the `PosProdD` slot separately from the `TopProdD` slot. The comparison in `nd_of_irr` remains as in §7.4.3.14. The named inputs above and the highest-product structure retain their own proof obligations. [Archive provenance](../sources/SOURCES.md#chapter-7-74315--strict-spectral-bounds-below-the-highest-product-derivative)

**Classical normalization.** Bernstein–Zelevinsky I, Lemma 4.5 and §4.14, supplies the filtration in the normalized derivative convention. In positive order $\ell$ its normalized derivative is $D_\ell(-)(-\ell/2)$, since each successive quotient contributes an inverse square-root modulus. At order zero the same formula leaves the representation unchanged. Undoing the normalization on the product twists both Levi blocks by $\ell/2$ because the determinant on the Levi is the product of the block determinants. The original normalizations of the two factors contributed $-i/2,-k/2$. The resulting twists are $((\ell-i)/2,(\ell-k)/2)=(k/2,i/2)$. Bernstein's §8.2 uses the shifted convention of §7 and the corresponding strict exponent condition, including at order zero. The local proof here follows the archive's extraction from an individual central eigenpair and its equality test. Zelevinsky's unlinked-segment theorem is used for the irreducible principal-series factor in Example 2. [Bernstein–Zelevinsky I, pp. 444–445, 450–452, 455, 457–458](https://www.numdam.org/item/10.24033/asens.1333/) · [Bernstein, pp. 81–83, 88–89](https://www.math.tau.ac.il/~bernstei/Publication_list/publication_texts/Bernstein-P-invar-SLN.pdf) · [Zelevinsky II, §4, p. 184](https://www.numdam.org/item/10.24033/asens.1379/)

#### 7.4.3.16 The highest derivative of a parabolic product

A derivative of a parabolic product can have several graded pieces. In Bernstein's irreducibility argument we need the whole representation at the highest order. The separate highest orders determine when the filtration collapses to a single quotient. Keeping the determinant twists through that collapse identifies the action and gives the smaller-rank representation used in the induction.

**First example. Two characters inducing to $\mathrm{GL}_2(\mathbb Q_2)$ [Expository].** Take $\eta(x)=\mathrm i^{v_2(x)}$ with $\mathrm i^2=-1$, the trivial character $\mathbf 1$, and a nontrivial continuous additive character $\psi$ with $\psi(1/2)=-1$. One can use the exponential of $2\pi\mathrm i$ times the finite negative-power part of the dyadic expansion. In the normalized product $Y=\eta\times\mathbf 1$, the section $f(bk)=|a/d|_2^{1/2}\eta(a)$ for $b$ upper triangular with diagonal $(a,d)$ and $k\in\mathrm{GL}_2(\mathbb Z_2)$ satisfies $f(1)=1$. The decomposition $G_2=BK$ and triviality of the multiplier on $B\cap K$ make it well-defined and smooth. The scalar at $4I_2$ is $\eta(4)=-1$, since the parabolic modulus there is one.

1. Each rank-one mirabolic and last-column radical is trivial. The first unnormalized derivative of either character is its underlying line on the trivial group $G_0$. Both highest orders are $1$, and both shifts $(1-1)/2$ are zero.
2. At order one of $Y$, the Leibniz pairs are $(0,1)$ and $(1,0)$. Each quotient is a line on $G_1$. The first is $\eta|\cdot|_2^{1/2}$ and the second is $|\cdot|_2^{1/2}$. At $4I_1$ their scalars are $-1/2$ and $1/2$. In each quotient the cross twist with exponent $1/2$ acts on the block of remaining rank one.
3. At order two only $(1,1)$ is legal. Both cross twists have exponent $1/2$ on $G_0$ and act trivially. The product of the two lines there is a line. The entire derivative $D_2(Y)$ is this line, with central scalar $1$ for every $x$. The common exponent $(2-1)/2$ acts trivially at residual rank zero. There is no admissible higher order. The order-one pieces act on $G_1$ and each has a different scalar at $4$ from the actual highest layer.

**Definitions and named inputs.** Let $F$ be a nonarchimedean local field, $G_m=\mathrm{GL}_m(F)$, $G_0=\{1\}$ and $z_m(x)=xI_m$ for $x\in F^\times$. Fix any continuous nontrivial $\psi:F\to S^1$. The representations are complex. Write $\nu(g)=|\det g|_F$ and $A(s)=A\otimes\nu^s$ for a real $s$. This twist keeps the carrier and multiplies the action at $g$ by $\nu(g)^s$. The product $A\times B$ is normalized induction of the exterior tensor from the standard upper block parabolic. Set $D_0(\pi)=\pi$. To get $D_j(\pi)$ for $j>0$ on rank $m$, restrict to the mirabolic fixing the last row of the identity. Take $j-1$ successive last-column coinvariants with the character given by $\psi$ on the bottom coordinate of that column, then ordinary last-column coinvariants. These quotients carry no modulus factors. The result acts on rank $m-j$. An order $h$ is highest if $D_h(\pi)\ne0$ and $D_{h'}(\pi)=0$ for every $n',h'$ and rank identification $m=n'+h'$ with $h'>h$. Unitarisability means existence of a positive definite invariant Hermitian form on the smooth carrier.

- **Ordered Leibniz filtration.** The input `LeibnizOrd` applies for every such $\psi$, every two smooth factors $\pi_1,\pi_2$ on $G_r,G_t$ and every rank identification $r+t=n+\ell$. It gives a descending invariant filtration $F_0=D_\ell(\pi_1\times\pi_2)$ through $F_{\ell+1}=0$. For each $0\le i\le\ell$ put $k=\ell-i$. If $i\le r$ and $k\le t$, the quotient $F_i/F_{i+1}$ is equivariantly isomorphic to
  $$
  D_i(\pi_1)(k/2)\times D_k(\pi_2)(i/2)
  $$
  at the identified rank $(r-i)+(t-k)=n$. Otherwise $F_i=F_{i+1}$.
- **Shifted highest derivative.** The input `DerivTop` applies for every such $\psi$, all $n,h\ge0$ and every smooth irreducible unitarisable $\pi$ of $G_{n+h}$ with $h\ge1$. Assume $D_h(\pi)\ne0$ and $D_{h'}(\pi)=0$ for every $n',h'$ and $n+h=n'+h'$ with $h'>h$. Then $D_h(\pi)((1-h)/2)$ is irreducible and unitarisable.
- **Mirabolic existence and comparison.** For every such $\psi$, every $m\ge0$ and every nonzero smooth representation $\tau$ of the mirabolic of $G_{m+1}$, there is $0\le n\le m$ with nonzero grouped twisted Jacquet quotient for `derUnipM` and `derCharM` at $(m,n)$. Explicitly, the subgroup consists of upper unitriangular matrices whose first $n$ columns are those of the identity, and its character is $\psi(\sum_{u=n+1}^{m}g_{u,u+1})$ with row and column numbers starting at $1$. For every additive character $\psi$, all $n,j\ge0$ and every mirabolic module in $G_{n+j+1}$, this grouped quotient at $(n+j,n)$ is linearly isomorphic to the result of $j$ twisted last-column steps followed by one ordinary step. The comparison here is used on carriers. Restriction and each last-column quotient preserve smoothness.

The existence supplier argues by induction on the mirabolic rank. At rank one the group is trivial and the quotient keeps a nonzero vector. At greater rank choose $v\ne0$. If it survives the ordinary quotient, the order-one kernel comparison identifies this with the grouped quotient at $n=m$. Otherwise the mirabolic kernel-separation lemma gives a Levi translate of $v$ which survives the first twisted quotient. That quotient is a nonzero smooth module of the smaller mirabolic. Induction gives a nonzero grouped quotient there, and the one-step quotient comparison identifies it with the grouped quotient at the same remaining rank in the original module. These kernel, smoothness and comparison lemmas are the named leaves behind the existence supplier.

**Lemma 7.3at (Highest orders and collapse of the filtration) [Lean, read].** A nonzero smooth $G_m$-module has a highest order, which is positive when $m>0$. If two such modules $\pi_1,\pi_2$ have highest orders $a,b$, then at order $a+b$ of their product the whole derivative is equivariantly isomorphic to the Leibniz quotient for $(a,b)$. All admissible higher orders of the product vanish.

*Proof.* The order set is finite and contains $0$ because $D_0$ is the identity. Its maximum supplies nonvanishing there and vanishing at every admissible higher order. For $m>0$, apply mirabolic existence to the smooth restriction on the same nonzero space. The index $0\le n\le m-1$ of the resulting grouped quotient yields $D_{m-n}(\pi)\ne0$ by comparison. This gives a positive order.

In a descending filtration, $F_i/F_{i+1}=0$ implies every vector of $F_i$ is in $F_{i+1}$, hence equality. If every quotient is zero, all terms equal the final zero term. If every quotient other than the one at $i_0$ is zero, chaining from the two ends gives $F_{i_0}=F_0$ and $F_{i_0+1}=0$. The map $v\mapsto[v]$ from the whole space to the exceptional quotient is equivariant and bijective.

At any admissible order $\ell\ge a+b$, a pair exceeding a rank bound gives equal adjacent terms by `LeibnizOrd`. For a legal pair, $i>a$ makes the first factor zero, and $k>b$ makes the second factor zero. Either condition makes the tensor zero, since pure tensors span and one coordinate is always zero. The induced space then consists of the zero section. If both $i\le a$ and $k\le b$, then $\ell=i+k\le a+b$. For $\ell>a+b$ this leaves no surviving layer. At $\ell=a+b$, simultaneous bounds force $i=a$ and $k=b$. This pair is legal. Applying the quotient map above proves the claimed equivariant identification. $\square$

**Theorem 7.3au (Production of the highest product derivative) [Lean, read].** Assume the named supplies above. For every such $\psi$, every $r,t\ge0$ with $N=r+t>0$, and all smooth irreducible unitarisable $\pi_1,\pi_2$ on $G_r,G_t$, let their highest orders be $a,b$. Put $h=a+b$, $r'=r-a$, $t'=t-b$ and $n=r'+t'$. Then $N=n+h$, $h>0$, and $h$ is highest for the product. There exist smooth irreducible unitarisable $\sigma_1,\sigma_2$ on $G_{r'},G_{t'}$ and a character $\chi:G_n\to\mathbb C^\times$ with an equivariant linear isomorphism
$$
 D_h(\pi_1\times\pi_2)\simeq(\sigma_1\times\sigma_2)\otimes\chi.
$$
One can take $\sigma_1=D_a(\pi_1)((1-a)/2)$, $\sigma_2=D_b(\pi_2)((1-b)/2)$ and $\chi=|\det|_F^{(h-1)/2}$. The formal implication `topProd_of` alongside `DerivTop` and `LeibnizOrd` takes `DerivPos`, `LFDeriv`, `CentralSub`, `EigProd` and `EigFilt` with their original quantifiers from §7.4.3.15. Those five parameters are unused in this proof body.

*Proof.* An irreducible representation has nonzero carrier. At least one of $r,t$ is positive, so Lemma 7.3at gives $h>0$. Rank subtraction gives $N=n+h$. A positive-rank factor has positive highest order, and `DerivTop` gives irreducibility and unitarisability of its shifted derivative. A factor of highest order zero has rank zero. Its zeroth derivative is the original line on the trivial group and its twist acts trivially because the determinant is one. Both shifted factors are smooth by [derivative smoothness](#74322-smooth-actions-on-twisted-jacquet-quotients) and the open kernel of $\nu^s$. Identifying equal ranks by substitution preserves the action and vector space.

Let $s=(h-1)/2$. The equalities
$$
 (1-a)/2+s=b/2,\qquad (1-b)/2+s=a/2
$$
recover both cross twists in the exceptional quotient. Consecutive twists add exponents on the same carrier. To distribute $s$ over the product, write its normalized covariance as $f(pg)=M(p)f(g)$, where $M(p)$ is the Levi action times $\delta_P(p)^{1/2}$. The map $f(g)\mapsto\nu(g)^s f(g)$ transforms it to the covariance for the two twisted factors since the determinant on $P$ is the product of the block determinants. The inverse multiplies by $\nu(g)^{-s}$. These maps preserve smoothness by intersection of any open stabilizer with the open kernel of $\nu^s$. They intertwine the globally twisted right-translation action with ordinary right translation in the product of twisted factors, since $\nu(gu)^s=\nu(g)^s\nu(u)^s$. Composing the exceptional quotient identification with this inverse gives the displayed isomorphism.

To see that the target is nonzero, take $u_i\ne0$ in each shifted factor. Linear functionals taking value one on $u_i$ certify $u_1\otimes u_2\ne0$. Choose a compact open subgroup $K$ of $G_n$ so small that $P\cap K$ fixes this tensor under the smooth normalized multiplier $M$. The congruence subgroups give a basis at the identity, which allows this choice. Set $f(pk)=M(p)(u_1\otimes u_2)$ on $PK$ and zero off it. Two decompositions differ on the $P$ side by an element of $P\cap K$, so the value is well-defined. The set $PK$ is left $P$-stable and right $K$-stable, yielding covariance and smoothness. In particular $f(1)=u_1\otimes u_2\ne0$. This includes rank zero with $P=K=\{1\}$. The global twist retains the nonzero carrier and the intertwiner pulls the section back to a nonzero vector of $D_h$. Lemma 7.3at gives all the required higher-order vanishings. $\square$

**Central actions under the isomorphism.** Write $X=|x|_F>0$. The surviving quotient map, the Leibniz intertwiner and the final twist-distribution intertwiner are equivariant and injective. They carry any nonzero $z_n(x)$-eigenvector of eigenvalue $c$ in $D_h$ to a nonzero vector of the same eigenvalue in the final twisted product. On comparing the action with the untwisted product on its own carrier, the image vector stays fixed as a vector, and its eigenvalue becomes $X^{-ns}c$. Indeed $\det z_n(x)=x^n$. For instance, if $\sigma_i$ has scalar action $\omega_i(x)$ at its scalar matrix, the scalar on the twisted product is $X^{ns}\omega_1(x)\omega_2(x)$. The induced-model calculation is $f(gz_n(x))=f(z_n(x)g)$ with $\delta_P(z_n(x))=1$. The calculation compares the full actions, with no factorization required of the original eigenvector.

**Second example. Two positive-rank determinant blocks with positive residual ranks [Expository].** In the same field with the same $\psi$, take $\pi_1=\eta\circ\det$ and $\pi_2=\mathbf 1$ on two copies of $G_2$. These are smooth irreducible unitary lines. Their last-column radicals act trivially, so the first ordinary quotients are the lines with characters $\eta$ and $\mathbf 1$ on $G_1$. At order two the first twisted quotient imposes $\pi_i(u(y))v-\psi(y)v=0$. Taking $y=1/2$ imposes $2v=0$ and kills each carrier. Thus $a=b=1$, $N=4$, $h=2$ and $r'=t'=1$, $n=2$. Each factor shift is zero, and their scalars at $4I_1$ are $-1$ and $1$.

At order zero, $4I_4$ acts by $\eta(4^2)=1$. At order one the pairs $(0,1)$ and $(1,0)$ leave residual ranks $(2,1)$ and $(1,2)$ respectively. Each applies a twist of exponent $1/2$ to the rank-two block, multiplying its scalar by $|4|_2^{2/2}=1/4$. The layer scalars at $4I_3$ are respectively $\eta(4^2)/4=1/4$ and $\eta(4)/4=-1/4$. Each layer has a section taking value one at the identity, since the characters and modulus on its integral parabolic are trivial. The same section construction on the $(2,2)$ parabolic gives $Y$ a section taking value one at the identity. The order-one layer scalars occur on actual vectors of the derivative. If $T$ is the scalar-matrix operator and $c,d$ are its two distinct quotient scalars, the filtration gives $(T-c)(T-d)=0$. For a lift of a nonzero class in the $c$ layer, the polynomial $(T-d)/(c-d)$ fixes the class and produces a nonzero $c$-eigenvector. Interchanging $c,d$ proves the corresponding assertion for $d$.

At order two, the legal pairs $(0,2)$ and $(2,0)$ give zero because a factor has order two. The pair $(1,1)$ gives the entire $G_2$-module
$$
 D_2(\pi_1\times\pi_2)\simeq
 (\eta|\cdot|_2^{1/2})\times|\cdot|_2^{1/2}
 \simeq(\eta\times\mathbf 1)(1/2).
$$
At orders three and four every legal pair contains an order at least two, so those derivatives vanish. At $x=4$ the two twisted line scalars are $-1/2$ and $1/2$, giving $-1/4$. The untwisted product has scalar $-1$, and the common twist exponent $s=1/2$ multiplies it by $|4|_2^{2s}=1/4$. The $G_2$ Borel section with coefficients $\eta|\cdot|_2^{1/2}$ and $|\cdot|_2^{1/2}$ is well-defined as in the first example, and takes value one at the identity. Its preimage witnesses nonvanishing at order two.

**Checks on the hypotheses and shifts.** Dropping $r+t>0$ while keeping $h>0$ fails for the two trivial lines on $G_0$. Their product is a line and $0=n+h$ forces $h=0$. Taking nonzero order zero in place of the highest order in each block of the second example would give product order zero even though $D_2$ is nonzero. Its two order-one quotients also show why one cannot use an arbitrary nonzero layer as the full derivative. Finally, omitting the common twist while retaining the prescribed $\sigma_i$ would give scalar $-1$ on $4I_2$ where the actual action is $-1/4$. An intertwiner would satisfy $(-1/4)E(v)=-E(v)$ for all $v$, and must be zero.

**How the rank induction uses the isomorphism [Lean, read].** In `prod_irreducible`, fix $\psi$ as above and assume `DerivTop`, `PosProdD` and `TopProdD`. The assertion at rank $N$ concerns every $r,t$ with $r+t=N$ and every smooth irreducible unitarisable pair there. At $N=0$ the factors and their product are lines on the trivial group. In positive rank `TopProdD` gives $N=n+h$ with $h>0$. The induction hypothesis at $n<N$ applies to $\sigma_1,\sigma_2$ and proves that their product is irreducible. A character twist preserves invariant subspaces, since each action is scaled by an invertible scalar. Consequently the whole $D_h$ is irreducible, with any character allowed by the contract.

The ambient product $Y$ is smooth admissible and unitarisable by the named admissibility and unitary-induction suppliers. Its invariant submodules have algebraic invariant complements by [§7.4.3.13](#74313-invariant-complements-of-admissible-smooth-representations). Each nonzero $S$ contains an irreducible nonzero $S_0$, by admissibility, the compact-open basis and these complements. The inherited `nd_of_irr` gives $D_h(S_0)\ne0$. A lower highest order for $S_0$ would supply the unitary comparison eigenvalue to the ambient derivative by split inclusion, contradicting `PosProdD`. A higher order contradicts vanishing in $Y$ by the same split injection. The injection of $D_h(S_0)$ into $D_h(Y)$ factors through $D_h(S)$, so $D_h(S)\ne0$. If $S$ were proper and nonzero, its invariant complement $T$ would also be nonzero. The derived projection onto $D_h(T)$ annihilates the image of $D_h(S)$ and is split surjective. The derived inclusion of $D_h(S)$ is split injective. Its image would then be a proper nonzero invariant subspace of $D_h(Y)$, a contradiction. These steps use the derivative's additive functoriality on split inclusions and projections. The package `bern_of_parts` chooses a continuous nontrivial additive character and transfers the conclusion to the binary product model via `nonempty_prod2_equiv`.

**Source and normalization notes.** In Bernstein–Zelevinsky I, §1.8(b), §§3.1–3.5, Lemma 4.5 and §4.14, each normalized quotient contributes an inverse half power of the determinant modulus on the remaining Levi. On the final Levi this gives $D_j(-)(-j/2)$. Undoing the normalization of the order-$\ell$ product derivative contributes $\ell/2$ to each factor, so the net exponents are $k/2$ and $i/2$ for the $(i,k)$ layer. Bernstein adds a half power in his shifted convention, giving $(1-j)/2$ relative to $D_j$. He uses the highest shifted product in the rank induction in §8.2, Corollary (a), p. 89, and credits Jacquet's proof in the introduction. Zelevinsky II, Theorem 8.1, p. 195, gives highest-derivative irreducibility. `DerivTop` also includes shifted unitarisability. [Bernstein–Zelevinsky I](https://www.numdam.org/item/10.24033/asens.1333/) · [Bernstein, pp. 51, 81–83, 88–89](https://www.math.tau.ac.il/~bernstei/Publication_list/publication_texts/Bernstein-P-invar-SLN.pdf) · [Zelevinsky II](https://www.numdam.org/item/10.24033/asens.1379/)

The [highest product supply](../sources/SOURCES.md#chapter-7-74316--the-highest-derivative-of-a-parabolic-product) records the A2 proof-body correspondence. The formal proof is Alpöge and Claude's. The local R3 reading, English explanation, examples and counterchecks are the book's, at author level with same-source preliminary acceptance. Kernel replay, final Main reachability and external peer review are separate checks.

#### 7.4.3.17 Separating mirabolic vectors by small-box averages

The induction that produces a nonzero derivative starts with a particular nonzero vector. If ordinary last-column coinvariants kill it, a translate by the Levi must survive the first twisted quotient. A character in one direction detects only one part of the restriction to the last column. The ordinary quotient and all translated twisted quotients together detect every vector.

**First example. Four character labels over $\mathbb Q_2$.** Take $\psi(x)=\exp(2\pi\mathrm i\{x\}_2)$, where $\{x\}_2$ is the finite sum of the negative powers of $2$ in the $2$-adic expansion of $x$. It represents $x$ modulo $\mathbb Z_2$ in $\mathbb Z[1/2]/\mathbb Z$, so $\psi$ is additive, is trivial on $\mathbb Z_2$ and has $\psi(1/2)=-1$. On $C_c^\infty(\mathbb Q_2)$, the space of compactly supported locally constant complex functions, let the column $x$ multiply $f(b)$ by $\psi(bx)$ and let $g\in\mathbb Q_2^\times$ act by $f(b)\mapsto f(gb)$. This is a smooth representation of the mirabolic in $\mathrm{GL}_2(\mathbb Q_2)$, as verified in the second example.

Write $f_0=\mathbf 1_{4\mathbb Z_2}$, $f_1=\mathbf 1_{1+4\mathbb Z_2}$ and $v=2f_0-f_1$. The box $K=\mathbb Z_2$ fixes $v$. For $L=2^{-2}\mathbb Z_2$, the representatives of $L/K$ are $t/4$ for $0\le t<4$. At $t/4$ the two bumps have weights $1$ and $\mathrm i^t$. The character with label $s$ modulo $4$ gives the weighted average
$$
 \frac14\sum_{t=0}^{3}\mathrm i^{-st}(2f_0-\mathrm i^t f_1)
 =
 \begin{cases}
 2 f_0 & s=0,\\
 -f_1 & s=1,\\
 0 & s=2,3 .
 \end{cases}
$$
The sum of $\mathrm i^{rt}$ over the four values of $t$ is $4$ for $r=0\bmod 4$ and zero otherwise by multiplication by $\mathrm i^r$. The four averages sum to $v$. Evaluation at $0$ kills the ordinary relations and evaluation at $1$ kills the relations twisted by $\psi$. Their values on $v$ are $2$ and $-1$, giving actual nonzero classes in both full last-column quotients.

**Definitions.** Let $F$ be a nonarchimedean local field, with valuation $\operatorname{ord}$ normalized by $\operatorname{ord}(\varpi)=1$ for a uniformizer $\varpi$. Write $\mathcal O$ for the valuation ring. For $d\ge1$, the mirabolic $P_{d+1}\subset\mathrm{GL}_{d+1}(F)$ fixes the last row of the identity. Write its last-column and Levi elements as
$$
 u(x)=\begin{pmatrix} I_d&x\\0&1\end{pmatrix},\qquad
 \ell(g)=\begin{pmatrix}g&0\\0&1\end{pmatrix},
$$
where $x$ is a column in $F^d$ and $g\in\mathrm{GL}_d(F)$. Put $\rho(x)=\tau(u(x))$ for a representation $\tau$ of the mirabolic. Smoothness means that every vector has an open stabilizer. For any representation $\rho$ of the additive group $F^d$, let $R_\theta(H)$ be the complex linear span of $\rho(x)w-\theta(x)w$ for $x\in H$ and all $w$, where $\theta$ is a character of a subgroup $H$. The twisted quotient is the carrier modulo this span, so the kernel of the quotient map is exactly $R_\theta(H)$.

Fix a continuous additive character $\psi:F\to S^1$ with values in the unit circle. For a row $a$, let $\chi_a(x)=\psi(ax)$, where $ax=\sum_i a_ix_i$. On a subgroup $H$ use the restriction of $\chi_a$. The ordinary character is $\chi_0=1$ and the distinguished twist is $\theta_{\mathrm{last}}=\chi_{e_d^{\mathsf T}}$, with $e_d^{\mathsf T}$ the last coordinate row. Let $B_j=(\varpi^j\mathcal O)^d$ for $j\in\mathbb Z$. These compact open boxes exhaust $F^d$ as $j$ decreases and form a neighborhood basis of $0$ as $j$ increases. We also use $B_j$ for the corresponding box of rows.

**Lemma (Conductor and common box) [Lean, read].** If $\psi$ is nontrivial, there is a unique integer $c$ such that $\psi$ is trivial on $\varpi^c\mathcal O$ and nontrivial on $\varpi^{c-1}\mathcal O$. The rows whose characters are trivial on $B_j$ are exactly $B_{c-j}$. If $v\in R_{\chi_a}(F^d)$ for every row $a$, then for every $M\in\mathbb Z$ there is an integer $J_0$ such that $v\in R_{\chi_a}(B_J)$ for every $a\in B_M$ and every $J\le J_0$.

*Proof.* Continuity gives a ball about zero whose character values satisfy $|z-1|<1/2$. Its image is a subgroup of the circle. A nonidentity value would have a principal angle of absolute value $\alpha$ with $0<\alpha<\pi/3$. Its first positive integer multiple reaching $\pi/3$ lies below $2\pi/3$, so the corresponding power lies at distance at least $1$ from $1$. Hence the ball has trivial image. The indices of the trivial balls form a nonempty upward-closed set of integers bounded below by $\operatorname{ord}(y)+1$ for any $y$ with $\psi(y)\ne1$. The least index is $c$. For $b\ne0$, multiplication by $b$ takes $\varpi^j\mathcal O$ onto $\varpi^{j+\operatorname{ord}(b)}\mathcal O$. Thus $\psi(b\,\cdot)$ is trivial on $\varpi^j\mathcal O$ exactly when $\operatorname{ord}(b)+j\ge c$. The zero scalar always works. Testing each coordinate gives necessity for a row, and additivity gives sufficiency.

For each $a$, membership in the span uses finitely many generators. All their column parameters lie in some $B_{j(a)}$. This gives membership on $B_{j(a)}$ and on every larger box. For $a'\in a+B_{c-j(a)}$, the character quotient $\chi_{a'}/\chi_a$ is trivial on $B_{j(a)}$. The very same finite sum witnesses membership for every $a'$ in this open neighborhood. These neighborhoods cover the compact parameter box $B_M$. Take a finite subcover and let $J_0$ be the minimum of the levels of its centers. Every $J\le J_0$ gives a box containing the generator box for whichever center covers $a'$. The uniformization uses only a level of triviality for $\psi$, so it also works for trivial $\psi$. The exact annihilator uses nontriviality. $\square$

Pointwise localization gives a level for each parameter, with no immediate lower bound on these integers. For the trivial action on a line over $\mathbb Q_2$, take $v=1$ and parameters $a=2^r$ for $r\ge0$ with the character of the first example. Membership in the twisted kernel on $B_j$ holds exactly when $r+j<0$. Each parameter works on some box, yet no common box works on this bounded, nonclosed set. Its missing limit parameter is $0$, where the ordinary kernel of the line vanishes. The compact box in the lemma includes the limiting parameters, whose finite witnesses supply the open cover. Selecting representatives of the final character quotient already requires specifying the common box.

**Lemma (Averaging on the common box) [Lean, read].** Let $\rho$ be smooth on $F^d$ and $\psi$ nontrivial with conductor $c$. Suppose $K=B_N$ fixes $v$, $L=B_J$ with $J\le N$, and $v\in R_{\chi_a}(L)$ for every $a\in B_{c-N}$. Then $v=0$.

*Proof.* Given a character $\theta$ of $L$ with open kernel, let $F_{\theta,w}(x)=\theta(x)^{-1}\rho(x)w$. This is constant on cosets of the subgroup of $L$ fixing $w$ and contained in $\ker\theta$. That subgroup is open and has finite index, since its disjoint open cosets cover the compact group $L$ and have a finite subcover. For $y\in L$, the orbit of a relation is
$$
 F_{\theta,\,\rho(y)w-\theta(y)w}(x)
 =\theta(y)\bigl(F_{\theta,w}(x+y)-F_{\theta,w}(x)\bigr).
$$
Translation by $y$ permutes the cosets and the sum of the difference is zero. For a finite linear combination of relations, intersect the required subgroups for the generator vectors. The same cancellation holds on every finer finite quotient. Conversely, if a coset sum of $F_{\theta,v}$ is zero over $L/H$, where $H$ fixes $v$ and is contained in $\ker\theta$, then summing $v-F_{\theta,v}(x)\in R_\theta(L)$ gives $[L:H]v\in R_\theta(L)$. The positive index is invertible over $\mathbb C$, so $v\in R_\theta(L)$. Refining a quotient by an open subgroup $H$ to one by $H'\subseteq H$ repeats each summand $[H:H']$ times, since each fibre has that many cosets. Hence the normalized sum is independent of the level. It is the compact Haar average with total mass one.

Take representatives $a$ of the finite quotient $I=B_{c-N}/B_{c-J}$. Its denominator is open in a compact group. Its labels give distinct characters on $L$, all trivial on $K$, by the conductor calculation. For each representative, apply the cancellation argument to its finite expression of $v$ in $R_{\chi_a}(L)$. Its character kernel is open because it contains a sufficiently small box. Intersect all the resulting finite-index open subgroups with $K$ to get one open subgroup $H\subseteq K$. For each label the sum $\sum_{x\in L/H}\chi_a(x)^{-1}\rho(x)v$ is zero. Every term is independent of the representative of $x$, since $H$ fixes $v$ and every $\chi_a$ is trivial on $H$. The refinement to $H$ makes translation cancellation available simultaneously for all generator vectors even when $K$ only fixes $v$.

For $x\in L$, the function $a\mapsto\chi_a(x)^{-1}$ is a character on $I$. If $x\in K$ it is identically one. If $x\notin K$, some $x_i$ has valuation less than $N$. Multiplying $\varpi^{c-N}\mathcal O$ by $x_i$ gives a ball strictly larger than the conductor ball. There exists $b\in\varpi^{c-N}\mathcal O$ with $\psi(bx_i)\ne1$. Use the row with $b$ in position $i$ and zero elsewhere. Translation of $I$ by this row multiplies the sum by a scalar different from one while preserving the sum. Hence
$$
 \sum_{a\in I}\chi_a(x)^{-1}
 =
 \begin{cases}
 |I| & x\in K,\\
 0 & x\notin K .
 \end{cases}
$$
Sum the zero orbit sums over the labels and exchange the two finite sums. Only the classes in $K/H$ contribute, each with $\rho(x)v=v$. This gives $0=|I|[K:H]v$. Both counts are positive integers, so $v=0$. This includes $J=N$, when $I$ has one element. $\square$

**Theorem (Separation by ordinary and translated twisted quotients) [Lean, read].** For every nonarchimedean local field $F$, every continuous nontrivial $\psi:F\to S^1$, every $d\ge1$ and every smooth complex representation $\tau$ of $P_{d+1}$ on $V$, suppose $v\in V$ satisfies
$$
 v\in R_1(F^d),\qquad
 \tau(\ell(g))v\in R_{\theta_{\mathrm{last}}}(F^d)
 \quad\text{for every }g\in\mathrm{GL}_d(F).
$$
Then $v=0$.

*Proof.* The matrices $u(x)$ and $u(x)^{-1}=u(-x)$ depend continuously on $x$. Thus $\rho$ is smooth by pullback of each open stabilizer. The stabilizer of $v$ contains a product of coordinate neighborhoods of zero. Choose a ball in each and take the maximum of their levels to get a single $B_N$ fixing $v$.

The ordinary hypothesis gives the row $a=0$. For $a\ne0$ choose $i$ with $a_i\ne0$. The coordinate rows $e_j^{\mathsf T}$ for $j\ne i$, together with $a$ in last position, are independent. The $i$-th coordinate in a linear relation forces the coefficient of $a$ to vanish, and the remaining coordinate rows are independent. These rows give an invertible matrix $g$ with last row $a$. Equivalently, replace the last row of the identity by the row $a$ with columns $i,d$ swapped, then swap columns $i,d$ of the resulting matrix. Its determinant before the column swap is $a_i$.

Conjugation gives $\ell(g)u(z)\ell(g)^{-1}=u(gz)$. Apply $\tau(\ell(g)^{-1})$ to a generator $\rho(x)w-\psi(x_d)w$ of the distinguished kernel. With $z=g^{-1}x$ this becomes
$$
 \rho(z)\tau(\ell(g)^{-1})w-\psi(az)\tau(\ell(g)^{-1})w,
$$
since $x_d=(gz)_d=az$. Apply this to the finite expression of $\tau(\ell(g))v$ to get $v\in R_{\chi_a}(F^d)$. We have membership for every parameter of the same vector $v$.

Apply the common-box lemma at $M=c-N$. Take $J=\min(J_0,N)$ so that $B_J$ contains the fixing box $B_N$. The averaging lemma gives $v=0$. $\square$

**Second example. Two directions over $\mathbb Q_3$.** Write $\psi_0(x)=\exp(2\pi\mathrm i\{x\}_3)$ with the negative-power convention of the first example, and put $\psi(x)=\psi_0(x/3)$. Then $c=1$ and $\zeta=\psi(1)$ is a primitive third root of unity. On $C_c^\infty(F^d)$, with $F=\mathbb Q_3$ and $d=2$, write the frequency as a column $b$. The formulas for either example are
$$
 (\rho(x)f)(b)=\psi(b^{\mathsf T}x)f(b),\qquad
 (\tau(\ell(g))f)(b)=f(g^{\mathsf T}b).
$$
Composition of pullbacks gives the Levi group law and conjugation takes $\rho(x)$ to $\rho(gx)$. Both actions preserve the function space. Cover the compact support of a given function by finitely many balls of constancy and refine to the smallest of their radii. Each chosen ball splits into finitely many cosets of this refining box. The function is therefore a finite linear combination of indicators of cosets of a single box $B_t$. A sufficiently small column box pairs the support into $\varpi^c\mathcal O$ and fixes the function. For large $s\ge1$, every $g\in I_d+\varpi^s\mathrm M_d(\mathcal O)$ acts under transpose by preserving $B_t$ and fixing each of the finitely many representatives modulo $B_t$. Such $g$ preserve each coset and its complement. These Levi and column neighborhoods give an open mirabolic stabilizer, also proving smoothness in the first example.

Set $K=3\mathbb Z_3^2$, $L=\mathbb Z_3^2$ and $f_i=\mathbf 1_{e_i+3\mathbb Z_3^2}$ for $i=1,2$. Let $v=f_1+2f_2$. The representatives of $L/K$ are the pairs $(x_1,x_2)$ with coordinates in $\{0,1,2\}$. The box $K$ fixes $v$ and the parameter quotient is $\mathbb Z_3^2/3\mathbb Z_3^2$. At label $(s,t)$ the average is
$$
 \frac19\sum_{x_1,x_2=0}^{2}
 \zeta^{-s x_1-t x_2}\bigl(\zeta^{x_1}f_1+2\zeta^{x_2}f_2\bigr)
 =\mathbf 1_{(s,t)=(1,0)} f_1+2\mathbf 1_{(s,t)=(0,1)} f_2 .
$$
The two sums separate by coordinate. In each, $\sum_{x=0}^2\zeta^{rx}$ is $3$ for $3\mid r$ and zero otherwise. The ordinary average is zero, so $v$ lies in the ordinary relation space already on $L$. Evaluation at $e_2$ kills the full distinguished relation space and has value $2$ on $v$. With $g$ the coordinate swap, it has value $1$ on $\tau(\ell(g))v$. The two nonzero averages thus exhibit actual surviving classes in the full twisted quotient, one after a Levi translate. The single bump $f_1$ gives a vector that requires a translate. It lies in the ordinary kernel since $\rho(e_1)f_1-f_1=(\zeta-1)f_1$, and in the distinguished kernel since $\rho(e_2)f_1-\psi(1)f_1=(1-\zeta)f_1$. Its swap is $f_2$, whose value at $e_2$ is $1$.

**Tests of the hypotheses.** With the testing character $\psi$ replaced by the trivial character, keep the action in the second example defined by its original nontrivial character. The ordinary relation space contains the nonzero $v$ and is Levi-stable by conjugation. Thus every Levi translate belongs to the now ordinary twisted relation space. Dropping the ordinary-kernel hypothesis also fails. On the trivial mirabolic line every nontrivially twisted relation space is the whole line, and the ordinary relation space is zero.

For a failure without smoothness, take $F=\mathbb Q_2$, $d=1$ and the first example's nontrivial $\psi$. Let $E$ be the fraction field of $\mathbb C[(F,+)]$, the group algebra of the abstract additive group, with basis $X^x$ for $x\in F$. This algebra is a domain: the supports of any two nonzero elements lie in a finitely generated torsion-free abelian subgroup, whose group algebra is a Laurent polynomial ring. Let $u(x)$ multiply by $X^x$, and let $\ell(g)$ apply the field automorphism induced by $X^x\mapsto X^{gx}$. These actions satisfy the group laws and the mirabolic conjugation formula. For every last-column character $\theta$ and any $x\ne0$, multiplication by $X^x-\theta(x)$ is invertible in $E$. Every element is one $\theta$-relation, including for $\theta=1$. Yet $1\in E$ is nonzero and its stabilizer on the last column is the nonopen subgroup $\{0\}$. This satisfies all the hypotheses of separation except smoothness.

**From separation to a positive derivative.** The archive's $\mathrm{Mir}(F,m)$ denotes the classical $P_{m+1}$. The separation declaration uses $d=m+1$ and hence acts on $\mathrm{Mir}(F,m+1)=P_{m+2}$. At classical rank $s\ge2$, choose $v\ne0$. If $v$ survives the ordinary quotient, the named order-one kernel comparison identifies this with survival in the grouped quotient of residual rank $s-1$. If $v$ is in the ordinary kernel, separation gives some $g$ with $\tau(\ell(g))v$ surviving the first $\Phi^-$ quotient. The embedded $P_{s-1}$ preserves the distinguished character. Pulling back the stabilizer of a representative gives an open subgroup fixing its quotient class. Thus $\Phi^-\tau$ is smooth on $P_{s-1}$ and is nonzero by the surviving class. Apply the induction there and use the named one-step linear quotient comparison to carry the nonzero grouped quotient back to the same residual rank in $P_s$.

At $s=1$, the mirabolic is trivial, the relation space is zero and the grouped quotient has residual rank zero. In general the grouped subgroup at residual rank $n$ is the upper unitriangular subgroup fixing the first $n$ columns of the identity. Its character applies $\psi$ to the sum of entries $(i,i+1)$ for $n+1\le i\le s-1$ in one-based indices. The induction gives a nonzero quotient for some $0\le n\le s-1$. For a nonzero smooth $G_s$-module with $s>0$, restriction to $P_s$ keeps the same carrier. The named iterated-to-grouped comparison then gives $D_{s-n}\ne0$. The largest admissible order exists because the orders are finite and $D_0$ is the identity. The highest-product theorem uses this positive order in choosing its highest orders. Its common twist and subsequent smaller-rank irreducibility argument take those orders as input. [Source declarations](#small-box-kernel-separation-supply)

**Classical antecedent and reading status.** Bernstein–Zelevinsky's 1976 account identifies radical characters with rows and their two Levi orbits in §§5.3–5.4. Under the Fourier sheaf model, §5.10 identifies $R_{\chi_a}$ with the sections vanishing at $a$. A section with zero germs everywhere is zero, giving the same separation implication by row transport. Proposition 5.12(d) gives the unnormalized mirabolic exact sequence. Part (e) characterizes vanishing of the entire first twisted quotient. The 1977 normalization in §3.2(e) gives the same exact sequence with modulus factors, and §3.5 gives the derivative filtration and hence positive-order existence. The finite-box proof follows A2 and makes the two levels and the annihilator explicit. [Bernstein–Zelevinsky 1976, pp. 44–48](https://www.uni-muenster.de/imperia/md/content/theoretische_mathematik/topologie/bernstein-zelevinsky.pdf) · [Bernstein–Zelevinsky I, §§1.2, 1.8, 3.1–3.5](https://www.numdam.org/item/10.24033/asens.1333/)

Local R3 covers the A2 separation, finite character sums and small-box averaging bodies at the author reading level. The quotient comparisons are named inputs. The exposition and examples are the book's and the A2 formalization is Alpöge and Claude's. A Lean kernel replay and Main reachability for this exact path remain to be checked. The existing community checks are recorded separately in the [contribution ledger](../CONTRIBUTIONS.md), and peer review remains open.


#### 7.4.3.18 From successive mirabolic quotients to one grouped derivative

The induction in §7.4.3.17 can find a nonzero class in a smaller mirabolic representation after taking one twisted quotient. To use that class at the original rank, we need to know which relations it satisfies on the original space. The last column and the upper-left block of a unipotent matrix give a way to answer this question. They also give a map that can be evaluated on the very vector used to witness nonvanishing.

**First example. The two branches on the affine mirabolic [Expository].** Let $F=\mathbb Q_2$, let $\mathcal O=\mathbb Z_2$, and take $\psi(x)=\exp(2\pi\mathrm i\{x\}_2)$, where $\{x\}_2$ is the finite negative-power part of $x$. In particular $\psi(1/2)=-1$ and $\psi$ is trivial on $\mathcal O$. On $W=C_c^\infty(F^\times)$, the locally constant compactly supported complex functions, let the matrix with first row $(a,y)$ and last row $(0,1)$ act by
$$
 (\rho(a,y)f)(z)=\psi(zy) f(za).
$$
Multiplying two such operators gives $\rho(ab,y+at)$ for the matrices $(a,y)$ and $(b,t)$. Each function is fixed by all $a$ in a sufficiently small open subgroup of $\mathcal O^\times$ and all $y$ in a sufficiently small open additive ball. For the first assertion, cover the compact support by finitely many constancy neighborhoods and use the continuity of multiplication. For the second, use boundedness of the support. These conditions give an open subgroup of the mirabolic in the stabilizer.

On the ordinary quotient each function dies. For every $z\ne0$, choose $y$ with $zy=1/2$. On a neighborhood of $z$ we have $\psi(zy)=-1$, so the restriction $f_0$ of $f$ to a compact open set there equals $-\tfrac12(\rho(1,y)-1)f_0$. A finite disjoint partition of the support into such sets gives the claim. For the twisted quotient, evaluation at $1$ kills every generator $(\rho(1,y)-\psi(y))f$. A function in the kernel vanishes near $1$. At every point of its compact support choose $y$ with $(z-1)y=1/2$. On a compact open neighborhood the coefficient $\psi(zy)-\psi(y)$ is $-2\psi(y)$, so division by that scalar expresses the piece as a relation. The same finite partition shows that evaluation has exactly the required kernel. The function $1_{1+2\mathcal O}$ evaluates to $1$, giving a nonzero class. Since the rank-one mirabolic is trivial, the following ordinary step leaves the line unchanged. Thus the two derivatives of $W$ are $D_1(W)=0$ and $D_2(W)=\mathbb C$. On $\mathbb C\oplus W$, with the first summand trivial, both branches are nonzero. The ordinary quotient is the first line, and the twisted quotient is the second. In the twisted branch $y=1/2$ gives the relation $2v$ on the first line. The two surviving classes can therefore be tracked by their original representatives.

**Conventions.** Use one-based rows and columns. Write $G_d=\mathrm{GL}_d(F)$, $G_0=\{1\}$, and $P_d\subset G_d$ for the group fixing the last row $e_d=(0,\ldots,0,1)$ by right multiplication. Write $U_d$ for its last-column subgroup. For $x\in F^{d-1}$ a column and $A\in G_{d-1}$, the matrices
$$
 u_d(x)=\begin{pmatrix}I&x\\0&1\end{pmatrix},
 \qquad \iota_d(A)=\operatorname{diag}(A,1)
$$
give the unique factorization $u_d(x)\iota_d(A)$ of a mirabolic element. Projection to $A$ is a homomorphism with kernel $U_d$. Thus $U_d$ is normal in $P_d$ and $\iota_d(A)u_d(x)\iota_d(A)^{-1}=u_d(Ax)$. At $d=1$ take $U_1=P_1=\{1\}$. For $d\ge2$, the first twisted step uses $\alpha_d(u_d(x))=\psi(x_{d-1})$. An embedded $p\in P_{d-1}$ preserves this character because $e_{d-1}p=e_{d-1}$. This is the action of a row on a column. In particular the relevant entry is $(d-1,d)$.

For $0\le n<d$, let $H_{d,n}$ be the upper unitriangular matrices in $G_d$ whose first $n$ columns are the corresponding identity columns. Set
$$
 \theta_{d,n}(h)=\psi\left(\sum_{i=n+1}^{d-1}h_{i,i+1}\right).
$$
The first superdiagonal entries of a product of upper unitriangular matrices are the sums of the corresponding entries, so this is a character. In A2, $P_d$, $U_d$, $H_{d,n}$ and $\theta_{d,n}$ are `Mir F (d-1)`, `MirUin F (d-1)`, `derUnipM F (d-1) n` and `derCharM F ψ (d-1) n`. The Lean sum starts with zero-based row $n$. When $n>0$, the entry $(n,n+1)$ in one-based notation is excluded even when it is free to vary.

For a complex representation $(\rho,V)$ of a group containing $N$ and a character $\theta:N\to\mathbb C^\times$, set
$$
 R_\rho(N,\theta)=\operatorname{span}_{\mathbb C}\{\rho(u)v-\theta(u)v:u\in N,\ v\in V\},
 \qquad Q_\rho(N,\theta)=V/R_\rho(N,\theta).
$$
These are `twKer` and `TwJacquet`. In $Q_\rho(N,\theta)$ the action of $u$ on a class is multiplication by $\theta(u)$. We use $\Phi^-$ for the unnormalized quotient by $(U_d,\alpha_d)$ with the embedded $P_{d-1}$ action, and $\Psi^-$ for the ordinary quotient by $(U_d,1)$ with the embedded $G_{d-1}$ action. This is the convention of `phiMinus` and `psiMinus`. The algebra below works for any circle-valued additive character $\psi$ on a nonarchimedean local field and any complex mirabolic representation. Smoothness and a continuous nontrivial $\psi$ enter the nonvanishing application.

**Lemma (Relations for a quotient taken in stages) [Lean, read].** Let $N_1\subset G$, let $s:M\to G$ be a group homomorphism whose image normalizes $N_1$ and preserves its character $\theta_1$, and set $q:V\to V/R_1$ with $R_1=R_\rho(N_1,\theta_1)$. Let $N_2\subset M$, with character $\theta_2$. Suppose that the subgroup $N\subset G$ consists of all $u_1s(a)$ for $u_1\in N_1$, $a\in N_2$, and that its character $\theta$ restricts to $\theta_1$ on $N_1$ and pulls back by $s$ to $\theta_2$ on $N_2$. Let $R=R_\rho(N,\theta)$ and let $R_2$ be the space of $(N_2,\theta_2)$ relations on $V/R_1$ under the descended $M$ action. Then $R_1\subseteq R$, $R_2=q(R)$ and $R=q^{-1}(R_2)$.

*Proof.* For $b\in M$, applying $\rho(s(b))$ to a generator for $u\in N_1$ gives the generator for $s(b)us(b)^{-1}$ at $\rho(s(b))v$, with the coefficient unchanged by character preservation. Therefore $b\cdot q(v)=q(\rho(s(b))v)$ is well-defined and defines an action. The restrictions of $\theta$ give $R_1\subseteq R$. For $a\in N_2$, lift a representative of a vector of $V/R_1$ to $v$. Its relation lifts to the original generator $\rho(s(a))v-\theta(s(a))v\in R$. This proves $R_2\subseteq q(R)$. In the other direction, for $u=u_1s(a)$ a generator of $R$ splits as
$$
 \rho(u)v-\theta(u)v=
 (\rho(u_1)-\theta_1(u_1))\rho(s(a))v+
 \theta_1(u_1)(\rho(s(a))v-\theta_2(a)v).
$$
The first term dies under $q$ and the second maps into $R_2$. Hence $q(R)\subseteq R_2$. Finally, if $q(v)\in R_2$, take $w\in R$ with $q(w)=q(v)$. Then $v-w\in R_1\subseteq R$, so $v\in R$, as required.

The third isomorphism theorem now has the concrete arrows
$$
 (q(v)+R_2)\longmapsto v+R,qquad v+R\longmapsto q(v)+R_2.
$$
Two original vectors give the same iterated class exactly when their difference lies in $q^{-1}(R_2)=R$. This covers both changes of a lift at the intermediate step and changes of a representative at the final step. The arrows are linear since both quotient maps are linear and surjective, and their two compositions fix every class. A2 first proves the two containments in `twKer_twAct_eq_map` and then composes Mathlib's `quotEquivOfEq` and `quotientQuotientEquivQuotient` in `twJacquet_twAct_equiv`. $\square$

**Theorem (Order one, one step, and all positive orders) [Lean, read].** Let $d=n+j+1$ with $n,j\ge0$, and let $\tau$ be any complex representation of $P_d$. The order-$j+1$ derivative $D_{j+1}(\tau)=\Psi^-(\Phi^-)^j(\tau)$ and $Q_\tau(H_{d,n},\theta_{d,n})$ are canonically linearly isomorphic. The arrows take a successive class of $v$ to the grouped class of $v$ and back. They intertwine $G_n$ acting through $g\mapsto \operatorname{diag}(g,I_{d-n})$ on the grouped quotient. Consequently they intertwine the same further determinant twist on both sides.

*Proof of order one.* In $H_{d,d-1}$ all entries outside the last column are prescribed. Its free entries are precisely the coordinates of $x$ in $u_d(x)$, and $\theta_{d,d-1}=1$ by the empty sum. Each generator of $R_\tau(U_d,1)$ is therefore a generator of $R_\tau(H_{d,d-1},\theta_{d,d-1})$ and vice versa, including at $d=1$. The identity on representatives gives the maps in both directions, and both actions use $\iota_d$.

*Proof of one step.* For $d\ge2$ and $0\le n\le d-2$, projection to the upper-left block restricts to a map $H_{d,n}\to H_{d-1,n}$. A projected matrix still has its first $n$ columns fixed and its last row is the last standard row because it is upper unitriangular. Conversely $u_d(x)\iota_d(h')$ is in $H_{d,n}$ for every $x$ and $h'\in H_{d-1,n}$. Multiplying the two blocks shows that the product has top-right column $x$ and upper-left block $h'$. Thus the restricted projection is split with kernel $U_d$ and every element has precisely this factorization. On $U_d$ the grouped character is $\alpha_d$, since the only adjacent entry that can contribute is $(d-1,d)$ and $n\le d-2$. On $\iota_d(H_{d-1,n})$ the last-column contribution is zero, and all earlier entries occur at the same indices. The restriction is $\theta_{d-1,n}$. The lemma applies with $M=P_{d-1}$ and $s=\iota_d|_{P_{d-1}}$. It gives the two inverse maps
$$
 Q_{\Phi^-\tau}(H_{d-1,n},\theta_{d-1,n})
 \ \simeq\ Q_\tau(H_{d,n},\theta_{d,n})
$$
on classes of the same vector. The argument uses the actual action of $H_{d-1,n}$ after the first quotient.

For equivariance, on any $H_{r,n}$ with $r>n$, the matrix $\ell_r(g)=\operatorname{diag}(g,I_{r-n})$ for $g\in G_n$ normalizes the subgroup. In blocks of sizes $n,r-n$, it sends $\left(\begin{smallmatrix}I_n&B\\0&C\end{smallmatrix}\right)$ to $\left(\begin{smallmatrix}I_n&gB\\0&C\end{smallmatrix}\right)$. The character uses entries of $C$ alone, so it is preserved. The first quotient uses the same lift of $\ell_{d-1}(g)$ as $\ell_d(g)$, and the only remaining actions are by those embedded matrices on classes. Acting first and comparing gives the class of $\tau(\ell_d(g))v$, just as comparing first and acting does. This also handles $G_0$.

*Proof of iteration.* Set $V_0=V$ and let $v_i$ denote the image of $v$ after the first $i$ twisted steps. Here $v_{i+1}$ is the last-column quotient of $v_i$ in rank $d-i$. After $j$ steps the rank is $n+1$, and the last map is ordinary. At $j=0$ use the order-one map. At $j>0$ first apply the comparison for $j-1$ to $\Phi^-\tau$. It sends the final class of $v_j$ to the grouped class of $v_1$ in rank $d-1$. Now use the one-step map to send that class to the grouped class of $v$. Reverse these two arrows to obtain the inverse. Surjectivity of all the quotient maps and the preceding representative test apply at each step. This is the induction in `iterPhi_twJacquet_equiv`, which composes the smaller comparison and the one-step map in that order. Each map is equivariant for the indicated lifts of $G_n$, so the composite is equivariant. The same induction with an arbitrary grouped quotient $Q(H_{r,b},\theta_{r,b})$ at the end, $0\le b<r$, begins with the identity instead of the order-one comparison. This is `iterPhi_derUnip` and compares $j$ twisted steps followed by that grouped quotient with $Q(H_{r+j,b},\theta_{r+j,b})$. Its action check uses $\ell_r(G_b)$.

For smooth $\tau$, a class of $v$ is fixed by the preimage of the open stabilizer of $v$ under the appropriate continuous block embedding. This also applies at every intermediate stage and makes all the stated actions smooth. $\square$

**Modulus and scalar matrices.** Write $\nu(g)=|\det g|_F$. The last-column action $x\mapsto Ax$ has modulus $\nu(A)$, as follows by elementary row operations and scaling the coordinates of additive Haar measure. The normalized Bernstein–Zelevinsky functors multiply the actions of the bare functors by $\nu^{-1/2}$. A determinant twist on the incoming representation is trivial on every relation subgroup here, since its determinant is one. It therefore leaves the generators unchanged. On a lift $\operatorname{diag}(g,I)$ it restricts to the same power of $\nu(g)$. Thus $j$ normalized twisted steps and one normalized ordinary step give the grouped action times $\nu^{-(j+1)/2}$. This also agrees with the modulus of $G_n$ on $H_{d,n}$. In the block formula above, the $d-n$ columns of $B$ are multiplied independently by $g$ and $C$ is unchanged. Product additive measure in the upper-unitriangular coordinates of $C$ and the entries of $B$ is Haar measure. Left translation acts there by triangular affine maps with diagonal one in the $C$ coordinates and translations in $B$ at each fixed $C$. The resulting modulus is $\nu(g)^{d-n}$. In particular for $z_n(a)=aI_n$ the normalized action is $|a|_F^{-n(j+1)/2}$ times the bare matrix action. The shifted convention of §7.4.3.16 uses the factor $\nu^{-j/2}$ relative to the bare derivative. For $n=0$ the determinant is one, and order zero for a $G_d$ representation is the original module. In A2, `dN` uses `psiN` after `iterN`, so its final ordinary step also contributes the inverse half modulus. It has the full factor $\nu^{-(j+1)/2}$.

**Second example. Two twisted steps with a surviving Levi [Expository].** We describe a smooth model for the hand calculation. If $L$ is a smooth $P_b$-module, let $E_b(L)$ consist of locally constant functions $f:G_b\to L$ with $f(pg)=p f(g)$ and compact support modulo $P_b$. Two matrices lie in the same left coset of $P_b$ exactly when their last rows agree. The nonzero row $e_b g$ therefore parametrizes the coset of $g$. Use the action

$$
 (\rho(A,x)f)(g)=\psi(e_b g x)f(gA),\qquad (A,x)\in P_{b+1}.
$$

The formula respects covariance and support, and the two operators multiply by the rule $(A,x)(B,y)=(AB,x+Ay)$. On the patch where a fixed coordinate of a row is nonzero there is a continuous choice of matrix with that last row, obtained by filling the first $b-1$ rows with the other coordinate rows. Near $e_b$ we may take $s(z)$ to be the identity with its last row replaced by $z$. A compact support can be covered by finitely many compact open pieces with these sections. The lifted support is therefore covered by $P_b K$ with $K$ compact. Local constancy gives a compact open subgroup of $G_b$ which fixes $f$ by right translation. Indeed cover $K$ by finitely many right cosets of compact open subgroups on which $f$ is constant and intersect the subgroups. The union of the chosen cosets is stable under the intersection. Its left $P_b$-saturation contains the support and is also right invariant. Covariance extends invariance from the cosets to this saturation, and the function is zero on its right-invariant complement. Boundedness of the support in row coordinates makes $\psi(e_b g x)=1$ there for all $x$ in a sufficiently small ball. These two stabilizer conditions give smoothness.

Evaluation at $1$ identifies $\Phi^-E_b(L)$ with $L$. The multiplier on $u_{b+1}(x)$ at $1$ is $\psi(e_b x)$, and for $A\in P_b$ the value of the translated function at $1$ is $f(A)=A f(1)$. Every $w\in L$ is the evaluation of the section supported over $e_b+2\mathcal O^b$ with value $w$ on $s(z)$. The rule $f(ps(z))=p w$ is well-defined by uniqueness of $p$ and is locally constant by smoothness of $w$. A function with zero evaluation vanishes on a row neighborhood of $e_b$. On its remaining compact support each row $z$ admits a column $x$ with $(z-e_b)x=1/2$. On a compact open neighborhood the relation coefficient is $-2\psi(e_b x)$, so every piece is a relation by division. For ordinary coinvariants the same argument uses $zx=1/2$ everywhere on the support and coefficient $-2$. Cutting the compact support into finitely many disjoint compact open pieces proves that $\Psi^-E_b(L)=0$.

Take $L=\mathbb C$ on $P_2$ via the character $\eta(a)=(-1)^{v_2(a)}$ on its upper-left entry $a$. Let $V=E_3(E_2(L))$ on $P_4$. Define $f_2$ over $e_2+2\mathcal O^2$ by $f_2(s(z))=1$, and $f_3$ over $e_3+2\mathcal O^3$ by $f_3(s(z))=f_2$, both zero off their indicated supports. The two evaluation quotients send $f_3$ to $f_2$ and then to $1$. At ranks four and three the ordinary quotients vanish by the preceding calculation. On $L$ the group $U_2$ acts trivially, so the final ordinary quotient is $L$ and another twisted quotient would kill it by the relation $2v$. Thus the only nonzero positive-order derivative is $D_3(V)=\mathbb C$ with $G_1$ acting by $\eta$. Its evaluation on $f_3$ is $1$. The grouped subgroup is $H_{4,1}$ and the character is $\psi(h_{23}+h_{34})$. For instance take a matrix with $h_{12}=1/2$, $h_{23}=1/2$, $h_{34}=0$, $h_{14}=1$, and $h_{13}=h_{24}=0$. Its last-column factor contributes $1$ to the character and its projected block contributes $-1$. The $h_{12}$ coordinate is handled by the final ordinary quotient. The grouped class of $f_3$ therefore survives and this matrix acts on its class by $-1$. The remaining Levi element $2\in G_1$ lifts to $\operatorname{diag}(2,1,1,1)$ and acts by $-1$ as well, since each intermediate lift deletes only a final $1$. At the Levi element $4$ the bare eigenvalue is $1$, the shift $\nu^{-1}$ gives $4$, and the fully normalized action gives $8$. All three evaluations refer to the same carrier class with the indicated actions.

**What the hypotheses protect.** Dropping normalization of the first subgroup by the lifted acting group can destroy the action on the first quotient even for the trivial character. In $E_2(\mathbb C)$ with trivial $P_2$ coefficient, let $N_1=\{u_3((x,0)^t):x\in F\}$ and let $s$ interchange the first two coordinates in the Levi. Evaluation at $1$ annihilates $R_\rho(N_1,1)$ because the row $e_2$ pairs to zero with every such column. Pick a section $f$ supported on a compact open neighborhood of $(1,0)$ with $f(s)=1$, using a local section taking value $s$ at that row. With $u=u_3((1/2,0)^t)$, the vector $(\rho(u)-1)f$ is a relation. After applying $\rho(s)$ its evaluation at $1$ is its old value at $s$, namely $-2$, so it no longer lies in the relation space. The coset of zero would have two different images. The same example uses a subgroup of an actual last-column radical.

Even a normal subgroup requires preservation of the character. In the first example $U_2\triangleleft P_2$ and $t=\operatorname{diag}(2,1)$ normalizes it. With $f=1_{2+4\mathcal O}$ and $u=u_2(1/2)$, the generator $(\rho(u)-\psi(1/2))f$ has zero evaluation at $1$. After $\rho(t)$ its evaluation at $1$ is $(\psi(2/2)-\psi(1/2))f(2)=2$. Hence the full Levi does not act by the representative formula on this twisted quotient. Finally, agreement of restricted characters in the comparison is a separate requirement. Take $N_1=N=U_2$, $N_2=\{1\}$ on $W$, $\theta_1=\psi$ and $\theta=1$. The iterated quotient is the evaluation line and the grouped quotient is zero by the first example. The proposed inverse on the class of $1_{1+2\mathcal O}$ would send the zero class to a nonzero one.

**Production and consumers [Lean, read].** In `ExistsNontrivialDerivative.lean:80–95` the ordinary branch uses the order-one equality of relation spaces at line 95. In the other branch, the separation result of §7.4.3.17 gives a Levi translate with nonzero twisted class at lines 81–87. After smoothness and induction on the smaller mirabolic, the one-step linear map at line 91 carries the resulting nonzero grouped class to the original rank. At rank one the ambient group is trivial. In `LeOfSubsingletonSubQuot.lean:280–290`, `isTop_pos` calls this existence result on the restriction of a smooth nonzero $G_d$-module, writes $d=n+j+1$, and uses the inverse of the all-orders comparison to obtain a nonzero class in the actual order-$j+1$ derivative. This contradicts vanishing at all strictly higher orders if the highest order were zero. The calls at lines 381–382 of `topProd_of` supply positivity for both positive-rank factors in §7.4.3.16. The Leibniz and shifted-highest inputs of that result keep their original hypotheses.

Two other call sites clarify the scope. The more general induction `IsSmoothIterPhi.lean:86–93` is used at lines 103–108 to transport grouped nonvanishing back through a chain with a grouped terminal step. In `SchwartzFunctionsEmbedCuspidalDerivative.lean:110–126`, `dN_equiv` uses `giso_psiG` and `psiG_mtw` to compare carriers after collecting the $j$ twisted steps into the exponent $-j/2$. Its source is `psiN` and its first equivariant map concerns `psiG`, which share a carrier. Hence passing to linear maps forgets the additional $-1/2$ in the source action as well as the collected twist. The last map is `iterPhi_twJacquet_equiv`. The next declaration uses the carrier equivalence for vanishing, with the cuspidal kernel assertion supplied separately.

**Classical source and reading status.** Bernstein and Zelevinsky I §1.8(b) gives the relation quotient and inverse half modulus. Section 1.9(c) identifies the composite of two localizations with localization at the product subgroup and product character when the stages are defined. Sections 3.1–3.2 specialize to the last-row mirabolic, the last-column subgroup and the last-coordinate character, and §3.5 gives the derivative as the ordinary step after the twisted steps. The unnormalized mirabolic conventions and character conventions appear in Bernstein and Zelevinsky's 1976 paper §§5.1–5.6 and 5.11. The present comparison on smooth modules is a specialization of these classical results. A2 implements it by span identities and the third isomorphism theorem. The representative proof also applies to the algebraic carrier comparison at the quantifiers of A2, including the trivial additive character. [Bernstein–Zelevinsky I, pp. 444–445 and 450–452](https://www.numdam.org/item/ASENS_1977_4_10_4_441_0.pdf) · [Bernstein–Zelevinsky 1976, pp. 44–46](https://www.uni-muenster.de/imperia/md/content/theoretische_mathematik/topologie/bernstein-zelevinsky.pdf)

The [mirabolic quotient comparison supply](#mirabolic-quotient-comparison-supply) lists the actual A2 and pinned Mathlib bodies. The local R3 reading is at author level. The equivariance formula for the grouped quotient is proved here on all representatives. The archived comparison declarations return linear equivalences, which suffice for the cited nonvanishing calls. Kernel replay of these declarations, their reachability from the Main proof term, independent audit of this section and peer review are separate statuses.

#### 7.4.3.19 Why normalized Jacquet modules have finite length

**Motivation.** A Bruhat filtration has finitely many cells. The representation attached to one cell can still have many subquotients. In Theorem 7.3z the row modules are Jacquet modules of the original factors, and the expansion requires a finite set of their irreducible classes. In a cuspidally induced representation, particular Jacquet modules have only simple or zero layers. Those modules together detect every strict inclusion in the module whose length we want to bound.

**Example 1. The upper Borel of $\mathrm{GL}_2$.** Let $\nu=|\cdot|_F$ and write $I(\chi_1,\chi_2)$ for normalized induction of two smooth characters. For $t=\operatorname{diag}(a,d)$, conjugation on the radical sends $x\mapsto(a/d)x$, giving $\delta_B(t)=|a/d|_F$. Evaluation at $1$ on the closed cell gives the quotient $\chi_1\boxtimes\chi_2$ after normalized coinvariants. It is onto because a section supported on $BK$ with value $1$ at $1$ exists for a sufficiently small compact open $K$ on whose intersection with $B$ the inducing character times $\delta_B^{1/2}$ is trivial.

On the open cell write $f_x=f(w n(x))$, with $w$ the swap and $n(x)=1+xE_{12}$. Sections vanishing on the closed cell identify with $C_c^\infty(F)$, since they vanish on a neighborhood of the closed point of the compact flag space. Right translation by $n(y)$ changes $f_x$ to $f_{x+y}$. Integration against additive Haar measure gives the coinvariant line. Indeed a compactly supported locally constant function is a finite linear combination of indicators of equal-volume cosets of one compact open additive subgroup. Its integral vanishes exactly when the coefficient sum vanishes, in which case the function is a sum of differences of translates of one indicator. With $\operatorname{vol}(\mathcal O_F)=1$, the indicator of $\mathcal O_F$ maps to $1$. The identity $w n(x)t=(wtw^{-1})w n(dx/a)$ gives the normalized scalar on the integral

$$
\delta_B(t)^{-1/2}\delta_B(wtw^{-1})^{1/2}|a/d|_F\,\chi_1(d)\chi_2(a)=\chi_2(a)\chi_1(d).
$$

Over $\mathbb Q_5$, for the reducible pair $(\nu^{1/2},\nu^{-1/2})$ and $t=\operatorname{diag}(5,1)$, the closed and open characters take values $5^{-1/2}$ and $5^{1/2}$ respectively. Thus the open line is $\chi_2\boxtimes\chi_1$ and the closed quotient is $\chi_1\boxtimes\chi_2$. Exactness gives length two, including when the characters coincide. When they are distinct, an element of the torus separating them has two distinct eigenvalues and its eigenspaces are torus-stable.

Write $\chi_\pm=\mu\nu^{\pm1/2}$ for a smooth character $\mu$ and $\mathrm{St}_\mu=(\mu\circ\det)\mathrm{St}_2$. The composition factors of the original principal series and their Jacquet characters are as follows.

| Ordered inducing pair | Submodule | Quotient | Normalized Jacquet characters of the two factors, in order |
|---|---|---|---|
| $\chi_-,\chi_+$ | $\mu\circ\det$ | $\mathrm{St}_\mu$ | $\chi_-\boxtimes\chi_+$, $\chi_+\boxtimes\chi_-$ |
| $\chi_+,\chi_-$ | $\mathrm{St}_\mu$ | $\mu\circ\det$ | $\chi_+\boxtimes\chi_-$, $\chi_-\boxtimes\chi_+$ |
| $\chi_1/\chi_2\ne\nu^{\pm1}$ | The whole irreducible series | Zero | The two Bruhat characters above for the irreducible series |

For the first row, cancel the common determinant twist. The covariance becomes left $B$-invariance, so the constant functions on the flag space give the trivial line. Its quotient is the Steinberg representation. The second row follows by exact smooth contragredience, which inverts the inducing characters in the same order and reverses the exact sequence. On the determinant line the radical acts trivially and the normalized character is $\delta_B(t)^{-1/2}\mu(ad)$. Subtracting this factor from the length-two list gives the Steinberg character in both rows. The rank-two length and irreducibility assertions use Proposition 1.11, with the Steinberg identification in §§9.1–9.2. [Zelevinsky II, pp. 170, 175, 197–198](https://www.numdam.org/item/ASENS_1980_4_13_2_165_0.pdf)

**Example 2. The $(2,1)$ parabolic of $\mathrm{GL}_3$.** Let $P$ have Levi $\mathrm{GL}_2(F)\times F^\times$ and radical written as columns $x\in F^2$. For $m=(A,d)$ the action is $x\mapsto Axd^{-1}$, giving

$$
\delta_P(A,d)=|\det A|_F|d|_F^{-2},\qquad
\delta_P(A,d)^{-1/2}=|\det A|_F^{-1/2}|d|_F .
$$

Use the principal series $\Pi=i_{B_3}^G(\nu^{1/2}\boxtimes\nu^{-1/2}\boxtimes\nu^3)$. Its induction space contains the spherical section with value $1$ at the identity, defined by covariance on $B_3\mathrm{GL}_3(\mathcal O_F)=G$. The inducing characters and modulus are trivial on diagonal units. The length is two by Zelevinsky II, §2.3, since the characters are distinct and there is one pair of the form $\{\rho,\nu\rho\}$. Inducing the rank-two exact sequence in stages gives a submodule $\mathrm{St}_2\times\nu^3$ and quotient $\mathbf 1_{\mathrm{GL}_2}\times\nu^3$, where $\times$ denotes normalized parabolic induction. Both are nonzero, since each has a section on a small open tube with any chosen nonzero value at $1$. Since their extension has length two, each is irreducible.

There are three size matrices for $(1,1,1)$ against $(2,1)$. The row indexed by $h$ is $(0,1)$ and each other row is $(1,0)$. This exhausts the matrices since column two sums to one. Row Jacquet operations are identities on $\mathrm{GL}_1$, and the factors in column one keep their original order. Normalized column induction gives the following composition factors.

| Row sent to the singleton | Normalized cell on $\mathrm{GL}_2\times F^\times$ | Irreducible factors, each of multiplicity one |
|---|---|---|
| $3$ | $I(\nu^{1/2},\nu^{-1/2})\boxtimes\nu^3$ | $\mathrm{St}_2\boxtimes\nu^3$, $\mathbf 1_{\mathrm{GL}_2}\boxtimes\nu^3$ |
| $2$ | $I(\nu^{1/2},\nu^3)\boxtimes\nu^{-1/2}$ | $I(\nu^{1/2},\nu^3)\boxtimes\nu^{-1/2}$ |
| $1$ | $I(\nu^{-1/2},\nu^3)\boxtimes\nu^{1/2}$ | $I(\nu^{-1/2},\nu^3)\boxtimes\nu^{1/2}$ |

The last two first-block differences are $5/2$ and $7/2$, so Example 1 gives irreducibility. The second factor acts by scalars. The three singleton characters distinguish the rows, and the two factors of row $3$ differ already on $\mathrm{GL}_2$. Hence $\ell(r_P\Pi)=4$. The central characters on $(zI_2,d)$ are $\nu^0(z)\nu^3(d)$ for both factors of row $3$, $\nu^{7/2}(z)\nu^{-1/2}(d)$ for row $2$, and $\nu^{5/2}(z)\nu^{1/2}(d)$ for row $1$. Under $r_{B_2\times F^\times}$ row $3$ gives the exponent triples $(1/2,-1/2,3)$ and $(-1/2,1/2,3)$, while rows $2$ and $1$ each give both orders in the first two entries. These are the six permutations of the original exponents. Applying the geometric lemma directly to $P$ against $P$ assigns these factors to the two original constituents of $\Pi$. The diagonal size matrix has rows $(2,0),(0,1)$ and preserves the inducing representation. The other has rows $(1,1),(1,0)$. It takes $r_{B_2}$ of the rank-two input, induces its first character together with $\nu^3$ in the first column, and leaves its second character on the singleton. Thus $r_P(\mathrm{St}_2\times\nu^3)$ has the Steinberg factor of row $3$ and the factor of row $2$, while $r_P(\mathbf 1_{\mathrm{GL}_2}\times\nu^3)$ has the trivial factor of row $3$ and the factor of row $1$. On unnormalized $P$-coinvariants the four factors have the common extra twist $|\det A|_F^{1/2}|d|_F^{-1}$. [Zelevinsky II, §§1.1–1.6 and 2.3](https://www.numdam.org/item/ASENS_1980_4_13_2_165_0.pdf)

**Definitions.** Let $F$ be a non-Archimedean local field with ring of integers $\mathcal O_F$, uniformizer $\varpi$ and residue cardinality $q$, normalized by $|\varpi|_F=q^{-1}$. All representation spaces are complex vector spaces. Smoothness means open vector stabilizers. Finite length means a finite composition series, equivalently both chain conditions on invariant subspaces. Take a finite linearly ordered set $\alpha$, finite sets $m_a$, a finite coordinate set $I$, and a bijection $e:\coprod_{a\in\alpha}m_a\to I$. The label of $i$ is the first coordinate of $e^{-1}(i)$. Write $P_e=M_eU_e$ for the upper block triangular subgroup, $M_e=\prod_a\mathrm{GL}(F^{m_a})$ embedded as block diagonal, and $U_e$ for its radical with identity diagonal blocks. Both $P_e$ and $U_e$ are closed by their entry equations. Empty blocks contribute trivial groups and rank zero is allowed.

For a representation $\pi$ on $V$ set

$$
D_U(V)=\operatorname{span}_{\mathbb C}\{\pi(u)v-v:u\in U,\ v\in V\},\qquad
V_U=V/D_U(V).
$$

Conjugation by $M$ preserves the span. The action $m[v]=[\pi(m)v]$ defines $r_P^u\pi$, and $r_P\pi=\delta_P^{-1/2}r_P^u\pi$. For $d_a=|m_a|$, write $g_a$ for the matrix in the $a$-th factor of a Levi element $g$. The action $X\mapsto g_aXg_b^{-1}$ on an $(a,b)$ radical block contributes $|\det g_a|_F^{d_b}|\det g_b|_F^{-d_a}$. Thus

$$
\delta_P(g)=\prod_a|\det g_a|_F^{\sum_{b>a}d_b-\sum_{b<a}d_b}.
$$

This is the positive automorphism module on the radical, extended to $P$ with value one on the radical. Compact subgroups are in its kernel. The companion definition uses the inverse of $\mathrm{deltaHalf}$ from the determinant formula. GroundTheory uses the inverse positive square root of its parabolic modular character. The comparison of lengths uses the invertibility of both twists. [BZ I, §§1.5, 1.7–1.9, 2.1–2.3](https://www.numdam.org/item/ASENS_1977_4_10_4_441_0.pdf)

For labels $b,d:\{1,\ldots,n\}\to\mathbb N$, say $d$ refines $b$ if $b(i)<b(j)$ implies $d(i)<d(j)$. Write $r_d^b$ for the normalized Jacquet functor inside $M_b$ with radical $N_d=U_d\cap M_b$. Cuspidal here means vanishing of those radical coinvariants for every genuine split inside an old block, with arbitrary subblock orders. BZ I calls this *quasicuspidal* and also requires admissibility for the term *cuspidal*. The archive's full-group embedding supplies the latter separately.

**Lemma 7.4.19a (exactness, stages and detection).** Normalized Jacquet functors in this setting are exact on smooth representations. If $d$ refines $b$, then $r_d^b r_b\pi\simeq r_d\pi$. More generally, let a topological group $H$ act smoothly on $X$, and let $(N_i)_{i\in J}$ be a finite family of subgroups with induced locally compact Hausdorff totally disconnected topology. Suppose each finite subset of each $N_i$ lies in a compact open subgroup of $N_i$. Give each $X_{N_i}$ a representation of a group $L_i$ whose elements act on classes as scalars times translates by elements of $H$. If those representations have finite length and every smooth irreducible subquotient $S$ of $X$ has $S_{N_i}\ne0$ for some $i$, then $X$ has finite length.

*Proof.* For $U_b$, let $s(i)$ count the coordinates with label strictly below $b(i)$ and take $t_e=\operatorname{diag}(\varpi^{-e s(i)})$. Conjugation multiplies an allowed off-diagonal entry $(i,j)$ by $\varpi^{e(s(j)-s(i))}$ with $s(j)-s(i)\ge1$. For any finite subset of the radical, choose $e$ making its entries and the entries of the inverses integral after conjugation. The subset is then in $U_b\cap t_e^{-1}\mathrm{GL}_n(\mathcal O_F)t_e$, compact open in $U_b$ by closedness. Intersecting with the closed Levi gives the property for $N_d$.

For such a subgroup $N$, every finite sum of relations is killed by averaging over one compact open subgroup containing all the group elements used. Conversely $v$ differs from its compact average by a sum of relations, since smoothness makes the orbit a finite coset set and we can divide by its size in $\mathbb C$. Thus an invariant subspace $A\subset V$ satisfies $A\cap D_N(V)=D_N(A)$ by averaging inside $A$. For an exact pair $A\to V\to C$, when a class $[v]$ maps to zero in $C_N$, average $v$ using a subgroup which kills its image in $C$. This gives the same class and lifts from $A$. Surjections stay surjective by lifting representatives. The scalar twist preserves exactness. Intersecting the stabilizer of a representative with the open kernel of the modulus proves output smoothness.

For stages, $U_d=U_b N_d$, with $U_b$ normal. Killing the two sets of relations kills the product relations, and both subgroups lie in $U_d$. The two quotient maps sending the class of $v$ to the class of $v$ are inverse. The first modulus is trivial on $N_d$, and on $M_d$ there is an identity $\delta_d=\delta_b\delta_{P_d\cap M_b}$, since the radical coordinates split into those between and those within the $b$-blocks. This proves normalized equivariance.

For detection, send each submodule $A\subseteq X$ to the tuple of its images in $X_{N_i}$. Each image is stable under $L_i$ by the action formula. Suppose $A\subsetneq B$ and all images agree. For $x\in B\setminus A$ set $C=A+\mathbb C[H]x$. The nonzero cyclic $C/A$ has a simple quotient $S$ by Zorn's lemma, since the union of any chain of proper submodules omits its generator. Exactness identifies $(C/A)_{N_i}$ with the quotient of the images of $C$ and $A$ in $X_{N_i}$, giving zero. Therefore $S_{N_i}=0$ for all $i$, a contradiction. Each strict step increases the sum of the lengths of the images, which is bounded by $\sum_i\ell(X_{N_i})$. A longest strict chain from zero to $X$ is a composition series. This argument includes zero modules and an empty test family. [BZ I, Proposition 1.9 and §2.14](https://www.numdam.org/item/ASENS_1977_4_10_4_441_0.pdf)

**Theorem 7.4.19b (normalized Jacquet finite length).** For every $F,\alpha,(m_a),I,e$ as above and every smooth finite-length complex representation $\pi$ of $\mathrm{GL}(F^I)$, the normalized Jacquet module $r_{P_e}\pi$ is a smooth finite-length representation of $M_e$. Its Jordan–Hölder multiplicities are natural numbers with finite support. **[Lean, read]** for the production bodies in the declaration table.

*Proof on naturally indexed matrices.* Start with labels on $\{1,\ldots,n\}$ and consider four steps.

1. **Embed an irreducible representation into cuspidal induction.** For a simple smooth representation $S$ of the full group, choose a label $c$ maximizing the number of distinct labels with $r_c S\ne0$. Constant labels have trivial radical and the count is at most $n$. Inside $M_b$, start with $d=b$ and maximize over refinements $d$. For a generator $v$ of $S$, its orbit under $K_0=\mathrm{GL}_n(\mathcal O_F)$ is finite by smoothness and compactness. Since $G=P_cK_0$, the classes of the translates in that orbit generate $r_c S$ under $M_c$: a translate by $muk$ has class $[\pi(mk)v]$, a scalar times the normalized translate by $m$ of the class of $\pi(k)v$. Inside $M_b$ the analogous decomposition uses $M_b\cap K_0$ and $P_d\cap M_b$. It follows by projecting a $P_d K_0$ decomposition of an element of $M_b$ to the $b$-Levi, since the compact factor then lies in $P_b$ and its block projection is integral with integral inverse. Iwasawa for arbitrary labels is obtained by sorting them with a permutation in $K_0$.

   A nonzero finitely generated module has a simple quotient $T$: a chain of proper submodules has proper union because a finite generating set contained in the union would lie in one member. Further genuine splits give zero Jacquet modules by maximality, since an internal labelling $c'$ can be encoded by $(1+\max c')c+c'$ while preserving the strict old order. Stages and surjectivity show that $T$ is cuspidal. Normalized Frobenius reciprocity sends the quotient map to a nonzero map into normalized induction of $T$, which is injective. Concretely, evaluation at $1$ factors through the radical quotient and transfers the factor $\delta^{1/2}$ in the induced covariance into $\delta^{-1/2}$ on the quotient. In the other direction a Levi map $h$ gives the section $g\mapsto h([\pi(g)v])$, with right open stabilizer from $v$ and covariance from the quotient action. In the full embedding the archive also invokes admissibility of $T$ from cuspidality. Its finite-length caller discards that field. [BZ I, §§2.3, 2.5](https://www.numdam.org/item/ASENS_1977_4_10_4_441_0.pdf)

2. **Analyze the cells for cuspidal data.** Put $X=i_c^G T$ for smooth irreducible cuspidal $T$. In the normalized geometric lemma a double coset for left $P_c$ and right $P_d$ with representative $w$ gives normalized induction in $M_d$ from $M_d\cap w^{-1}P_cw$ of the transported Jacquet module on $M_c\cap wP_dw^{-1}$. GroundTheory gives a finite filtration with onto cell maps and kernel the preceding term. A $c\circ w$-block meeting more than one $d$-block gives a proper row Jacquet module of $T$, hence a zero cell. If the two partitions agree, both relative radicals are trivial and both relative moduli are one. Evaluation at $1$ identifies the cell with the pullback of $T$ by $m\mapsto wmw^{-1}$, with inverse given by the action on the evaluation vector. That cell is simple.

   If $d$ has the same unordered block sizes as $c$, survival implies equality of the two partitions: containment gives a surjection of their block sets, and their cardinalities agree. Thus $r_d X$ has finite length for all such $d$ by the filtration.

   Conversely, if an irreducible cuspidal $\tau$ is a subquotient of $r_d X$, take the first filtration level whose intersection with a submodule surjecting onto $\tau$ maps nontrivially. That image is all of $\tau$ and the preceding level maps to zero, so $\tau$ is a subquotient of the cell. In a surviving cell the $c\circ w$-blocks lie inside $d$-blocks. If this is strict in a $d$-block $D$, let $R$ be the radical of the proper parabolic in $\mathrm{GL}(F^D)$ defined by that subdivision. In the restriction of $\tau$ to this factor take a nonzero cyclic submodule and a simple quotient $T_0$. All proper radical coinvariants of the restriction vanish by cuspidality, and exactness passes this property to $T_0$. The center of the factor acts on the cell by scalars: each of its elements transports to block scalars on the $c$-blocks and acts by smooth Schur on $T$, with the inducing modulus supplying a scalar. The same character holds on $T_0$. Taking the preimage of the cyclic submodule gives a submodule of the restricted cell surjecting onto $T_0$.

   Use projectivity of a smooth irreducible supercuspidal representation of $\mathrm{GL}(F^D)$ in the smooth category with its **fixed central character**. This yields an embedding of $T_0$ into the restricted cell. Yet every such map is zero: evaluate at an element of the product of the other factors. That element commutes with $R$, and the inducing action of $R$ is trivial because its conjugate is in the inducing radical and the modulus characters are trivial on it. Each evaluation then factors through $(T_0)_R=0$. Right translation by the $D$-factor gives zero at every point. The contradiction forces equality of the partitions. GroundTheory uses the fixed-central-character isotypic complement to pass from the absence of embeddings to the exclusion of a simple subquotient. Its two supplies are projective lifting and injective extension with the same central character. In that proof the isotypic part is the sum of images of intertwiners from $T_0$, and the kernel is the intersection of kernels of intertwiners to $T_0$. The complement identity makes the kernel the whole cell when all maps from $T_0$ vanish. A surjection from a submodule of the kernel would split by projectivity, and the identity on its embedded copy of $T_0$ would extend to the cell by injectivity. Such an extension vanishes on the kernel, a contradiction. The direct lifting argument above reaches the same exclusion. [BZ I, §§2.4, 2.11–2.14](https://www.numdam.org/item/ASENS_1977_4_10_4_441_0.pdf)

3. **Detect length at an arbitrary target $b$.** Put $Y=r_b X$. Use the finite set of tests $d:\{1,\ldots,n\}\to\{0,\ldots,n-1\}$ which refine $b$ and have block partition a permutation of $c$. For every test, $Y_{N_d}$ has the action $r_d^bY\simeq r_d X$, which has finite length by Step 2. The action on representatives is a scalar times translation by the included Levi element.

   For a smooth irreducible subquotient $S$ of $Y$, the relative embedding in Step 1 and Frobenius give a nonzero and hence surjective map $r_{d'}^b S\to\tau$ for some refinement $d'$ and simple cuspidal $\tau$. Exactness and stages make $\tau$ a subquotient of $r_{d'}X$. Step 2 forces $d'$ to have the permutation type of $c$. Replace $d'(i)$ by the number of coordinates with smaller $d'$-label. This is less than $n$, preserves strict order and equality, and thus gives an allowed test $d$ with $N_d=N_{d'}$. The surjection to $\tau$ proves $S_{N_d}\ne0$. Apply Lemma 7.4.19a. If there is no test, then $Y=0$, since any nonzero $Y$ has a simple subquotient by the cyclic argument and this would have produced a test.

4. **Return to the original representation.** Step 1 and exactness embed $r_b\pi$ for irreducible smooth $\pi$ in the finite-length module of Step 3. For arbitrary smooth finite-length $\pi$, its composition factors are smooth and applying $r_b$ gives a filtration with successive quotients their Jacquet modules, some possibly zero. Pull back a composition series from each of those quotients to obtain a finite composition series for $r_b\pi$. This is the induction over the composition series used by the GroundTheory production theorem. [Zelevinsky II, Proposition 1.4](https://www.numdam.org/item/ASENS_1980_4_13_2_165_0.pdf)

*Proof of transport to the companion model.* Choose $\psi:\operatorname{Fin}(|I|)\simeq I$ and $e_0=\psi^{-1}e$. Matrix reindexing sends $g$ to the matrix with entries $g_{\psi^{-1}(i),\psi^{-1}(j)}$. Pullback by this continuous isomorphism preserves smoothness by preimages of stabilizers and preserves the invariant lattice by surjectivity. Take the natural rank in $\alpha$ of the block label of each coordinate. This preserves strict comparisons and, by trichotomy, equality. The lower zero equations and the diagonal identity equations therefore identify the two parabolics and the two radicals. Each Levi tuple embeds in the labelled Levi. Conversely, take the diagonal blocks of a labelled Levi matrix. They are invertible and their embedding reconstructs the matrix. This is the Levi surjection used by the bridge.

Apply the GroundTheory theorem to the pulled-back representation. Undo its inverse square-root twist. Multiplication of each group operator by a nonzero scalar preserves its invariant subspaces in both directions. Pull the resulting action back along the Levi surjection, which also preserves the invariant lattice. On quotient classes send $[v]\mapsto[v]$ from the GroundTheory coinvariants to the companion quotient by the span of the character-$1$ relations. Every source relation belongs to the target span, and the map is onto by representatives. It intertwines the two Levi actions on each $[v]$. Length passes to the quotient. Entrywise reindexing then transports the radical relations and Levi actions from $e_0$ to $e$, with the identity on the Levi tuple. Apply the companion inverse square-root twist. [Pinned declaration and consumer table](#normalized-jacquet-finite-length-supply)

**Remarks.** To test the finite-length hypothesis, take $\bigoplus_{j\ge1}\mathbf 1_G$ with its algebraic direct-sum action. It is smooth, and for the upper Borel of $\mathrm{GL}_2$ its normalized Jacquet module is $\bigoplus_{j\ge1}(\nu^{-1/2}\boxtimes\nu^{1/2})$. The partial sums give a strict infinite chain. For a control on the smooth-category conclusion, take an abstract field embedding $\iota:\mathbb Q_p\hookrightarrow\mathbb C$, obtained by extending an embedding of a transcendence basis to an algebraic extension, and use it on the natural two-dimensional representation of the abstract group. A line invariant under each of the upper and lower elementary unipotents would have to be both of their distinct fixed lines, and the upper radical relation span is exactly the first coordinate line. Before normalization the quotient has character $(a,d)\mapsto\iota(d)$. On $\operatorname{diag}(1,d)$ with $d\in\mathbb Z_p^\times$ the normalized character is still $\iota(d)$, whose kernel there is trivial and fails to be open. This tests smoothness of the result while retaining algebraic length one.

Length measures the number of simple factors. The Steinberg constituent in Example 2 is infinite-dimensional, as disjoint compact open balls give arbitrarily large subspaces of locally constant functions on $\mathbb P^1(F)$ modulo constants. For a nonsplit finite-length example, let $g$ act by the matrix with diagonal entries $1$ and upper entry $v_F(\det g)$. It is smooth. Every unipotent radical acts trivially and the same Jordan action survives with the common normalizing twist. A matrix with determinant $\varpi$ has a nontrivial Jordan block, so the invariant line has no invariant complement. The theorem uses the radical quotient with trivial radical character. The highest mirabolic derivative uses its own nonvanishing and irreducibility arguments.

**Scope of the source reading.** The normalized geometric lemma supplies the cell filtration for smooth complex inducing data. The inner modular comparison is an input to this proof. [§7.4.3.31](#74331-recovering-the-cell-modulus-from-integral-matrices-and-diagonal-powers) reads its diagonal and integral-subgroup producers. The projective and injective steps use `CuspidalSplittingProjective.lean:39–43,195–199` for a smooth irreducible with vanishing proper Jacquet modules and a prescribed scalar central action. The deeper matrix-coefficient step is named. The separate cuspidal admissibility result in `CuspidalAdmissible.lean:271–481` uses Cartan decomposition and contraction at a principal congruence level. In the large-gap case the diagonal conjugation sends the finite family of radical witnesses into the averaging subgroup. In the bounded-gap case removing one scalar per block leaves finitely many exponent lists. The length caller uses the embedding and the cuspidal vanishing and drops the admissibility field. The fixed-vector lift for an admissible input and a compact open subgroup with Iwahori factorization is proved in [§7.4.3.24](#74324-jacquets-lemma-and-admissibility-at-congruence-level). The proof-body reading is author-level local R3. Lean kernel replay, Main proof-term reachability and independent review are pending. [Declaration and consumer table](#normalized-jacquet-finite-length-supply)

**Consumers and attribution.** The Bernstein–Zelevinsky finiteness bundle puts this result in the second of four fields. The cell multiplicity theorem projects that field for each row with the smoothness and finite-length hypotheses of that row. Its finite product $T'$ contains the tuples of row constituent classes. Outside $T'$ some row multiplicity is zero. The inherited exterior-tensor classification reindexes $T'$ by block factors. To obtain finite support of the *output* irreducible classes and natural-number column multiplicities in general, the argument also uses the column finite-length supply of §7.4.3.6.

The classical result with proof is already Zelevinsky II, Proposition 1.4, in the normalization of BZ I. BZ I, §§2.8 and 2.11–2.14, supply the cuspidal induction and detection argument that Zelevinsky combines with the geometric lemma and exactness. This section explains the Lean production by Alpöge and Claude, including its finite labelling family and explicit quotient transport. [Source and attribution record](../sources/SOURCES.md#chapter-7-normalized-jacquet-finite-length)

#### 7.4.3.20 From positive semidefinite forms to the strict lower-derivative bound

A unitary representation has scalar eigenvalues of modulus one at its centre. Its lower derivatives can have quite different scalar moduli, because the derivative is a quotient by unipotent relations and its natural action carries a determinant shift. The strict bound comes from two facts. A higher nonzero derivative forces the ordinary averaging limit at the current level to vanish. A scalar eigenvector at that level has an averaged norm which could fail to decay only if the scalar reached or exceeded the proposed bound.

For a first look, take the normalized principal series $1\times\eta$ of $\mathrm{GL}_2(\mathbb Q_2)$, where $\eta(x)=\mathrm i^{v_2(x)}$. Its first derivative has two one-dimensional graded pieces with scalar values $2^{-1/2}$ and $\mathrm i2^{-1/2}$ at $2I_1$. Its second derivative is a line on $\mathrm{GL}_0$, on which the scalar is $1$. The strict inequality belongs to the first derivative because the second derivative survives. In rank three an order-two lower derivative already involves the nonzero shift $-1/2$. We compute both examples below.

**Derivatives, levels and averages.** Let $F$ be a nonarchimedean local field, with normalized absolute value $a=|z|_F$ on $F^\times$, and let $\psi:F\to S^1$ be any continuous nontrivial additive character. Write $G_r=\mathrm{GL}_r(F)$, $G_0=\{1\}$ and $\nu(g)=|\det g|_F$. Use upper-left embeddings $g\mapsto\operatorname{diag}(g,I)$ and the mirabolic $P_r$ fixing the last row of the identity. For a smooth complex $G_N$-module $(\pi,V)$, $D_i(\pi)$ is the unnormalized derivative. For $i\ge1$ it restricts to $P_N$, takes $i-1$ successive last-column coinvariants with $\psi$ on the bottom coordinate of the column, and then takes ordinary last-column coinvariants. Put $D_0(\pi)=\pi$. The notation $D_i(\pi)(t)$ multiplies the action by $\nu^t$ on the same carrier.

Use zero-based matrix indices. Let $U_b$ be the upper unitriangular subgroup in $G_N$ whose first $b$ columns are those of the identity. Let $K_b$ be the span of $\pi(u)v-\psi(\sum_{r\ge b}u_{r,r+1})v$ for $u\in U_b$ and $v\in V$, with the sum restricted to entries of the matrix. Let $R_b$ use the sum starting at $\max(b-1,0)$ instead. Thus $R_N=0$. The two characters are `derChar` and `lvlChar`. For $i=j+1$, $N=n+i$, the grouped quotient dictionary gives a surjective linear map
$$
q:V\longrightarrow D_i(\pi),\qquad \ker q=K_n,
\qquad q(\pi(\operatorname{diag}(g,I_i))v)=D_i(\pi)(g)q(v).
$$
Here $D_i(\pi)(g)$ denotes the untwisted action. This uses the quotient comparison of §7.4.3.18 with its Levi action. [Grouped derivatives](#74318-from-successive-mirabolic-quotients-to-one-grouped-derivative) In particular $D_i(\pi)=0$ exactly when $K_n=V$, compatibly with the rank identifications. This follows from surjectivity and the kernel identity. The dictionary's map is the composite of the $j$ twisted quotient maps and the final ordinary quotient map.

For $b\le a_0$, $U_{a_0}$ is a subgroup of $U_b$. On $U_{a_0}$ a superdiagonal entry with row index $r<a_0-1$ has column index $r+1<a_0$ and is zero. Any two starting indices less than $a_0$ therefore give the same character on $U_{a_0}$. By inclusion of the spans of the relations, we have
$$
R_{a_0}\subset R_b,\qquad R_{a_0}\subset K_b\quad(b<a_0).
$$
The first inclusion here also allows $b=a_0$. This argument uses the original relation spaces on $V$.

A sesquilinear form is linear in its first variable. Write $\ker B=\{v:B(v,w)=0\text{ for every }w\}$. A positive semidefinite form is Hermitian with real diagonal entries $\ge0$. A level form of weight $s$ at $m$ ($m+2\le N$) is such a form $B$ that kills $R_{m+2}$ in the first variable and satisfies
$$
B(\pi(p)v,\pi(p)w)=|\det p|_F^s B(v,w)\qquad(p\in P_{m+2})
$$
under upper-left embedding. This is `Lvl`. In this mirabolic let $u(x)$, $x\in F^{m+1}$, fill the column of index $m+1$ above its diagonal. For a compact open additive subgroup $A\subset F^{m+1}$, let $P_A$ be the ordinary probability average of $\pi(u(x))$ and $P_{A,\psi}$ the average weighted by $\overline{\psi(x_m)}$. Both are finite sums on each vector. For the twisted average use a common open subgroup of $A$ fixing the vector and in the kernel of the character. The character has open kernel, since a sufficiently small arc about $1$ in $S^1$ contains no nontrivial subgroup and $F$ has a basis of open additive subgroups. Compactness gives finitely many cosets. Refining the subgroup repeats each summand with the same multiplicity, giving the same normalized sum.

The relation `IsAtom` between $B$ and $B_0$ is $B(P_Av,w)\to B_0(v,w)$ for each pair as $A$ increases by inclusion. The relation `IsDens` between $B$ and $B'$ at a fixed compact open additive subgroup $A_0$ is
$$
B'(v,w)=[A:A_0] B(P_{A,\psi}v,w)
$$
for every compact open $A$ containing a sufficiently large $A_1\supset A_0$ depending on $v,w$. The sums of two compact open additive subgroups are compact and open, so one can impose two eventual identities at once.

**The inputs to the assembly.** The following form inputs apply for each such $\psi$, every $m,N$ with $m+2\le N$, every smooth complex $G_N$-module, every real $s$ and every level form $B$ as above. The density, splitting and lifting statements use a compact open additive subgroup $A_0$ of $F^{m+1}$.

| Input | Object or implication |
|---|---|
| `UAtom` | Supplies an atom $B_0$ in the stated limit relation. It is positive semidefinite, is dominated by $B$ on the diagonal, kills $K_{m+1}$ and has determinant covariance of weight $s$ both on the embedded $G_{m+1}$ and on $P_{m+2}$. |
| `UDens` | Supplies a density $B'$ with the stated eventual identities. It is positive semidefinite, kills $R_{m+1}$ and has covariance of weight $s+1$ on $P_{m+1}$. If $B'(v,v)=0$, then $v\in R_{m+1}+\ker B$. |
| `USplit` | For $B_0,B'$ satisfying the two relations with $B$, if the entire diagonal of $B'$ is zero then $B_0=B$. If $B_0=c_0 B$ and some $B'(v,v)\ne0$, then $c_0=0$. |
| `ULift` | Given the density $B'$ and a positive semidefinite $C$ killing $R_{m+1}$, with covariance of weight $s+1$ on $P_{m+1}$ and diagonal dominated by $B'$, supplies a weight-$s$ level form $I$ at $m$, dominated by $B$, with density $C$ at the same $A_0$ and atom zero. |
| `UShell` | For $B$ with atom zero, every $z\in F^\times$ with $a<1$, $c\in\mathbb C$ and $v\in V$ such that $\pi(\operatorname{diag}(zI_{m+1},I))v-cv\in K_{m+1}$ and $v\notin K_{m+1}+\ker B$ satisfy $|c|^2<a^{(m+1)s}$. The proof below gives the local shell estimate. |

The input `ThmB` is the proportionality of mirabolic-invariant forms. For every rank $N\ge1$, a smooth irreducible $\pi$ of $G_N$ with a fixed invariant positive definite Hermitian form $H$ has the following property. Every sesquilinear form invariant under $P_N$ equals $c_0H$ for some $c_0\in\mathbb C$. It is the form interface in the archive.

The input `UEig` applies to every $\psi$ as above, $n,i\ge0$, smooth irreducible $\pi$ of $G_{n+i}$ and real $t$. If a nonzero subquotient $(\sigma,W)$ of $D_i(\pi)(t)$ has scalar character $\omega:F^\times\to\mathbb C^\times$, then for each $z\in F^\times$ the shifted action at $zI_n$ has an eigenvector $x\ne0$ in the whole derivative with eigenvalue $\omega(z)$. A subquotient here comes with an invariant subspace $S$ and a surjective intertwiner $f:S\to W$. The separate interface `UAdm` supplies admissibility of $D_i(\pi)$ for the same smooth irreducible inputs and all $i$. Admissibility consists of smoothness and finite-dimensional fixed spaces for compact open subgroups. The concrete `uEig` uses `uAdm` internally, as follows. Lift $0\ne w\in W$ to $y\in S$. In the untwisted derivative choose a compact open $J$ fixing $y$, and set $E=D_i(\pi)^J$. Centrality makes $E$ stable under $T=D_i(\pi)(t)(zI_n)$, since multiplying an operator by a scalar preserves that stability. On the finite-dimensional space $E\cap S$, $T-\omega(z)$ takes values in $\ker f$. It misses $y$ and so has a nonzero kernel. A vector from this kernel gives the required $x$. The `uAdm` declaration uses ordinary irreducible admissibility at order zero and derivative smoothness and finite length, with irreducible admissibility of the constituents, at positive orders. [§7.4.3.21](#74321-why-mirabolic-derivatives-have-finite-length) proves the finite-length and admissibility steps.

**Lemma (The form at each level) [Lean, read].** Start with $C_0=H$ on $V$, where $H$ is invariant positive definite Hermitian. Make $C_{d+1}$ the density of $C_d$ at the standard lattice $\mathcal O_F^{N-1-d}$ whenever $d+2\le N$. For such $d$, $C_d$ is a level form at $m=N-2-d$ with weight $d$. For every $d+1\le N$,
$$
C_d(v,v)=0\ \Longrightarrow\ v\in R_{N-d}.
$$
If some $C_{d+1}(v,v)\ne0$, the atom of $C_d$ vanishes as a form, assuming `UAtom`, `USplit`, `ULift` and `ThmB` for the original smooth irreducible representation.

*Proof.* The standard lattices are finite products of the compact open unit ball. At $d=0$ the form is positive semidefinite, kills $R_N=0$ and has the required weight-zero covariance. At each successor the density supplies semidefiniteness, annihilation of $R_{N-d-1}$ and covariance on $P_{N-d-1}$ with weight $d+1$. These give the next level whenever that level has a following column. They also apply at $d+1=N-1$. For the diagonal implication the base case is positive definiteness. At the successor `UDens` places a diagonal-zero vector in $R_{N-d-1}+\ker C_d$. An element of $\ker C_d$ has zero diagonal, hence belongs to $R_{N-d}$ by induction, which is included in $R_{N-d-1}$. This proves the implication for all indices stated.

For proportionality, at index $\ell$ with $\ell+1\le N$ consider any semidefinite form $C$ that kills $R_{N-\ell}$, has covariance of weight $\ell$ on $P_{N-\ell}$ and is dominated on the diagonal by $C_\ell$. At $\ell=0$, `ThmB` makes it proportional to $H$. At $\ell=d+1$, `ULift` with parent $C_d$ supplies $I$ with density $C$ and the conditions for the same assertion at $d$. Write $I=c_0C_d$ by induction. For each $v,w$, use one common lattice in the eventual equalities for $I$ and $C_d$. The identical index factor and first-variable linearity give $C(v,w)=c_0 C_{d+1}(v,w)$. This proves the proportionality at every level.

The atom of $C_d$ meets these conditions at $\ell=d$: `UAtom` gives covariance on $P_{N-d}$, diagonal domination and annihilation of $K_{N-d-1}\supset R_{N-d}$. It follows that the atom equals $c_0 C_d$. When a diagonal value of $C_{d+1}$ is nonzero, the second clause of `USplit` gives $c_0=0$. The first clause concerns the separate case in which the entire next diagonal vanishes. $\square$

**Lemma (The strict bound from expanding balls) [Lean, read].** The `UShell` estimate holds with the level, atom and vector hypotheses in the table.

*Proof.* Write $n=m+1$, $g=\operatorname{diag}(zI_n,I)$, $\lambda=a^{ns}>0$ and $L=R_{n+1}$. Let $M$ be the span of $\pi(u(x))y-y$ for $x\in F^n$ and $y\in V$. We have $K_n\subset L+M$ and the column group preserves $L$. Indeed, an element $U\in U_n$ factors as $u(x)U'$ by clearing column $n$ above the diagonal, with $U'\in U_{n+1}$. The character defining $K_n$ agrees on this factorization with the character defining $L$ on $U'$, since it starts at row $n$. The corresponding twisted relation decomposes into a column translate of an $L$-relation and a scalar multiple of an ordinary column difference. Conjugation by $u(x)$ preserves $U_{n+1}$ and its character. It preserves the first $n+1$ columns because $u(x)$ and its inverse carry their span into itself. On superdiagonal entries with row at least $n$, left multiplication changes only earlier rows and right multiplication changes only column $n$. Thus it preserves the relation span $L$. Also $M\subset K_n$ because the derivative character is trivial on $u(x)$.

Write $\pi(g)v=cv+w_1+w_2$ with $w_1\in L$ and $w_2\in M$. Express $w_2$ as a finite sum of column differences with coefficients. Take an integer $b\ge0$ so that $A_\ell=z^{-(\ell+b)}\mathcal O_F^n$ contains all translations in those differences for $\ell\ge0$. Each $P_{A_\ell}$ then kills $w_2$ by permutation of cosets under each translation. These finite sums can use a common stabilizer inside $A_\ell$ for all vectors in each calculation. We have $P_{A_\ell}w_1\in L$. The ordinary average is self-adjoint for $B$ because the column subgroup acts isometrically and inversion permutes the cosets. It is also idempotent because its image is fixed by the whole subgroup being averaged. Consequently
$$
 B(P_{A_\ell}\pi(g)v,\pi(g)v)=|c|^2 B(P_{A_\ell}v,v).
$$
In this expansion the averaged error in the first variable has zero pairing, and the error in the second variable has zero pairing by self-adjointness and Hermitian symmetry.

Since $g u(x)g^{-1}=u(zx)$ and $zA_{\ell+1}=A_\ell$, transporting the finite average gives $P_{A_\ell}\pi(g)=\pi(g)P_{A_{\ell+1}}$. The level covariance then gives $\lambda B(P_{A_{\ell+1}}v,v)$ as another expression for the same value. With $b_\ell=B(P_{A_\ell}v,v)$ we get
$$
\lambda b_{\ell+1}=|c|^2 b_\ell,\qquad
b_\ell=B(P_{A_\ell}v,P_{A_\ell}v)\ge0.
$$
The normalized absolute value condition $a<1$ makes these balls increasing and cofinal among compact open additive subgroups. Each coordinate of a compact subgroup is bounded, so the entire subgroup fits in a sufficiently large ball. The atom-zero condition gives $b_\ell\to0$. If $|c|^2\ge\lambda$ then $b_\ell\ge b_0$ for all $\ell$, so $b_0=0$. Equality in the proposed bound is included: it would make the sequence constant.

For a positive semidefinite form, $B(y,y)=0$ implies $y\in\ker B$. To see this, fix $w$, put $b'=B(y,w)$, $r=B(w,w)\ge0$ and $t=1/(1+r)$. The diagonal at $y-tb'w$ is $(t^2r-2t)|b'|^2$. Its coefficient is strictly negative since $tr<1$. Nonnegativity for every $w$ forces $b'=0$. Apply this to $y=P_{A_0}v$, with $A_0$ here the first ball of the sequence. The vector $v-P_{A_0}v$ is a finite average of ordinary column differences and thus is in $K_n$. This puts $v$ in $K_n+\ker B$, contrary to the vector hypothesis. $\square$

**Theorem (Strict modulus for a positive non-highest derivative) [Lean, read].** Assume the seven inputs `UAtom`, `UDens`, `USplit`, `ULift`, `UShell`, `UEig` and `ThmB` just stated. For every such $F,\psi$, all $n\ge0$, $i\ge1$ and every smooth irreducible unitarisable complex $G_{n+i}$-module $\pi$, suppose there are $n',h'\ge0$ and a rank identification $n+i=n'+h'$ with $h'>i$ and $D_{h'}(\pi)\ne0$. For every nonzero complex representation $(\sigma,W)$ that is a subquotient of $D_i(\pi)((1-i)/2)$ and every homomorphism $\omega:F^\times\to\mathbb C^\times$ satisfying $\sigma(zI_n)=\omega(z)\operatorname{id}_W$ for all $z$, we have
$$
|\omega(z)|<1\qquad (z\in F^\times,\ |z|_F<1).
$$

*Proof.* Write $i=j+1$ and $N=n+i$. The higher order forces $n'<n$, in particular $n\ge1$. Fix a positive definite invariant form $H$ on $\pi$. By the grouped quotient and rank transport, $K_{n'}\ne V$. If all diagonal values of $C_{j+1}$ were zero, the level lemma would put all of $V$ in $R_{N-j-1}=R_n$. Since $R_n\subset K_{n'}$, this would give $K_{n'}=V$. Thus the next density has a nonzero diagonal value. The atom of $C_j$ is zero, and $C_j$ has level $m=n-1$ with weight $j$.

Fix $z$ as in the statement. Set $t=(1-i)/2=-j/2$. Apply `UEig` to obtain a nonzero vector in the shifted derivative of eigenvalue $\omega(z)$, and write it as $q(v)$ by surjectivity. The shift multiplies the scalar action by
$$
d_t=|\det(zI_n)|_F^t=a^{nt}>0.
$$
Thus $c=d_t^{-1}\omega(z)$ is the eigenvalue in the untwisted derivative on the same vector. Equivariance of $q$ gives
$$
\pi(\operatorname{diag}(zI_n,I_i))v-cv\in K_n.
$$
Also $\ker C_j\subset R_{N-j}=R_{n+1}\subset K_n$. For the first inclusion, membership in the left kernel gives zero diagonal, and the level lemma applies. Because $q(v)\ne0$, $v$ is outside $K_n+\ker C_j=K_n$. This uses a containment of kernels and leaves open the possibility of nonzero $K_n$ and of a degenerate $C_j$.

Now `UShell` with $m=n-1$ and $s=j$ gives $|c|^2<a^{nj}$. Since the determinant is $z^n$ and $2nt=-nj$, the factor $d_t$ has squared modulus $a^{-nj}$. Multiplying the strict inequality by this positive factor gives
$$
 |\omega(z)|^2=|c|^2 a^{-nj}<a^{nj}a^{-nj}=1.
$$
The nonnegative modulus is therefore strictly less than one. $\square$

**Two calculations on actual representations [Expository].** Use $F=\mathbb Q_2$, $z=2$, $a=1/2$, and $\psi(x)=\exp(2\pi\mathrm i\,\{x\}_2)$ where $\{x\}_2$ is the finite negative-power part of the dyadic expansion modulo integers. Then $\psi(1/2)=-1$. Set $\chi_e(x)=\mathrm i^{e v_2(x)}$. Each $\chi_e$ is a smooth unitary line. For a product of such characters in rank $r$, normalized Borel induction gives a smooth module with covariance $\delta_B^{1/2}\prod_k\chi_{e_k}(a_k)$ on diagonal $(a_1,\ldots,a_r)$. It has a section taking value $1$ at the identity, obtained by extending the covariance on $BK$ with right-$K$ invariance for $K=G_r(\mathbb Z_2)$. This is well-defined because the multiplier is trivial on $B\cap K$ and $BK=G_r$ by Iwasawa decomposition. The normalized unitary induction form is the integral of $f(k)\overline{h(k)}$ over $K$ with total mass one. The product of two section values has covariance $\delta_B$ because the inducing character is unitary. The quotient integration formula makes the integral of such a density over the space of left $B$-cosets invariant under right translation. Positivity is strict for a nonzero smooth section, since its restriction to $K$ is nonzero on an open set. Zelevinsky's singleton-segment criterion gives irreducibility when no ratio of two inducing characters equals $|\cdot|_F$ or $|\cdot|_F^{-1}$, as is the case for the unitary phase characters below. [Zelevinsky II, §4.2](https://www.numdam.org/item/10.24033/asens.1379/)

Each rank-one factor has $D_0=\chi_e$ and $D_1=\mathbb C$ on the trivial group, since its mirabolic and unipotent radical are trivial. Apply the Leibniz filtration of the product in the unnormalized derivative convention. For an order-$i$ derivative of the $r$ factors the graded pieces correspond to deleting $i$ distinct characters. Each remaining block carries a twist of exponent $i/2$. This follows by induction from the binary cross twists: if the last factor is deleted, every earlier surviving factor picks up an extra $1/2$, and otherwise the last surviving factor picks up $i/2$ while the earlier surviving factors keep their previous $i/2$. In passing from an earlier filtration to a binary layer with the last factor, normalized parabolic induction is exact and induction in stages gives the indicated Borel induction. Each piece is nonzero by the same section construction, including empty induction as the line on $G_0$. At $zI_{r-i}$ the parabolic modulus is one. The scalar of the untwisted piece with remaining index set $J$ is $a^{(r-i)i/2}\prod_{k\in J}\chi_{e_k}(z)$. The shift multiplies it by $a^{(r-i)(1-i)/2}$, leaving $a^{(r-i)/2}\prod_{k\in J}\chi_{e_k}(z)$. [Bernstein–Zelevinsky I, §§1.9, 3.5, 4.5, 4.14](https://www.numdam.org/item/10.24033/asens.1333/)

- **Rank two, $1\times\chi_1$.** Order zero has scalar $\mathrm i$ at $2I_2$. At order one $n=1$, $j=t=0$. The two pieces on $G_1$ have characters $\nu^{1/2}$ and $\nu^{1/2}\chi_1$. Their scalars at $2$ are $1/\sqrt2$ and $\mathrm i/\sqrt2$. Their squared moduli are $1/2<1=a^{nj}$. At order two there is a single nonzero quotient, the whole line on $G_0$. Its shift is trivial on that group and the scalar is $1$. This proves that order one is non-highest and order two is highest, with the empty determinant equal to one.
- **Rank three, $1\times\chi_1\times\chi_2$.** Order zero has scalar $-\mathrm i$ at $2I_3$. At order one the remaining pairs $(0,1),(0,2),(1,2)$ of character exponents give central values $\mathrm i/2,-1/2,-\mathrm i/2$ at $2I_2$. Their shift is zero and their squared moduli are $1/4<1$. At order two there are three lines on $G_1$. For the remaining exponents $0,1,2$, the unshifted values $c$ at $2$ are $1/2,\mathrm i/2,-1/2$. Thus $|c|^2=1/4<1/2=a^{nj}$ with $n=j=1$. Here $t=-1/2$, $d_t=\sqrt2$, so the shifted values are $1/\sqrt2,\mathrm i/\sqrt2,-1/\sqrt2$, and their squared moduli are $1/2<1$. Reversing the shift would give squared moduli $1/8$ and would fail to give the normalized values. At order three there is exactly one nonzero piece, the line on $G_0$ with scalar $1$. Both lower orders have a higher nonzero derivative.

Each piece in these calculations is a genuine nonzero subquotient with a central character on all $F^\times$. At the specified $z$, the scalars in a given positive order are distinct whenever there is more than one piece. If $T$ is the scalar-matrix action and the graded scalars are $c_1,\ldots,c_d$, the filtration gives $\prod_k(T-c_k)=0$. For a lift of a nonzero class in the $c_k$ piece, applying $\prod_{\ell\ne k}(T-c_\ell)/(c_k-c_\ell)$ fixes that class and gives a nonzero $c_k$-eigenvector in the whole derivative. Thus these values also occur on actual eigenvectors before passage to a subquotient.

**What the hypotheses exclude.** For a counterexample to removing positive definiteness, take $\nu^{-1}\times\nu$ on $G_2$ over the same field, with $\nu$ on each rank-one block equal to the absolute value. Its singleton segments are unlinked, since the ratio is $\nu^{-2}$, so the principal series is smooth irreducible. It has a nondegenerate invariant Hermitian form. Indeed, its smooth Hermitian dual is $\nu\times\nu^{-1}$ by the compact-picture pairing of normalized induction, and the two irreducible products are isomorphic by equality of composition factors under exchange. To see the pairing, integrate the product of sections on $K$ with the dual inducing characters. The product transforms by $\delta_B$, and the integral is invariant. Sections in the dual compact picture separate each nonzero section by a compact open patch, so the induced isomorphism with the Hermitian dual yields a nonzero invariant sesquilinear form. At least one of its Hermitian and skew-Hermitian parts (dividing the latter by $\mathrm i$) is nonzero. The radical of that Hermitian form is invariant and is zero by irreducibility. The second derivative is again a nonzero line and the first has a piece $\nu^{-1/2}$, with $|\omega(2)|^2=2$. This also shows that the invariant nondegenerate Hermitian form must be indefinite: on an irreducible representation, any nonzero invariant semidefinite form, after changing sign if necessary, is definite by the diagonal-zero lemma and invariance of the radical. A positive definite form would give the theorem's bound. If the weakening permits a zero positive semidefinite form, this example has that form as well. If one still requires a **nonzero** invariant positive semidefinite form on the irreducible original representation, the radical argument recovers positive definiteness and the conclusion. [Zelevinsky II, §1.9 and Theorem 4.2](https://www.numdam.org/item/10.24033/asens.1379/)

For deletion of original irreducibility take $(1\times\chi_1)\oplus\mathbf 1_{G_2}$ with the direct sum positive definite form. Derivatives preserve this finite direct sum because each successive relation span is the sum of the corresponding spans in the two summands. On the determinant line $\mathbf 1_{G_2}$ the ordinary first quotient retains the line on $G_1$, with modulus $1$ at $2$, while the first twisted step of $D_2$ imposes $v-\psi(1/2)v=2v$ and kills the line. The principal-series summand supplies $D_2\ne0$ for the whole module. Thus order one is below the highest for the whole module and still has the modulus-one subquotient. The projection onto the trivial summand gives an invariant form on the direct sum supported on just that summand, which also shows precisely how mirabolic proportionality fails when its original irreducibility premise is removed.

At order zero the theorem's premise $i\ge1$ fails. The unshifted $D_0$ in the unitary examples has unit central modulus. A separate twist $D_0(1/2)$ would give modulus $a^{r/2}$; the shell proof does not extend to $j=-1$. At residual rank zero with positive order $i=N$, there is no admissible higher $h'$. If the higher-order premise were dropped, the actual highest lines in both examples would give equality. A zero derivative has no nonzero subquotient, even at an order below some surviving one.

**Source and scope.** Bernstein's 1984 criterion gives the classical lower-order conclusion in §§7.2–7.4, pp. 81–83, using smooth irreducibility of the original $G_N$-module, the positive definite invariant form, and homogeneity and finite length for the restricted mirabolic module. His pairing proportionality is Theorem A and §5.3, pp. 73–75; the paper's Theorem B concerns distributions. Section 9.4, pp. 98–100, proves the strict condition by shell integrability: the positive eigenfunction modulo compactly supported terms has a nonzero geometric tail when its eigenvalue modulus is at least one. Here the formal argument uses expanding-ball averages and the zero atom on the same representation. A Bernstein–Zelevinsky normalized derivative contributes $\nu^{-i/2}$ relative to $D_i$ by one inverse half modulus per column quotient. Bernstein then multiplies by $\nu^{1/2}$, giving the shift $(1-i)/2$. His exponent statement is phrased for irreducible subquotients. A nonzero subquotient with a scalar action has the same scalar on a simple quotient of any nonzero cyclic submodule. Such a quotient exists since a chain of proper submodules of a cyclic module has proper union. Taking the preimage of the cyclic submodule under the original subquotient map realizes this simple quotient as a subquotient of the derivative. Thus the classical result already covers the spectral assertion for these subquotients. [Bernstein, Theorem A and §§5, 7, 9](https://www.math.tau.ac.il/~bernstei/Publication_list/publication_texts/Bernstein-P-invar-SLN.pdf) · [Bernstein–Zelevinsky I](https://www.numdam.org/item/10.24033/asens.1333/)

The [source and consumer record](#lower-derivative-form-and-shell-supply) identifies Alpöge and Claude's `derivPos_of` and its local helpers. The `UAdm` argument that `uAsm` passes separately goes to `DerivTop`. The lower branch takes `UEig`, whose concrete producer calls `uAdm` itself. The product proof consumes the resulting `DerivPos` through its factor estimate in the positive non-highest branch. The highest-order modulus and both product assemblies retain their cited scope. The assembly and the local strict shell estimate are author-level R3 readings. The full atom and splitting construction, density and lift construction, derivative admissibility's deeper supplies and the production of `ThmB` retain their named interfaces.

#### 7.4.3.21 Why mirabolic derivatives have finite length

The shell argument of [§7.4.3.20](#74320-from-positive-semidefinite-forms-to-the-strict-lower-derivative-bound) needs a finite-dimensional fixed space in the derivative itself. A derivative can still be infinite-dimensional. To control its fixed spaces, we first control its composition factors. There are two quotients in the argument. The first removes the radical of a two-block parabolic. The second takes a Whittaker quotient on the right block and leaves a representation of the left block.

Consider a normalized principal series of $G_2=\mathrm{GL}_2(F)$ induced from $1$ and a nontrivial unramified quadratic character $\epsilon$. At order one the right block is $G_1$, whose upper unitriangular subgroup is trivial. Both characters can occur on the left, with the half-power from undoing the Jacquet normalization. At order two the left block is $G_0=\{1\}$. Now the right block is the whole $G_2$ and its Whittaker quotient gives a single line. We will compute both orders and then see what changes in rank three.

**Definition.** Put $G_r=\mathrm{GL}_r(F)$ and $\nu_r(g)=|\det g|_F$, with $\nu_0=1$. Fix a continuous nontrivial additive character $\psi$ of a nonarchimedean local field $F$. Write $D_0(\pi)=\pi$. For $i=j+1>0$ and $N=n+i$, define $D_i(\pi)$ on $G_n$ by restricting to the last-row mirabolic of $G_N$, taking $j$ successive last-column coinvariants with $\psi$ on the last free entry, then taking ordinary last-column coinvariants. These quotients carry no modulus twists. This is `derivB ψ i`, whose positive branch uses `deriv k ψ j`. In particular, $j=0$ gives order one.

Let $P$ be the upper parabolic of shape $(n,i)$ with radical $U$. The unnormalized Jacquet module $J_U(\pi)$ is the ordinary coinvariant quotient for $U$, with the action of $M=G_n\times G_i$ through the block diagonal embedding. The normalized action is obtained by multiplying by $\delta_P^{-1/2}$, where $\delta_P(g,h)=\nu_n(g)^i\nu_i(h)^{-n}$. Write $U_i$ for the upper unitriangular subgroup of $G_i$ and $\theta_i(u)=\psi(\sum_{a=1}^{i-1}u_{a,a+1})$. For an $M$-module $Y$ set
$$
 K_\theta(Y)=\operatorname{span}_{\mathbb C}\{Y(1,u)y-\theta_i(u)y:u\in U_i,\ y\in Y\},
 \qquad T(Y)=Y/K_\theta(Y).
$$
The left block acts on $T(Y)$ by $g[y]=[Y(g,1)y]$ because $(g,1)$ commutes with $(1,u)$ and preserves the relations. These data specify `rightUnip`, `rightWhit` and `twAct` with the left inclusion. For $i>1$ the character on $U_i$ is nontrivial. The character on the radical $U$ used to form the first quotient is trivial.

**Lemma (The right-block quotient on a simple factor) [Lean, read].** Assume the named two-block exterior tensor decomposition `LeviTensor.nonempty_equiv_piTensor` and the named Whittaker dimension bound `whitRankIrr`. For smooth irreducible $Y$ on $M$, the quotient $T(Y)$ is zero or smooth irreducible on $G_n$.

*Proof.* The coordinate evaluation map `phi` from the indexed Levi to $M$ is continuous and surjective, with inverse given by filling the two coordinates with $g,h$. Pulling $Y$ back preserves smoothness and preserves exactly its invariant subspaces. Apply the tensor decomposition, which `base` invokes with `BZCuspPair.irrAdm`. This gives smooth irreducibles $(A,\alpha)$ on $G_n$ and $(B,\beta)$ on $G_i$. The equivalence $\Xi:Y\to A\otimes B$ is the Levi equivalence followed by `piFinTwoTensor`. The latter sends the two-coordinate pure tensor to $a\otimes b$. The action on those tensors, extended by linearity, gives
$$
 \Xi Y(g,h)=(\alpha(g)\otimes\beta(h))\Xi.
$$

Let $L$ be the span of $\beta(u)b-\theta_i(u)b$ in $B$. A tensor of $a$ with any such difference is the image under $\Xi$ of a relation in $Y$. This gives $\operatorname{im}(A\otimes L)\subseteq\Xi K_\theta(Y)$. Conversely, expanding $\Xi y$ in pure tensors and applying $1\otimes\beta(u)-\theta_i(u)\operatorname{id}$ puts the right factor of each term in $L$. The two relation spaces coincide.

If $L=B$ this kills the whole tensor product. Otherwise `whitRankIrr` gives $\dim_{\mathbb C}(B/L)=1$. Choose a surjection $\lambda:B\to\mathbb C$ with kernel $L$. The map $a\otimes b\mapsto\lambda(b)a$ is onto $A$ and its kernel is $\operatorname{im}(A\otimes L)$. To see the kernel, take $b_0$ with $\lambda(b_0)=1$ and use $B=L\oplus\mathbb C b_0$. The map descends to a $G_n$-equivariant isomorphism $T(Y)\simeq A$. In `base`, tensor exactness computes the kernel and an injection into $A$ suffices for finite length. The surjectivity just shown identifies the surviving factor as having length one. $\square$

**Lemma (Finite length through the right-block quotient) [Lean, read].** With the same inputs, if $Y$ is a smooth finite-length $M$-module, then $\ell_{G_n}(T(Y))\le\ell_M(Y)$.

*Proof.* For an $M$-intertwiner $f$, the map $T(f)$ sends $[y]$ to $[f(y)]$ since $f$ carries a defining relation to a defining relation. It intertwines the left action. It is surjective if $f$ is surjective, by lifting representatives. Consider $0\to X\xrightarrow{b}Y\xrightarrow{p}Z\to0$. If $[y]\in\ker T(p)$, express $p(y)$ as a finite sum of relations in $Z$. Lift the vector in each relation along $p$ to write $p(y)=p(w)$ with $w\in K_\theta(Y)$. Then $y-w\in\ker p$, so $y-w=b(x)$ and $[y]=T(b)[x]$. The reverse containment follows from $pb=0$. This gives exactness at the middle and surjectivity at the right.

Take a composition series $0=Y_0\subset Y_1\subset\cdots\subset Y_m=Y$. Put $S_a=Y_a/Y_{a-1}$. The preceding argument gives
$$
 0\longrightarrow\operatorname{im}(T(Y_{a-1})\to T(Y_a))
 \longrightarrow T(Y_a)\longrightarrow T(S_a)\longrightarrow0.
$$
A quotient of a finite-length module has at most its length: take the images of a composition series and drop repetitions. An extension has length the sum of the two lengths: lift the series from the quotient and place it above a series for the submodule. Here $S_a$ is smooth as a subquotient and $T(S_a)$ has length at most one by the simple-factor lemma. Induction from $T(0)=0$ proves the bound. The Lean proof `finLen` uses well-founded induction on the upper and lower endpoints of each interval of subrepresentations. Equal endpoints give zero, a cover invokes `base`, and an intermediate endpoint invokes `d_exact` and extension of finite length. It then passes from the top-over-bottom subquotient to $Y$ by a surjection. $\square$

**Theorem (Length of the iterated derivative and its admissibility) [Lean, read].** Let $\pi$ be a smooth finite-length complex $G_N$-module. Assume the normalized Jacquet finite-length input from [§7.4.3.19](#74319-why-normalized-jacquet-modules-have-finite-length), the named inputs of the simple-factor lemma, and `DerEquiv`, the comparison of the two positive-order quotient constructions. Then $D_i(\pi)$ has finite length on $G_{N-i}$ for every $0\le i\le N$. If all irreducible subquotients of $D_i(\pi)$ are admissible **on $G_{N-i}$**, then $D_i(\pi)$ is admissible there. In the A2 application the original $\pi$ is irreducible and the named irreducible admissibility theorem on $G_{N-i}$ supplies the subquotient hypothesis.

*Proof of finite length.* Order zero is the identity. At positive order put $n=N-i$. The normalized Jacquet module has finite length under its indexed Levi action by the cited input. Undoing the twist multiplies each action operator by a nonzero scalar, preserving the invariant subspaces. Pullback by the surjective isomorphism `leviTwo` from the product group to the indexed Levi also preserves these subspaces. Thus `jacU₂`, the unnormalized Jacquet quotient under $G_n\times G_i$, has finite length. It is smooth because an open stabilizer of a representative pulls back along the continuous block embedding to fix the class. Apply the preceding lemma to get finite length for `derRep`, namely $T(J_U(\pi))$ on $G_n$.

For the last arrow, `derEquiv` compares two surjections from the original carrier $V_\pi$. The first sends $v$ through the mirabolic steps to $D_i(\pi)$. The second sends it through $J_U(\pi)$ and then $T$ to `derRep`. The two kernels are the grouped relation space from [§7.4.3.18](#74318-from-successive-mirabolic-quotients-to-one-grouped-derivative). Its group consists of matrices with diagonal blocks $I_n$ and $u\in U_i$, arbitrary upper-right block and zero lower-left block. Its character is $\theta_i(u)$. On the iterated side the grouped kernel comes from the successive relation spaces and restriction to the mirabolic. On the two-block side, each such matrix factors into the radical and $\operatorname{diag}(I_n,u)$. The relation for a product is the sum of a radical difference on a translated vector and a right-block relation. Conversely, both kinds of relation occur in the grouped space. The unique linear equivalence $E$ sending the first image of each $v$ to the second is $G_n$-equivariant because both actions are induced by $\operatorname{diag}(g,I_i)$. Transport the composition series along $E^{-1}$. This is the direction `E.symm` in `derFin_of`. That declaration uses an irreducible original $\pi$ to obtain length one at the start. The same argument gives the stated finite-length variant. $\square$

*Proof of admissibility.* The derivative is smooth because restriction and each quotient inherit open stabilizers along the continuous inclusions of the residual groups. This is packaged in `isSmooth_deriv`. At zero, smoothness is that of $\pi$.

For the fixed-space argument let $H$ be any topological group and $V$ a smooth finite-length $H$-module whose irreducible subquotients are admissible. For a compact open subgroup $C$ of $H$ and a composition-series step $0\to A\xrightarrow{b}B\xrightarrow{p}S\to0$, the kernel of $B^C\to S^C$ is $b(A^C)$. A fixed vector in the kernel has a unique preimage under $b$, which must be fixed by equivariance and injectivity. Thus, when the two right-hand dimensions are finite,
$$
 \dim B^C=\dim A^C+\dim\operatorname{im}(B^C\to S^C)
       \le \dim A^C+\dim S^C .
$$
Surjectivity on fixed spaces is unnecessary for this bound. Starting from zero proves finiteness for $V^C$.

The actual proof of `AdmFL.isAdmissible_of_hasFiniteLength` views $V$ as a module over $\mathbb C[H]$. Stability under every $h$ is equivalent to stability under their finite linear combinations, giving the submodule correspondence. Group-algebra maps give intertwiners. The induction on finite length passes to a submodule with simple quotient. The submodule's irreducible subquotients are subquotients of $V$ by transitivity, so it inherits the induction hypothesis. The quotient is irreducible by the correspondence and admissible by the stated hypothesis. The proof bounds the fixed space using the kernel argument and retains smoothness as a separate assumption.

In `isAdmissible_derivB`, the group $H$ is $G_n$ at positive order. Every irreducible subquotient inherits [smoothness from the derivative](#74322-smooth-actions-on-twisted-jacquet-quotients), so `irreducibleAdmissibleGL_top` applies to each such module at rank $n$. At order zero the code applies that theorem to the original irreducible representation. This yields `uAdm` for the untwisted derivative. $\square$

**Example 1. A quadratic pair on $G_2(\mathbb Q_3)$ [Expository].** Take the additive character from the finite negative-power part of the $3$-adic expansion, followed by $x\mapsto\exp(2\pi\mathrm i x)$ on $\mathbb Q/\mathbb Z$. Thus $\psi(1/3)$ is a primitive cube root of unity. Set $\epsilon(x)=(-1)^{v_3(x)}$ and $I_2=1\times\epsilon$, using normalized Borel induction. The ratio at $3$ is $-1$, whereas $\nu_1^{\pm1}(3)$ is $1/3$ or $3$. The singleton segments are unlinked, so $D_0(I_2)=I_2$ has length one.

For a principal series in rank $r$, the Bernstein–Zelevinsky normalized derivative is $\partial_i=\nu_{r-i}^{-i/2}D_i$. Each column quotient introduces an inverse half modulus whose restriction to the final block is $\nu_{r-i}^{-1/2}$. The normalized Leibniz filtration allocates the derivative order across the inducing factors. Each rank-one character has order zero equal to itself and order one equal to $\mathbb C$ on $G_0$, since its mirabolic and column group are trivial. At order one, allocations $(1,0)$ and $(0,1)$ leave $\epsilon$ and $1$. The factors of $D_1(I_2)$ are $\nu_1^{1/2}\epsilon$ and $\nu_1^{1/2}$, with values $-1/\sqrt3$ and $1/\sqrt3$ at $3$. In the two-block model the normalized $(1,1)$ Jacquet factors are the two permutations. Undoing normalization gives the same half-power on the left, and $U_1=\{1\}$ leaves both factors.

At order two only $(1,1)$ contributes. Its product is one line on $G_0$, with action $1$ at the unique element. The radical for $(0,2)$ is trivial, so this calculation also gives the dimension of the right Whittaker quotient. The lengths are $1,2,1$. [Bernstein–Zelevinsky I, §§2.11–2.12, 3.5, 4.5 and 4.14](https://doi.org/10.24033/asens.1333) · [Zelevinsky II, Theorem 4.2](https://doi.org/10.24033/asens.1379)

**Example 2. Three unramified lines on $G_3(\mathbb Q_5)$ [Expository].** Use the corresponding additive character with $\psi(1/5)=\exp(2\pi\mathrm i/5)$ and set $\eta(x)=\mathrm i^{v_5(x)}$. Put $I_3=1\times\eta\times\eta^2$. Pairwise ratios at $5$ are among $\mathrm i,-1,-\mathrm i$, so the singleton segments are pairwise unlinked and $D_0(I_3)$ has length one. Both examples are actual smooth nonzero inductions. The section taking value $1$ on $\mathrm{GL}_r(\mathcal O_F)$ extends by normalized covariance and Iwasawa decomposition, because the inducing multiplier is trivial on the intersection of the Borel with that compact subgroup.

Apply the normalized Leibniz filtration twice. At order one, delete a single label. The factors of $\nu_2^{-1/2}D_1(I_3)$ are
$$
 \eta\times\eta^2,\qquad 1\times\eta^2,\qquad 1\times\eta.
$$
Each is irreducible by the same unlinked test. For the archive derivative twist by $\nu_2^{1/2}$. At $5I_2$ this twist is $|5^2|_5^{1/2}=1/5$. The central values are $-\mathrm i/5,-1/5,\mathrm i/5$, respectively. The $(2,1)$ Jacquet filtration gives those left pairs with the deleted character on the right, where $U_1$ acts trivially.

At order two, deleting $(1,\eta)$, $(1,\eta^2)$ and $(\eta,\eta^2)$ leaves $\eta^2,\eta,1$, respectively. The twist on the archive derivative is $\nu_1$, giving values $-1/5,\mathrm i/5,1/5$ at $5$. In the $(1,2)$ Jacquet filtration each right block is an irreducible rank-two principal series. Its Whittaker quotient is one-dimensional by the rank-two Leibniz calculation, which at order two only used the two rank-one highest derivatives. Undoing Jacquet normalization gives $\nu_1$ on the left and $\nu_2^{-1/2}$ on the right, which is trivial on $U_2$. To apply the twisted quotient to this filtration one can also use its exactness on smooth modules. If a relation sum lies in a submodule, put its finitely many unipotent elements in a compact open subgroup and average with weight $\theta_i^{-1}$. The average kills each relation in the sum, and a vector killed by the average is itself a sum of relations in its own module, by subtracting its average. Such subgroups exhaust $U_i$, by dilating the integral upper unitriangular group with diagonal powers of a uniformizer. This also explains directly why the three right-block lines survive in the filtration.

At order three, deleting all three labels gives one line on $G_0$, with no twist. The lengths are $1,3,3,1$. These are counts of filtration factors and require no splitting of the derivative. [Bernstein–Zelevinsky I, §§1.8–1.9, 2.11–2.12, 3.5, 4.5 and 4.14](https://doi.org/10.24033/asens.1333) · [Zelevinsky II, Theorem 4.2](https://doi.org/10.24033/asens.1379)

At maximum possible order the target group is trivial, so admissibility means finite complex dimension. That derivative can vanish. On the determinant line $\chi\circ\det$ of $G_2$, order zero is that line and order one is $\chi$ on $G_1$. Order two starts with a twisted step. A column element with $\psi(x)\ne1$ acts by the identity and its relation $(1-\psi(x))v$ kills the line. The lengths are $1,1,0$, so the highest **nonzero** order is one. Orders beyond $N$ are outside the archive's rank-indexed definition.

**What fails without the hypotheses [Expository].** Take $\Pi=\bigoplus_{q\ge0}I_2$ with the diagonal action on the copies. It is smooth because every vector has finite support. At each step the relation space is the direct sum of the individual relation spaces: project each relation onto its components for one inclusion and use a vector supported in one summand for the other. Thus $D_2(\Pi)=\bigoplus_{q\ge0}\mathbb C$ on $G_0$. Its finite partial sums form a strictly increasing chain and its fixed space for $\{1\}$ is infinite-dimensional. Its irreducible subquotients are admissible lines. Smoothness and admissibility of all simple subquotients therefore permit both infinite derivative length and failure of admissibility when finite length is dropped.

For the general admissibility lemma without the simple-subquotient hypothesis, take $V=\bigoplus_{m\in\mathbb Z}\mathbb C e_m$ and the discrete group $H$ generated by $S e_m=e_{m+1}$ and $A e_m=2^m e_m$. Every nonzero invariant subspace has a nonzero finite-support vector. A polynomial in $A$ that is one at a chosen eigenvalue in that vector and zero at its other eigenvalues extracts a multiple of one $e_m$. Powers of $S$ then give every $e_m$. The representation is smooth and has length one, but $\{1\}$ is compact open and fixes all of $V$. Its sole simple factor is inadmissible. The group mixes the coordinate lines of this vector-space direct sum. The irreducible admissibility input for $G_n$ rules out this failure on the groups used in the derivative theorem.

**Return to the shell argument.** In `ExistsEigenOfSubquot.lean:81`, `uEig` calls `uAdm k ψ hc h1 n i π hs hi`. At line 99 it takes the finite-dimensionality of the untwisted compact-open fixed space from the second field of that result. Line 98 uses this space for the shifted scalar operator. This supplies the `UEig` step of [§7.4.3.20](#74320-from-positive-semidefinite-forms-to-the-strict-lower-derivative-bound) for the same derivative and the same residual $G_n$.

The classical inputs come from Bernstein–Zelevinsky's column functors and product filtration, Zelevinsky's Jacquet finite-length and unlinked-segment theorems, and the exterior-tensor and compact fixed-space results in the smooth theory. The [source record](../sources/SOURCES.md#chapter-7-mirabolic-derivative-finite-length-and-admissibility) locates the Alpöge–Claude assembly and its admissibility induction. The deeper Bernstein–Zelevinsky, Levi classification and Whittaker multiplicity supplies retain their named interfaces. The direct arguments have author-level local R3 reading.

#### 7.4.3.22 Smooth actions on twisted Jacquet quotients

A mirabolic derivative removes a column at each step. The column acts on the new vector space by a prescribed scalar character, and the next group must act on that same vector space before we can remove the next column. There are two things to check. A block matrix must carry the relations defining the quotient to relations of the same kind. Then each quotient vector must have an open stabilizer for the new action. The rank-two calculation below illustrates the first check, and the rank-three calculation shows how a stabilizer can grow upon passage to the quotient.

**A first calculation over $\mathbb Q_5$ [Expository].** Put $F=\mathbb Q_5$, $\mathcal O=\mathbb Z_5$ and $\zeta=\exp(2\pi\mathrm i/5)$. Use the additive character $\psi$ obtained by applying $x\mapsto\exp(2\pi\mathrm i x)$ to the finite negative-power part of a $5$-adic expansion modulo $\mathbb Z$. This character has kernel $\mathcal O$ and $\psi(1/5)=\zeta$. In the mirabolic of $\mathrm{GL}_2(F)$ a column with entry $x$ acts on the space $C_c^\infty(F)$ of locally constant compactly supported functions by multiplying $f(t)$ by $\psi(tx)$. The ordinary quotient evaluates at $t=0$ and the quotient for the character $x\mapsto\psi(x)$ evaluates at $t=1$. Indeed every defining relation vanishes at the corresponding point. We prove below that these evaluation maps have exactly the relation spaces as kernels. The Levi element $\operatorname{diag}(2,1)$ acts by $f(t)\mapsto f(2t)$, so it respects evaluation at $0$. At $1$ its effect is evaluation at $2$, and the explicit relation computed below detects the failure of descent.

**Definition (Twisted coinvariants and smoothness) [Lean].** A complex representation $\rho$ of a group $G$ on $V$ is an action by invertible linear maps. For a subgroup $U\le G$ and a character $\theta:U\to\mathbb C^\times$, set
$$
 r_\theta(u,v)=\rho(u)v-\theta(u)v,\qquad
 K_\theta(V)=\operatorname{span}_{\mathbb C}\{r_\theta(u,v):u\in U,\ v\in V\},\qquad
 V_{U,\theta}=V/K_\theta(V).
$$
Write $q(v)=[v]$ for the quotient map. These are algebraic spans and quotients. In particular $q(\rho(u)v)=\theta(u)q(v)$. The case $\theta=1$ gives ordinary coinvariants. For a topological group $G$, smoothness means that $G_v=\{g:\rho(g)v=v\}$ is open for every $v$. The quotient construction uses the topology on the acting groups through this condition.

**Lemma (Descent through a character-preserving homomorphism) [Lean, read].** Let $s:M\to G$ be a group homomorphism. Suppose that for every $m\in M$ and $u\in U$ the element $u'=s(m)us(m)^{-1}$ lies in $U$ and $\theta(u')=\theta(u)$. Then there is a unique $M$-action on $V_{U,\theta}$ making $q$ equivariant for $\rho\circ s$. For an intertwiner $f:V\to W$ of $G$-representations, the induced map of quotients is $M$-equivariant for the same $U,\theta,s$.

*Proof.* Writing $g=s(m)$, the equality $gu=u'g$ and linearity give
$$
 \rho(g)r_\theta(u,v)
 =\rho(u')\rho(g)v-\theta(u')\rho(g)v
 =r_\theta(u',\rho(g)v).
$$
Thus $\rho(g)K_\theta(V)\subseteq K_\theta(V)$. The same inclusion for $m^{-1}$ gives equality. If $[v]=[w]$, then $v-w\in K_\theta(V)$ and $\rho(g)v-\rho(g)w\in K_\theta(V)$. Hence $\bar\rho(m)[v]=[\rho(s(m))v]$ defines a linear map. On each class, $\bar\rho(1)[v]=[v]$ and
$$
 \bar\rho(a)\bar\rho(b)[v]=[\rho(s(a))\rho(s(b))v]
 =[\rho(s(ab))v]=\bar\rho(ab)[v].
$$
In particular the operator for $m^{-1}$ inverts the operator for $m$. Equivariance of $q$ forces the formula on all classes. The span is minimal for imposing the scalar action of $U$: any linear map $L:V\to Z$ with $L(\rho(u)v)=\theta(u)L(v)$ kills every generator and hence factors uniquely through $q$. In the case of $f$, the equation $f(r_\theta(u,v))=r_\theta(u,f(v))$ shows that the rule $[v]\mapsto[f(v)]$ respects representatives. It commutes with the action because $f\rho(s(m))=\rho_W(s(m))f$. $\square$

The generator calculation is `Gwa2.aux4`. The induced linear operator is the quotient map construction `mapQ` in `Gwa2.twAct`. The identity and product checks in `aux6` and `aux8` use surjectivity of the representative map. `DYhc8.conj_invariant_character_mem` and `DYhc8.twAct` give the parallel calculation used for the ordinary step. The ordinary and twisted mirabolic definitions in `GlobalTheory.BZMir` use the same representative formula through their own `twAct`. The map-of-representations argument also explains the well-definedness of the `dMap` input to the right-block length argument in §7.4.3.21. [Pinned formal sources](../sources/SOURCES.md#chapter-7-smooth-actions-on-twisted-jacquet-quotients) · [§7.4.3.21](#74321-why-mirabolic-derivatives-have-finite-length)

**Lemma (Open stabilizers descend) [Lean, read].** Under the descent hypotheses, assume $G$ and $M$ are topological groups, $s$ is continuous and $\rho$ is smooth. Then $\bar\rho$ is smooth.

*Proof.* For any action, its vector stabilizer is a subgroup: the identity fixes the vector, the composition of two fixers fixes it, and if an operator fixes it then so does its inverse. Choose a class $x=[v]$ by surjectivity of $q$. Its representative has open stabilizer $G_v$. The subgroup
$$
 H=s^{-1}(G_v)=\{m:\rho(s(m))v=v\}
$$
is open by continuity. If $m\in H$, then $\bar\rho(m)x=q(\rho(s(m))v)=x$. Thus $H\le M_x$. For each $a\in M_x$ the left translate $aH$ is open because left translation is a homeomorphism with inverse translation by $a^{-1}$. The union of these translates is $M_x$, so $M_x$ is open. The same argument works with any open identity neighborhood contained in a stabilizer: translate the neighborhood by each element of the stabilizer. $\square$

In `Gwa2.isSmooth_twAct` the preimage of $G_v$ is first regarded as a neighborhood of the identity, and `isOpen_fixer` proves openness of the whole subgroup. `DYhc8.main` repeats this with $s$ equal to the Levi inclusion and uses `isOpen_fixed`. The direct `vecStab` definition in `VectorStabilizer.lean` packages the subgroup check and supplies the wrapper in `SmoothPhiMinus.lean`. The two producers construct their own fixer subgroups inside their openness helpers. The public general-purpose `twisted_action_smooth` uses the parallel `TwistedActionSmooth.lean` proof with `Subgroup.isOpen_mono`. Continuity of $s$ is the topological input. The argument only uses the character algebraically and only requires one original representative for each class. [Pinned formal sources](../sources/SOURCES.md#chapter-7-smooth-actions-on-twisted-jacquet-quotients)

**Proposition (The two mirabolic steps) [Lean, read].** Write $G_r=\mathrm{GL}_r(F)$ for a nonarchimedean local field $F$, with $G_0=\{1\}$. For $r\ge1$, let $P_r\subseteq G_r$ fix the last row covector, with $U_r$ its last-column subgroup. In blocks write
$$
 u_r(b)=\begin{pmatrix} I_{r-1}&b\\0&1\end{pmatrix},\qquad
 L_{r-1}(A)=\begin{pmatrix} A&0\\0&1\end{pmatrix}.
$$
The archive's $\operatorname{Mir}(F,n)$ is $P_{n+1}$ and `MirUin k n` is $U_{n+1}$. For smooth $\tau$ on $P_r$, the unnormalized ordinary quotient $\Psi^-\tau=\tau_{U_r,1}$ is smooth on $G_{r-1}$. For $r\ge2$, the unnormalized twisted quotient $\Phi^-_\psi\tau=\tau_{U_r,\theta}$, with $\theta(u_r(b))=\psi(b_{r-1})$, is smooth on $P_{r-1}$.

*Proof.* The column group law is $u_r(b)u_r(c)=u_r(b+c)$, so the scalar prescription for the twisted quotient is a character. Block multiplication gives
$$
 L_{r-1}(A)u_r(b)L_{r-1}(A)^{-1}=u_r(Ab).
$$
Thus every $A\in G_{r-1}$ preserves the trivial character. For $A\in P_{r-1}$ its last row is $(0,\ldots,0,1)$, so $(Ab)_{r-1}=b_{r-1}$. This proves character preservation for the indicated twisted action, even for the trivial choice of $\psi$.

To check continuity, put the product topology of the entries on the matrix ring. Each entry of $A\mapsto\operatorname{diag}(A,1)$ is either a coordinate projection or a constant. This is a continuous unital multiplicative map of matrix monoids. On units it sends $A^{-1}$ to $\operatorname{diag}(A^{-1},1)$, so on the pair of matrix coordinates $(A,A^{-1})$ it is given by continuous maps on both components. This is the units-map continuity used in Lean. Over $F$ the inverse is also continuous in the entries by the adjugate formula on the locus of nonzero determinant. Restricting the target to the mirabolic subgroup with its subspace topology preserves continuity. In the twisted case first include $P_{r-1}$ into $G_{r-1}$ continuously, then apply that Levi map. These are `continuous_glEmbHom`, `continuous_glEmb` and `continuous_levi` on the twisted path. On the ordinary path `DYhc8.continuous_glEmbMat` and `DYhc8.continuous_levi` do the entry and units checks. The rank-one ordinary step uses the map from the trivial $G_0$ to $P_1$ and the trivial column group. The two lemmas now supply both actions and their smoothness. $\square$

In `ColMatMulGlEmbMat.lean`, `levi_normalises` proves the first conjugation condition and `levi_stab` uses `mirChar_eq` and `mulVec_last_of_mem` for the second. On the twisted path `BZMirSmooth.smPhiMinus` invokes the wrapper for `Gwa2.isSmooth_twAct`. On the ordinary path `BZMirFun.smPsiMinus` invokes `DYhc8.main`, whose own `psiMinus` uses `levi_conj_unipotent_mem`. Its wrapper file also contains a continuity proof for the public Levi, while the direct call to `main` uses the continuity proof inside the production file. The two `*Statement.lean` files export these results as `GlobalTheory.T.smooth_phi_minus` and `GlobalTheory.T.smooth_psi_minus`. [Pinned formal sources](../sources/SOURCES.md#chapter-7-smooth-actions-on-twisted-jacquet-quotients)

**Theorem (Smoothness through the iteration) [Lean, read].** Let $N=n+j+1$, with $n,j\ge0$. For a smooth $G_N$-representation $\pi$, the archive's unnormalized derivative
$$
 D_{j+1}(\pi)=\Psi^-\bigl((\Phi^-_\psi)^j(\pi|_{P_N})\bigr)
$$
is smooth on $G_n$.

*Proof.* Restriction to $P_N$ preserves smoothness since the stabilizer of a vector is the preimage of its $G_N$-stabilizer under the continuous subgroup inclusion. This is `isSmooth_resM`. More generally, on an input smooth on $P_{n+j+1}$, show by induction on $j$ that `iterPhi` gives a smooth $P_{n+1}$-module. At $j=0$ it returns the input. With $j+1$ twisted steps, the input group is $P_{n+j+2}$. Apply $\Phi^-_\psi$ once, producing the smooth $P_{n+j+1}$-module that `MRep.phiM` packages. Apply the $j$-step result to that module. This is the recursion of `isSmooth_iterPhi` in `IsSmoothIterPhi.lean:74–77`. Finally `derivM` applies $\Psi^-$ to the output, so it is smooth on $G_n$. The theorem `isSmooth_deriv` at lines 82–84 is exactly restriction, iteration and this final ordinary quotient. The Lean argument `j` of `deriv` counts twisted steps. The positive order of `derivB` is $j+1$, and order zero returns the original smooth action. These smoothness proofs work for every additive character allowed by the definitions. $\square$

**The hand calculations completed over $\mathbb Q_5$ [Expository].** For $d=1,2$ use $V_d=C_c^\infty(F^d)$ on row vectors $t$. Identify the matrices of $P_{d+1}$ with pairs $(A,b)$ whose product is $(AB,b+Ac)$ for factors $(A,b)$ and $(B,c)$. Let $\eta_1(A)=1$ and $\eta_2(A)=(-1)^{v_5(\det A)}$. Define
$$
 (\rho_d(A,b)f)(t)=\eta_d(A)\psi(tb)f(tA).
$$
The product formula follows by applying the two operators successively: the phases multiply to $\psi(tb+tAc)$, the argument becomes $tAB$ and the determinant factors multiply. These operators preserve compact support and local constancy, and the group inverse gives the inverse operator. To see smoothness, each $f$ is constant on cosets of $5^h\mathcal O^d$ for some integer $h\ge0$ and supported in $5^{-L}\mathcal O^d$ for some $L\ge0$. A common $h$ follows by a finite cover of its compact support by cosets on which it is constant. For $m\ge\max(1,h+L)$ take $A\in I_d+5^m\operatorname{Mat}_d(\mathcal O)$ and $b\in5^L\mathcal O^d$. Such $A$ preserve both the support bound ball and its complement. Inside the ball, $tA-t\in5^h\mathcal O^d$, $tb\in\mathcal O$ and $\eta_d(A)=1$. Thus these pairs form an open identity neighborhood fixing $f$.

For any row $\lambda$, use the character $u_{d+1}(b)\mapsto\psi(\lambda b)$. Evaluation $f\mapsto f(\lambda)$ kills its relation space, since the generators are functions
$$
 t\longmapsto (\psi(tb)-\psi(\lambda b))f(t).
$$
Conversely, if $f(\lambda)=0$, its compact support avoids $\lambda$. For each $t$ in the support choose a coordinate $i$ with $t_i-\lambda_i\ne0$ and choose $b_i=1/(5(t_i-\lambda_i))$ with the other entries of $b$ zero. Then $\psi((t-\lambda)b)=\zeta\ne1$. The multiplier $\psi(tb)-\psi(\lambda b)$ is a nonzero constant in a small ball about $t$. Take a finite subcover of the support by such compact open balls and refine it into disjoint compact open pieces. On each piece divide the restriction of $f$ by the nonzero multiplier and extend the result by zero. Summing the corresponding relations yields $f$. Evaluation is surjective by the indicator function of a ball about $\lambda$, so the quotient is a line with action $\eta_d(A)$ whenever $\lambda A=\lambda$.

1. **Ordinary and twisted quotients in rank two.** At $d=1$, the class of $f_0=\mathbf 1_{5\mathcal O}$ is the ordinary basis at $\lambda=0$. For $a=5$ the representative becomes $\mathbf 1_{\mathcal O}$, whose value at $0$ is still $1$. In fact the whole $G_1$ acts trivially on the line. At $\lambda=1$ the basis is the class of $f_1=\mathbf 1_{1+5\mathcal O}$. With $b=1/5$, the column operator multiplies $f_1$ by $\zeta$, since $t/5-1/5$ lies in $\mathcal O$ on the ball. The acting group is $P_1=\{1\}$, so its whole stabilizer is open. A final ordinary step on this $P_1$-line is the identity on the vector space, producing the same line on $G_0$.

2. **A nontrivial residual action in rank three.** At $d=2$ put $f_0=\mathbf 1_{(5\mathcal O)^2}$ and $f_1=\mathbf 1_{(0,1)+(5\mathcal O)^2}$. For the ordinary quotient, evaluating at $(0,0)$ gives the basis $[f_0]$. The Levi element $A=\operatorname{diag}(5,1)$ has action $-1$ on this line, since $\eta_2(A)=-1$ and $(0,0)A=(0,0)$. For the twisted quotient use $\lambda=(0,1)$ and basis $[f_1]$. With $b=(1,1/5)^{\mathsf T}$, on the support one has $tb=1/5+5x+y$ where $t=(5x,1+5y)$, so the column multiplies $f_1$ by $\zeta$. For any $A=\begin{pmatrix}a&c\\0&1\end{pmatrix}$, evaluation at $(0,1)$ gives the scalar $(-1)^{v_5(a)}$. In particular $A=\begin{pmatrix}5&1\\0&1\end{pmatrix}$ sends $b$ to $(5+1/5,1/5)^{\mathsf T}$ and gives scalar $-1$ on the twisted basis without changing the column character. The class stabilizer in $P_2$ is all pairs with even $v_5(a)$, an open subgroup. For the representative $f_1$, the pulled-back stabilizer is given by $a\in\mathcal O^\times$ and $c\in\mathcal O$. Indeed $\lambda A=\lambda$, so preservation of the support is equivalent to $\mathcal O^2 A=\mathcal O^2$. The two rows of $A$ must be integral and its determinant must be a unit, which also makes $\eta_2(A)=1$. The inclusion is strict: $A=\operatorname{diag}(25,1)$ fixes the class but changes $f_1$, as seen at $t=(1/5,1)$ where $tA=(5,1)$. On this $P_2$-line the column of $P_2$ acts trivially. A final ordinary step leaves the line with character $a\mapsto(-1)^{v_5(a)}$ on $G_1$. A second twisted step would instead kill it, since the column with entry $1/5$ imposes $(1-\zeta)[f_1]=0$ in the new quotient.

**Dropping character preservation [Expository].** In the rank-two example retain the full Levi as a candidate acting group for the quotient at $\lambda=1$. Let $f_2=\mathbf 1_{2+5\mathcal O}$ and $b=1/5$. The relation $w=(\rho_1(1,b)-\zeta)f_2$ is $(\zeta^2-\zeta)f_2$, and $w(1)=0$. The element $s(2)=\operatorname{diag}(2,1)$ normalizes the column group by $b\mapsto 2b$, but changes the character value from $\zeta$ to $\zeta^2$. The translate of $w$ has value $w(2)=\zeta^2-\zeta\ne0$ at $1$. Thus it sends a zero class to a nonzero class under the proposed representative rule. The algebraic obstruction occurs even though the block map is continuous and the input is smooth.

**Where the smoothness proof is used.** In `IsSmoothIterPhi.lean:102–104`, `phi_vanish` takes the iterated smoothness proof and applies the twisted supplier once more for the input of `exists_nontrivial_derivative`. At line 144, `pair_iter` passes both twisted smoothness proofs, for $\psi$ and $\psi^{-1}$, to its recursive call. In the strict-product proof, `NontrivialOfNeBot.lean:124–127,133` passes smoothness of both shifted factor derivatives to the product eigenvector extraction, and `PosProdOf.lean:60–64` uses it for the shifted factor before applying the strict bound. In the highest-product proof, `sigma_facts` in `LeOfSubsingletonSubQuot.lean:349–357` uses it for each smooth shifted highest factor. Both files obtain positive-order smoothness from `isSmooth_deriv` through `isSmooth_derivB`. `NuPairOfDerivativesJacquet.lean:102–104` passes smoothness of the derivative of the contragredient with $\psi^{-1}$ to its dual-subquotient call. At `ExistsEigenOfSubquot.lean:56–59`, `isAdmissible_derivB` passes this section's output as the smoothness input $h_D$. It also passes the separate finite-length result and uses $h_D$ to obtain smoothness of each irreducible subquotient before invoking irreducible admissibility. This is the input boundary used by the lower shell in §7.4.3.20. [Product bounds](#74315-strict-spectral-bounds-below-the-highest-product-derivative) · [Highest product](#74316-the-highest-derivative-of-a-parabolic-product) · [Derivative length and admissibility](#74321-why-mirabolic-derivatives-have-finite-length)

**Source and scope.** Bernstein–Zelevinsky I uses open vector stabilizers in §1.5, the character-preserving action on the relation-space quotient in §1.8(b), and the two mirabolic functors and their iteration in §§3.1–3.5. The classical functors there include the inverse half modulus. The actions proved here are the archive's unnormalized ones. The pinned source record attributes the formal proof to Alpöge with Claude and identifies the locally read bodies. The topology and quotient infrastructure from Mathlib, the deeper pairing and nonvanishing suppliers and the previously named inputs to derivative length and admissibility retain their own source boundaries. This section has author-level local R3 reading. Independent review, kernel replay and compiled Main reachability are pending. [Bernstein–Zelevinsky I](https://www.numdam.org/item/10.24033/asens.1333/) · [Pinned formal sources](../sources/SOURCES.md#chapter-7-smooth-actions-on-twisted-jacquet-quotients)

#### 7.4.3.23 From an integral lattice basis to ordered Iwasawa decomposition

Proposition 7.3u reduces a point $wq$ of a Bruhat cell to an integral representative by writing $wq=pk$. For this step, the right factor must preserve the whole standard lattice. Think of the columns of $g$ as generators of the image lattice. Changing its basis changes the matrix on the right, while making that basis respect the coordinate flag puts the new matrix in the parabolic. The flag argument in [§7.4.3.8](#7438-jacquet-modules-and-induction-of-exterior-tensors) gives the general picture. Here we follow the coordinate-ideal construction that supplies Proposition 7.3u in the archive.

**Example over $\mathbb Q_5$ with two coordinates.** Use the upper Borel and begin with
$$
g=\begin{pmatrix}1&1/5\\1/5&1\end{pmatrix},\qquad
S=\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad
T=\begin{pmatrix}1&0\\-5&1\end{pmatrix}.
$$
The last row $(1/5,1)$ has largest absolute value at column $1$. Swap columns by right multiplication by $S$. In $gS$ the last row is $(1,1/5)$, so subtract $5$ times column $2$ from column $1$ by right multiplication by $T$. Then
$$
p=gST=\begin{pmatrix}-24/5&1\\0&1/5\end{pmatrix},\qquad
k=T^{-1}S^{-1}=\begin{pmatrix}0&1\\1&5\end{pmatrix},\qquad
k^{-1}=\begin{pmatrix}-5&1\\1&0\end{pmatrix}.
$$
The bottom coordinate ideal of $g\mathbb Z_5^2$ is $(1/5)\mathbb Z_5$. The vectors with bottom coordinate zero are generated by the first column of $p$, with first coordinate $-24/5$. The first row of $pk$ is $(1,-24/5+5)=(1,1/5)$ and its second row is $(1/5,1)$. The determinants of $g,p,k$ are $24/25,-24/25,-1$. Both $k$ and its inverse have integral entries.

**Example over $\mathbb Q_5$ with labels $(0,0,1)$.** Take
$$
g=\begin{pmatrix}1&0&1/5\\0&1&1/5\\1/5&1&5\end{pmatrix}.
$$
Let $S$ interchange columns $1$ and $3$ on right multiplication, and let $V$ interchange columns $1$ and $2$. With $E_{ij}$ denoting the matrix unit in row $i$, column $j$, put $T=I-25E_{31}-5E_{32}$ and $U=I-5E_{21}$. The pivot for the last row is the original first entry $1/5$. After $S$, the last row is $(5,1,1/5)$, so right multiplication by $T$ clears its first two entries. The remaining steps are
$$
gST=\begin{pmatrix}-124/5&-5&1\\1/5&1&0\\0&0&1/5\end{pmatrix},
\qquad
gSTV=\begin{pmatrix}-5&-124/5&1\\1&1/5&0\\0&0&1/5\end{pmatrix}.
$$
The first two columns of $gST$ generate the lattice in the top two coordinates. Its second coordinate ideal is $(1/5)\mathbb Z_5$, so $V$ moves that pivot to column $2$ and $U$ clears the second coordinate of column $1$. We obtain
$$
p=gSTVU=\begin{pmatrix}119&-124/5&1\\0&1/5&0\\0&0&1/5\end{pmatrix},
\quad
k=U^{-1}V^{-1}T^{-1}S^{-1}=\begin{pmatrix}0&1&0\\0&5&1\\1&5&25\end{pmatrix},
\quad
k^{-1}=\begin{pmatrix}120&-25&1\\1&0&0\\-5&1&0\end{pmatrix}.
$$
The first row of $pk$ is $(1,119-124+5,-124/5+25)=(1,0,1/5)$, and the other rows are $(0,1,1/5)$ and $(1/5,1,5)$. The determinants are $\det g=\det p=119/25$ and $\det k=1$. The two right factors displayed as inverses have integral entries. The block flag keeps only the top two-coordinate space and the whole space. Thus $gST$, with its nonzero $(2,1)$ entry, could already serve as the parabolic factor. Completing the coordinate flag gives the upper triangular choice made by the archive proof.

**Definitions.** Let $F$ be a nonarchimedean local field with its discrete valuation $v$, normalized by $v(\varpi)=1$ for a uniformizer $\varpi$. Write $v(0)=+\infty$, $\mathcal O=\{a:v(a)\ge 0\}$, $G=\mathrm{GL}_n(F)$, $L_0=\mathcal O^n$ and $K_0=\mathrm{GL}_n(\mathcal O)$ inside $G$. The absolute value is $|a|=|\kappa|^{-v(a)}$ for $a\ne0$, where $\kappa$ is the residue field, and $|0|=0$. Matrices act on column vectors. For $\beta:\{1,\ldots,n\}\to A$ into a linearly ordered set, let $P_\beta$ consist of $p\in G$ with $p_{ij}=0$ whenever $\beta(j)<\beta(i)$. This is the stabilizer of the flag whose spaces are spanned by the $e_i$ with $\beta(i)\le a$, for successive distinct labels $a$ in the image. Indeed, preservation of a flag space containing $e_j$ forces each entry of $pe_j$ in a later block to vanish. Conversely the entry conditions give inclusion of each flag space into itself, hence equality by invertibility and finite dimension. Let $B$ be the full upper triangular subgroup.

**Lemma (integer changes of basis).** For $a\in G$, one has $aL_0=L_0$ if and only if $a\in K_0$.

*Proof.* Inclusion $aL_0\subseteq L_0$ is equivalent to integrality of the columns, by testing on the $e_j$ and taking $\mathcal O$-linear combinations. Equality implies inclusion for both $a$ and $a^{-1}$. Conversely those two inclusions give equality. Integral matrices for $a$ and $a^{-1}$ give inverse matrices over $\mathcal O$, since their products are the identity over $F$ and $\mathcal O$ embeds in $F$. This is the lattice stabilizer criterion in `GLnLattice.lean:96–122` and `GLnLocal.lean:27–62`. $\square$

**Proposition (ordered Iwasawa decomposition) [Lean, read].** For every $n\ge 0$, every monotone $\beta$ into a linearly ordered set, and every $g\in G$, there exist $p\in P_\beta$ and $k\in K_0$ with $g=pk$. Consequently $G=P_\beta K_0$.

*Proof.* Put $L=gL_0$ and $Z_j=\operatorname{span}_F(e_1,\ldots,e_j)$ for $0\le j\le n$. Choose $d=\varpi^m$ with $m\ge 0$ clearing the denominators of all entries of $g$. Then $dL\subseteq L_0$, since the columns of $dg$ are integral. For each $j$, choose $d_j=\varpi^{m_j}\ne0$ clearing the denominators of the column $g^{-1}e_j$. Then $d_je_j=g(d_jg^{-1}e_j)\in L$. These are the boundedness and fullness witnesses. Existence of the powers uses the same discrete valuation in both directions, with $g^{-1}$ used only for the fullness witness at this stage.

For $1\le j\le n$ let $S_j=\{x_j:x\in L\cap Z_j\}$. This is an $\mathcal O$-submodule of $F$ with $d_j\in S_j$ and $dS_j\subseteq\mathcal O$. The archive forms the ideal $J_j=\{r\in \mathcal O:r d^{-1}\in S_j\}=dS_j$. Since $\mathcal O$ is a discrete valuation ring, a nonzero ideal is principal. Explicitly, a nonzero element of $J_j$ of smallest valuation generates it: the quotient of any other element by this one has nonnegative valuation. Transport a generator back by $d^{-1}$ to get $t_j\ne0$ with $S_j=t_j\mathcal O$, and lift it to a column $u_j\in L\cap Z_j$ with $(u_j)_j=t_j$. Equivalently $t_j$ has maximal absolute value in $S_j$. Multiplication by a unit and a different lift can change the column without changing the conclusion.

The columns span in the order of the flag. At $j=0$, $L\cap Z_0$ is zero. For $x\in L\cap Z_j$, write $x_j=r t_j$ with $r\in \mathcal O$. Then $x-ru_j\in L\cap Z_{j-1}$, because its $j$th coordinate becomes zero and both terms already vanish in higher coordinates. Induction gives $L\cap Z_j=\sum_{i\le j}\mathcal O u_i$, with the reverse inclusion coming from $u_i\in L\cap Z_i$. The archive's natural-number induction tests the vectors vanishing in indices at least $j$ with zero-based coordinates. Once $j\ge n$ the added vanishing condition is vacuous and the established spanning conclusion persists.

Let $b$ have columns $u_j$. It is upper triangular and $\det b=\prod_j t_j\ne0$, so these columns are also independent. By the spanning identity $bL_0=L=gL_0$. Thus $k=b^{-1}g$ fixes $L_0$, and the lemma gives $k\in K_0$. Since $\beta$ is monotone, $\beta(j)<\beta(i)$ implies $j<i$. The corresponding entries of $b$ vanish, giving $p=b\in P_\beta$, and left multiplication of $k=b^{-1}g$ by $p$ gives $g=pk$.

When $n=0$, both the group and the factorization consist of the identity, with empty determinant product $1$. For positive $n$, coordinates with the same label form one block and impose zero conditions only across strict decreases. Since the labels are monotone, the flag for $P_\beta$ is the subflag at the ends of those consecutive blocks. There is no required pivot at an unused label. In a block-size description, an empty block repeats a flag space and contributes the trivial zero-dimensional group. Every product of the displayed factors belongs to $G$, giving the reverse set inclusion. $\square$

**Computing the lifted generators.** The preceding proof uses principal ideals and lifts. One way to compute those lifts from the columns is to start at row $n$ and maintain the following invariant at row $j$. The first $j$ columns are an $\mathcal O$-basis of $L\cap Z_j$, and later columns have already been assigned to their flag steps. The original columns of $g$ give the invariant at $j=n$. Among the entries in row $j$ of the first $j$ columns, choose a nonzero entry of largest absolute value. Such an entry exists because $d_j e_j\in L\cap Z_j$. The row entries generate $S_j$, so the maximum generates that ideal: all other entries divided by it lie in $\mathcal O$.

Right multiply by a transposition $S_j'$ supported on the first $j$ positions to put the pivot $t$ in column $j$. Use the identity if it is already there. If several entries tie, any one with the maximal absolute value works. With $a_i$ denoting the other row entries after the swap, right multiply by
$$
T_j'=I-\sum_{i<j}(a_i/t)E_{ji}.
$$
This subtracts $(a_i/t)$ times column $j$ from column $i$. For $i<j$ and $h<j$, the product $E_{ji}E_{jh}$ is zero. The sum therefore has square zero and the inverse has the plus sign. Both the transposition and the shear are in $K_0$. After clearing, row $j$ of the first $j$ columns has just the nonzero entry $t$ in position $j$. A combination of these columns has $j$th coordinate zero precisely when its coefficient of column $j$ is zero. The first $j-1$ columns therefore form a basis of $L\cap Z_{j-1}$. Later columns were untouched. The index decreases to $0$, with the step at $j=1$ requiring no clearing.

With $C=S_n'T_n'\cdots S_1'T_1'$ in the order executed, the resulting $p$ is $gC$, and $k=C^{-1}=(T_1')^{-1}(S_1')^{-1}\cdots(T_n')^{-1}(S_n')^{-1}$ is the right factor in $g=pk$. With column-vector conventions, these operations do not permute the ambient row flag. The separate `Tuple.sort` wrapper for unsorted labels reindexes rows and columns together. Its convention is $S e_i=e_{s(i)}$ for $s=\operatorname{sort}(\beta)$, so the input to the ordered theorem is $S^{-1}gS$ with labels $\beta\circ s$. The wrapper returns the conjugates $SpS^{-1}$ and $SkS^{-1}$ of the factors in sorted coordinates. The Bruhat permutation $w$ acts by left multiplication on $q$, and $wq$ is the whole input. [Source ledger](../sources/SOURCES.md#chapter-7-ordered-iwasawa-from-an-integral-lattice-basis)

**Counterexamples.** In dimension two, replace $K_0$ by the diagonal unit group $D=\{\operatorname{diag}(u_1,u_2):u_i\in \mathbb Z_5^\times\}$. For the upper Borel one has $D\subset B$ and $BD=B$. The swap matrix has nonzero lower-left entry, so the asserted factorization fails even for an integral invertible input. If the input is allowed to be singular while the factors still lie in the displayed groups, $\operatorname{diag}(1,0)$ is a counterexample because the product of two invertible matrices is invertible. Finally, integrality plus invertibility over $\mathbb Q_5$ alone does not make a basis change of $L_0$: $\operatorname{diag}(5,1)$ sends $L_0$ into a proper sublattice and its inverse has entry $1/5$.

**Use in the cell and in finite length.** In Step 5 of [Proposition 7.3u](#7435-levels-in-the-unipotent-radical-and-supports-on-a-cell), `GeometricLemmaCompact.lean:205–222` calls the inherited wrapper on $wq$, where $q\in Q=P_\gamma$. From $wq=pk$ and $f(wq)\ne0$, covariance implies $f(k)\ne0$. Also $k=p^{-1}wq\in PwQ$. The old support proof puts $k$ in $K_c=K_0\cap\{f\ne0\}\cap\overline{PwQ}$ and supplies $k=p'wl$ with $l$ in the compact set $\Lambda_f\subset Q$. Thus $x=ql^{-1}\in Q$ and $wxw^{-1}=pp'\in P$. The new factorization supplies $p,k$. The older proof supplies compactness of $K_0$, closedness of $P,Q$, the clopen nonzero locus by right smoothness, the open $Y$ with $f$ vanishing off $Y$ and $\overline{PwQ}\cap Y=PwQ$, and the open orbit map and finite subcover used to obtain $\Lambda_f$.

In [§7.4.3.19](#74319-why-normalized-jacquet-modules-have-finite-length) the same wrapper is applied to $g\in M_\beta$ with the finer labels $\gamma$ in `FiniteLengthLeviJacquet.lean:129–151`. Refinement gives $P_\gamma\subseteq P_\beta$ and consequently $k=p^{-1}g\in P_\beta$. Project $g=pk$ by the block-diagonal homomorphism for $\beta$. It fixes $g$, retains the $\gamma$-vanishing in the left factor, and projects both the right factor and its inverse entrywise to integral matrices. This gives $g=qk'$ with $q\in M_\beta\cap P_\gamma$ and $k'\in M_\beta\cap K_0$. The compactness of the latter subgroup and an open congruence level fixing a cyclic vector give finitely many translates. Their classes generate the normalized Jacquet module over $M_\gamma$: the unipotent factor acts trivially on classes and the modulus contributes a nonzero scalar. The producer at lines 155–224 supplies this finite generating set to the irreducible-quotient step at lines 291–295. In the full group the corresponding call at `JacquetAdmissible.lean:292` uses $g=pk$ directly, without a block projection. Its finite generating set enters the full-group embedding at line 439. Finite-length detection uses the relative embedding at `FiniteLength.lean:88`, and the irreducible Jacquet case uses the full-group embedding at line 115. The remaining finite-length argument and its inputs are those of §7.4.3.19. The smooth action on twisted quotients in [§7.4.3.22](#74322-smooth-actions-on-twisted-jacquet-quotients) uses its own stabilizer and quotient proofs.

**Sources and scope.** This is the classical Iwasawa factorization for split general linear groups. The earlier exposition in §§7.4.3.8–10 covers the flag-space argument and the separate normalized-induction elimination route. The proof above follows `Iwasawa.lean:226–362` of A2, supplied by the Alpöge–Claude archive. The maximum-absolute-value column implementation and the examples are the book's account of how to realize its principal-ideal choices. Bruhat and Tits give the general Iwasawa decomposition in Proposition 4.4.3 under the good maximal bounded subgroup hypotheses. Casselman uses $G=PK$ for a good compact $K$ to obtain the restriction model. Bernstein and Zelevinsky use the ordered block parabolics and compactness modulo $P$ in their treatment of induction and Jacquet modules. The local proof-body reading has author-level R3 status, with published predecessors retaining their own grades. [Bruhat–Tits I, Proposition 4.4.3, p. 80](https://www.numdam.org/item/PMIHES_1972__41__5_0/) · [Casselman, §3.1, pp. 32–33](https://personal.math.ubc.ca/~cass/research/pdf/p-adic-book.pdf) · [Bernstein–Zelevinsky, §§2.1–2.3, p. 446](https://www.numdam.org/item/ASENS_1977_4_10_4_441_0/) · [Declaration and consumer record](../sources/SOURCES.md#chapter-7-ordered-iwasawa-from-an-integral-lattice-basis)

#### 7.4.3.24 Jacquet's lemma and admissibility at congruence level

**Motivation.** A class in a Jacquet module can be fixed by a compact part of the Levi even when a chosen representative is moved by the ambient group. To use that class in a calculation on the original representation, we need a representative at the same level. The finite-length argument in [§7.4.3.19](#74319-why-normalized-jacquet-modules-have-finite-length) assembled composition factors. Here we lift fixed vectors and bound the dimension of each Levi fixed space.

**Example 1 (unramified principal series of $\mathrm{GL}_2(\mathbb Q_3)$).** Put $F=\mathbb Q_3$, $\mathcal O=\mathbb Z_3$, $G=\mathrm{GL}_2(F)$, $K_0=\mathrm{GL}_2(\mathcal O)$ and $K_1=\ker(K_0\to\mathrm{GL}_2(\mathbb F_3))$. Write $B=TN$ for the upper Borel, with diagonal torus $T$ and upper unipotent $N=\{n(x):x\in F\}$, where $n(x)=1+xE_{12}$. Take $V=i_B^G(\chi_1\boxtimes\chi_2)$ with $\chi_1(3)=1$ and $\chi_2(3)=2$, and both characters trivial on $\mathcal O^\times$. Use right translation and the covariance $f(bg)=\mu(b)f(g)$ with $\mu=\delta_B^{1/2}(\chi_1\boxtimes\chi_2)$ and $\delta_B(\operatorname{diag}(a,d))=\lvert a/d\rvert_F$. The same computation works for every unramified inducing pair.

By $G=BK_0$ and $\mu|_{B\cap K_0}=1$, restriction identifies $V^{K_1}$ with functions on $B(\mathbb F_3)\backslash\mathrm{GL}_2(\mathbb F_3)$. The bottom row line identifies this quotient with $\mathbb P^1(\mathbb F_3)$. Label the lines $\infty=[0:1]$, $0=[1:0]$, $1=[1:1]$ and $2=[1:2]$. In that order, take the indicator sections $f_\infty,f_0,f_1,f_2$, extended by the inducing covariance. Thus $\dim V^{K_1}=4$ and evaluation at $1$ has row $(1,0,0,0)$.

Let $w=\begin{pmatrix}0&1\\1&0\end{pmatrix}$. The closed point of $B\backslash G$ is $B$, and the open chart consists of $Bw n(x)$ with bottom row line $[1:x]$. For $x\in\mathcal O$, $f_j(w n(x))$ is the indicator of $j+3\mathcal O$ for $j=0,1,2$. For $\lvert x\rvert_F>1$,
$$
 w n(x)=\begin{pmatrix}-1/x&1\\0&x\end{pmatrix}
        \begin{pmatrix}1&0\\1/x&1\end{pmatrix}.
$$
The second factor reduces to $1$, so only $f_\infty$ is nonzero there, with value $\lvert x\rvert_F^{-1}\chi_1(-1/x)\chi_2(x)$. For any smooth section $f$, the second factor lies in its right stabilizer for sufficiently large $\lvert x\rvert_F$, since it tends to $1$. Therefore $f-f(1)f_\infty$ is compactly supported on the open chart.

Use the two coordinates
$$
L_0(f)=f(1),\qquad
L_1(f)=\int_F (f-f(1)f_\infty)(w n(x))\,dx,\qquad
\operatorname{vol}(\mathcal O)=1.
$$
Right translation by $n(y)$ preserves $L_0$ and translates the open chart by $y$. The translate of $f_\infty$ minus $f_\infty$ is compactly supported, since the tail depends only on the valuation of $x$. Its integral is zero by integrating over an additive ball containing both the support of the difference and $y$. Translation by $y$ preserves that ball. Hence both coordinates descend to $V_N$. If both vanish, the section is compactly supported on the open cell and has integral zero. Write it as a finite combination of equal-volume coset indicators at one additive level. The coefficient sum is zero, so the function is a sum of differences of translates, giving zero in $V_N$. The two coordinates identify $V_N$ with $\mathbb C^2$, since $f_\infty$ and $3f_0$ give the coordinate vectors.

For $t=\operatorname{diag}(a,d)\in T(\mathcal O)$, the identity $w n(x)t=(wtw^{-1})w n(dx/a)$ gives unit Jacobian and inducing multiplier $1$. It preserves $f_\infty$, whose open chart values depend only on the valuation, and preserves both functionals. Thus $V_N$ is fixed by $T(\mathcal O)$, hence by $K_1\cap T$. On this group the normalizing twist is $1$. The fixed-vector projection in the indicated bases is
$$
 \begin{pmatrix}1&0&0&0\\0&1/3&1/3&1/3\end{pmatrix}.
$$
Its rank is two, and its kernel has basis $f_1-f_0,f_2-f_0$.

**Example 2 (Steinberg and the maximal compact control).** Use $W=C^\infty(B\backslash G)$ with right translation and $\mathrm{St}_2=W/\mathbb C\mathbf 1$. This is the quotient of $i_B^G(\nu^{-1/2}\boxtimes\nu^{1/2})$ by the constant sections, where $\nu=\lvert\cdot\rvert_F$. For $F=\mathbb Q_3$, denote the four indicators in this model by $b_\infty,b_0,b_1,b_2$. They span $W^{K_1}$ and sum to $\mathbf 1$. Compact averaging lifts any $K_1$-fixed class to a $K_1$-fixed function, so $\dim\mathrm{St}_2^{K_1}=3$, with basis $[b_0],[b_1],[b_2]$. Subtracting the value at the closed point gives the unique representative vanishing there. On the open chart this identifies $\mathrm{St}_2$ as an $N$-representation with $C_c^\infty(F)$ under translations. The equal-volume coset argument identifies its coinvariants with $\mathbb C$ by integration. The quotient action of $t=\operatorname{diag}(a,d)$ multiplies the integral by $\lvert a/d\rvert_F$, since it sends $x$ to $dx/a$. Consequently the normalized character is $\lvert a/d\rvert_F^{1/2}$ and its $K_1\cap T$ fixed dimension is one. The projection is
$$
 \begin{pmatrix}1/3&1/3&1/3\end{pmatrix}.
$$
The vector $3[b_0]$ lifts $1$. The two differences $[b_1]-[b_0]$ and $[b_2]-[b_0]$ span the kernel. In four indicator coordinates the functional has row $(-1,1/3,1/3,1/3)$, which annihilates the constants.

Now take any prime $p$ and replace $K_1$ by $\mathrm{GL}_2(\mathbb Z_p)$. The latter acts transitively on $B\backslash G$ by [§7.4.3.23](#74323-from-an-integral-lattice-basis-to-ordered-iwasawa-decomposition). Its fixed functions in $W$ are exactly the constants, so averaging gives $\mathrm{St}_2^{\mathrm{GL}_2(\mathbb Z_p)}=0$. The integral calculation over $\mathbb Q_p$ still gives the one-dimensional character $\lvert a/d\rvert^{1/2}$, trivial on $T(\mathbb Z_p)$. The projection is $0\to\mathbb C$ and fails to be surjective. A product of a lower integral unipotent, a diagonal unit matrix and an upper integral unipotent has upper-left entry a unit. The swap $w$ has upper-left entry zero. Thus the maximal compact fails the Iwahori factorization hypothesis for $B$. The Steinberg input remains admissible: for each open compact subgroup $H$ the compact flag space has finitely many open $H$-orbits, so $W^H$ is finite-dimensional and compact averaging passes this bound to the quotient.

**Definitions.** Let $F$ now be any nonarchimedean local field, with integers $\mathcal O$ and uniformizer $\varpi$. In $G=\mathrm{GL}_n(F)$ let $P=MN$ be a block upper parabolic, with opposite unipotent $\bar N$, and let $(\pi,V)$ be smooth over $\mathbb C$. For a subgroup $H$ write $V^H$ for its fixed vectors. Admissibility means $\dim V^H<\infty$ for every compact open $H\subset G$. The quotient $q:V\to V_N$ kills the span of all $\pi(u)v-v$ for $u\in N$. Since $M$ normalizes $N$, it acts by $q(v)\mapsto q(\pi(y)v)$ for $y\in M$. Write $r_P(V)=\delta_P^{-1/2}\otimes V_N$ for the normalized action, with $\delta_P(y)$ the factor by which conjugation by $y$ scales measure on $N$.

For a compact open $K\subset G$, put $K_+=K\cap N$, $K_M=K\cap M$ and $K_-=K\cap\bar N$. An Iwahori factorization relative to $P$ is $K=K_-K_MK_+$. Inverting gives $K=K_+K_MK_-$ as well. The linear map $q_K:V^K\to(V_N)^{K_M}$ is $v\mapsto q(v)$ by $M$-equivariance. This is the archive's `jacquetFixedMap`.

**Lemma (factorization and contraction at positive level).** For $m\ge1$, the group $K_m=1+\varpi^m\operatorname{Mat}_n(\mathcal O)$ satisfies
$$
 K_m=(K_m\cap\bar N)(K_m\cap M)(K_m\cap N).
$$
With $t_e=\operatorname{rankTorus}(e)$ as in [§7.4.3.5](#7435-levels-in-the-unipotent-radical-and-supports-on-a-cell), conjugation by $t_e$ sends $K_m\cap N$ into $K_{m+e}\cap N$, and conjugation by $t_e^{-1}$ sends $K_m\cap\bar N$ into $K_{m+e}\cap\bar N$. The single element $t_1\in Z(M)$ gives both inclusions at $e=1$ and both uniform contractions by iteration. In the convention where the upper radical contracts under forward conjugation, its scalars are strictly dominant: the ratio of an earlier block scalar to a later one has absolute value less than $1$. The archive records the two level gains in `rankTorus_conj_mem_congruenceSubgroup` and `rankTorus_inv_conj_mem_congruenceSubgroup` and the common contraction in `exists_central_contracting`.

*Proof.* Split off the first block and write $g=\begin{pmatrix}A&B\\C&D\end{pmatrix}$. At positive level $A$ is the identity modulo $\varpi^m$, so $A^{-1}$ is integral. The exact identity is
$$
 g=\begin{pmatrix}1&0\\CA^{-1}&1\end{pmatrix}
   \begin{pmatrix}A&0\\0&D-CA^{-1}B\end{pmatrix}
   \begin{pmatrix}1&A^{-1}B\\0&1\end{pmatrix}.
$$
The two off-diagonal factors have entries in $\varpi^m\mathcal O$ off the diagonal blocks, and the Schur complement is the identity modulo $\varpi^m$. Repeat on the trailing blocks. Embedded lower factors combine on the left, diagonal pivots give the Levi factor, and upper factors combine on the right. The reverse inclusion holds because each factor belongs to $K_m$. Reindexing the coordinates accommodates arbitrary ordered block labels. The standard Iwahori subgroup is the preimage of the upper triangular subgroup under reduction at level one. For consecutive blocks in increasing order, each pivot is upper triangular with unit diagonal modulo $\varpi$, the lower off-block entries are divisible by $\varpi$, and the Schur complement reduces to the original trailing block. The same elimination gives its Iwahori factorization. The archive uses scalar pivots in the order of block labels and then coordinate indices. [§7.4.3.25](#74325-from-restricted-pivot-elimination-to-iwahori-factorization) proves that scalar elimination and identifies the two projections needed to produce factors inside the original subgroup.

The diagonal entries of $t_e$ are $\varpi^{-er(i)}$, where $r(i)$ counts coordinates in earlier blocks. Thus conjugation by $t_e$ multiplies the entry $u_{ij}$ by $\varpi^{e(r(j)-r(i))}$. Above the blocks the exponent is at least $e$. Below the blocks conjugation by $t_e^{-1}$ multiplies $z_{ij}$ by $\varpi^{e(r(i)-r(j))}$, again with exponent at least $e$. The diagonal blocks stay equal to the identity, and the same estimates apply to $u^{-1}$ and $z^{-1}$. In the reverse directions the exponents change sign. Positive powers of $t_1$ contract $N$ and expand $\bar N$, and negative powers contract $\bar N$ and expand $N$. For example $a=\operatorname{diag}(3,1)$ differs from $t_1$ by a scalar in $\mathrm{GL}_2(\mathbb Q_3)$ and gives $a n(x)a^{-1}=n(3x)$ and $a^{-1}(1+yE_{21})a=1+3yE_{21}$. Since $K_{m+e}$ tends to the identity, both contractions are uniform on the level subgroups. $\square$

**Jacquet's lemma (admissible form).** If $V$ is admissible and the compact open subgroup $K$ has Iwahori factorization relative to $P$, then $q_K$ is surjective. In particular this holds for $K_m$ with $m\ge1$ and for the standard Iwahori with monotone block labels. The archive specializes the general map in `jacquetFixedMap_surjective_congruenceSubgroup` and `jacquetFixedMap_surjective_iwahori`.

*Proof.* For a compact subgroup $H$, let $e_Hv=\int_H\pi(h)v\,dh$, with mass one. Smoothness and compactness make this a finite average over the cosets of $H\cap\operatorname{Stab}(v)$. The cosets are permuted by left multiplication, so $e_Hv$ is fixed by $H$. For $H\subset N$ one has $q(e_Hv)=q(v)$.

First suppose $w$ is fixed by $K_-$ and its class is fixed by $K_M$. In the reverse factorization $k=uyz$ with $u\in K_+$, $y\in K_M$, $z\in K_-$,
$$
 q(\pi(k)w)=q(\pi(u)\pi(y)w)=q(\pi(y)w)=q(w).
$$
Thus the average $e_Kw$ lifts $q(w)$ term by term. Equivalently, first average by $K_M$. This preserves $K_-$-invariance by normalization and preserves the class. The resulting vector $w'$ is fixed by $K_M$ and $K_-$. Its $K$-orbit is its $K_+$-orbit by the reverse factorization. Both averages are uniform on the same finite orbit, so $e_Kw'=e_{K_+}w'$. The $K_+$ average preserves the class because $K_+\subset N$. The archive implements the first argument using a sum over cosets in $K$.

For general compact open $K$ choose a fixed $a=t_c\in Z(M)$ with $c>0$ such that $a^{-1}K_-a\subset K_-$. Indeed $K$ contains some $K_\ell$. Compactness gives a uniform lower valuation bound $-b$ for the entries of all its elements and their inverses. For $z\in K_-$ the nonzero off-block entries of $a^{-1}za$ and its inverse now have valuation at least $c-b$. Take $c\ge b+\ell$ to put the conjugate in $K_\ell\cap\bar N\subset K_-$. The same estimate with $jc$ gives $a^{-j}K_-a^j\subset U$ for every identity neighborhood $U$ and all sufficiently large $j$. The proof of `jacquetFixedMap_surjective` chooses $c$ by this compact entry bound. At $K_m$ the sharper estimate permits $a=t_1$.

Let $A$ be the action of $a$ on $V_N$. It is invertible, since both $a$ and $a^{-1}$ normalize $N$, and it commutes with $K_M$. Put $J=q(V^K)$, which is finite-dimensional by admissibility. For $x\in V^K$ the vector $\pi(a)x$ is fixed by $K_-$ because $a^{-1}K_-a\subset K$, and by $K_M$ because $a$ commutes with it. The averaging step puts $Aq(x)$ in $J$. The injective endomorphism $A\vert_J$ of a finite-dimensional space is surjective, giving $A^{-1}J=J$.

Finally choose any lift $v$ of $\eta\in(V_N)^{K_M}$. Smoothness and uniform contraction give $j$ with $a^{-j}K_-a^j\subset\operatorname{Stab}(v)$. Then $\pi(a^j)v$ is fixed by $K_-$ and its class $A^j\eta$ is fixed by $K_M$. Averaging puts $A^j\eta$ in $J$, and $A^{-1}J=J$ puts $\eta$ there as well. $\square$

**Corollary (normalized Jacquet admissibility).** If $V$ is admissible, then for every $m\ge1$,
$$
 \dim r_P(V)^{K_m\cap M}
 =\dim (V_N)^{K_m\cap M}
 \le \dim V^{K_m}.
$$
In particular $r_P(V)$ is admissible over $M$.

*Proof.* The positive continuous character $\delta_P$ is trivial on a compact subgroup of $M$. Its image is a compact subgroup of $\mathbb R_{>0}$, and any positive real number different from $1$ has powers or inverse powers unbounded there. On $K_m\cap M$ the two actions therefore have identical fixed spaces, which is the rewrite `fixedVectors_jacquetRep_congruenceSubgroup`. The inequality follows from the surjection at this level. Each class has a lift whose open stabilizer contains some $K_m$, so the triviality of the twist on $K_m\cap M$ also shows that the normalized action is smooth. For any compact open $L\subset M$, choose $m\ge1$ with $K_m\cap M\subset L$ by the identity basis. Then $r_P(V)^L\subset r_P(V)^{K_m\cap M}$, which is finite-dimensional. The archive takes $m=\max(m_1,1)$ to ensure the positive level. $\square$

**Notes on the sources and uses.** Casselman's Theorem 3.3.3 is the projection statement. His Theorem 3.3.4, called Jacquet's First Lemma, gives the averaging identity on vectors already fixed by $K_M$ and $K_-$, and Corollary 3.3.5 gives the equality of their images. Theorem 3.3.1 contains admissibility. Casselman bounds arbitrary finite-dimensional target subspaces using a common translate. The Lean proof uses the invariant finite-dimensional image to undo a translate, as in Renard's Theorem VI.6.1 with the corresponding choice of contraction direction. Bernstein–Zelevinsky (1976), Theorem 3.14 and §§3.16–3.17, prove admissibility at congruence level. Their 1977 Proposition 2.3(e) records preservation of admissibility for normalized functors. Renard proves the stronger smooth-input projection theorem separately in VI.9.1. [Classical sources and declaration ledger](../sources/SOURCES.md#chapter-7-jacquets-lemma-and-admissibility)

The finite-length producer traced in §7.4.3.19 follows its own refinement tests and embedding. The fixed-vector results have three further uses in the archive.

- **Matrix coefficients.** In `AdmissibleCentralLeviCongruence.lean:17`, `exists_coeff_geometric` lifts a nonzero Jacquet class $y$ fixed by $K_m\cap M$ with central eigenvalue $\Lambda$ to $w\in V^{K_m}$. The central element $a$ satisfies $a^{-1}(K_m\cap\bar N)a\subset K_m\cap\bar N$, which supplies the opposite-radical invariance of each $\pi(a^j)w$. It chooses a functional taking $y$ to $1$ and composes it with the quotient and $K_m$-averaging. The averaging identity gives a $K_m$-invariant functional $\ell$ with $\ell(\pi(a^j)w)=\Lambda^j$ for all $j\ge0$.
- **Central eigenvectors.** In `AdmissibleCentralLeviFixedSubmodule.lean:19–32`, `exists_eigenvector_fixed` uses smoothness to put a chosen class $w_0\in W\setminus T$ into Levi fixed spaces at sufficiently deep levels. Admissibility bounds their dimensions, and the twist equality transfers that bound to the untwisted action. The central operator preserves $W'=W\cap(V_N)^{K_m\cap M}$. It acts by the specified nonzero scalar on the nonzero quotient $W'/(W'\cap T)$, and finite-dimensional eigenvalue lifting gives a nonzero fixed eigenvector in $W'$.
- **Local finiteness under block scalars.** In `EmbScalarMemLevi.lean:144–185`, `lfin_of_quot` uses the same admissibility and equality for the two-block Levi. The quotient map factors through untwisted Jacquet coinvariants because the derivative character is trivial on the block radical. A congruence fixed space containing the lifted class is finite-dimensional and stable under the Levi central scalars. Its image gives the required finite-dimensional scalar-stable subspace of the derivative quotient.

The production reading is local R3 [Lean, read]. The specific proof bodies, consumer calls and named inputs are recorded in [§7.6.1](#normalized-jacquet-finite-length-supply). Lean kernel replay, Main proof-term reachability and independent review remain pending.

#### 7.4.3.25 From restricted pivot elimination to Iwahori factorization

The factorization used in [§7.4.3.24](#74324-jacquets-lemma-and-admissibility-at-congruence-level) requires each factor to stay at the original level. A scalar row operation can clear an entry over a field and still leave the subgroup under consideration. The archive gives a criterion that keeps track of each operation and of the two block-diagonal projections needed at the end. The coordinate order within a block matters during elimination: a shear inside a diagonal block contributes to the Levi factor.

**First calculation over $\mathbb Q_3$.** Take two singleton blocks in increasing order and write $E_{ij}$ for the matrix unit in row $i$, column $j$. The matrix
$$
 k=\begin{pmatrix}4&3\\6&7\end{pmatrix}
$$
has determinant $10$ and is the identity modulo $3$. The first pivot is $4$. Subtracting $(6/4)$ times row $1$ from row $2$ gives $h=\begin{pmatrix}4&3\\0&5/2\end{pmatrix}$. The second pivot is $5/2$, and its shear is the identity because there are no later rows. The accumulated shear is $q=1-(3/2)E_{21}$ and its inverse is $p=1+(3/2)E_{21}$. Its diagonal projection is $m_1=1$, and that of $h$ is $m_2=\operatorname{diag}(4,5/2)$. Hence
$$
 z=\begin{pmatrix}1&0\\3/2&1\end{pmatrix},\qquad
 y=\begin{pmatrix}4&0\\0&5/2\end{pmatrix},\qquad
 x=\begin{pmatrix}1&3/4\\0&1\end{pmatrix}.
$$
Indeed $yx$ has first row $(4,3)$, and multiplying by $z$ gives the second row $(6,9/2+5/2)=(6,7)$. With $v_3(3)=1$ and $v_3(0)=+\infty$, the pivots have valuation $0$ and every nonzero entry of $k-1$, $z-1$, $y-1$, and $x-1$ has valuation $1$. Their determinants are $10,1,10,1$, respectively. All three factors are therefore in the first principal congruence subgroup.

**Ordered blocks and shears.** Let $F$ be any field, let $G=\mathrm{GL}_n(F)$, and let $\beta$ label the coordinates in a linearly ordered set. The blocks are the nonempty fibers of $\beta$. Use $P$ for the subgroup of matrices with $g_{ij}=0$ when $\beta(j)<\beta(i)$, and $P^-$ for the subgroup given by the reverse order on the labels. These are stabilizers of the flags spanned by successive initial blocks in the respective orders: containment of a flag subspace in itself is equality by invertibility and dimension. In particular each is closed under inverses. The common Levi $M=P\cap P^-$ consists of the invertible block-diagonal matrices.

For either triangular subgroup define its Levi projection $\ell$ by retaining $g_{ij}$ exactly when $\beta(i)=\beta(j)$. To see that this is a homomorphism, take two block-upper matrices $A,B$. In the product entry $(AB)_{ij}$ with $\beta(i)=\beta(j)$, a summand $A_{ir}B_{rj}$ can be nonzero only when $\beta(i)\le\beta(r)\le\beta(j)$, so only the same block contributes. The calculation in the reverse order has the reversed inequalities and the same conclusion. Off the retained blocks both sides of the projection identity vanish, and the identity projects to itself. Applying multiplicativity to $g$ and $g^{-1}$ in both orders proves that $\ell(g^{-1})$ is the inverse of $\ell(g)$. The two maps $\ell_+:P\to M$ and $\ell_-:P^-\to M$ restrict to the identity on $M$. Their kernels $N$ and $\bar N$ consist of the respective triangular matrices with identity diagonal blocks. Each kernel is normal in its own triangular subgroup, since projecting a conjugate gives a conjugate of the identity.

Order individual indices by the injective lexicographic key $\kappa(i)=(\beta(i),i)$. For a matrix $h$ and a pivot index $a$, let $D_a(h)$ be supported on column $a$, with entry $h_{ia}/h_{aa}$ at $(i,a)$ if $\kappa(a)<\kappa(i)$, and zero elsewhere. In the archive the field inverse of zero is defined to be zero, so this matrix can be formed for every $h$. The clearing assertion below uses $h_{aa}\ne0$. Row $a$ of $D_a(h)$ vanishes. Thus every term in $D_a(h)^2$ vanishes: the only possible intermediate index is $a$, where the second matrix has zero row. The shear $S_a(h)=1-D_a(h)$ has inverse $1+D_a(h)$. Its off-diagonal support has $\beta(a)\le\beta(i)$, so $S_a(h)$ belongs to $P^-$. Left multiplication by $S_a(h)$ leaves earlier rows and the pivot row fixed and, in each later row $i$, replaces entry $h_{ij}$ by
$$
 h_{ij}-\frac{h_{ia}}{h_{aa}}h_{aj}.
$$
With $j=a$ this clears the pivot column below $a$ in key order. This describes `elimKey`, `elimCol` and `elimGL` in `IwahoriFactorization.lean:17–108`. The GL element is constructed there directly from its value and inverse. [Declaration ledger](../sources/SOURCES.md#chapter-7-restricted-pivot-elimination)

**Lemma (restricted triangularization).** Let $K\le G$. Suppose that every $h\in K$ has $h_{aa}\ne0$ for every $a$ (`hdiag`), and that $S_a(h)\in K$ for every such $h,a$ (`helim`). For every $k\in K$ there is $q\in K\cap P^-$ with $qk\in K\cap P$.

*Proof.* As in `exists_mul_mem_blockUpper`, induct on a finite set of pivot columns by adjoining an index $a$ whose key is largest in the new set. The induction assertion for a set $T$ is that some $q\in K\cap P^-$ makes $(qk)_{ij}=0$ whenever $j\in T$ and $\kappa(j)<\kappa(i)$. For the empty set use $q=1$. At the insertion step put $h=qk$. Since $q,k\in K$, the current $h$ is in $K$, so its $a$th pivot is nonzero and $S_a(h)\in K$. The updated multiplier $S_a(h)q$ belongs to $K\cap P^-$, and it clears the desired entries in column $a$.

For an old column $j\in T$ and a row $i$ later than $j$, the old entry $h_{ij}$ is zero. If row $i$ is changed, the correction uses $h_{aj}$, which is also zero because $\kappa(j)<\kappa(a)$. This strict inequality follows from maximality, the distinctness of the inserted index, and injectivity of the key. If row $i$ is unchanged, its old zero persists directly. This proves the invariant. Use all columns at the end. Whenever $\beta(j)<\beta(i)$, the key puts $j$ before $i$, so $qk\in P$. Every intermediate matrix lies in $K$, so `hdiag` applies at each new pivot. The empty index set gives the identity case. $\square$

**Theorem (factorization from restricted pivots).** In addition to `hdiag` and `helim`, assume `hlevi`, $\ell_+(P\cap K)\subseteq K$, and `hlevi'`, $\ell_-(P^-\cap K)\subseteq K$. Then for every $k\in K$ there are
$$
 z\in K\cap\bar N,\qquad y\in K\cap M,\qquad x\in K\cap N,\qquad k=zyx .
$$

*Proof.* Use the lemma and set $p=q^{-1}$ and $h=qk$. Thus $p\in K\cap P^-$, $h\in K\cap P$, and $k=ph$. Set $m_1=\ell_-(p)$ and $m_2=\ell_+(h)$. Reversing the labels changes which inequalities define triangularity and preserves all equal-label tests. In particular the Levi in the reverse order is the same $M$. The hypotheses `hlevi'` and `hlevi` put $m_1$ and $m_2$ in $K$. Applying the reverse projection shows $m_1^{-1}p\in\bar N$. We need the opposite factor on the *left* of the Levi, so conjugate this element by $m_1\in P^-$. Normality of the kernel inside $P^-$ gives
$$
 z=m_1(m_1^{-1}p)m_1^{-1}=p m_1^{-1}\in\bar N .
$$
Equivalently, block-diagonal conjugation acts on each block by left and right multiplication by invertible diagonal blocks, preserving both the zero blocks and the identity blocks of the opposite radical. The forward projection gives $x=m_2^{-1}h\in N$. Take $y=m_1m_2\in M$. All three are in $K$ by its multiplication and inverse laws, and
$$
 (p m_1^{-1})(m_1 m_2)(m_2^{-1}h)=ph=k .
$$
Conversely the product of any such three factors is in $K$. Inverting a factorization of $k^{-1}\in K$ gives the upper–Levi–opposite order for $k$. This is the direction change used by the Jacquet average. $\square$

**Positive congruence depth.** Now let $F$ be a nonarchimedean local field, $\mathcal O$ its integer ring, $\varpi$ a uniformizer, and $v$ its additive valuation with $v(\varpi)=1$. For $m\ge1$, let $K_m$ be the kernel of reduction modulo $\varpi^m$ in $\mathrm{GL}_n(\mathcal O)$. The archive's multiplicative bound by the $m$th power of the uniformizer's value is $v(\cdot)\ge m$ in additive notation. To enter $K_m$, the archive uses a two-sided bound on $g-1$ and $g^{-1}-1$: it implies integrality of both $g$ and $g^{-1}$ on adding the identity, and the bound on $g-1$ gives the reduction. A member of $K_m$ has the bounds on both sides because its inverse is again in the kernel.

For `hdiag`, the diagonal of $h\in K_m$ is $1$ modulo $\varpi^m$, hence consists of units. In the code this is obtained via $K_m\subseteq K_1\subseteq I$, where $I$ is the standard Iwahori. For `helim`, each possibly nonzero entry of $D_a(h)$ has $i\ne a$ and hence numerator in $\varpi^m\mathcal O$. Its denominator is a unit. Both $S_a(h)-1=-D_a(h)$ and $S_a(h)^{-1}-1=D_a(h)$ obey the depth bound. For `hlevi` and `hlevi'`, the difference of the projection and the identity is obtained by keeping precisely the same-label entries of the original difference. Apply this to $g$ and $g^{-1}$, using $\ell(g)^{-1}=\ell(g^{-1})$ in the corresponding triangular group. Both bounds hold, and so both projections land in $K_m$. This proves the factorization for arbitrary ordered labels at positive depth.

**Standard Iwahori.** Let $I$ be the inverse image in $\mathrm{GL}_n(\mathcal O)$ of the invertible upper triangular subgroup over the residue field. The entry tests are integrality everywhere, $v(g_{ij})\ge1$ for $i>j$, and $v(g_{ii})=0$. They suffice because the determinant of the reduction is the product of the nonzero diagonal entries. In particular `hdiag` holds. For `helim`, assume that $\beta$ is monotone in coordinate order. If $\kappa(a)<\kappa(i)$ and the labels agree, then $a<i$ by the tie-breaker. If $\beta(a)<\beta(i)$, monotonicity would contradict $i\le a$, so again $a<i$. The numerator of every active $h_{ia}/h_{aa}$ therefore has valuation at least $1$ and the denominator has valuation $0$. The shear has integral entries, is the identity modulo $\varpi$, and lies in $I$. In the archive the Iwahori entry test is checked directly: the identity entries minus $D_a(h)$ are integral, the entries below the coordinate diagonal have positive valuation, and the diagonal entries remain units. Both projection tests follow by retaining the diagonal entries, keeping or zeroing integral entries, and keeping or zeroing entries of positive valuation below the coordinate diagonal. This uses the same test for each order, including for $P^-$ when the reversed labels are no longer monotone. The shear test only used monotonicity for the original pivot order.

**A two-block calculation over $\mathbb Q_5$.** Take $\beta=(0,0,1)$ and use the standard Iwahori. Put
$$
 k=\begin{pmatrix}2&1&1\\5&11/2&9/2\\5&15/2&59/6\end{pmatrix}.
$$
Pivot $2$ gives $S_1=1-(5/2)(E_{21}+E_{31})$ and
$$
 S_1 k=\begin{pmatrix}2&1&1\\0&3&2\\0&5&22/3\end{pmatrix}.
$$
Pivot $3$ gives $S_2=1-(5/3)E_{32}$, so
$$
 h=S_2S_1 k=\begin{pmatrix}2&1&1\\0&3&2\\0&0&4\end{pmatrix}.
$$
The second shear leaves the earlier zero in row $3$, column $1$ because row $2$ already has zero there. The final pivot is $4$ and its shear is the identity. Thus $\det k=24$. The accumulated shear and its inverse are
$$
 q=\begin{pmatrix}1&0&0\\-5/2&1&0\\5/3&-5/3&1\end{pmatrix},
 \qquad
 p=\begin{pmatrix}1&0&0\\5/2&1&0\\5/2&5/3&1\end{pmatrix}.
$$
Here the $(3,1)$ entry of $q$ is $-5/2+25/6=5/3$. The projections are
$$
 m_1=\begin{pmatrix}1&0&0\\5/2&1&0\\0&0&1\end{pmatrix},
 \qquad
 m_2=\begin{pmatrix}2&1&0\\0&3&0\\0&0&4\end{pmatrix}.
$$
The bottom row of $p m_1^{-1}$ starts with $5/2-(5/3)(5/2)=-5/3$. Solving the upper triangular system for the last column of $x$ gives $2/3$ in row $2$ and $(1-2/3)/2=1/6$ in row $1$. Explicitly,
$$
 z=\begin{pmatrix}1&0&0\\0&1&0\\-5/3&5/3&1\end{pmatrix},
 \quad
 y=\begin{pmatrix}2&1&0\\5&11/2&0\\0&0&4\end{pmatrix},
 \quad
 x=\begin{pmatrix}1&0&1/6\\0&1&2/3\\0&0&1\end{pmatrix}.
$$
The last column of $yx$ has entries $1,9/2,4$. The bottom row of $zyx$ is $(5,15/2,4-5/3+(5/3)(9/2))=(5,15/2,59/6)$, and its first two rows are those of $k$. All three pivots have $v_5=0$. Each nonzero off-diagonal entry of $S_1,S_2,q,p,m_1,z$ has valuation $1$, whereas the upper off-diagonal entries of $h,m_2$ that are nonzero have valuation $0$. The nonzero lower off-diagonal entries of $k,z,y$ have valuation $1$, and the nonzero upper off-diagonal entries of $k,y,x$ have valuation $0$. They all have unit diagonals. Thus $z,y,x$ pass all three Iwahori tests. In particular the $(2,1)$ entry $5$ of $y$ is within the first block, exactly where the first shear contributes to the Levi.

**What can fail.** In $\mathrm{GL}_2(\mathbb Z_3)$, the matrix $\begin{pmatrix}3&1\\1&1\end{pmatrix}$ has determinant $2$ and a nonunit leading pivot. Any lower-unitriangular, diagonal, upper-unitriangular factorization over $\mathbb Q_3$ has lower coefficient $1/3$ because the first column equals $(3,3z_{21})^t$. That shear leaves the integral subgroup. For the coordinate swap, the leading entry is zero. Every product in the prescribed order has nonzero upper-left entry, namely the first diagonal entry of its Levi factor. The swap therefore gives failure even in the ambient field group.

There is also a subgroup over a field for which the two projections and the nonzero-pivot condition hold, but the shears do not stay in the subgroup. For the singleton blocks over $\mathbb Q$, let $K$ be the cyclic subgroup generated by $b=\begin{pmatrix}2&1\\1&2\end{pmatrix}$. Its powers have diagonal entries $(3^r+1)/2$ and two off-diagonal entries $(3^r-1)/2$ for every integer $r$, by the eigenvectors $(1,1)^t$ and $(1,-1)^t$. The diagonal entries are nonzero, and each triangular intersection is trivial because $3^r=1$ only for $r=0$. Both projection hypotheses then hold on the identity alone. The shear $1-E_{21}/2$ at $b$ is outside $K$, and all three permitted factor groups are trivial, so $b$ cannot be their product.

**Sources and use.** The proof follows `IwahoriFactorization.lean:17–199,210–383` in A2, with the group constructions supplied by `Iwasawa.lean:19–34` and `InductionParabolicGroups.lean:14–186`. The nonzero-pivot induction and the proof of the four hypotheses are local [Lean, read], author-level R3. The rational matrices and the subgroup counterexample are textbook calculations. Casselman's discussion and Proposition 1.4.4 record the local factorization in the classical setting and include conjugation conditions in the terminology. Here the product identity is the input that the archive passes to the Jacquet lift. [Casselman, p. 14](https://personal.math.ubc.ca/~cass/research/pdf/p-adic-book.pdf#page=14) · [Archive, pin and declaration ledger](../sources/SOURCES.md#chapter-7-restricted-pivot-elimination)

The two local factorizations at lines 336–353 feed `jacquetFixedMap_surjective_congruenceSubgroup` at lines 521–524 and `jacquetFixedMap_surjective_iwahori` at lines 528–531, respectively. Each consumer supplies compactness and openness separately. The [averaging and rank-torus contraction arguments](#74324-jacquets-lemma-and-admissibility-at-congruence-level) and the [finite-length chain](#74319-why-normalized-jacquet-modules-have-finite-length) are developed in their respective sections.

#### 7.4.3.26 How Gaussian elimination produces double-coset representatives

The geometric lemma uses pieces supported on $P\dot wQ$. Before ordering these pieces, we need to put an arbitrary matrix $g$ in one of them. Ordinary Gaussian elimination allows row swaps. A row swap can change the orbit under left multiplication by upper triangular matrices. We record the pivot locations in a permutation and use triangular matrices to clear rows and columns. The calculation works over any field. For the geometric lemma, take that field to be the non-Archimedean local field of §7.4.3.4.

**Example ($\mathrm{GL}_2$).** Work over $\mathbb Q$, which also gives matrices over $\mathbb Q_p$. Let $g=\begin{pmatrix}5&7\\2&3\end{pmatrix}$, of determinant $1$, and write $E_{ij}$ for the matrix with a $1$ at $(i,j)$ and zeros elsewhere. Start with the last row. Its first entry, $2$, is the pivot. Subtract $3/2$ times column $1$ from column $2$, then subtract $5/2$ times row $2$ from row $1$:

$$
g\underbrace{\begin{pmatrix}1&-3/2\\0&1\end{pmatrix}}_{R}
=\begin{pmatrix}5&-1/2\\2&0\end{pmatrix},\qquad
\underbrace{\begin{pmatrix}1&-5/2\\0&1\end{pmatrix}}_{L}gR
=\begin{pmatrix}0&-1/2\\2&0\end{pmatrix}.
$$

The first row now has its only nonzero entry in column $2$, which has no other nonzero entry. The two clearing matrices for that row are identities. The reduced matrix is $D\dot w$, with $D=\operatorname{diag}(-1/2,2)$ and $\dot w=\begin{pmatrix}0&1\\1&0\end{pmatrix}$. The factors $b_{\mathrm L}=L^{-1}D$ and $b_{\mathrm R}=R^{-1}$ are invertible upper triangular. Their product with $\dot w$ recovers all four original entries.

$$
\begin{aligned}
b_{\mathrm L}\dot w
&=\begin{pmatrix}-1/2&5\\0&2\end{pmatrix}
  \begin{pmatrix}0&1\\1&0\end{pmatrix}
=\begin{pmatrix}5&-1/2\\2&0\end{pmatrix},\\
(b_{\mathrm L}\dot w)b_{\mathrm R}
&=\begin{pmatrix}5&-1/2\\2&0\end{pmatrix}
  \begin{pmatrix}1&3/2\\0&1\end{pmatrix}
=\begin{pmatrix}5&5(3/2)-1/2\\2&2(3/2)+0\end{pmatrix}
=\begin{pmatrix}5&7\\2&3\end{pmatrix}.
\end{aligned}
$$

**Example ($\mathrm{GL}_3$).** Let $g=\begin{pmatrix}-3&5&3\\3&-10&-11\\0&5&10\end{pmatrix}$, of determinant $30$. The pivot in row $3$ is $5$ in column $2$. Right multiplication by $C_3=I-2E_{23}$ replaces column $3$ by column $3$ minus twice column $2$. Left multiplication by $A_3=I-E_{13}+2E_{23}$ then uses row $3$ to clear column $2$ in rows $1$ and $2$.

$$
gC_3=\begin{pmatrix}-3&5&-7\\3&-10&9\\0&5&0\end{pmatrix},
\qquad A_3gC_3=\begin{pmatrix}-3&0&-7\\3&0&9\\0&5&0\end{pmatrix}.
$$

The pivot in row $2$ is now $3$ in column $1$. Right multiplication by $C_2=I-3E_{13}$ clears the $9$ to its right. Left multiplication by $A_2=I+E_{12}$ clears the $-3$ above it. Row $1$ then has its pivot in column $3$, with all other entries of its row and column already zero. The third step uses identity multipliers.

$$
A_3gC_3C_2=\begin{pmatrix}-3&0&2\\3&0&0\\0&5&0\end{pmatrix},
\qquad A_2A_3gC_3C_2=\begin{pmatrix}0&0&2\\3&0&0\\0&5&0\end{pmatrix}.
$$

The row-to-pivot-column list is $(3,1,2)$, so the permutation sending columns to rows is $w=(123)$, with list $(2,3,1)$. Put $D=\operatorname{diag}(2,3,5)$. The accumulated multipliers and the factors obtained by inversion are

$$
\begin{aligned}
L=A_2 A_3&=\begin{pmatrix}1&1&1\\0&1&2\\0&0&1\end{pmatrix},
& R=C_3 C_2&=\begin{pmatrix}1&0&-3\\0&1&-2\\0&0&1\end{pmatrix},\\
b_{\mathrm L}=L^{-1}D&=\begin{pmatrix}2&-3&5\\0&3&-10\\0&0&5\end{pmatrix},
& b_{\mathrm R}=R^{-1}&=\begin{pmatrix}1&0&3\\0&1&2\\0&0&1\end{pmatrix}.
\end{aligned}
$$

Right multiplying $b_{\mathrm L}$ by $\dot w$ takes its columns in order $2,3,1$. The first two columns of the subsequent product with $b_{\mathrm R}$ stay fixed. The third is three times the first plus twice the second plus the third.

$$
\begin{aligned}
b_{\mathrm L}\dot w
&=\begin{pmatrix}2&-3&5\\0&3&-10\\0&0&5\end{pmatrix}
  \begin{pmatrix}0&0&1\\1&0&0\\0&1&0\end{pmatrix}
=\begin{pmatrix}-3&5&2\\3&-10&0\\0&5&0\end{pmatrix},\\
(b_{\mathrm L}\dot w)b_{\mathrm R}
&=\begin{pmatrix}
-3&5&3(-3)+2(5)+2\\
3&-10&3(3)+2(-10)+0\\
0&5&3(0)+2(5)+0
\end{pmatrix}
=\begin{pmatrix}-3&5&3\\3&-10&-11\\0&5&10\end{pmatrix}.
\end{aligned}
$$

**Definitions.** Let $F$ be a field, $n\ge 0$, and $G=\mathrm{GL}_n(F)$. We use indices $1,\ldots,n$ in formulas. A2 uses `Fin n`, starting at zero. The Borel subgroup $B$ consists of the invertible matrices $b$ satisfying $b_{ij}=0$ for $j<i$. For a permutation $w$ set $(\dot w)_{ij}=\delta_{i,w(j)}$. Thus $\dot w e_j=e_{w(j)}$, $\dot u\dot v=\dot{uv}$ with $uv(j)=u(v(j))$, and

$$
(M\dot w)_{rc}=M_{r,w(c)},\qquad
(\dot w M)_{rc}=M_{w^{-1}(r),c}.
$$

For subgroups $P,Q\subseteq G$, the double coset $P\dot wQ$ consists of all $p\dot wq$ with $p\in P$ and $q\in Q$. For a block labeling $\beta$ on the coordinates, $P_\beta$ consists of those $p\in G$ with $p_{ij}=0$ when $\beta(j)<\beta(i)$. If the labels are weakly increasing, this is the usual standard block upper triangular subgroup. Arbitrary labels allow the same condition in reordered coordinates. We take $P=P_\beta$ and $Q=P_\gamma$ for labelings $\beta,\gamma$ with nonnegative integer values.

**Lemma (one more reduced row) [Lean, read].** Call row $i$ reduced if it has precisely one nonzero entry, at column $p(i)$, and that entry is the only nonzero entry in column $p(i)$. If $H\in G$ has all rows below $i$ reduced, there exist upper unitriangular matrices $A,C$ for which $AHC$ has all rows from $i$ to $n$ reduced.

**Proof.** Invertibility rules out a zero row. Let $j$ be the least column with $H_{ij}\ne0$ and set $a=H_{ij}$. The columns of the previously reduced pivots have zero entry in row $i$, so $j$ is a new pivot column. In each row below $i$, the entry in column $j$ is zero.

First put $C=I+\sum_{c>j}v_c E_{jc}$ with $v_c=-H_{ic}/a$ for $c>j$ and $v_c=0$ otherwise. For $M=HC$ we have $M_{rc}=H_{rc}+H_{rj}v_c$. The entries of row $i$ to the left of $j$ are already zero, those to its right become zero and $M_{ij}=a$. Every row below $i$ stays fixed since $H_{rj}=0$ there. Every old pivot column stays fixed since its coefficient $v_{p(r)}$ vanishes, even when that column lies to the right of $j$.

Next put $A=I+\sum_{r<i}u_r E_{ri}$ with $u_r=-M_{rj}/a$ for $r<i$ and $u_r=0$ otherwise. Then $(AM)_{rc}=M_{rc}+u_r M_{ic}$. Only column $j$ can change, and every entry above row $i$ in that column becomes zero. Row $i$ and the rows below it stay fixed. Both multipliers have diagonal $1$, so they belong to $B$. In `RowsReduced` the witness is a function $p$ on all coordinates with its conditions imposed only on the processed rows. The step updates $p(i)$ to $j$ and leaves each previously assigned pivot unchanged.

**Proposition (Borel and block-parabolic coverage) [Lean, read].** For every $g\in G$, some $w$ and $b_{\mathrm L},b_{\mathrm R}\in B$ satisfy $g=b_{\mathrm L}\dot w b_{\mathrm R}$. For every pair of labelings $\beta,\gamma$ as above, some $v$ and $p\in P_\beta$, $q\in P_\gamma$ satisfy $g=p\dot v q$. In particular, as sets of matrices,

$$
G=\bigcup_{w\in S_n} B\dot wB
 =\bigcup_{v\in S_n} P_\beta\dot v P_\gamma .
$$

**Proof.** Start with the empty set of reduced rows. Move from the last row to the first by the lemma. If $H=LgR$, after a step we have $AHC=(AL)g(RC)$. New row multipliers accumulate on the left of $L$ and new column multipliers on the right of $R$. The archive inducts on the number $d$ of processed rows. `RowsReduced` holds from the zero-based index $n-d$, and $d=n$ gives the condition on every row. This includes $n=0$, for which the empty permutation and identity matrices suffice.

At the end, two different rows cannot have the same pivot column because each such column has only one nonzero entry. Therefore $p$ is injective and hence bijective on the finite coordinate set. Set $w=p^{-1}$ and $D_{ii}=(LgR)_{i,p(i)}$, with $D$ diagonal. In row $i$, the entry of $D\dot w$ in column $c$ is $D_{ii}$ when $w(c)=i$, equivalently $c=p(i)$, and zero otherwise. Hence $LgR=D\dot w$. The pivot entries make $D$ invertible, so $L^{-1}D$ and $R^{-1}$ are in $B$ and give the required factors.

For the block groups, choose permutations $s,t$ such that $\beta\circ s$ and $\gamma\circ t$ are weakly increasing. A2 uses `Tuple.sort` for these two independent changes of coordinates. Apply Borel coverage to $\dot s^{-1} g\dot t$ and write the result as $b_{\mathrm L}\dot w b_{\mathrm R}$. If $\delta$ is weakly increasing and $\delta(j)<\delta(i)$, then $j<i$. This implies that every matrix in $B$ lies in $P_\delta$ in the sorted coordinates. For any $b\in G$ the entry of $\dot s b\dot s^{-1}$ at $(r,c)$ is $b_{s^{-1}(r),s^{-1}(c)}$. It follows that $\dot s b\dot s^{-1}\in P_\beta$ exactly when $b\in P_{\beta\circ s}$, and the same calculation with $t,\gamma$ works on the right. Undoing the changes of coordinates now gives

$$
g=\underbrace{(\dot s b_{\mathrm L}\dot s^{-1})}_{p\in P_\beta}\,
  \underbrace{\dot{(swt^{-1})}}_{\dot v}\,
  \underbrace{(\dot t b_{\mathrm R}\dot t^{-1})}_{q\in P_\gamma}.
$$

Each product on either right-hand union lies in $G$, since both outer factors and the permutation matrix are invertible. This proves the reverse inclusions.

**The two sorts in the $\mathrm{GL}_3$ example.** Take $\beta=(1,0,1)$, $\gamma=(0,1,0)$, $s=(12)$ and $t=(23)$. These give $\beta\circ s=(0,1,1)$ and $\gamma\circ t=(0,0,1)$. For $\widetilde g=\dot s g\dot t^{-1}$ the sorted input is exactly the matrix $g$ in the example. The middle permutation for $\widetilde g$ is $s(123)t^{-1}=1$. The two factors, expressed in the original coordinates, give

$$
\widetilde g
=\begin{pmatrix}3&0&-10\\-3&2&5\\0&0&5\end{pmatrix}
 \begin{pmatrix}1&3&0\\0&1&0\\0&2&1\end{pmatrix}
=\begin{pmatrix}3&-11&-10\\-3&3&5\\0&10&5\end{pmatrix}.
$$

For $\beta$ the forbidden entries are $(1,2),(3,2)$, and for $\gamma$ they are $(2,1),(2,3)$. These zeros occur in the respective factors.

**Why the conventions matter.** In the $\mathrm{GL}_2$ example, exchanging the roles of the two displayed Borel factors gives $(b_{\mathrm R}\dot w b_{\mathrm L})_{21}=-1/2$, whereas $g_{21}=2$. An upper triangular left multiplier adds a later row to an earlier row. An upper triangular right multiplier adds an earlier column to a later column. With lower triangular subgroups the identity double coset changes. For instance $I+E_{12}$ belongs to the upper triangular identity coset, and lies outside the lower triangular identity coset. In $\mathrm{GL}_3$, interpreting the row-to-column list as the column-to-row permutation would give $\dot w^{-1}$. Its $(3,1)$ entry is $1$, while $g_{31}=0$. For upper triangular factors $X,Y$ we have $(XMY)_{31}=X_{33}M_{31}Y_{11}$. Thus no upper triangular invertible factors on the two sides of $\dot w^{-1}$ can recover this $g$. Finally, deleting invertibility allows $\begin{pmatrix}1&2\\0&0\end{pmatrix}$, whose last row supplies no pivot. Its determinant also prevents membership in any $B\dot wB$ or $P_\beta\dot vP_\gamma$.

**Use in the geometric lemma.** `GeometricLemmaCells.lean:322–341` passes $\dot s^{-1}g\dot t$ to `exists_mem_doubleCoset_permGL` at line 333. It unpacks the left and right Borel factors at line 334 and returns the witnesses in $P\dot v Q$ at lines 335–341. `GeometricLemmaFiltration.lean:132` takes this membership for its original $g$. The finite set there is the image of permutations under their rank arrays. At lines 133–140 the code finds the index of the array for $v$, uses the chosen permutation for that array, and transfers the membership to the chosen cell using `cellRank_of_mem_doubleCoset` and `mem_doubleCoset_of_cellRank_eq`. The uniqueness at lines 141–150 is uniqueness of the **index** in this enumeration. `GeometricLemmaUnnormalized.lean:54–69` uses the resulting cover to identify the last support union with $G$. The rank-array criterion and the passage to the Jacquet support filtration are supplied by [§7.4.3.4](#7434-from-one-cell-to-the-full-bruhat-filtration), with the level and support inputs in [§7.4.3.5](#7435-levels-in-the-unipotent-radical-and-supports-on-a-cell).

[§7.4.3.27](#74327-why-the-same-matrix-gives-only-one-permutation) proves that the Borel permutation is unique and identifies the double-coset quotient.

**Reading scope and classical sources.** The coverage proof above follows `FiniteBruhat.lean:11–81,90–287` and `GeometricLemmaCells.lean:304–341`, with the block subgroup from `Iwasawa.lean:19–34`. These are paths under `lean/src/GroundTheory/AutomorphicForms` in Alpöge with Claude’s A2, SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. This is local proof-body reading (R3). The archive’s separate Borel uniqueness chain is `perm_eq_one_of_forall_le`, `borel_diag_ne_zero`, `eq_of_permGL_mem_doubleCoset`, `doubleCoset_permGL_injective` and `bruhat_decomposition` (`FiniteBruhat.lean:54–59,83–88,289–325`). The proposition here asserts existence. For the block groups, permutation matrices supported inside a single block can already represent the same double coset as the identity. The inherited criterion for equality of cells uses `cellRank_of_mem_doubleCoset`, `cellRank_permGL`, `permGL_mem_doubleCoset_of_card` and `mem_doubleCoset_of_cellRank_eq`. The downstream averages and surjectivity retain their conditions from §§7.4.3.3–5. Lean kernel replay, proof-term reachability from `Main` and independent review of this reading remain pending. The separate compact-subgroup factorization is in [§7.4.3.25](#74325-from-restricted-pivot-elimination-to-iwahori-factorization). For the column-reduction proof with a monomial core used elsewhere in A2, see [§13.4.23](13-greens-theorem-and-the-literature-layer.md#13423-column-reduction-and-the-unique-monomial-core-bruhat-decomposition).

The classical rational Bruhat decomposition appears in Borel and Tits (1965), §5.15, pp. 100–101, using the unipotent radical and the normalizer of a maximal split torus. Bernstein and Zelevinsky (1977), §6.4, p. 468, use parabolic double cosets in the reductive local-field setting. Zelevinsky (1980), §1.6, pp. 171–172, uses matrices of block intersection sizes to index the $\mathrm{GL}_n$ geometric-lemma pieces. The row calculations above explain the particular A2 construction. [Borel–Tits](https://www.numdam.org/item/PMIHES_1965__27__55_0.pdf) · [Bernstein–Zelevinsky](https://www.numdam.org/item/ASENS_1977_4_10_4_441_0.pdf) · [Zelevinsky](https://www.numdam.org/item/ASENS_1980_4_13_2_165_0.pdf) · [Declaration table](#borel-elimination-and-parabolic-cell-coverage)

#### 7.4.3.27 Why the same matrix gives only one permutation

Gaussian elimination in [§7.4.3.26](#74326-how-gaussian-elimination-produces-double-coset-representatives) places each invertible matrix in a Borel double coset. Does a different pair of triangular factors give a different permutation? The proof compares two proposed representatives after cancelling the outside factors. At one entry in each column, a diagonal entry of an invertible triangular matrix forces an inequality between the two proposed row positions. A permutation cannot send every index to a weakly smaller one and at least one index to a strictly smaller one.

**First example.** Take the same rational matrix $g=\begin{pmatrix}5&7\\2&3\end{pmatrix}$ as in §7.4.3.26. The standard line is $F_1=\mathbb Q e_1$. The first column spans $gF_1=\mathbb Q(5,2)^{\mathsf T}$, which meets $F_1$ in dimension $0$. Any invertible upper triangular left factor preserves $F_1$, and a right factor of the same kind preserves the span of the first column. Thus this matrix cannot come from the identity permutation, whose first column spans $F_1$. In three dimensions the same calculation with a single line can leave several candidates. Using every pair of flag steps will distinguish them.

**Definitions.** Let $F$ be any field, $n\ge 0$, $G=\mathrm{GL}_n(F)$ and $B$ its upper triangular subgroup. Write $S_n$ for the permutations of $\{1,\ldots,n\}$. In A2 the ordered indices are zero-based and denoted by `Fin n`. We use the column-to-row convention $\dot w e_a=e_{w(a)}$, so $\dot u\dot v=\dot{uv}$ with $uv(a)=u(v(a))$. In particular,

$$
(X\dot w)_{r,a}=X_{r,w(a)},\qquad
(\dot wY)_{r,a}=Y_{w^{-1}(r),a}.
$$

Write $B g B=\{x g y:x,y\in B\}$, and write $[g]$ for the class of $g$ in the set $B\backslash G/B$ of double cosets. Two matrices have the same class exactly when one is in the double coset of the other. Indeed, if $h=xgy$ with $x,y\in B$, then $BhB=B x g y B=BgB$ by subgroup closure and inverses. The reverse implication follows from $h\in BhB$.

**Lemma (two representatives) [Lean, read].** If $\dot\tau\in B\dot\sigma B$, then $\sigma=\tau$.

**Proof.** Write $\dot\tau=x\dot\sigma y$ with $x,y\in B$. Then $x\dot\sigma=\dot\tau y^{-1}$ and $y^{-1}\in B$. At row $\tau(a)$ and column $a$ this gives

$$
x_{\tau(a),\sigma(a)}
=(y^{-1})_{\tau^{-1}(\tau(a)),a}
=(y^{-1})_{a,a}\ne 0 .
$$

The last inequality holds because the determinant of an invertible upper triangular matrix is the nonzero product of its diagonal entries. The entry of $x$ must be on or above the diagonal, so $\tau(a)\le\sigma(a)$ for every $a$. Set $\pi=\tau\sigma^{-1}$. Substituting $a=\sigma^{-1}(r)$ gives $\pi(r)\le r$. Since $\pi$ is bijective, $\sum_r \pi(r)=\sum_r r$ as a sum of natural-number indices. Consequently the nonnegative differences $r-\pi(r)$ sum to zero and each difference vanishes, regardless of the characteristic of $F$. Therefore $\pi=1$ and $\tau=\sigma$. The determinant step is `borel_diag_ne_zero` and the finite-order step is `perm_eq_one_of_forall_le`. [A2 declaration ledger](#borel-uniqueness-and-the-double-coset-quotient)

**Theorem (unique Borel label and double-coset bijection) [Lean, read].** For every field $F$ and every $n\ge 0$, each $g\in G$ has a unique $w\in S_n$ such that $g\in B\dot wB$. In particular,

$$
G=\coprod_{w\in S_n} B\dot w B,\qquad
S_n\xrightarrow{\ \sim\ }B\backslash G/B,\quad w\longmapsto[\dot w].
$$

**Proof.** Suppose $g\in B\dot\sigma B\cap B\dot\tau B$. The equality of cosets through $g$ gives $B\dot\sigma B=BgB=B\dot\tau B$. Thus $\dot\tau\in B\dot\sigma B$, and the lemma gives $\sigma=\tau$. This is the archive's `doubleCoset_permGL_injective`, which starts with a common matrix $g$. Existence is the Borel case of §7.4.3.26, used directly by `bruhat_decomposition`. The cover and the empty intersections for distinct indices give the disjoint union.

For the quotient map, equality $[\dot\sigma]=[\dot\tau]$ supplies $x,y\in B$ with $\dot\tau=x\dot\sigma y$. Apply the lemma to obtain injectivity. Given a quotient class $q$, choose a representative $g$ in $G$. Coverage gives $g\in B\dot wB$. Then $[\dot w]=[g]=q$, proving surjectivity. The inverse sends $[g]$ to the unique label of $g$. It is independent of the representative because every element of $BgB$ lies in the same $B\dot wB$. In `bijective_mk_permGL` the chosen representative is `q.out` and `out_eq'` identifies its class with $q$. Also, if $\dot\sigma=\dot\tau$, then $\dot\tau\in B\dot\sigma B$, so $\sigma=\tau$. This last consequence gives the separate matrix-map statement `permGL_injective`.

When $n=0$, the zero-dimensional vector space has one automorphism, and $G$, $B$ and $S_0$ are all singletons. The determinant is the empty product $1$ and the sum of indices is empty. Both the disjoint union and the quotient assertion still hold.

**Reading the label from two complete flags.** Let $F_i=\operatorname{span}(e_1,\ldots,e_i)$ for $0\le i\le n$, with $F_0=0$. Put $d_{ij}(g)=\dim(F_i\cap gF_j)$. If $g=X\dot wY$ with $X,Y\in B$, then $YF_j=F_j$ and $X^{-1}F_i=F_i$. Applying $X^{-1}$ to the intersection gives

$$
d_{ij}(g)=\dim(F_i\cap\dot w F_j)
=\#\{a\le j:w(a)\le i\}.
$$

Equivalently, project $gF_j$ onto the last $n-i$ coordinates. The map has kernel $F_i\cap gF_j$ and is represented in the first $j$ columns of $g$ by the southwest rectangle with rows $i+1,\ldots,n$. Hence $d_{ij}(g)$ is $j$ minus its rank, with zero rank for an empty rectangle. The difference $d_{ij}-d_{i,j-1}$ first reaches $1$ at $i=w(j)$. Equivalently, the mixed difference $d_{ij}-d_{i-1,j}-d_{i,j-1}+d_{i-1,j-1}$ is $1$ precisely at $(w(j),j)$. This explains how complete-flag data recover the column-to-row label used in the theorem.

**The two hand calculations.** We keep the Borel factors from §7.4.3.26. In each array below the row and column indices start at $0$.

*In $\mathrm{GL}_2(\mathbb Q)$*, put $s=(12)$, $X=\begin{pmatrix}-1/2&5\\0&2\end{pmatrix}$ and $Y=\begin{pmatrix}1&3/2\\0&1\end{pmatrix}$. The lower entries of $X$ and $Y$ vanish, and their determinants are $-1$ and $1$. Multiplying by $\dot s$ on the right swaps the columns of $X$. The next multiplication adds $3/2$ times the first column to the second:

$$
X\dot s=\begin{pmatrix}5&-1/2\\2&0\end{pmatrix},\qquad
(X\dot s)Y=\begin{pmatrix}5&5(3/2)-1/2\\2&2(3/2)\end{pmatrix}
=\begin{pmatrix}5&7\\2&3\end{pmatrix}.
$$

The nonempty southwest rectangles for $i=1$ are $(2)$ and $(2,3)$, of rank $1$ each. For $i=0$ the first column is nonzero and the full matrix has determinant $1$. For $i=2$ all projected ranks vanish. Including the empty first column of the array gives

$$
(d_{ij}(g))=\begin{pmatrix}0&0&0\\0&0&1\\0&1&2\end{pmatrix}.
$$

The first rises occur at rows $2,1$ for columns $1,2$ respectively, giving $s$ alone. For the single block of size $2$, the block group is $P=\mathrm{GL}_2(\mathbb Q)$ and $\dot s$ belongs to $P$. In fact replacing the right Borel by $P$ alone already suffices. The formula $g=X I(\dot sY)$ has right factor $\dot sY=\begin{pmatrix}0&1\\1&3/2\end{pmatrix}$ in $P$, with determinant $-1$. Thus $B\dot s P=BIP$, while $X$ is still upper triangular. With $P$ on both sides the same two representatives give $P\dot sP=PIP$. The surviving flag steps $0,V$ give intersection dimensions $0,0,0,2$ in row order for either label.

*In $\mathrm{GL}_3(\mathbb Q)$*, take $w=(123)$, with list $(2,3,1)$. The factors and both products are

$$
\begin{aligned}
X&=\begin{pmatrix}2&-3&5\\0&3&-10\\0&0&5\end{pmatrix},&
Y&=\begin{pmatrix}1&0&3\\0&1&2\\0&0&1\end{pmatrix},\\
X\dot w&=\begin{pmatrix}-3&5&2\\3&-10&0\\0&5&0\end{pmatrix},&
(X\dot w)Y&=\begin{pmatrix}
-3&5&-9+10+2\\
3&-10&9-20\\
0&5&0+10
\end{pmatrix}
=\begin{pmatrix}-3&5&3\\3&-10&-11\\0&5&10\end{pmatrix}.
\end{aligned}
$$

The factors are upper triangular with determinants $30$ and $1$. The first product lists columns $2,3,1$ of $X$, and $Y$ fixes the first two and adds three times column $1$ and twice column $2$ to column $3$. For $i=1$ the southwest ranks at $j=1,2,3$ are $1,2,2$: the projection of column $1$ is $(3,0)^{\mathsf T}$ and the first two projected columns have determinant $15$. For $i=2$ the bottom row gives ranks $0,1,1$. For $i=0$ the first $j$ columns are independent since $\det g=30$, and for $i=3$ the projection is zero. Thus

$$
(d_{ij}(g))=
\begin{pmatrix}
0&0&0&0\\
0&0&0&1\\
0&1&1&2\\
0&1&2&3
\end{pmatrix}.
$$

The rises give $(2,3,1)$. In particular $w^{-1}$ has list $(3,1,2)$ and would give $d_{2,1}=0$ in place of $1$. In entry terms its first column has its $1$ in row $3$, so the $(3,1)$ entry of any $X'\dot w^{-1}Y'$ with $X',Y'\in B$ is $X'_{33}Y'_{11}\ne0$, whereas $g_{31}=0$.

Now let $P$ preserve $F_2$, the block group for $(2,1)$. Put $t=(12)$ within the first block. Then $\dot t\in P$ and $tw=(23)$ with list $(1,3,2)$. The same $g$ has the factorization

$$
g=(X\dot t)\dot{(tw)}Y,\qquad
X\dot t=\begin{pmatrix}-3&2&5\\3&0&-10\\0&0&5\end{pmatrix}.
$$

Here the two lower-left entries vanish, the leading block has determinant $-6$ and the final diagonal block is $5$. The right factor $Y$ remains upper triangular. The columns of $X\dot t$ in order $1,3,2$ give the same $X\dot w$ displayed above. This is a failure of uniqueness after weakening just the left triangular hypothesis to block upper triangularity. At the level of representatives, $P\dot wB=P\dot{(tw)}B$, and the equality also holds with $P$ on the right. Both representatives give $d_{2,2}=1$ for the surviving nontrivial pair of partial flag steps. More generally, left and right permutations supported in blocks can be absorbed into the corresponding block groups. For the existing block rank criterion see [§7.4.3.4](#7434-from-one-cell-to-the-full-bruhat-filtration).

**Borel use in Chapter 7.** In `WhittakerCells.lean:282–287`, `bruhatCell g` takes the label supplied by coverage and comes with its membership witness. At :289–295, `bruhatCell_eq_iff` invokes `doubleCoset_permGL_injective` on that witness and any proposed membership. The specialization `bruhatCell_permGL` evaluates the label on a permutation matrix, and `bruhatCell_mul_mul` makes the label invariant under the two Borel factors. For Borel cells the southwest rank `llRank` measures the quotient projection in the complete-flag calculation. For zero-based $i,j<n$, `llRank i j g` is the rank of rows $i,\ldots,n-1$ and columns $0,\ldots,j$, so in the flag notation above it is $(j+1)-d_{i,j+1}(g)$. The separate rank interface `bruhatCell_eq_iff_llRank` is listed under the [Borel declaration ledger](#borel-uniqueness-and-the-double-coset-quotient).

**Sources and reading status.** Borel and Tits give the rational Bruhat decomposition with disjoint cells in §5.15, pp. 100–101 of their 1965 paper. The entry proof and quotient argument here follow `FiniteBruhat.lean:54–59,83–88,289–325,331–356` in Alpöge with Claude's A2, SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`, with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The determinant, finite sum and double-coset interfaces are from Mathlib. The flag interpretation and calculations explain the same label in ordinary linear algebra. The reading grade is local author-level R3. Same-source review of this subsection, different-source review, kernel replay and proof-term reachability from `Main` are pending. [Borel–Tits](https://www.numdam.org/item/PMIHES_1965__27__55_0.pdf) · [Pinned declarations](../sources/SOURCES.md#ch07-borel-uniqueness)

#### 7.4.3.28 Why compact-subgroup averaging needs no topology on the representation space

In [§7.4.3.3](#7433-compact-bumps-and-averaged-kernels-on-a-single-cell), averaging replaces an induced section by one in the same Jacquet class that vanishes on a specified cell. In [§7.4.3.4](#7434-from-one-cell-to-the-full-bruhat-filtration), averaging instead kills a finite collection of coinvariant relations and lets cell evaluation descend. Both arguments take place in algebraic complex vector spaces. The topological input is on the group: an open stabilizer cuts a compact subgroup into finitely many cosets. Each coset contributes one value and carries the same weight.

**Example 1 (a nonnormal stabilizer in $\mathrm{GL}_2$).** Put $G=\mathrm{GL}_2(\mathbb Q_2)$ and $K=\mathrm{GL}_2(\mathbb Z_2)$. This subgroup is compact and open: it is the subset of the compact open set of integral matrices on which the determinant is a unit, a condition read modulo $2$. Reduction maps $K$ onto $\mathrm{GL}_2(\mathbb F_2)$, since lifting matrix entries preserves odd determinant. Write $e_1,e_2$ for the standard columns. Let $S\le K$ be the preimage of the stabilizer of $e_1$, and set $f=1_S$ on all of $G$. The set $S$ is compact open, so $f$ is locally constant. Its full right stabilizer is $S$: membership is preserved by right multiplication by $S$, and the test at $1$ excludes any other element.

The six invertible matrices over $\mathbb F_2$ have three possible first columns and two choices of second column for each. The subgroup fixing $e_1$ has order two. It is nonnormal because interchanging the coordinate columns conjugates it to the distinct stabilizer of $e_2$. The cosets $rS$ are indexed by the first column of $r$ modulo $2$. In the order $e_1,e_2,e_1+e_2$, the values at representatives are $1,0,0$. Averaging gives $1/3$ at $1$. At any $x\in K$, left multiplication by $x$ permutes the three columns, and for $x\notin K$ all the terms vanish. Thus the average is $\tfrac13 1_K$. The principal subgroup $D=\ker(K\to\mathrm{GL}_2(\mathbb F_2))$ has index $6$ and lies in $S$. At that resolution the sum at $1$ is $2$, and $2/6=1/3$.

Now take $s=\begin{pmatrix}0&1\\1&0\end{pmatrix}$. The subgroup for $R_s f$, where $R_s f(x)=f(xs)$, is $sSs^{-1}$. The simultaneous refinement of $S$ and $sSs^{-1}$ is $D$, since a matrix fixing both columns modulo $2$ is the identity. The six refined terms for $R_s f$ contain exactly two ones, so its average is again $\tfrac13 1_K$. Trying to right multiply representatives of the original three cosets can fail. Choose lifts with column pairs $(e_1,e_2)$, $(e_2,e_1+e_2)$ and $(e_1+e_2,e_2)$. Every first column after multiplication by $s$ is different from $e_1$, so this three-term recipe gives zero at $1$. Replacing the middle representative by the lift of $(e_2,e_1)$ preserves its coset and changes the recipe to $1/3$. This exhibits the role of stability in changing representatives.

**Example 2 (the $(2,1)$ radical of $\mathrm{GL}_3$).** Over $F=\mathbb Q_3$, write $\mathcal O=\mathbb Z_3$ and $n(x,y)=1+xE_{13}+yE_{23}$. These matrices form the upper unipotent radical $N$ of the $(2,1)$ parabolic. Multiplication adds the two coordinates. The subgroups $K'=n(\mathcal O,\mathcal O)$ and $K=n(\mathcal O,3\mathcal O)$ are compact open in $N$, of relative index $[K':K]=3$. In the ambient group put $J=\mathrm{GL}_3(\mathcal O)$ and let $H$ be the inverse image in $J$ of the subgroup $\{n(a,b):a,b\in\mathbb F_3\}$. The determinant-unit condition and reduction show that $J$, $H$ and each principal congruence subgroup $J_i=\ker(J\to\mathrm{GL}_3(\mathcal O/3^i\mathcal O))$ are compact open in the ambient group.

Define $f$ to be zero off $H$. If $g\in H$ reduces to $n(a,b)$, put $f(g)=\widetilde a+2\widetilde b$, with the tildes denoting representatives $0,1,2$. This is a nonconstant locally constant function fixed on the right by $J_1$. Its stabilizer intersects $K'$ in $n(3\mathcal O,3\mathcal O)$: that subgroup fixes the function, and $f(k)=f(1)=0$ for a stabilizing $k\in K'$ forces both residues to be zero. For each fixed $b=0,1,2$, the three values indexed by $a=0,1,2$ are
$$
(0,1,2),\qquad (2,3,4),\qquad (4,5,6).
$$
The row sums are $3,9,15$. Thus $A_K f$ on the three rows has values $1,3,5$, and $A_{K'}f=3\,1_H$. Indeed at a general point of $H$, right multiplication by $K$ permutes the first residues of its row, and right multiplication by $K'$ reaches all nine residues once. Right multiplication by $K'$ cannot bring an element outside $H$ into $H$. At the finer level $n(9\mathcal O,9\mathcal O)=J_2\cap K'$ the $81$ classes repeat each value nine times, so the average at $1$ is $243/81=3$. In the nested calculation the average of $1,3,5$ is $3$. Applying $A_K$ after $A_{K'}$ also gives $3\,1_H$. Finally the nine translates have sum $27\,1_H$, so their nine differences $R_{n(a,b)}f-f$ sum to $27\,1_H-9f$. This gives the identity $f-3\,1_H=-\tfrac19\sum_{a,b=0}^2(R_{n(a,b)}f-f)$ on the whole ambient group. These are calculations on matrix-group functions. The cell application below uses the covariant subspace of induced sections.

**Definitions.** Let $G$ be any group, $W$ a complex vector space, $f:G\to W$ an arbitrary function and $K\le G$. Write $R_k f(x)=f(xk)$. In the archive,
$$
\operatorname{rightStab}(f)=\{s\in G:f(xs)=f(x)\text{ for every }x\in G\},
\qquad S_f=K\cap\operatorname{rightStab}(f).
$$
The identity fixes $f$. If $s$ and $t$ fix it, then $f(xst)=f(xs)=f(x)$. Using the relation for $s$ at $xs^{-1}$ gives the inverse relation. Hence $\operatorname{rightStab}(f)$ is a subgroup. We view $S_f$ as a subgroup of $K$, the Lean construction `subgroupOf`. A point of $K/S$ always means a **left coset** $rS$, and the notation denotes a set even for nonnormal $S$. For $H,K\le G$, $H.\mathrm{relIndex}(K)$ is the index of $H\cap K$ in $K$.

In `avgSub`, for any $S\le K$ choose a representative $r_q$ of each $q\in K/S$ by `Quotient.out`. The total expression is $(S.\mathrm{index}:\mathbb C)^{-1}$ times the `finsum` of $q\mapsto f(xr_q)$. The operation `avgOver` uses $S=S_f$. Denote it by $A_K f$. Its finite-quotient hypothesis, `AvgFinite K f`, is $\operatorname{rightStab}(f).\mathrm{relIndex}(K)\ne0$. For a finite coset set this gives the formula
$$
A_K f(x)=\frac1{[K:S_f]}\sum_{q\in K/S_f} f(xr_q).
$$
The index is a natural-number cardinal, with value zero for an infinite coset set. The `finsum` sums the terms over finite support and gives zero on infinite support. These are two distinct conventions. Even when the support of the summands is finite, an infinite index contributes the scalar $0^{-1}=0$. The normalization of an average uses the positive integer index of the whole finite coset set. [A2 and pinned Mathlib declarations](../sources/SOURCES.md#ch07-compact-average)

**Lemma 7.4.3.28A (refining a level).** Suppose $S\le T\le K$, all the coset sets below are finite, and $\phi:K\to W$ satisfies $\phi(kt)=\phi(k)$ for $t\in T$. Then
$$
\sum_{q\in K/S}\phi(r_q)=[T:S]\sum_{p\in K/T}\phi(r_p).
$$
In particular, if $S\le S_f$ has finite index in $K$, the mean computed over $K/S$ agrees with $A_K f$ at every $x$. Two finite-index stabilizing subgroups can both be used by passing to their intersection.

**Proof.** Replacing $r$ by $rs$ in a coset $rS$ preserves $\phi(r)$ by the given invariance. Above each coset $rT$, the map $tS\mapsto rtS$ gives a bijection from $T/S$ to its fiber under $K/S\to K/T$. Every summand on that fiber equals $\phi(r)$. This is the product of coset sets used by `sum_quotient_out_of_le`, with the first coordinate given by forgetting to the coarser coset. For the mean take $T=S_f$ and $\phi(k)=f(xk)$. Finiteness of $K/S$ implies finiteness of its image $K/T$ and of the fiber above $T$. Thus $[K:S]=[K:T][T:S]$, and the factor $[T:S]$ cancels over $\mathbb C$. The map $k(S_1\cap S_2)\mapsto(kS_1,kS_2)$ is injective, so the common refinement of two finite-index subgroups also has finite index. All of these arguments apply to coset sets of nonnormal subgroups. $\square$

**Theorem 7.4.3.28B (algebraic averaging).** Let $\mathcal F_K$ consist of the functions satisfying `AvgFinite K f`. This is a complex vector space, stable under $R_k$ for $k\in K$. If $G$ is a topological group, $K$ is compact and an open subgroup $U\le G$ fixes $f$ on the right, then $f\in\mathcal F_K$. On $\mathcal F_K$ the map $A_K$ has the following properties.

1. It is linear and commutes with postcomposition by any complex-linear map on the values. If every $R_k f$, $k\in K$, belongs to a given subspace, so does $A_K f$.
2. For $k\in K$ we have $R_k A_K f=A_K f$ and $A_K R_k f=A_K f$. The image of $A_K$ is the space of right $K$-fixed functions, and $A_K$ acts as the identity on that image.
3. If $K\le K'$ and $f\in\mathcal F_{K'}$, both iterated averages are defined by finite coset sets, and $A_{K'}A_K f=A_K A_{K'}f=A_{K'}f$.
4. The difference $f-A_K f$ belongs to the algebraic span of $\{R_k f-f:k\in K\}$. On any $K$-stable subspace of $\mathcal F_K$, the kernel of the average is the span of the $K$-translation differences of vectors in that subspace.

**Proof.** For the topological assertion in its more general index form, take any open subgroup $L\le G$. Its pullback $L\cap K$ is open in the compact group $K$ with its subspace topology. Left translates of $L\cap K$ form an open cover of $K$. The cosets are disjoint, so a finite subcover contains every coset. This proves $L.\mathrm{relIndex}(K)\ne0$. The Lean proof obtains a compact-space instance on $K$, pulls back openness along the subtype map and invokes Mathlib's `Subgroup.quotient_finite_of_isOpen`. A subgroup containing an open subgroup is open by the same translate argument. In particular $\operatorname{rightStab}(f)$ is open if it contains $U$. Neither the index argument nor `avgFinite_of_isOpen` requires $K$ to be open in $G$.

For linearity, intersect the stabilizers in $K$ of two functions. This is a finite-index level by the lemma, and it stabilizes their sum. All three means can now be computed over the same set. Scaling a function or applying a linear map to its values likewise preserves the original stabilizing level. At that level each assertion is linearity of finite sums. The function-valued form of the formula, $A_K f=[K:S_f]^{-1}\sum_q R_{r_q}f$, proves the subspace assertion.

For the equality $R_k A_K f=A_K f$, the numerator at $xk$ has terms $f(xkr_q)$. Left multiplication by $k$ permutes the cosets $r_q S_f$ and the summands are independent of the representatives. For $A_K R_k f$, use the kernel $D$ of the left action of $K$ on $K/S_f$. It is the intersection of the conjugates of $S_f$ in $K$, is normal in $K$, lies in $S_f$, and has finite index because the permutation group of the coset set is finite. This is the `normalCore` in the Lean proof. For $d\in D$, $f(xdk)=f(xk(k^{-1}dk))=f(xk)$, so $D$ stabilizes the translated input too. Compute both averages on $K/D$. Right multiplication by $kD$ now permutes this finite group, giving $A_K R_k f=A_K f$. A fixed function has index one, so it is recovered. This proves the projection assertion.

For nesting, $K/(K\cap\operatorname{rightStab}(f))$ injects into $K'/(K'\cap\operatorname{rightStab}(f))$ by inclusion. Use the normal core $D'$ of the latter stabilizer in $K'$ to compute the outer mean. If $d\in D'$ and $r$ is an inner representative, then $f(ydr)=f(yr(r^{-1}dr))=f(yr)$, so $D'$ stabilizes the inner average. Put $d'=[K':D']$ and $m=[K:S_f]$, and write $t_i$ for the outer representatives and $r_j$ for the inner ones. The finite double sum is
$$
A_{K'}A_K f(x)=\frac1m\sum_{j=1}^m\frac1{d'}\sum_{i=1}^{d'} f(xt_i r_j).
$$
Each inner sum with its factor $1/d'$ is $A_{K'}f(x)$ by the right multiplication permutation on $K'/D'$. The $m$ equal terms cancel the factor $1/m$. In the other order, $A_{K'} f$ is already fixed by $K$, so its $K$-average recovers it.

Finally the coefficients in the average sum to one. Thus
$$
f-A_K f=-\frac1{[K:S_f]}\sum_q (R_{r_q}f-f).
$$
Each generator is killed by $A_K$ by input translation invariance. Conversely, if $A_K f=0$ in the given stable subspace, the displayed identity expresses $f$ in the span of its translation differences. All differences are finite linear combinations, independent of any completion. $\square$

**Remark (application to a representation).** For a smooth representation $\rho$ on an algebraic complex vector space $V$, apply the formula to $f_v(g)=\rho(g)v$ with $W=V$. Its right stabilizer is the stabilizer of $v$, by evaluating at $1$ and using the representation law. For compact $K$, $A_K f_v(1)$ is the mean of the finite $K$-orbit of $v$, is fixed by $K$, and represents $v$ in $V_K=V/\operatorname{span}\{\rho(k)u-u\}$. Indeed $A_K f_v(x)=\rho(x)A_K f_v(1)$, so the fixedness and kernel statements above specialize to the representation. For scalar-valued functions, normalized Haar measure on a compact $K$ gives each coset of a finite-index **open** subgroup measure $1/[K:S]$ by left invariance. This recovers the finite formula on such cosets. The formula itself uses only vector addition and multiplication by complex scalars. Bernstein and Zelevinsky use an algebraic complex representation with open vector stabilizers in §1.2, state exactness of localization under the compact-subgroup hypothesis in Proposition 1.9(a), and use the quotient integral in the cell calculation of §5.17. [Paper] [Bernstein–Zelevinsky (1977), pp. 443, 445, 466–467](https://www.numdam.org/item/ASENS_1977_4_10_4_441_0/)

**Remark (what fails when the hypotheses are removed).** For the discrete additive group $G=K=\mathbb Z$ take $W=\mathbb C$ and $f=1_{\{0\}}$. The stabilizer $\{0\}$ is open and has infinite index. At each $x$ exactly one summand is nonzero and the `finsum` equals one, yet the archive's total expression is zero. The algebraic sum of coordinates on the space of finitely supported functions sends every translation difference to zero and sends $f$ to one. Thus $f-A_K f$ fails the span conclusion. Compactness alone cannot replace the open stabilizer either: on the additive compact group $\mathbb Z_3$, the indicator of $\{0\}$ has the nonopen stabilizer $\{0\}$, again infinite index, and the same finitely supported calculation. For a compact scalar example with a different Haar value, take its complement $1-1_{\{0\}}$. The stabilizer stays trivial, so the total expression is still zero, whereas its normalized Haar integral is one. Every singleton has Haar measure zero, since there are arbitrarily many disjoint translates of equal mass. These two examples isolate the two hypotheses of the compact/open finiteness criterion. For the separate stability requirement on the *chosen* averaging level, Example 1 gives a finite-index subgroup $S$ which does not stabilize $R_s f$. Its representative recipe already fails at finite index.

**How the single-cell proofs use the average.** Return to the notation $Q=LN$, $C=PwQ$, $A=N\cap w^{-1}Pw$, and the coefficient action $\theta$ (the archive’s `cellRepA`) from [§7.4.3.2](#7432-evaluation-on-a-single-bruhat-cell). Let $Y$ be the open support region with $\overline C\cap Y=C$, stable under $Q$ on the right. For an induced section $f$ supported in $Y$ and $t\in L$, put $h_t(y)=f(wyt)$. If $U$ fixes $f$ on the right, $tUt^{-1}$ fixes $h_t$ on the right, since $w(y tut^{-1})t=(wyt)u$. This yields `avgFinite_cellFun` on any compact group being used in the ambient matrices. The cell value, at a sufficient support level $K$, is the class of $A_K h_t(1)$ in $W_A$, multiplied by the positive relative volume `cellNorm` of $K$. That scalar is separate from the reciprocal index in the mean.

* **From vanishing cell value to an average representing the same global class.** In `exists_avgOver_cellFun_eq_zero`, a zero cell value implies $v=A_K h_t(1)$ lies in the coefficient coinvariant kernel. Finitely many relations for $v$ fit into a compact open subgroup of $A$, which fits at a larger unipotent level $K'$. The support condition gives $h_t(y)=0$ on $K'$ outside $AK$. After nesting, the sum over $K'/K$ is supported on the image of $(K'\cap A)/(K\cap A)$, by right $K$-invariance and the support condition. The coset map is injective, and comparing denominators gives
  $$
  A_{K'}h_t(1)=\frac{[K'\cap A:K\cap A]}{[K':K]}\,u,
  \qquad u=A_{K'\cap A}(A_K h_t)(1).
  $$
  Left $A$-covariance passes through $A_K$ by linearity on the values. It gives $\theta(b)u=u$ for $b\in K'\cap A$ by right invariance of the outer average at the identity. At the call of `sub_avgOver_mem_span` the input is $A_K h_t$. Evaluation at $1$ takes each translate difference to $\theta(b)v-v$, so $v-u$ belongs to the coefficient relations for $K'\cap A$. The `fixedProj_eq_iff` and `fixedProj_apply_of_mem_coinvariantsKer` calls identify $u$ with the fixed projection of $v$ and give $u=0$, because the original relations for $v$ lie in that subgroup. This proves vanishing at the larger level before taking the coefficient quotient. [A2 `GeometricLemmaCount.lean:57–170`, `GeometricLemmaCellKernel.lean:49–138`](../sources/SOURCES.md#ch07-compact-average)

  For the global representative, `exists_sub_mem_ker_of_cellJacquet_eq_zero` first chooses finitely many integral Levi representatives $t$ and takes one common level $N_E$. The direct calls at lines 217 and 229 give finiteness and keep $g=A_{N_E}f$ inside the induced space. Conjugation by these Levi representatives preserves $N_E$. The support count and left covariance propagate each zero at $1$ to the entire cell, and right $Q$-stability of $Y$ retains support in $Y$. At lines 317–349 the archive writes the difference $f-g$ inside the induced space using `avgOver_eq_sum_translates` (line 335) and identifies each summand with an $N$-coinvariant relation. This is the function difference formula with every translate typed as an induced vector. Hence $g$ is supported in $Y\setminus C$ and represents $[f]$ in the ambient Jacquet quotient. `gradedJacquetMap_eq_zero_iff` consumes this representative through its kernel argument at lines 259–263. [A2 `GeometricLemmaCellKernel.lean:192–349`, `GeometricLemmaGraded.lean:240–263`](../sources/SOURCES.md#ch07-compact-average)

* **From an ambient coinvariant relation to vanishing cell value.** In `cellJacquet_eq_zero_of_mk_eq_zero`, a finite span witness for $[f]=0$ fits inside a compact open subgroup of $N$ by `exists_mem_coinvariantsKer`; let $K$ be its image in $G$. Compactness and the open stabilizers of the induced vectors give finiteness for the linear map $v\mapsto A_K v$. The calls are `avgFinite_of_isOpen` at line 108, `avgOver_add` and `avgOver_smul` at lines 112 and 114, and `avgOver_comp_mul_right` at line 130 to kill each generator $R_k v-v$. Thus $A_K f=0$. The support-preserving average at lines 19–32 uses `avgOver_mem` and the zero-summand lemma. For `cellJacquet_avgOver`, pass to a common support level $N_E$ containing $tKt^{-1}$, also compact inside $N$. Conjugation transports the inner average to $A_{tKt^{-1}}h_t$ at line 68. The outer mean satisfies $A_{N_E}A_{tKt^{-1}}h_t=A_{N_E}h_t$ by the direct `avgOver_avgOver` call at lines 75–76. At the same $N_E$ the relative volume and projection are the same for both evaluations. The compact/open index result also enters the relative-volume construction directly through `IsCellCompact.relIndex_ne_zero`, which intersects an ambient open group with $N$ before pulling back to the compact level. The zero average therefore implies a zero cell value, giving the kernel inclusion for `jacquetSupported` and hence descent of the cell map. [A2 `GeometricLemmaGraded.lean:19–194`](../sources/SOURCES.md#ch07-compact-average)

**Source and reading boundary.** [Lean, read] The average, its finite-quotient and topology proofs, and the direct calls above are read at the A2 pin `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. The average bodies are in `lean/src/GroundTheory/AutomorphicForms/GeometricLemmaAverage.lean:16–355`; Mathlib is pinned at `0df444a360eaa60ab8c11dca51a86af692955474`. The worked examples and the functional formulation of the theorem are expository. The coefficient projection's complement construction (`exists_nhds_cosetSum_eq_zero`, `exists_normal_subgroup`, `disjoint_fixedVectors_coinvariantsKer`, `codisjoint_fixedVectors_coinvariantsKer`) is proved in [§7.4.3.29](#74329-why-fixed-vectors-complement-the-coinvariant-relations). The other named supplies here are `exists_finset_levi_eq_mul`, the ambient support-level supply `exists_unipotentCompactG_support`, the exhaustions `exists_unipotentCompactG_of_isCompact` and `exists_compactOpen_unipotentRadical`, and the relative-volume conversion `cellNorm_eq_of_le`. Their use retains the hypotheses of [§§7.4.3.3–6](#7433-compact-bumps-and-averaged-kernels-on-a-single-cell). The cited levels and support suppliers have their prior reading in §7.4.3.5. The declaration ledger records the scope of the local reading. Independent review, proof-cone kernel replay and reachability from `Main` remain open for this subsection. [Declaration ledger](../sources/SOURCES.md#ch07-compact-average)

#### 7.4.3.29 Why fixed vectors complement the coinvariant relations

The single-cell kernel proof in [§7.4.3.28](#74328-why-compact-subgroup-averaging-needs-no-topology-on-the-representation-space) produces a coefficient vector $u$ that is fixed by a compact open subgroup and represents the same coinvariant class as a vector $v$. The class of $v$ is zero. To conclude that $u=0$, one needs the map from fixed vectors to coinvariants to be injective. To explain the Lean map used at that step, we will also show that every class has a fixed representative. The resulting unique representative is the coefficient projection.

[§7.4.3.30](#74330-how-local-compactness-and-total-disconnectedness-give-compact-open-subgroups) proves the local topological ingredients used to find the initial compact open subgroup for Lemma A.

**Example 1 (the left regular representation of $C_3$).** Give $G=K=\langle a\mid a^3=1\rangle$ the discrete topology. On $V=\mathbb C[C_3]$ let $e_i$ denote the basis element for $a^i$, with indices modulo $3$. The action is $\rho(a)e_i=e_{i+1}$. For $v=(x_0,x_1,x_2)^{\mathsf T}$, the three terms at the normal level $N=\{1\}$ are
$$
(x_0,x_1,x_2)^{\mathsf T},\quad (x_2,x_0,x_1)^{\mathsf T},\quad
(x_1,x_2,x_0)^{\mathsf T}.
$$
Their mean is $m s$ with $m=(x_0+x_1+x_2)/3$ and $s=e_0+e_1+e_2$. The invariants are the line $\mathbb C s$ because the action cycles the coordinates. The relation space is the plane of coordinate sum zero. Each generator $\rho(k)v-v$ has sum zero, and $d_1=e_1-e_0$ and $d_2=e_2-e_0$ are generators that are independent and span that plane. In the ordered basis $(s,d_1,d_2)$ the coordinates of $v$ are $(m,x_1-m,x_2-m)^{\mathsf T}$. The synthesis matrix $D$ takes these coordinates to the original coordinates, while the projection matrix $P$ is written in the original basis:
$$
D=\begin{pmatrix}1&-1&-1\\1&1&0\\1&0&1\end{pmatrix},
\qquad
D^{-1}=\frac13\begin{pmatrix}1&1&1\\-1&2&-1\\-1&-1&2\end{pmatrix},
\qquad
P=\frac13\begin{pmatrix}1&1&1\\1&1&1\\1&1&1\end{pmatrix}.
$$
Thus $D^{-1}PD=\operatorname{diag}(1,0,0)$. For $v=(4,-1,3)^{\mathsf T}$ the three translates sum to $(6,6,6)^{\mathsf T}$, and $v=2s-3d_1+d_2$. The fixed component is $2s$ and the relation component is $(2,-3,1)^{\mathsf T}$.

**Example 2 (a permutation representation of $S_3$).** Take $G=K=S_3$ with the discrete topology, acting on four letters by permuting $1,2,3$ and fixing $4$. On the basis $(e_1,e_2,e_3,e_4)$, the six vectors in the mean of $v=(a,b,c,d)^{\mathsf T}$ have first three coordinates
$$
(a,b,c),\quad(b,a,c),\quad(c,b,a),\quad(a,c,b),\quad(c,a,b),\quad(b,c,a).
$$
The fourth coordinate is always $d$. The numerator has first three coordinates $2(a+b+c)$ and fourth coordinate $6d$. Write $s=e_1+e_2+e_3$ and $m=(a+b+c)/3$. The fixed component is $ms+de_4$. In particular $e_1$ has stabilizer $\{1,(23)\}$, which is nonnormal since a conjugate is the stabilizer of $e_2$. At the normal level $\{1\}$, each of $e_1,e_2,e_3$ occurs twice in the sum for $e_1$. The difference $e_2-e_1=\rho((12))e_1-e_1$ has zero sum at that level, as both terms have numerator $2s$.

Every relation has coordinate sum zero on the first orbit and fourth coordinate zero. The two transposition differences $d_2=e_2-e_1$ and $d_3=e_3-e_1$ are independent and span the space with those conditions. In the basis $(s,e_4,d_2,d_3)$ the coordinates of $v$ are $(m,d,b-m,c-m)^{\mathsf T}$. With the same matrix conventions as in Example 1,
$$
D=\begin{pmatrix}1&0&-1&-1\\1&0&1&0\\1&0&0&1\\0&1&0&0\end{pmatrix},
\qquad
D^{-1}=\frac13\begin{pmatrix}1&1&1&0\\0&0&0&3\\-1&2&-1&0\\-1&-1&2&0\end{pmatrix},
\qquad
P=\frac13\begin{pmatrix}1&1&1&0\\1&1&1&0\\1&1&1&0\\0&0&0&3\end{pmatrix}.
$$
Here $D^{-1}PD=\operatorname{diag}(1,1,0,0)$. For $(a,b,c,d)=(5,2,-1,7)$ the six terms sum to $(12,12,12,42)^{\mathsf T}$. The decomposition is $2s+7e_4-3d_3$, and the relation component is $(3,0,-3,0)^{\mathsf T}$.

**Definitions.** Let $G$ be a Hausdorff, locally compact, totally disconnected topological group. Let $\rho$ be a complex-linear representation on an algebraic vector space $V$. The construction uses only the vector-space structure on $V$. Smoothness means that $G_v=\{g\in G:\rho(g)v=v\}$ is open for every $v\in V$. Fix a compact open subgroup $K\le G$. Define
$$
V^K=\{v\in V:\rho(k)v=v\text{ for all }k\in K\},
\qquad
R_K=\operatorname{span}_{\mathbb C}\{\rho(k)v-v:k\in K,\ v\in V\},
\qquad V_K=V/R_K .
$$
Write $q_K:V\to V_K$ for the quotient. The archive's `coinvariantsKer ρ K` is this algebraic span, and `fixedVectors ρ K` is $V^K$. For $N\le G$ the quotient in `cosetSum ρ K N` is the set of left cosets of $N\cap K$ in $K$. Lean uses the subgroup `N.subgroupOf K` of the type $K$. In every application below the coset set is finite. For $N\le K$ we abbreviate the finite expression by
$$
S_N(v)=\sum_{q\in K/N}\rho(r_q)v,\qquad r_q\in q .
$$
The Lean definition is a sum with `Quotient.out` representatives and finite-support summation. Its finite evaluation lemma gives exactly this expression. If $v$ is fixed by $N$, replacing $r_q$ by $r_q n$ with $n\in N$ preserves the summand by $\rho(r_qn)v=\rho(r_q)\rho(n)v=\rho(r_q)v$. For an arbitrary input to $S_N$ we use the same chosen representatives throughout. [Lean, read] [A2 and Mathlib source ledger](../sources/SOURCES.md#ch07-fixed-proj)

**Lemma 7.4.3.29A (a common normal level).** Each identity neighborhood $U$ in $G$ contains an open subgroup $N\le K$, normal in $K$, with $[K:N]<\infty$.

**Proof.** The production body `exists_normal_subgroup` applies `exists_compactOpenSubgroup_normalized` to $U\cap K$, a neighborhood of $1$ because $K$ is open. To see how the latter supplies the level, take a compact open $L$ inside $U\cap K$ from the compact-open neighborhood supply discussed in [§7.4.3.9](#7439-open-normal-levels-in-compact-groups). The inverse image of $L$ under $(k,x)\mapsto kxk^{-1}$ is open and contains $K\times\{1\}$. The compact tube lemma gives an open neighborhood of $1$ whose elements have all their $K$-conjugates in $L$. Consequently the subgroup
$$
N=\{x\in G:kxk^{-1}\in L\text{ for every }k\in K\}
$$
contains an identity neighborhood and is open, since translates of that neighborhood cover it by open sets. Using $k=1$ gives $N\le L$, so $N\le K$ and $N\subseteq U$. For $j,k\in K$ and $x\in N$, the conjugate $j(kxk^{-1})j^{-1}=(jk)x(jk)^{-1}$ lies in $L$. This proves the required normality in $K$. The normalized supplier also gets compactness of $N$ because open subgroups are closed and $L$ is compact. For the wrapper's index conclusion, the open cosets of $N$ cover compact $K$, hence there are finitely many. Lean obtains this via the compact subtype $K$ and `Subgroup.quotient_finite_of_isOpen`. This explains the actual normalized-neighborhood call. The construction of the initial compact open $L$ is used as a supply. $\square$

**Lemma 7.4.3.29B (the unnormalized sum).** Let $N\trianglelefteq K$ have finite index $n$. If $v\in V^N$, then $S_N(v)\in V^K$. For $k\in K$ and $v\in V^N$ we have $S_N(\rho(k)v)=S_N(v)$. For $w\in V^K$ we have $S_N(w)=nw$.

**Proof.** Fix $k\in K$ and write $\bar k=kN$. In $\rho(k)S_N(v)$, the term indexed by $q$ is $\rho(kr_q)v$. The product $kr_q$ represents $\bar kq$ and left multiplication by $\bar k$ permutes $K/N$. In $S_N(\rho(k)v)$ the term is instead $\rho(r_qk)v$. The product $r_qk$ represents $q\bar k$ in the quotient group, so the permutation is right multiplication by $\bar k$. Normality ensures this reindexing is valid on the quotient. In both arguments the representative calculation above applies to $v$. Finally every $r_q$ belongs to $K$, so all $n$ summands on a $K$-fixed vector equal that vector. These are `cosetSum_mem_fixedVectors`, `cosetSum_apply_act` and `cosetSum_of_mem`, respectively. The last formula uses only a finite coset set. $\square$

**Lemma 7.4.3.29C (one level kills any given finite relation sum).** For every $x\in R_K$ there is an identity neighborhood $U$ such that $S_N(x)=0$ for every open normal finite-index $N\le K$ contained in $U$. For a finite list of such $x$, a single $N$ can be used for the whole list.

**Proof.** Write $x=\sum_{i=1}^{m} c_i(\rho(k_i)u_i-u_i)$ with $k_i\in K$. The existence of a finite expression is the meaning of the algebraic span. The empty expression is allowed. Take $U=\bigcap_{i=1}^{m}G_{u_i}$, with the empty intersection equal to $G$. Each $G_{u_i}$ is an open subgroup containing $1$. For any $N$ as in the statement, the same $N$ fixes every $u_i$. Each difference is killed by the right-multiplication identity of Lemma B. The finite sum of operators $S_N$ is linear, so
$$
S_N(x)=\sum_{i=1}^{m}c_i\bigl(S_N(\rho(k_i)u_i)-S_N(u_i)\bigr)=0.
$$
For a finite list, intersect the neighborhoods of all its chosen expressions and apply Lemma A once. One may also intersect with the stabilizer of any additional vector to be used at that level.

Lean proves the single-sum neighborhood assertion by span induction in `exists_nhds_cosetSum_eq_zero`: the generator uses its input vector's stabilizer, the zero case uses the whole group, addition takes the intersection, and scalar multiplication keeps the same neighborhood. Its conclusion is slightly more general. For a subgroup $N\le G$ contained in $U$ and normalized by $K$, it suffices that $K/(K\cap N)$ be finite. Indeed the same permutation proof works on $K/(K\cap N)$ and $N$ fixes every selected $u_i$. The span-induction declaration uses a topology on $G$ for the neighborhoods and smoothness. The group-topology, local compactness, Hausdorff and total-disconnectedness instances are omitted there. They are present in the topological supply and in the decomposition below. $\square$

**Theorem 7.4.3.29D (fixed vectors and coinvariant relations).** Under the stated hypotheses,
$$
V=V^K\oplus R_K .
$$
The restriction of $q_K$ to $V^K$ is an isomorphism. For each $v$, take any open normal finite-index $N\le K$ which fixes $v$. Put $n=[K:N]$. The fixed coordinate of $v$ is $n^{-1}S_N(v)$.

**Proof.** First let $w\in V^K\cap R_K$. Apply Lemma C to its expression as a relation and Lemma A to its resulting neighborhood. Then $S_N(w)=0$. Since $w\in V^K$, Lemma B gives $S_N(w)=nw$. The quotient has the identity coset, so $n\ge1$ and its complex image is nonzero. Thus $w=0$. This is `disjoint_fixedVectors_coinvariantsKer`.

For any $v$, apply Lemma A to $G_v$ to obtain a level $N$ fixing $v$, and set $p=n^{-1}S_N(v)$. By Lemma B we have $p\in V^K$. Because the sum has $n$ terms,
$$
v-p=\frac1n\sum_{q\in K/N}\bigl(v-\rho(r_q)v\bigr).
$$
Each term is the negative of a generator of $R_K$, so $v-p\in R_K$. This is `codisjoint_fixedVectors_coinvariantsKer`. The two results together are `isCompl_fixedVectors_coinvariantsKer`. If $v=p'+r'$ is a second decomposition into the same subspaces, then $p-p'=r'-(v-p)$ lies in their zero intersection. Hence $p=p'$ and the remaining coordinates agree. In particular any two levels fixing $v$ give the same normalized sum. This argument applies also when the chosen levels fix different finite lists. Surjectivity of $q_K|_{V^K}$ follows from $q_K(v)=q_K(p)$, and its injectivity is precisely the zero-intersection statement. $\square$

**The coefficient projection.** In A2, `fixedProj` is `Submodule.projectionOnto` applied to the two complementary submodules of Theorem D. The latter is the first coordinate of the inverse to $(p,r)\mapsto p+r$. It gives a complex-linear map $F_K:V\to V^K$. Linearity also follows directly from uniqueness: the sum of two decompositions and a scalar multiple of a decomposition are decompositions in the same two subspaces. If $\iota:V^K\to V$ is inclusion, the endomorphism $P_K=\iota F_K$ is idempotent because $P_K$ fixes every vector in $V^K$. We have
$$
\operatorname{im}P_K=V^K,\qquad
\ker P_K=\ker F_K=R_K,\qquad
F_K|_{V^K}=\operatorname{id}_{V^K}.
$$
Indeed the fixed vectors are reached by applying $F_K$ to themselves, and $F_K(v)=0$ exactly when the decomposition is $v=0+v$ with $v\in R_K$. Any linear map into $V^K$ that is the identity there and kills $R_K$ must take $p+r$ to $p$, so it equals $F_K$. Equivalently, $P_K$ is the unique idempotent endomorphism with this image and kernel. The archive's `fixedProj_eq_iff` states, for $w\in V^K$, that $F_K(v)=w$ exactly when $v-w\in R_K$. Its `fixedProj_apply_act` follows because $\rho(k)v-v$ belongs to $R_K$. [Lean, read] [Projection declarations](../sources/SOURCES.md#ch07-fixed-proj)

**Comparison with the published function average.** With $f_v(g)=\rho(g)v$, the normal level chosen for $v$ lies in the right stabilizer of $f_v$. Apply the finite refinement formula of §7.4.3.28A at $1$ to get $A_K f_v(1)=n^{-1}S_N(v)=P_Kv$. The function average and the coefficient projection are defined on different spaces, and this evaluation identifies their values on orbit functions. The parallel compact-group construction `LocGL.isCompl_fixed_twKer` and its `idem` belong to [§7.4.3.7](#7437-exterior-tensor-classification-on-a-block-levi). Here the declarations are `GroundTheory.Automorphic.isCompl_fixedVectors_coinvariantsKer` and `GroundTheory.Automorphic.fixedProj`, which the cell kernel actually invokes. [A2 declarations](../sources/SOURCES.md#ch07-fixed-proj)

**Remark (when the index is zero in the scalar field).** In the field-valued generalization the same argument works whenever the relevant finite indices are invertible, in particular if all open normal finite indices in $K$ are invertible. To test removal of that hypothesis, give $G=K=C_2=\{1,a\}$ the discrete topology and let it act on $\mathbb F_2[C_2]$ by the left regular action. The vector space is two-dimensional with basis $(e_1,e_a)$. This action is smooth, and all the group-topological hypotheses and the compact open subgroup condition hold. The scalar field is the only change from the corresponding complex regular representation of $C_2$. The vector $e_1$ forces the fixing level $N=\{1\}$, of index $2$. The unnormalized operator has matrix
$$
S_N=\begin{pmatrix}1&1\\1&1\end{pmatrix}.
$$
Both $V^K$ and $R_K$ equal the nonzero line spanned by $e_1+e_a$, since $a$ swaps the basis and $\rho(a)e_1-e_1=e_a+e_1$. Thus $S_N$ still kills each relation, but $S_N(e_1+e_a)=0$ and $2=0$ in the field. The cancellation in the intersection proof is lost and division by $2$ is unavailable in the sum proof. In fact $V^K+R_K$ is only that line, and $S_N^2=0$ with $S_N\ne 0$. An idempotent with that image and kernel cannot exist since it would have to fix and kill the same nonzero vector. This is a counterexample to the field-valued generalization with the invertibility condition deleted. The fixed A2 theorem has complex scalars.

**Return to the coefficient kernel of Lemma 7.3m.** In `exists_avgOver_cellFun_eq_zero`, let $A$ be the cell unipotent group, $\theta$ its smooth representation on the coefficients $W$, and $h$ the cell function at a fixed Levi argument. Write $K_e$ for the radical level `unipotentCompactG γ e`. Use §7.4.3.28 for the function averages. The inputs at the coefficient projection call are
$$
v=(A_{K_e}h)(1),\qquad
h'=A_{K_e}h,\qquad
B=(K_{e'}\cap A)\text{ viewed in }A,\qquad
u=(A_{K_{e'}\cap A}h')(1).
$$
Here $B$ is compact open in $A$, whose topology comes from its closed embedding in the ambient group. The established level comparison at `GeometricLemmaCellKernel.lean:88–89` reduces the desired vanishing to $u=0$. At lines 105–115, covariance of $h'$ and the right invariance of the outer average give $u\in W^B$. At lines 116–129, the finite difference identity for $h'$ is evaluated at $1$. For $b\in B$ the evaluation of its translate difference is $\theta(b)v-v$, so $v-u\in R_B$. These are the two inputs of the `fixedProj_eq_iff` call at 130–132. The earlier vanishing of the coefficient quotient class yields $v\in R_{A'}$ for a compact open subgroup $A'\le A$ at lines 65–76. The larger level has $A'\le B$ at 133–134. Inclusion of generators gives $R_{A'}\subseteq R_B$. Now `fixedProj_apply_of_mem_coinvariantsKer` at 135–136 kills $v$, so $u=F_B(v)=0$. In this last equality we identify the fixed vector with its image in $W$. This is the projection of Theorem D for $(G,\rho,K)=(A,\theta,B)$. The later call at line 211 consumes the resulting vanishing to obtain the smaller-support representative of Theorem 7.3n. [Lean, read] [Single-cell source ledger](../sources/SOURCES.md#ch07-fixed-proj)

**Sources and reading boundary.** [Lean, read] The coefficient construction and the three finite-sum suppliers were read in A2 `lean/src/GroundTheory/AutomorphicForms/SmoothRep.lean:90–142,249–367`. A2 is Levent Alpöge with Claude's archive, SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. Mathlib is pinned at `0df444a360eaa60ab8c11dca51a86af692955474`. The compact-open and compact-tube interfaces, cell geometry and relative cell normalization retain the reading boundaries recorded in the source ledger. [Paper] Bernstein and Zelevinsky use the open-stabilizer convention with algebraic complex vector spaces in §1.2, state localization exactness for a limit of compact subgroups in Proposition 1.9(a), and pass to coefficient coinvariants before integrating on the cell quotient in §5.17. [Expository] The worked examples, the field-valued comparison and the identification with the orbit-function average explain the A2 construction. [Source ledger](../sources/SOURCES.md#ch07-fixed-proj) · [Bernstein–Zelevinsky (1977), pp. 443, 445, 466–467](https://www.numdam.org/item/ASENS_1977_4_10_4_441_0/)

#### 7.4.3.30 How local compactness and total disconnectedness give compact open subgroups

The open-normal-level argument in [§7.4.3.9](#7439-open-normal-levels-in-compact-groups) starts inside a compact group. For the coefficient projection in [§7.4.3.29](#74329-why-fixed-vectors-complement-the-coinvariant-relations), the ambient group can be noncompact, and an identity neighborhood can come from the stabilizers of several coefficient vectors. We need to find a compact open subgroup inside such a neighborhood. The construction takes a compact open **set** around the identity and uses one neighborhood of right multipliers that works for the entire set.

**Example 1 (additive balls).** Normalize $|p|_p=p^{-1}$ and put $B_n=p^n\mathbb Z_p$ for $n\in\mathbb Z$. The unit ball $\mathbb Z_p$ is compact. In the completion model, it is closed by continuity of the norm and hence complete. Its residue classes modulo $p^r\mathbb Z_p$ for $r\ge1$ have representatives $0,1,\ldots,p^r-1$. Indeed, approximate any integral $p$-adic number to within $p^{-r}$ by an integral rational, write the rational with denominator prime to $p$, and reduce that denominator using its inverse modulo $p^r$. Two distinct representatives differ by an integer of valuation less than $r$. These finitely many classes cover the unit ball by balls of radius $p^{-r}$, so it is totally bounded. Completeness and total boundedness give compactness. This is also the compatible-residue model used in §7.4.3.9.

Multiplication by $p^n$ is a homeomorphism, so $B_n$ is compact for every $n$, including negative $n$. It is open because the discrete norm values give
$$
 B_n=\{x:|x|_p\le p^{-n}\}=\{x:|x|_p<p^{1-n}\}.
$$
The identity $0$ is in $B_n$, $|-x|_p=|x|_p$, and $|x+y|_p\le\max(|x|_p,|y|_p)$. These verify the subgroup laws and give $B_n+B_m=B_{\min(n,m)}$: the upper bound gives inclusion and addition by zero gives the reverse inclusion. As $n$ tends to infinity, the radii tend to zero, giving a neighborhood basis. Translates of the balls are clopen and separate distinct points, and the metric is Hausdorff. Thus the same balls also exhibit local compactness and total disconnectedness.

For a compact open set built from two balls, take $p=3$ and $W=B_2\cup(3+B_2)$. This is compact and open as a finite union of translates. For any $w=9a$ or $w=3+9a$ and any $v=9b$ with $a,b\in\mathbb Z_3$, the residue of $w+v$ modulo $9$ equals that of $w$. Hence $W+B_2=W$. The larger $B_1$ contains $6$, and $0+6\notin W$ since the only residues of $W$ are $0$ and $3$. Also $3+3=6$ shows that $W$ itself is not an additive subgroup.

**Example 2 (matrix congruence neighborhoods).** Give $G=\mathrm{GL}_2(\mathbb Q_p)$ the topology from its four matrix entries and let
$$
 K_n=I+p^nM_2(\mathbb Z_p),\qquad n\ge1.
$$
The determinant of each $A=I+p^nX$ with $X$ integral is congruent to $1$ modulo $p^n$, so $A$ is invertible and $\det(A)$ is a unit in $\mathbb Z_p$. Matrix multiplication is polynomial in the entries and inversion is the adjugate divided by the nonzero determinant. This makes $G$ a topological group in the indicated topology. The four independent entry conditions make $K_n$ a translate of a product of four compact open balls in the full matrix space. Since the entire translate lies in $G$, it is compact and open in $G$. The entry balls shrink to zero, so these sets form a basis at $I$. The entry topology is Hausdorff and distinct matrices are separated by a clopen ball condition on one entry. Translates of $K_1$ give compact neighborhoods everywhere.

The identity belongs to $K_n$. For the inverse, $A^{-1}=(\det A)^{-1}\operatorname{adj}(A)$ has integral entries, so
$$
 A^{-1}-I=-p^n A^{-1}X\in p^nM_2(\mathbb Z_p).
$$
For the product, if $A=I+p^nX$ and $B=I+p^mY$ with $n,m\ge1$, then
$$
 AB-I=p^nX+p^mY+p^{n+m}XY.
$$
Every entry of $XY$ is integral, so every entry of the difference has valuation at least $\min(n,m)$. In particular these are subgroups. For $p=3$ and $n=m=1$ take $A=I+3E_{12}$ and $B=I+3E_{21}$, where $E_{ij}$ is a matrix unit. The inverses are $I-3E_{12}$ and $I-3E_{21}$ since each matrix unit squares to zero. The products are
$$
 AB=\begin{pmatrix}10&3\\3&1\end{pmatrix},\qquad
 BA=\begin{pmatrix}1&3\\3&10\end{pmatrix}.
$$
Both differences from $I$ have every entry divisible by $3$, and the cross terms are $9E_{11}$ and $9E_{22}$, respectively. To see the role of a right multiplier, use $D=\operatorname{diag}(3,1)$ and $W=DK_1$. Left translation makes $W$ compact open, and the product calculation gives $WK_1=W$. In the left product, $AD\notin W$, since $D^{-1}AD=I+E_{12}\notin K_1$. The same $K_1$ on the left fails the inclusion. The general integral matrix construction appears in [§12.4.7](12-galois-representations-and-local-langlands.md#1247-integral-matrices-and-the-compact-open-congruence-basis).

**Definitions.** A neighborhood of $x$ is any set containing an open set that contains $x$. A clopen set is both closed and open, and a zero-dimensional space here means one with a basis of clopen sets. A space is totally disconnected if every nonempty connected subset is a singleton. Local compactness means that every point has a basis of compact neighborhoods, the convention of Mathlib's `LocallyCompactSpace`. In a Hausdorff space, it is equivalent to requiring one compact neighborhood at each point. For subsets of a space with multiplication, $WV=\{wv:w\in W,\ v\in V\}$. In a topological group, multiplication is jointly continuous and inversion is continuous.

**Lemma 7.4.3.30A (compact open neighborhoods).** Let $X$ be locally compact, Hausdorff and totally disconnected. For every $x\in X$ and every neighborhood $U$ of $x$, there is a compact open set $W$ with $x\in W\subseteq U$.

**Proof.** First recall the compact-space argument from §7.4.3.9, using it here on a space with no group structure. In a compact Hausdorff space $S$, let $Q_x$ be the intersection of all clopen sets containing $x$. If an open set $O$ contains $Q_x$, the complements of those clopens cover the compact closed set $S\setminus O$. A finite subcover gives a clopen set $C$ containing $x$ inside $O$, namely the intersection of the finitely many clopens selected. If the complement is empty, use $C=S$.

To see that $Q_x$ is connected, suppose $Q_x=F\cup H$ is a separation into two nonempty relatively clopen parts with $x\in F$. Both are closed in $S$ because $Q_x$ is closed. There are disjoint open neighborhoods $A$ of $F$ and $B$ of $H$. Here is where compactness and Hausdorff separation enter. For a point of $F$, use disjoint Hausdorff neighborhoods against each point of $H$, then use a finite subcover of $H$. Intersect the finitely many neighborhoods on the point's side and take the union on the $H$ side. This gives disjoint open neighborhoods of that point and of all of $H$. Now cover the compact $F$ by finitely many of the point neighborhoods. Their union and the intersection of the corresponding neighborhoods of $H$ give $A,B$. Apply the finite-intersection argument to $O=A\cup B$. The resulting $C$ contains $Q_x$ by its definition. The set $C\cap A$ is clopen in $S$: it is open, and its complement is $(S\setminus C)\cup(C\cap B)$, also open. It contains $x$ and misses $H$, contrary to the definition of $Q_x$. Thus $Q_x$ is connected. It is the connected component of $x$, since any connected set containing $x$ lies on the same side as $x$ of every clopen partition. If $S$ is totally disconnected, $Q_x=\{x\}$. The finite-intersection argument now applies inside any open neighborhood of $x$ in $S$, producing a relative clopen basis.

For the step from compact to locally compact, pick a compact neighborhood $S$ of $x$ inside $U$. Its subspace topology is compact Hausdorff and totally disconnected: connected subsets remain connected under the inclusion. Also $x\in\operatorname{int}_X S$. The preceding argument in $S$ gives a relative clopen $W$ with
$$
 x\in W\subseteq\operatorname{int}_X S\subseteq S\subseteq U.
$$
Write $W=S\cap O$ for an open set $O$ in $X$. The interior containment gives $W=O\cap\operatorname{int}_X S$, so $W$ is open in $X$. It is compact because it is closed in compact $S$, and closed in $X$ because $X$ is Hausdorff. This proves the compact open neighborhood assertion and yields a clopen basis in $X$. $\square$

The other convention for local compactness leads to the same starting point. Given just one compact neighborhood $S_0$ of $x$, choose an ambient open $O$ with $x\in O\subseteq U\cap\operatorname{int}_X S_0$. In the compact Hausdorff space $S_0$, separate $\{x\}$ and $S_0\setminus O$ by disjoint relative open sets $A,B$. The relative closure of $A$ avoids $B$, so it is a compact subset of $O$. It contains the ambient open neighborhood $A\cap\operatorname{int}_X S_0$ of $x$. This supplies the compact neighborhood inside $U$ used in the proof.

**Lean correspondence.** In the pinned Mathlib, `loc_compact_Haus_tot_disc_of_zero_dim` proves the clopen basis in `Mathlib/Topology/Separation/Profinite.lean:84–114`. It chooses $S$ by `exists_compact_subset`, applies `compact_exists_isClopen_in_isOpen` on the compact subtype, and carries the result into $X$ by the closed embedding of $S$ and the open embedding of the subtype over its interior. The compact basis uses `connectedComponent_eq_iInter_isClopen` and downward directedness under finite intersection. In A2, `exists_isCompact_isOpen_subset` first selects a compact neighborhood inside $U$, applies the clopen basis inside that compact neighborhood, and uses closed-subset compactness. This last step matters because the basis theorem specifies clopen sets, which can be noncompact. [Lean, read] [Declaration ledger](../sources/SOURCES.md#ch07-zero-dimensional)

**Lemma 7.4.3.30B (one neighborhood of right multipliers).** Suppose $G$ has a topology, a two-sided unit $1$ and a jointly continuous multiplication. If $W$ is compact, $U$ is open and $W\subseteq U$, then an open neighborhood $V$ of $1$ satisfies $WV\subseteq U$.

**Proof.** For each $w\in W$, the inverse image of $U$ under multiplication contains $(w,1)$ because $w1=w\in U$. By the product topology it contains an open rectangle $A_w\times V_w$ containing $(w,1)$. Thus $A_wV_w\subseteq U$. The open sets $A_w$ cover $W$. Choose a finite subcover $A_{w_1},\ldots,A_{w_r}$ and set $V=\bigcap_{i=1}^r V_{w_i}$. This finite intersection is open and contains $1$. Given any $w\in W$ and any $v\in V$, choose $i$ with $w\in A_{w_i}$. The same $v$ lies in $V_{w_i}$, so $wv\in U$. If $W$ is empty, take $V=G$. The argument requires only continuity at the pairs $(w,1)$ and compactness of $W$. $\square$

In `Mathlib/Topology/Algebra/Group/Basic.lean:1253–1277`, `compact_open_separated_mul_right` assumes `TopologicalSpace`, `MulOneClass` and `ContinuousMul`. Its conclusion gives $V\in\mathcal N(1)$, where $\mathcal N(1)$ is the neighborhood filter. The proof uses `IsCompact.induction_on` on the property of a set $T$ that some identity neighborhood satisfies $TV\subseteq U$. The empty set allows the whole space, restriction preserves the witness, and union intersects the two witnesses. The local step uses the product neighborhood filter at $(w,1)$ to get the rectangle. The open-rectangle proof above spells out the same uniform choice using a finite subcover. The factor order is $WV$ throughout. [Lean, read] [Declaration ledger](../sources/SOURCES.md#ch07-zero-dimensional)

**Theorem 7.4.3.30C (compact open subgroup basis).** Let $G$ be a locally compact Hausdorff totally disconnected topological group. Every identity neighborhood $U$ contains a compact open subgroup of $G$. The left cosets of these subgroups give neighborhood bases at all points.

**Proof.** Apply Lemma A to put a compact open set $W$ between $1$ and $U$. Apply Lemma B with target $W$ itself to obtain $WV\subseteq W$. These are the two inputs at lines 30–31 of A2's `exists_openSubgroup_isCompact_subset`. Its construction at lines 33–52 gives the compact open subgroup inside $W$ as the right-translation stabilizer of $W$, with carrier $\{g:\forall w\in G,\ w\in W\iff wg\in W\}$. We invoke that construction here. Every compact open subgroup is itself an identity neighborhood, giving the basis statement. Left translation is a homeomorphism and carries this identity basis to the one at $g$. A2 packages the two bases in `hasBasis_nhds_one_compactOpenSubgroup` and `hasBasis_nhds_compactOpenSubgroup`. $\square$

**Return to the finite levels.** In `SmoothRep.lean:249–259`, `exists_normal_subgroup` starts with an already compact open subgroup $K$ and an identity neighborhood $U$. Openness of $K$ makes $U\cap K$ an ambient identity neighborhood. The A2 supplier `exists_compactOpenSubgroup_normalized` uses the initial compact open subgroup inside $U\cap K$ at line 83 of `LocallyProfinite.lean`. For normalization it additionally uses compactness of $K$ and the compact tube at $K\times\{1\}$ under the continuous conjugation map $(k,g)\mapsto kgk^{-1}$. The resulting $N$ lies in $K$, is open in $G$, and is normalized by $K$, so $N$ is normal in $K$. The quotient finiteness step only needs the compact topology on the subtype $K$ and the openness of the pullback of $N$ to it. In fact the quotient is compact as a continuous image and discrete because each coset is open. Normality gives the quotient its group law. The averaging in [§7.4.3.28](#74328-why-compact-subgroup-averaging-needs-no-topology-on-the-representation-space) already gets finite coset sets by compactness and relative openness. For example, `GeometricLemmaAverage.lean:344–355` uses these ingredients with the intersection of $K$ and a right stabilizer that contains an open subgroup. The coefficient projection of §7.4.3.29 uses the normalized level to get a finite quotient **group**. The resulting projection is the same one invoked in `GeometricLemmaCellKernel.lean:130–136`. [Lean, read] [Declaration ledger](../sources/SOURCES.md#ch07-zero-dimensional)

**Remark (the real additive group).** The group $(\mathbb R,+)$ is locally compact and Hausdorff, with compact neighborhoods $[-r,r]$ at $0$ for $r>0$. Dropping total disconnectedness permits this example. Any open subgroup contains some interval $(-\epsilon,\epsilon)$ about zero. For any $t\in\mathbb R$, choose a positive integer $m$ with $|t|/m<\epsilon$. Then $t/m$ belongs to the subgroup and adding it $m$ times puts $t$ in the subgroup. Thus the only open subgroup is $\mathbb R$, which is noncompact and cannot fit inside $(-1,1)$. The right-multiplier lemma still applies in additive form. For example, $[-1,1]+(-1,1)\subset(-2,2)$. The supply that fails is the compact open neighborhood in Lemma A. In the connected space $\mathbb R$ every clopen neighborhood is the entire space.

**Sources.** [Lean, read] The space-to-group interface is in A2 `lean/src/GroundTheory/AutomorphicForms/LocallyProfinite.lean:12–66`, archive SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. Mathlib is pinned at `0df444a360eaa60ab8c11dca51a86af692955474`. [Paper] Bernstein and Zelevinsky's 1976 English article gives the compact open space and group basis conventions in §1.1, p. 6, and the matrix congruence basis in §3.1, p. 28. [Expository] The hand computations and the real comparison illustrate the two Mathlib inputs. The geometric support and volume suppliers retain the scope of §§7.4.3.28–29. [Declaration ledger](../sources/SOURCES.md#ch07-zero-dimensional) · [Bernstein–Zelevinsky (1976), pp. 6 and 28](https://www.uni-muenster.de/imperia/md/content/theoretische_mathematik/topologie/bernstein-zelevinsky.pdf)

### 7.4.4 Top-level P17 $\to$ P7 $\to$ P4 assembly (`HypsAlt` $\to$ `TopG` $\to$ `EveryCharacter`)

Finally, we connect `P17` all the way back to Part I (`EveryCharacter`) by reading the four short
assembly files `SiegelEisensteinSecondTermHypotheses.lean`, `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/TopShape.lean`, `DesWin.lean`, and
`TopPlug.lean` in full (`R3` / `[Lean, read]`).

**Theorem 7.4 (From definite-unitary theta hypotheses and `VWin` to `TopG` and `EveryCharacter`).**
*Assume the seven packages:*
- *`P : UnitaryGroupThirdPlaceHypotheses` (`src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/BernsteinUnitaryProductIrreducible.lean:22`),*
- *`F : ThetaLocalInputs`,*
- *`hA : ThetaIntegralsAgree` and `hM : LocalMatching` (`src/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/WeilTensorModels.lean:585,581`),*
- *`hX : CovolumeBoundOfX` (`src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/LiftLambdaBound.lean:60`),*
- *`hL : RecTExists` (partial local Langlands, node `P15`, `src/Development/AutomorphicArithmetic/Foundations/LocalLanglands/IsRecTOfIsRec.lean:78`), and*
- *`hV : VWin` (the Tate–Shafarevich window bound, node `P12`, `src/Development/AutomorphicArithmetic/CharacterBoxes/ExistsPageN.lean:49`).*

*Then `Nonempty (HypsAlt (fun 𝒞 => Closed 𝒞 fun Fm _ => LinkN Fm) DefiniteSideCondition)` holds,
`TopG` holds, `ZeroFreeAll` holds, and `UpperTheory.EveryCharacter` holds!*
*(Lean: `nonempty_hyps_definite_side_of_closed_bound` and
`every_character_of_theta_integrals_local_matching`,
`src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/SiegelEisensteinSecondTermHypotheses.lean:44,69`;
`shape_closed_link_n_of_green`, `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/TopShape.lean:33`;
`topDesWin`, `src/Development/AutomorphicArithmetic/CharacterBoxes/DesWin.lean:11`;
`zero_free_all_of_green_v_win` and `every_character_of_green_v_win`, `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/TopPlug.lean:12,16`.)* [Lean, read]

*Proof.* Follow the four-stage wiring diagram in the Lean proof terms:

1. **Building `HypsAlt` (`nonempty_hyps_definite_side_of_closed_bound`, `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/SiegelEisensteinSecondTermHypotheses.lean:44–68`):**
   - Unramified Howe duality (`howeUnram_holds`) + convergent unitary Siegel–Weil (`P.siegelWeilUnitaryConvergent`)
     imply separation of functionals (`hS`, `:48`).
   - Combining `hS` with real Howe duality (`F.howeDualityReal`), cuspidal Green characters (`P.greenCuspidal`),
     the Hecke–Tate functional equation (`C.fe`), `ThetaIntegralsAgree` (`hA`), and `LocalMatching` (`hM`)
     assembles rational row test vectors (`hRat : S0.RowRat`, `:49`), fits the constant function
     (`hFit : S0.ConstantFunctionFits`, `:51`), and produces an evaluation-grid threshold `CF1` (`evaluation_grid_of_join`, `:52`).
   - Discrete-series covers, Harish-Chandra modules, cusp rapid decay, Casselman–Wallach, and ray
     class fields (`P.*`) produce a second threshold `CF0` (`rowFun_at_gridA_alt`, `:55`).
   - Taking `max CF0 CF1`, applying partial local Langlands `hL : RecTExists` and `hX : CovolumeBoundOfX`
     to link the covolume/height bundles (`hL3`, `:65`), and invoking `hypotheses_nonempty_of_unramified_exponents_alt`
     (`:68`) inhabits `Nonempty (HypsAlt S0.NL DefiniteSideCondition)` (where `S0.NL` comes from `P.nLink`
     via `boundAtTwoThree_linked_of_recT`, `:73`).
2. **Wiring `HypsAlt` + Green's classification into the nine chain links (`shape_closed_link_n_of_green`,
   `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/TopShape.lean:33–55`):**
   Given `hGreen : GlobalTheory.GLq.Green` (obtained from `P.greenRegularCharacters` via
   `green_of_regular`, `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumRangeEqRoots.lean:225`) and the fields of `HypsAlt`, `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/TopShape.lean`
   derives:
   - `hDIV`: the divisibility link `Closed (D3 3 𝒜) ... LinkDIVt` (`:47`, from `link_brest_alt`,
     `wire_sel_alt`, twisted admissibility `hA2`, and spectral decay `hC5`);
   - `hE`: smooth design existence `DesignExists` (`:50`, from `hEx`, `hTu`, class-number formula `hn4`,
     and `hLit`);
   - `closed_linkEta_of_duty` (`LinkEta`), `closed_linkIRR_of_join_count hGreen` (`LinkIRR`),
     `link_alt_alt_alt` (`SmallLevelRankEq`), `hgl.1` (lattice rank `NuFullF ∧ J.MuRank`),
     `closed_linkG_of_duty` (`LinkG`), `link_alt_alt_bis` (`LinkS`), and `hgl.2` (`LinkGLOBAL`),
     feeding all nine into `topDesWin` (`:52–55`)!
3. **Converting the nine links + `HypV` into `FamilyClassConnected` (`topDesWin`, `src/Development/AutomorphicArithmetic/CharacterBoxes/DesWin.lean:11–31`):**
   Intersecting the eventual $\varepsilon$-thresholds `min ε1 ε3` of `DesignExists` and the nine
   `Closed` links produces, for every $0 < \varepsilon < \min(\varepsilon_1, \varepsilon_3)$, a family
   `Fm : FamP eps` in `G.cls la`; combining `HypV` (supplied by `VWin`!) with `LinkN` and
   `SmallLevelRankEq` via `divinN_of_hypV` (`src/Development/AutomorphicArithmetic/CharacterBoxes/DivinNOfHypV.lean:117`, node `P11`, Chapter 10) discharges
   the congruence-to-$Ш^1$ hypothesis of `aD` (`LinkDIVt`), and `aGL` (`LinkGLOBAL`) outputs
   `ChainTied Fm eD eL ...` across `Fm.Win`, establishing `TopG`!
4. **Closing to `EveryCharacter` (`src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/TopPlug.lean:12–18`):**
   `zero_free_all_of_green_v_win` plugs `TopG` and `fun ψ => supplyChi ψ (hV ψ)` (Theorem 4.9, at
   window exponent `la := 3 / 2`) into `zeroFreeAll_of_topG` (`src/Development/AutomorphicArithmetic/CharacterBoxes/ZeroFreeAllOfTopG.lean:26`, Theorem 3.7
   + Corollary 5.6), yielding `ZeroFreeAll`, and `imprimitive` (`src/Development/AutomorphicArithmetic/CharacterBoxes/Imprimitive.lean:5`, Proposition 2.2)
   extends zero-freeness on $\Re s > 1/2$ to every Dirichlet character (`UpperTheory.EveryCharacter`)! $\square$

---

#### 7.4.3.31 Recovering the cell modulus from integral matrices and diagonal powers

The geometric lemma uses two descriptions of the scalar on the coefficient of a cell. The support calculation gives the inverse half-modulus of the Jacquet parabolic, the cell volume multiplier and the transported half-modulus of the inducing parabolic. The normalized cell functor gives the column half-modulus and the inverse row half-modulus. To compare these descriptions on a general cell matrix, first remove the part on which both characters have value one. The remaining datum is a single tuple of uniformizer exponents that works for both characters.

**Two examples.** Use coordinates numbered from $1$, and let $q$ be the residue field size. In $\mathrm{GL}_3$, take $P$ of type $(2,1)$, $Q$ Borel, and the open-cell permutation $w=(3,1,2)$ in one-line notation. For $t=\operatorname{diag}(\varpi^2,\varpi^{-1},1)$, the two scalar descriptions both give $q^{-1/2}$. The inverse conjugation sends the same diagonal entries to different places and gives a different inducing-parabolic modulus. In $\mathrm{GL}_4$, take both parabolics of type $(2,2)$ and $w=(2,3,4,1)$. All four row-column intersections have size one. Both relative half-moduli can contribute, and a nonintegral upper entry in the cell group can disappear from the character calculation. The complete values are calculated below.

**Definitions.** Work over a nonarchimedean local field $F$ with valuation ring $\mathcal O$, uniformizer $\varpi$ and absolute value $|x|$ given by the additive Haar scaling factor. Thus $|\varpi|=q^{-1}$, since the $q$ cosets of $\varpi\mathcal O$ in $\mathcal O$ have equal mass. For a block label $\alpha$ write $P_\alpha$ for the matrices whose $(i,j)$ entries vanish for $\alpha(j)<\alpha(i)$ and $L_\alpha$ for the block diagonal subgroup. The $\alpha$-Levi projection $\operatorname{pr}_\alpha$ on $P_\alpha$ keeps the entries with $\alpha(i)=\alpha(j)$ and zeroes the others. Write $H(\alpha,\theta)=L_\alpha\cap P_\theta$. Use $\beta$ for the inducing parabolic $P=P_\beta$, $\gamma$ for the Jacquet parabolic $Q=P_\gamma$ and $W e_i=e_{w(i)}$ for the permutation matrix. Set
$$
\delta=\beta\circ w,\qquad \eta=\gamma\circ w^{-1},\qquad H=H(\gamma,\delta),\qquad
\ell_w(h)=\operatorname{pr}_\beta(WhW^{-1})\in H(\beta,\eta).
$$
The Lean map $\ell_w$ is <code>cellInnerHom</code>. Conjugation takes $P_\delta$ into $P_\beta$. A retained entry in the projection has $(\eta(r),\eta(c))=(\gamma(w^{-1}r),\gamma(w^{-1}c))$. If $\eta(c)<\eta(r)$, the original entry vanishes because $h\in L_\gamma$. This proves the indicated codomain. The projection is a homomorphism because at equal-label endpoints a product can have a contribution only from an intermediate index with that same label.

For $\mu\in\mathbb Z^n$ set $t=t_\mu=\operatorname{diag}(\varpi^{\mu_i})$ and $m_i=|\varpi^{\mu_i}|$. Write $f_{ij}=m_i/m_j=q^{\mu_j-\mu_i}$. Every diagonal power belongs to $H$. Write $\Delta_S$ for the modular character of a group $S$ in the archive's convention of conjugation on the unipotent radical for $P_\alpha$. The two scalar homomorphisms on $H$ are
$$
\begin{aligned}
\chi_{\mathrm{cell}}(h)&=\Delta_Q(h)^{-1/2}\,\lambda(h)\,\Delta_P(WhW^{-1})^{1/2},\\
\chi_{\mathrm{norm}}(h)&=\Delta_{H(\gamma,\delta)}(h)^{1/2}\,\Delta_{H(\beta,\eta)}(\ell_w(h))^{-1/2}.
\end{aligned}
$$
Here $\lambda$ is the cell volume character <code>cellChar</code> restricted to $H$. Every square root is the positive real one, viewed in $\mathbb C$ in the twist.

**Lemma 7.31A (the five diagonal values).** In the following order, let $A,B,C,D,X$ denote $\Delta_Q(t)$, $\Delta_P(WtW^{-1})$, $\Delta_{H(\gamma,\delta)}(t)$, $\Delta_{H(\beta,\eta)}(\ell_w(t))$ and $\lambda(t)$. Each value is the product of $f_{ij}$ over its row in the table.

| Factor | Source-coordinate ordered pairs $(i,j)$ |
|---|---|
| $A$ | $\gamma(i)<\gamma(j)$ |
| $B$ | $\delta(i)<\delta(j)$ |
| $C$ | $\gamma(i)=\gamma(j)$ and $\delta(i)<\delta(j)$ |
| $D$ | $\delta(i)=\delta(j)$ and $\gamma(i)<\gamma(j)$ |
| $X$ | $\gamma(i)<\gamma(j)$ and $\delta(j)<\delta(i)$ |

*Proof.* Let $E_{ij}$ have its only nonzero entry, a $1$, in row $i$, column $j$. A diagonal matrix with entries $a_i$ acts by conjugation on $E_{ij}$ with eigenvalue $a_i/a_j$. The archived parabolic determinant formula therefore gives one ratio per strictly ascending $\gamma$-pair for $Q$ at $t$. In <code>modularCharacter_leviIncl_diagPow</code> the inclusion $L_\gamma\to Q$ leaves the underlying matrix unchanged. The diagonal matrix meets the auxiliary ordinary Borel membership condition of the parabolic formula, since all its off-diagonal entries vanish. This gives $A$. The same formula applies on $P$ after conjugation.

Indeed $(Wg)_{rc}=g_{w^{-1}r,c}$ and $(gW^{-1})_{rc}=g_{r,w^{-1}c}$ by the unique nonzero coefficient in each permutation row or column. Their composition gives
$$
(WtW^{-1})_{rc}=
\begin{cases}
\varpi^{\mu_{w^{-1}r}} & r=c,\\
0 & r\ne c.
\end{cases}
$$
If $r\ne c$, injectivity of $w^{-1}$ gives distinct source indices. In the parabolic formula for $P$, the pairs $(r,c)$ have $\beta(r)<\beta(c)$. The map $(i,j)\mapsto(wi,wj)$ is a bijection from the pairs for $B$ onto these pairs, with inverse $(r,c)\mapsto(w^{-1}r,w^{-1}c)$. Its target ratio at $(wi,wj)$ is $m_i/m_j$. In Lean this is <code>Equiv.prodCongr w w</code> restricted by <code>Equiv.subtypeEquiv</code>, followed by <code>Fintype.prod_equiv</code> with the displayed termwise equality. The $w^{-1}$ in the entries and the $w$ in the bijection serve different roles.

For $H(\alpha,\theta)$ the coordinate space of its linear chart consists of the matrices spanned by $E_{ij}$ with $\alpha(i)=\alpha(j)$ and $\theta(i)\le\theta(j)$. Denote this index set by $I$. The group is the invertible locus in that space. In these coordinates, left and right multiplication by a group element are linear automorphisms. Their absolute determinants are the left and right chart factors. The ratio is $\Delta_{H(\alpha,\theta)}$, so it is the absolute determinant of conjugation, which combines left multiplication by the element with right multiplication by its inverse. For a diagonal $g$ with entries $a_i$, the $(i,j)$ entry of $gg^{-1}=1$ gives $a_i(g^{-1})_{ij}=1_{i=j}$. In particular $a_i\ne0$, and $(g^{-1})_{ij}=1_{i=j}/a_i$. On the chart basis $E_{ij}$ the matrix of conjugation is diagonal with entry $a_i/a_j$, hence its absolute determinant is the product over $I$ of $|a_i|/|a_j|$. This is the passage through <code>leviParCoord</code> and <code>det_adLeviPar_of_diagonal</code>. At a general input basis vector $E_{rs}$ the $(i,j)$ entry is $g_{ir}(g^{-1})_{sj}$. It is zero unless $(i,j)=(r,s)$.

The subset of $I$ with $\theta(i)=\theta(j)$ is stable under $(i,j)\mapsto(j,i)$. The numerator and denominator products on that subset are equal and nonzero. This removes every equal-$\theta$ factor, including the diagonal units, and leaves precisely the strict $\theta$-pairs with equal $\alpha$. Apply this to $(\alpha,\theta)=(\gamma,\delta)$ for $C$. For $D$ use $(\alpha,\theta)=(\beta,\eta)$. The projection defining $\ell_w(t)$ keeps every diagonal entry of $WtW^{-1}$, since $\beta(r)=\beta(r)$. All other entries are already zero. The same finite bijection $(i,j)\mapsto(wi,wj)$ now matches $\delta(i)=\delta(j)$ and $\gamma(i)<\gamma(j)$ with $\beta(r)=\beta(c)$ and $\eta(r)<\eta(c)$. Again the target ratio at $(wi,wj)$ is $m_i/m_j$. In particular $B$ and $D$ evaluate using the very same $\mu$ as $A$ and $C$.

For $X$, the two pattern groups are $N=N_\gamma$ and $U=N_\gamma\cap P_\delta$. Their coordinates are the entries in the patterns
$$
T_N=\{(i,j):\gamma(i)<\gamma(j)\},\qquad
T_U=\{(i,j)\in T_N:\delta(i)\le\delta(j)\}.
$$
Both patterns are transitive, so the finite matrix products in the unipotent groups respect the indicated supports. In each pattern the integral subgroup has entry box $\mathcal O^T$. To see that integrality of the displayed entries suffices, write a matrix in the pattern as $1+Y$. Every entry in $Y^s$ follows a path with $s$ strict label increases. Thus $Y^n=0$ for $n>0$, and the finite inverse series gives integral inverse entries. On this box inverse conjugation $t^{-1}(\cdot)t$ sends the $(i,j)$ coordinate to $\varpi^{\mu_j-\mu_i}$ times itself. The relative volume of the resulting box is therefore $\prod_{(i,j)\in T}|\varpi|^{\mu_j-\mu_i}$. The archive computes the ratio by intersecting the two boxes. In each coordinate, put $d=\mu_j-\mu_i$. The intersection lattice is $\varpi^{\max(d,0)}\mathcal O$. Its index in the original box is $q^{\max(d,0)}$ and its index in the conjugate box is $q^{\max(-d,0)}$. For the full index one can use product Haar measure in the entry coordinates: multiplication on the left is triangular with diagonal $1$ when the coordinates are ordered by increasing label gap. In the $(i,j)$ slot the cross-terms involve $Y_{kj}$ with $\gamma(k)>\gamma(i)$ and smaller gap. Successive translations preserve product measure, so each coset has the mass of the intersection. The ratio of the two indices gives the stated relative volume, with the original index in the denominator. This is the intersection calculation used by <code>relVol_map_conj_diagPow</code>.

The level-zero group for the cell is $N\cap\mathrm{GL}_n(\mathcal O)$. Its intersection with $U$ is the integral box for $T_U$. Diagonal conjugation preserves $U$, so intersecting after conjugation gives the conjugate of the $T_U$ box. The cell norm on the conjugated subgroup is the relative volume for $T_N$ divided by that for $T_U$. The cell character is the reciprocal of this norm since the initial norm is $1$. Factors for $T_U$ cancel. For each remaining pair $\delta(j)<\delta(i)$, inversion returns $|\varpi|^{\mu_i-\mu_j}=f_{ij}$. This also explains why <code>cellChar_diagPow</code> passes from the filter on all ordered pairs to just the $X$ row. $\square$

The source is A2, SHA-256 <code>9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc</code>. The main diagonal bodies are <code>GeometricLemmaNormal.lean:150–238</code>. The coordinate determinant and strict-filter reduction are in <code>GeometricLemmaModular.lean:227–385</code>, the relative volume and cell evaluation in <code>GeometricLemmaCellChar.lean:384–443, 506–592, 658–744</code>, and the entry projection and its codomain in <code>InductionParabolicGroups.lean:81–114</code> and <code>GeometricLemmaCharacters.lean:90–93, 258–277</code>. Paths start at <code>lean/src/GroundTheory/AutomorphicForms/</code>. [Lean, read]

**Lemma 7.31B (reduction using the integral subgroup).** Put $K=\mathrm{GL}_n(\mathcal O)$ and $K_H=H\cap K$. For every $h\in H$ there is a $\mu\in\mathbb Z^n$, chosen before the homomorphism, such that $\psi(h)=\psi(t_\mu)$ for every monoid homomorphism from $H$ to a commutative monoid that is one on $K_H$. Both $\chi_{\mathrm{cell}}$ and $\chi_{\mathrm{norm}}$ are one there.

*Proof of the reduction.* Project $h$ along the $\delta$-blocks, writing $\ell=\operatorname{pr}_\delta(h)$ and $u=\ell^{-1}h$. The entries of $\ell$ vanish across distinct $\delta$-blocks by the projection and across distinct $\gamma$-blocks because they did so in $h$. Hence $\ell$ is in the Levi of the combined label $(\gamma,\delta)$, ordered lexicographically in Lean. This Levi is in $H$, since equal combined labels force both equalities. The projection is a homomorphism and fixes $\ell$, so $u$ belongs to $H\cap N_\delta$.

Here is how the integral factors for $\ell$ are produced. Choose one $s\ge0$ such that all entries of $\varpi^s\ell$ lie in $\mathcal O$. In each combined-label fibre $I_a$, the restricted $\ell_a$ has inverse $(\ell^{-1})_a$: both full matrices are block diagonal for these fibres, and the block product is the block of the full product. Consequently the scaled matrix on each fibre has nonzero determinant. Its image lattice in $\mathcal O^{I_a}$ has full rank. The Smith basis theorem gives an ambient basis $(b_i)$, a basis $(c_i)$ of that lattice and nonzero scalars $a_i$ with $c_i=a_i b_i$. Write $a_i$ as a unit times $\varpi^{e_i}$, $e_i\ge0$. The matrix with columns $b_i$ is integral invertible. The matrix expressing the columns of the scaled matrix in the $c_i$ basis is integral invertible too, since the scaled matrix maps the standard basis to a basis of its image. Equivalently, the matrix of preimages of the $c_i$ is its inverse, as follows by multiplying by the scaled matrix and cancelling over $F$. Absorb the diagonal units into the first change of basis. Lean orders the $e_i$ inside each finite block, via reindexing the two bases together. It transports the result from the finite ordinal back to the fibre with the same index equivalence on rows and columns.

Assemble these two integral changes of basis, including their inverse blocks, along the combined-label fibres. The assembly is multiplicative because a block diagonal product has no cross-fibre summands. It sends fibrewise diagonals to a diagonal in the original coordinates. Dividing out the common $\varpi^s$ now gives
$$
\ell=k_1t_\mu k_2,\qquad \mu_i=e_i-s,\qquad k_1,k_2\in K_H.
$$
This is the block assembly in <code>exists_eq_mul_diagPow_mul_levi</code>. The exponent at $i$ comes from the fibre containing $i$, and the same $\varpi$ and clearing exponent $s$ are used over all fibres. Sorting across the full index set could move entries into other fibres and is unnecessary.

For the factor $u$, write $r_i$ for the number of coordinates with $\delta$-label strictly below $\delta(i)$. Set $z_e=\operatorname{diag}(\varpi^{-e r_i})$, which belongs to $H$. Every potentially nonzero off-diagonal entry of $u$ or $u^{-1}$ has $\delta(i)<\delta(j)$. Conjugation by $z_e$ multiplies it by $\varpi^{e(r_j-r_i)}$. The difference is a positive integer. A single sufficiently large $e$ therefore makes the entries of both conjugates integral. Their diagonal entries are $1$. Thus $z_euz_e^{-1}\in K_H$. This is the singleton case of the entry-bound level exhaustion from [§7.4.3.5](#7435-levels-in-the-unipotent-radical-and-supports-on-a-cell), with the rank torus for $\delta$. For any $\psi$ in the lemma, multiplicativity and $\psi(z_euz_e^{-1})=1$ give
$$
\psi(u)=\psi(z_e^{-1})\,1\,\psi(z_e)=1.
$$
The last equality uses $\psi(z_e^{-1}z_e)=1$ even when the target is specified only as a monoid. In $h=k_1t_\mu k_2u$ every factor other than $t_\mu$ now evaluates to one. The construction of $\mu$ precedes the choice of $\psi$, as in <code>exists_diagPow_eq</code>.

*Proof of triviality on the integral part.* The subgroup $K$ is compact open by the compact-submonoid theorem applied to integral matrix units. [§7.4.3.32](#74332-why-the-integral-matrix-units-are-compact) reconstructs this supply. Each $P_\alpha$ and $H(\alpha,\theta)$ is closed in $\mathrm{GL}_n(F)$ by the zero entry conditions, so the intersection with $K$ is compact open in that group. In the linear chart the intersection has finite positive mass. Left and right translation by an element of the subgroup both preserve it, so the two pushforward scaling factors are one by evaluating them on this set. The chart left and right moduli are therefore one as well, and their ratio is one. This is the proof used in both <code>modularCharacter_eq_one_of_mem_integralGL</code> and <code>modularCharacter_leviPar_eq_one_of_mem_integralGL</code>. Taking a square root or its inverse preserves the value one.

For $k\in K_H$, the matrix used in the $Q$ factor is $k$ itself. The permutation matrices $W$ and $W^{-1}$ have integral entries, hence $WkW^{-1}$ lies in $K$. Its $\beta$-projection also lies there: keep the equal-$\beta$ entries of the matrix and do the same to its inverse. These give the matrix and inverse of the projection because the projection is a homomorphism. This supplies the integral input for the row modulus, while the column modulus uses $k$ directly.

For the cell volume factor, $k\in L_\gamma$ normalizes $N_\gamma$, and $k\in K$ conjugates $K$ onto itself. Hence inverse conjugation takes the level-zero group $N_\gamma\cap K$ onto itself. The numerator and denominator in the definition of $\lambda(k)$ are the same positive cell norm, so $\lambda(k)=1$. Every factor of each character has now been accounted for on $K_H$. $\square$

The reduction is <code>GeometricLemmaCharacters.lean:24–82</code> through <code>LeviCartan.lean:18–34, 42–112, 118–201</code> and the Smith-to-diagonal construction in <code>Cartan.lean:33–116</code>. Compact triviality uses <code>GLnLocal.lean:44–62, 144–168</code>, <code>MeasuresChart.lean:162–197, 274–280</code>, <code>MeasuresParabolic.lean:531–541</code>, <code>GeometricLemmaModular.lean:208–218</code>, <code>GeometricLemmaCellGroups.lean:151–155, 178–182, 223–238</code>, and <code>GeometricLemmaCellChar.lean:641–681</code>. [Lean, read]

**Theorem 7.31C (the same normalized character).** On $H$, $\chi_{\mathrm{cell}}=\chi_{\mathrm{norm}}$.

*Proof.* For $h\in H$ apply Lemma 7.31B with the same $\mu$ to the two homomorphisms <code>cellScalarHom</code> and <code>normScalarHom</code>. Lemma 7.31A gives their values at $t_\mu$ as $A^{-1/2}XB^{1/2}$ and $C^{1/2}D^{-1/2}$. Use the paired-root product comparison from Proposition 7.3g, in the form $X^2BD=CA$ of <code>prod_character_identity</code>. The factors are positive, so the positive-square-root conversion <code>sqrt_identity</code> gives their equality. This is the pointwise argument of <code>cellScalarHom_eq_normScalarHom</code>, <code>GeometricLemmaNormal.lean:298–351</code>.

In <code>cellCoinvEquiv_twist</code>, the element $b$ of <code>cellLeviSub</code> is sent to $h=\texttt{cellLeviSubIncl}(b)$ in this same $H$. The proof evaluates the equality of homomorphisms at that $h$ and substitutes it in the coefficient action under <code>cellCoinvEquiv</code>. The existing twist and induction intertwiners then give the normalization step of Theorem 7.3r. [Lean, read] [The earlier filtration argument](#7434-from-one-cell-to-the-full-bruhat-filtration)

**First calculation, $\mathrm{GL}_3$ with $(2,1)$ and Borel.** In the first example the labels are $\beta=(0,0,1)$, $\gamma=(0,1,2)$, $\delta=(1,0,0)$ and $\eta=(1,2,0)$. The source exponents are $(2,-1,0)$. The exponent vector in target coordinates after conjugation and after projection is $(-1,0,2)$. Each table entry $(i,j):a$ means the factor for that ordered root is $q^a$.

| Factor | Source roots and their exponents | Value | Factor used in the scalar |
|---|---|---|---|
| $A$ | $(1,2):-3$, $(1,3):-2$, $(2,3):1$ | $q^{-4}$ | $A^{-1/2}=q^2$ |
| $B$ | $(2,1):3$, $(3,1):2$ | $q^5$ | $B^{1/2}=q^{5/2}$ |
| $C$ | empty | $1$ | $C^{1/2}=1$ |
| $D$ | $(2,3):1$ | $q$ | $D^{-1/2}=q^{-1/2}$ |
| $X$ | $(1,2):-3$, $(1,3):-2$ | $q^{-5}$ | $X=q^{-5}$ |

The target roots for $B$ are $(1,3),(2,3)$, in the displayed source order. The target root for $D$ is $(1,2)$. The pattern $T_N$ is exactly the $A$ list and $T_U=\{(2,3)\}$. The inverse conjugation box thus contributes $q^4$ for $T_N$ and $q^{-1}$ for $T_U$, giving $\lambda=q^{-5}$. The first scalar is $q^{2-5+5/2}=q^{-1/2}$. The second is $1\cdot q^{-1/2}$. For $h=k t$ with $k=\operatorname{diag}(-1,1,1)\in K_H$, both values are again $q^{-1/2}$.

If the inducing factor is evaluated at $W^{-1}tW$ while the cell $w$ and the other factors are held fixed, its target exponent vector becomes $(0,2,-1)$. The two actual $\beta$-roots $(1,3),(2,3)$ now give $q^{-1}$ and $q^{-3}$, so the first scalar becomes $q^{2-5-2}=q^{-5}$, unequal to $q^{-1/2}$. Both conjugated diagonals are valid elements of $P_\beta$.

**Second calculation, $\mathrm{GL}_4$ with both parabolics of type $(2,2)$.** Here $\beta=\gamma=(0,0,1,1)$, $\delta=(0,1,1,0)$ and $\eta=(1,0,0,1)$. Choose $\mu=(2,-1,4,0)$, so target exponents under both conjugation and projection are $(0,2,-1,4)$.

| Factor | Source roots and their exponents | Value | Factor used in the scalar |
|---|---|---|---|
| $A$ | $(1,3):2$, $(1,4):-2$, $(2,3):5$, $(2,4):1$ | $q^6$ | $A^{-1/2}=q^{-3}$ |
| $B$ | $(1,2):-3$, $(1,3):2$, $(4,2):-1$, $(4,3):4$ | $q^2$ | $B^{1/2}=q$ |
| $C$ | $(1,2):-3$, $(4,3):4$ | $q$ | $C^{1/2}=q^{1/2}$ |
| $D$ | $(1,4):-2$, $(2,3):5$ | $q^3$ | $D^{-1/2}=q^{-3/2}$ |
| $X$ | $(2,4):1$ | $q$ | $X=q$ |

The target roots for $B$ are $(2,3),(2,4),(1,3),(1,4)$, in the displayed source order, and those for $D$ are $(2,1),(3,4)$. The root $(2,1)$ is lower triangular in natural coordinate order and ascending for $\eta$. The pattern $T_U$ is $\{(1,3),(1,4),(2,3)\}$, with source exponents $2,-2,5$. The inverse conjugation box gives $q^{-6}$ on $T_N$ and $q^{-5}$ on $T_U$, hence $\lambda=q$. The first scalar is $q^{-3+1+1}=q^{-1}$ and the second is $q^{1/2-3/2}=q^{-1}$. Omitting the actual $D$ root $(1,4)$ would give $D=q^5$ and the second scalar $q^{-2}$, which is unequal to $q^{-1}$.

In this cell the rank vector is $(0,2,2,0)$. Take $u=1+\varpi^{-2}E_{12}\in H\cap N_\delta$, $k=\operatorname{diag}(1,1,1,-1)$ and $h=k t u$. The projection of $h$ to the $\delta$-Levi is $kt$. With $z_1=\operatorname{diag}(1,\varpi^{-2},\varpi^{-2},1)$, one has $z_1uz_1^{-1}=1+E_{12}$, whose inverse is $1-E_{12}$. These two integral matrices display the witness for killing $u$ in Lemma 7.31B. Both characters have value $q^{-1}$ at this $h$.

**Why the compact hypothesis matters.** In Lemma 7.31B drop just the requirement that $\psi$ be one on $K_H$. Over $\mathbb Q_3$ take the first cell, which has $H$ equal to the full diagonal torus. On its first coordinate let $\psi$ take the sign of the residue of the unit part: write $a=3^r v$ with $v\in\mathbb Z_3^\times$ and send $v$ to $1$ or $-1$ according as $\bar v=1$ or $2$. This is a multiplicative complex character. It is one on every uniformizer-power diagonal, including arbitrary choices of exponents, and equals $-1$ on $\operatorname{diag}(-1,1,1)$. Therefore the diagonal evaluation alone cannot recover such a character.

**Notes on sources.** The classical normalized cell functor is stated in Bernstein–Zelevinsky, *Induced representations of reductive $p$-adic groups I*, Ann. Sci. Éc. Norm. Supér. (4) **10** (1977), Theorem 5.2, printed p. 460, with the modulus convention and functorial twists in §§1.7–1.8, pp. 443–445. Zelevinsky's *Induced representations of reductive $p$-adic groups II*, ibid. **13** (1980), §§1.2–1.3 and 1.6, printed pp. 170–172, states the $\mathrm{GL}_n$ filtration and its block-size matrices. [Paper] [Bernstein–Zelevinsky](https://www.numdam.org/item/ASENS_1977_4_10_4_441_0/) · [Zelevinsky](https://www.numdam.org/item/ASENS_1980_4_13_2_165_0/)

The Lean constructions are from Alpöge with Claude's A2 archive. The Smith basis and finite product reindexing used by the archive come from Mathlib at <code>0df444a360eaa60ab8c11dca51a86af692955474</code>. The textbook derivations and the two calculations above are this book's. The Mathlib Smith basis theorem and the local-field Haar and valuation infrastructure enter as named inputs. The read level here concerns the displayed local producers and their use at <code>GeometricLemma.lean:31–44</code>. [Source ledger](../sources/SOURCES.md#chapter-7-cell-modulus-on-integral-matrices-and-diagonal-powers)

#### 7.4.3.32 Why the integral matrix units are compact

The coefficient normalization in [§7.4.3.31](#74331-recovering-the-cell-modulus-from-integral-matrices-and-diagonal-powers) uses one subgroup of $\mathrm{GL}_n(F)$ to make both scalar homomorphisms equal to one on the integral part of the cell. To see why this subgroup is compact, start in the full matrix monoid. An integral matrix can be invertible over $F$ while sending the standard lattice into a proper sublattice. The compactness argument tracks the inverse as a second matrix and imposes integrality on its entries too.

**Example 1 (rank one over $\mathbb Q_3$).** Use $v_3(3)=1$, $v_3(0)=+\infty$, and $|x|_3=3^{-v_3(x)}$. The integer ring is $\mathbb Z_3=\{x:|x|_3\le1\}$. For $a\ne0$, the two entry conditions are $v_3(a)\ge0$ and $v_3(a^{-1})=-v_3(a)\ge0$, hence $v_3(a)=0$. Take $a=7/2$ and $b=2/7$. Both valuations are zero because $2$ and $7$ are prime to $3$. The products $ab=ba=14/14=1$ put $(a,b)$ in the inverse relation inside $\mathbb Z_3\times\mathbb Z_3$. Modulo $3$, each coordinate is $2$, and $2\cdot2=1$ in $\mathbb F_3$. The integral element $3$ has inverse $1/3$ of valuation $-1$. This gives the exact subgroup $\mathbb Z_3^\times$ inside $\mathbb Q_3^\times$.

**Example 2 (a non-diagonal matrix over $\mathbb Q_3$).** Put
$$
 A=\begin{pmatrix}2&3\\0&5\end{pmatrix},
 \qquad B=\begin{pmatrix}1/2&-3/10\\0&1/5\end{pmatrix}.
$$
The determinant of $A$ is $10$. The diagonal entries of both $AB$ and $BA$ are $1$. Their upper-right entries are $2(-3/10)+3/5=0$ and $3/2+(-3/10)5=0$, respectively. Thus $B=A^{-1}$. The diagonal entries of $A$ and $B$ have valuation zero, each upper-right entry has valuation one, and each lower-left zero is integral. Both matrices belong to $M_2(\mathbb Z_3)$. Their reduced matrices are both $\operatorname{diag}(2,2)$, with product $I_2$. In particular $A$ lies in the intersection of the upper triangular group with the integral subgroup, the kind of intersection used to test the parabolic modulus below.

**Definition (the topology on units).** Let $M$ be a monoid with a topology. A unit $u$ consists of an element $a$ and a two-sided inverse $b$, with $ab=ba=1$. The inverse is unique: a left inverse $c$ and a right inverse $b$ satisfy $c=c(ab)=(ca)b=b$. The opposite monoid $M^{\mathrm{op}}$ has the same underlying space via the homeomorphism $\operatorname{op}$, with multiplication in reverse order. Write $\operatorname{unop}$ for its inverse. Mathlib gives $M^\times$ the topology induced by
$$
 \iota(u)=(a,\operatorname{op}(b))\in M\times M^{\mathrm{op}} .
$$
This is an embedding by its induced topology and injectivity. The opposite factor records the identity $(aa')^{-1}=b'b$ when multiplying two units with values $a,a'$ and inverses $b,b'$. For a map into $M^\times$, continuity is equivalent to continuity of both its value and its inverse value in $M$. After identifying the opposite factor with $M$, inversion on units is the restriction of the continuous coordinate swap $(a,b)\mapsto(b,a)$. Both coordinates are built into the topology from the start, so continuity of inversion follows from its formula on the pair. If one uses the value topology alone, continuity of the inverse coordinate is a separate assertion. The invertible matrix case admits that assertion by the adjugate formula, as in [§12.4.7](12-galois-representations-and-local-langlands.md#1247-integral-matrices-and-the-compact-open-congruence-basis). The units construction itself applies to any monoid. [Pinned topology and embedding](../sources/SOURCES.md#ch07-compact-units)

**Lemma 7.4.3.32A (units of a compact submonoid) [Lean, read].** Let $M$ be a monoid with a $T_1$ topology and jointly continuous multiplication. If $S\subseteq M$ is a submonoid and is compact as a subset of $M$, then the subgroup $S.\mathrm{units}$ of $M^\times$ is compact in the units topology. Here $S.\mathrm{units}$ consists of the units of $M$ whose value and inverse value both lie in $S$. Equivalently, it is the image of the unit group of the submonoid.

**Proof.** The range of $\iota$ consists of exactly the pairs $(a,\operatorname{op}(b))$ satisfying
$$
 ab=1,\qquad ba=1.
$$
A unit supplies the two equations, and any pair satisfying them supplies a unit, with $a$ as value and $b$ as inverse. After applying $\operatorname{unop}$ to the second coordinate, the two ordered product maps are continuous by joint continuity of multiplication. The two equations therefore define the intersection of two closed preimages of $\{1\}$. The $T_1$ assumption supplies closedness of this singleton. Thus $\iota$ is a closed embedding.

The set $S^{\mathrm{op}}=\operatorname{op}(S)$ is compact by the opposite-space homeomorphism. The product $S\times S^{\mathrm{op}}$ is compact. Its intersection with the closed range of $\iota$ is a closed subset of this compact product and hence compact. The inverse homeomorphism from the range to $M^\times$ carries the intersection onto $S.\mathrm{units}$. Indeed the intersection requires both $a,b\in S$, and the two equations are then equations in $S$ with the same identity as in $M$. This is the compact-preimage step for the closed embedding in Mathlib. $\square$

**The exact hypotheses.** In the pinned declaration `Submonoid.units_isCompact`, the ambient type has `Monoid`, `TopologicalSpace`, `T1Space` and `ContinuousMul` instances, $S$ is an implicit `Submonoid`, and the explicit premise is `IsCompact (S : Set M)`. The conclusion is `IsCompact (S.units : Set Mˣ)`. The products are maps of two variables and use joint continuity. Closedness of $\{1\}$ is all the proof spends of $T_1$. Hausdorff separation holds in the matrix application. The declaration has no Hausdorff, local compactness, commutativity or ambient inverse hypothesis. Inversion of units and the embedding follow from the pair construction. [Pinned declaration and direct dependencies](../sources/SOURCES.md#ch07-compact-units)

**Lemma 7.4.3.32B (the subgroup used in the cell calculation) [Lean, read].** For the local field $F$ and the finite size $n$ of A2's `GLnLocal`, the subgroup $K=\mathrm{integralGL}(F,n)$ of $G=\mathrm{GL}_n(F)$ is compact and open.

**Proof.** Put $M=M_n(F)$ and $\mathcal O=\mathcal O_F$. The ambient topology of $M$ is the iterated product $F^{\{1,\dots,n\}\times\{1,\dots,n\}}$ in row and column coordinates. A2 supplies Hausdorff separation of $F$ and uses its topological ring operations. Consequently $M$ is Hausdorff, hence $T_1$, and its multiplication is jointly continuous: each output entry is the finite sum $\sum_j A_{ij}B_{jk}$. The local field supplies the compactness and openness of $\mathcal O$ in $F$. [Local field and matrix instances](../sources/SOURCES.md#ch07-compact-units)

The subring `integralMatrices` is the image of $M_n(\mathcal O)\to M_n(F)$. Membership amounts to an integral entry at every position: any such matrix can be lifted by giving each entry its $\mathcal O$ membership witness. Write $S$ for its underlying multiplicative submonoid. As a subset of $M$, $S$ is the product of one copy of $\mathcal O$ at every position. The proof of `isCompact_integralGL` uses `isCompact_univ_pi` twice, first for the entries of each row and then for the rows. Finite coordinates suffice here. The product compactness theorem itself also applies to arbitrary products.

The definition of $K$ is the image of the group homomorphism induced by the entrywise inclusion on matrix units. A unit of $M_n(\mathcal O)$ supplies an integral matrix and an integral inverse, and the homomorphism preserves inversion. Conversely, if $g\in G$ has both matrices integral, lift the value and inverse to $A,B\in M_n(\mathcal O)$. The inclusion is injective entrywise and preserves products and identity. Thus $g g^{-1}=g^{-1}g=I_n$ in $M_n(F)$ implies $AB=BA=I_n$ in $M_n(\mathcal O)$. The pair $(A,B)$ is a unit over $\mathcal O$ and maps to $g$. This is `mem_integralGL_iff`. In `integralGL_eq_units`, A2 compares these two entry conditions with `Submonoid.mem_units_iff` using `mem_integralMatrices` on each side. It obtains $K=S.\mathrm{units}$ as subgroups of the same $G$. The preceding lemma now yields compactness of $K$.

The same membership test describes $K$ as the intersection of the preimages of $\mathcal O$ under all the value-entry and inverse-entry functions. The entry projections are continuous, and the inverse-entry maps are their compositions with continuous inversion on units. These are finitely many open conditions, as used in `isOpen_integralGL`. The empty matrix case gives the one-element group. $\square$

**What the inverse constraint prevents [Expository].** For $j\ge1$ the matrices
$$
 A_j=\begin{pmatrix}3^j&1\\0&1\end{pmatrix},
 \qquad
 A_j^{-1}=\begin{pmatrix}3^{-j}&-3^{-j}\\0&1\end{pmatrix}
$$
are inverse pairs over $\mathbb Q_3$, as multiplication in either order shows. All $A_j$ are integral and their entries have norm at most one. The first entry of $A_j^{-1}$ has norm $3^j$. The set $\{g\in\mathrm{GL}_2(\mathbb Q_3):g\in M_2(\mathbb Z_3)\}$ is therefore noncompact: its image under the continuous real-valued function $g\mapsto |(g^{-1})_{11}|_3$ is unbounded. In the forward matrix coordinate the same sequence converges to $\left(\begin{smallmatrix}0&1\\0&1\end{smallmatrix}\right)$, which is singular. The compact product proof uses closedness of the inverse relation inside the two boxes.

The separation assumption in the abstract lemma also has a direct deletion test. Adjoin an absorbing element $z$ to an infinite group $H$ and give the resulting monoid the topology in which every subset of $H$ is open and the only open set containing $z$ is the whole monoid. Take $S=M$. An open cover contains the whole monoid because it covers $z$, so $S$ is compact. Multiplication is jointly continuous: the preimage of a subset of $H$ is a union of open singletons in $H\times H$, and the preimage of the whole monoid is the whole product. The units are $H$, discrete in the pair topology by the singleton open sets in the first coordinate. This infinite group is noncompact. Here the identity singleton fails to be closed because its complement contains $z$ and is proper.

Joint continuity can also be tested independently. On the additive monoid $M=\mathbb Z$, make each point except $1$ isolated and give $1$ the neighborhoods consisting of $1$ and all but finitely many other points. This is compact Hausdorff, and we take $S=M$. In the pair topology on units, both coordinates are $a$ and $-a$. At least one is isolated in $M$, so every unit is isolated. The units are infinite and fail to be compact. Addition fails to be jointly continuous: $j$ and $-j$ both converge to $1$ as $j$ tends to infinity, while their sums stay $0$ and fail to converge to $2$.

**The same subgroup in the coefficient calculation [Lean, read].** The two modulus calls in A2, `modularCharacter_eq_one_of_mem_integralGL` and `modularCharacter_leviPar_eq_one_of_mem_integralGL`, take $H$ to be the block upper subgroup and the relative Levi parabolic, respectively. Both are closed in $G$ by their entry equations. They use $V=H\cap K$ as an open subgroup of $H$ by the openness of $K$. The inclusion $H\hookrightarrow G$ is a closed embedding, so its preimage of the compact $K$ is compact. This applies the same closed-embedding principle used for the unit pairs.

For $v\in V$, left and right translation by $v$ each have preimage $V$ on $V$: the forward inclusion uses subgroup closure, and the reverse uses $v^{-1}\in V$. In `MeasuresChart.modulus_eq_one_of_mem` the transported additive Haar measure $\nu$ of the chart satisfies $0<\nu(V)<\infty$, by nonempty openness and compactness, respectively. Evaluating the two pushforward identities on $V$ gives $\nu(V)=L(v)^{-1}\nu(V)$ and $\nu(V)=R(v)^{-1}\nu(V)$ for the left and right chart moduli $L,R$. Cancelling gives $L(v)=R(v)=1$, so the modular character $L(v)/R(v)$ is one. This is the chart proof used in A2. In general the same conclusion holds for any continuous character from a compact subgroup to $\mathbb R_{>0}$, since the logarithm of its image is a compact subgroup of $(\mathbb R,+)$ and the integer multiples of any nonzero element are unbounded.

This supplies the square-root and inverse-square-root factors at integral elements in `cellScalarHom_eq_normScalarHom`. On the cell side the Levi inclusion keeps the matrix, and conjugation by the integral permutation matrix preserves $K$. The separate cell factor is one by `cellChar_eq_one_of_mem_integralGL`, which uses preservation of the level-zero unipotent subgroup under both conjugations. On the normalized side the relative Levi element is integral, and the conjugated element remains integral after the Levi projection by `leviProj_mem_integralGL`. Thus both homomorphisms are one on the intersection required by the same witness in `exists_diagPow_eq`. The equality from [§7.4.3.31](#74331-recovering-the-cell-modulus-from-integral-matrices-and-diagonal-powers) is evaluated at `cellLeviSubIncl b` in `cellCoinvEquiv_twist`, where it identifies the scalars in the two actions on the coefficient coinvariants. [Declaration map and inherited supplies](../sources/SOURCES.md#ch07-compact-units)

**Remark.** Bernstein and Zelevinsky use this integral matrix subgroup in the structure of $\mathrm{GL}_n(F)$ in the 1976 English translation, §3.1, printed p. 28. The general compact-open subgroup selection and coefficient projection are developed in [§§7.4.3.29–30](#74329-why-fixed-vectors-complement-the-coinvariant-relations). The source record identifies the local field, chart and diagonal supplies used here. [Bernstein–Zelevinsky](https://www.uni-muenster.de/imperia/md/content/theoretische_mathematik/topologie/bernstein-zelevinsky.pdf) · [Reading scope](../sources/SOURCES.md#ch07-compact-units)

<a id="fixed-vectors-opposite-vacuum-orbit"></a>

#### 7.4.3.33 Fixed vectors and the opposite vacuum orbit

At an unramified inert place, a local test vector fixed by the integral subgroup on one side can be written using translates of a single vacuum by the other group. This gives the finite sums used in the local spherical-lattice argument. The route here is through lattice classes and descent in a natural-number height. The split-place identification in §7.4.3.1 uses its own local model.

**Example before the definitions.** In dimension one on each side over an unramified quadratic extension of $\mathbb Q_3$, both unitary groups are integral. Their orbit of the vacuum is a singleton. Yet the translation model has infinitely many lattice classes. On the class of $1/3$, the norm-one element $(1+3i)/(1-3i)$ acts by a nontrivial cube root of unity even though it fixes the class. The scalar is essential. The two computations below give the exact phase and the resulting fixed line.

**Local data.** Let $L$ be a complete discretely valued field of characteristic zero, with multiplicative valuation $v$ with values in $\{0\}\cup\langle\gamma\rangle$ as in A2, with $\gamma=v(\varpi)<1$ the specified generator. Write $\mathcal O=\{a:v(a)\le 1\}$ and $\bar a=\sigma(a)$. The unramified input requires $\sigma^2=1$, $v(\bar a)=v(a)$, $\bar\varpi=\varpi$, some integral $a$ with $v(\bar a-a)=1$, and residue cardinality $q^2$ for an odd integer $q\ge2$. The residue field has odd characteristic, so $2$ is a unit in $\mathcal O$. Take integral invertible hermitian matrices $J_S,J_T$ of sizes $n,n'$ (their inverses are integral too), a unit $\delta$ with $\bar\delta=-\delta$, and an additive character $\psi:L\to\mathbb C^\times$ trivial on the fixed integral scalars with $\psi(\varpi^{-1}a)\ne1$ for some fixed integral $a$. Write $x^\dagger=\bar x^{\,t}$ and put
$$
D=\operatorname{Mat}_{n'\times n}(L),\qquad
\Lambda=\operatorname{Mat}_{n'\times n}(\mathcal O),\qquad
H(x,y)=\delta\operatorname{tr}(J_S^{-1}y^\dagger J_Tx),\quad B(x,y)=H(x,y)+\overline{H(x,y)}.
$$
Let $G_S=U(J_S)$ and $G_T=U(J_T)$, where $U(J)=\{g:g^\dagger Jg=J\}$. Put $K_S=G_S\cap\mathrm{GL}_n(\mathcal O)$ and $K_T=G_T\cap\mathrm{GL}_{n'}(\mathcal O)$. These subgroups preserve the standard lattices in both directions. The ring $\mathcal O$ is compact by completeness and the finite quotients by powers of $\varpi$. The pairs of integral matrices $(g,g^{-1})$ form a closed subset of a product of compact matrix spaces, cut out by the two inverse equations. The unitary equation is closed there, so $K_S$ and $K_T$ are compact. The proof below uses their integral group action.

A `LocPair` consists of the above numerical and ring data and the following laws on a complex vector space $M$. There is a group action $\omega:G_S\times G_T\to\mathrm{GL}_{\mathbb C}(M)$, given in A2 as a monoid homomorphism into linear endomorphisms. The translation operators obey
$$
\rho(0)=1,\qquad \rho(x)\rho(y)=\psi(B(x,y)/2)\rho(x+y),\qquad
\omega(g,h)\rho(x)=\rho(hxg^{-1})\omega(g,h).
$$
A vacuum $t$ satisfies $\rho(u)t=t$ for every $u\in\Lambda$. The translates of **all** vacua span $M$, and every $(k_S,k_T)\in K_S\times K_T$ fixes every vacuum. For the theorem, pick one vacuum $s\ne0$ and require that $\rho(D)s$ alone span $M$. This is the cyclicity required of the chosen vacuum.

The fixed spaces $M^{K_S}$ and $M^{K_T}$ consist of $w$ fixed by $\omega(k,1)$ and $\omega(1,k)$ respectively for every $k$ in the relevant subgroup. Define $S_S$ to be the complex span of $\omega(g,1)s$ for $g\in G_S$, and $S_T$ to be the complex span of $\omega(1,h)s$ for $h\in G_T$. Each span consists of finite linear combinations, allowing the empty sum. All operations below take place in the algebraic vector space $M$.

**Lemma (finite-support descent).** Suppose $M=\bigoplus_{c\in I}V_c$ with $\dim V_c\le1$, a group $K$ permutes the summands, and $\mu:I\to\mathbb N$ is constant along orbits. Let $S\subseteq M^K$ be a subspace. Assume that for every orbit $O$ admitting a nonzero fixed vector in $W_O=\bigoplus_{c\in O}V_c$, there are $v\in S$ and $u$ supported strictly below the height of $O$ with $0\ne v-u\in W_O$. Then $M^K=S$.

*Proof.* Projection to any union of orbits commutes with $K$ because the decomposition is direct and stable. Within an orbit a fixed vector is determined by its projection to any one summand, since a group element transports that projection to every other summand. Thus $\dim W_O^K\le1$, including infinite orbits. For the witness $v$, projection to $W_O$ gives $v-u$ and projection to the complement gives $u$, so both are fixed. By strong induction on the orbit height, every fixed orbit component of $u$ belongs to $S$. Only finitely many components occur, so $u\in S$. Hence the nonzero $v-u$ spans $W_O^K$ inside $S$. The zero fixed space requires no witness. Summing the finitely many orbit components of any fixed vector proves the lemma. This expands the coordinate and height argument in `FixedMemOfOrbitHeight.lean:44–79,94–157,167–258`.

**Theorem (two vacuum-orbit spans, with local lattice inputs).** For the same `LocPair` and nonzero cyclic vacuum above, use the local integral-Gram and extremal Gram-class suppliers described below on the given and adjoint-transposed data. Then
$$
M^{K_S}=S_T,\qquad M^{K_T}=S_S.
$$
The inclusions from left to right are the first and second clauses, respectively, of `HoweUnram`.

*Proof of the second clause.* Put $e_x=\rho(x)s$. Additivity of $\psi$ makes its values invertible. The multiplication law gives $\rho(-x)\rho(x)$ a nonzero scalar times the identity, so $e_x\ne0$. For $u\in\Lambda$ the same law gives $e_{x+u}=\psi(-B(x,u)/2)e_x$. Each $c=x+\Lambda$ therefore defines one line $V_c=\mathbb C e_x$. These lines span by cyclicity.

The trace identities give $\overline{H(x,y)}=-H(y,x)$, so $B$ is alternating and additive in both arguments. For $u\in\Lambda$,
$$
\rho(u)e_x=\psi(B(u,x))e_x.
$$
These eigencharacters distinguish lattice classes. For $z=x-y\notin\Lambda$, the matrix $\delta J_S^{-1}z^\dagger J_T$ has a nonintegral entry $b$, since multiplication by the forms and the skew unit is invertible over the integral lattices. Choose the transposed entry of $u$ to be $\varpi^{-1}a/(2b)$, and the other entries zero, where $a$ is the fixed integral scalar from the character hypothesis. Discreteness gives $v(b)\ge v(\varpi)^{-1}$, so the entry is integral. The trace then gives $H(u,z)=\varpi^{-1}a/2$. This scalar is fixed by conjugation, so $B(u,z)=\varpi^{-1}a$ and the two eigenvalues differ. To see independence, take a nontrivial finite dependence of minimum length. Apply $\rho(u)$ minus the eigenvalue on one summand, choosing $u$ to distinguish it from another summand. The resulting shorter dependence still has a nonzero coefficient. A single nonzero $e_x$ cannot give a dependence. Thus $M$ is the algebraic direct sum of the $V_c$.

By covariance and vacuum fixity, $\omega(1,k)e_x=e_{kx}$ for $k\in K_T$. Left multiplication by $k$ acts on $D/\Lambda$ since both $k$ and $k^{-1}$ preserve integral columns. The height from the archive is
$$
\mu(x+\Lambda)=\operatorname{latIdx}(x)
=\#\operatorname{im}\bigl(\mathcal O^n\longrightarrow L^{n'}/\mathcal O^{n'},\ a\longmapsto xa+\mathcal O^{n'}\bigr).
$$
The image is finite because multiplying $x$ by a sufficiently large power of $\varpi$ clears its denominators and the residue field is finite. Adding an integral matrix leaves the displayed map unchanged. Left multiplication by $k$ induces an automorphism of the target quotient and preserves the image cardinality. The product action makes $\omega(g,1)$ commute with $\omega(1,k)$, so $S_S\subseteq M^{K_T}$.

Here is the supplier and its use in the descent. For an orbit $O=K_T(x+\Lambda)$ with a nonzero fixed vector, the projection onto $V_{x+\Lambda}$ is nonzero by transitivity. Hence any $h\in K_T$ with $hx-x\in\Lambda$ acts trivially on $e_x$, giving $\psi(B(x,hx-x)/2)=1$. The theorem uses the following four local lattice implications for the original and the swapped pair.

1. For every $x$, if every integral unitary $h$ with $hx-x\in\Lambda$ has the displayed trivial phase, there is $\ell\in\Lambda$ such that $z=x-\ell$ has $zJ_S^{-1}z^\dagger\in\operatorname{Mat}_{n'}(\mathcal O)$.
2. For each $z$ with integral Gram as above, there is a finite set $C$ containing $z$ with distinct classes and coefficients $c_y\ne0$. For every $y\in C$, require the integral-kernel inclusion $K_z\subseteq K_y$, where $K_x=\{b\in\mathcal O^n:xb\in\mathcal O^{n'}\}$, and $yJ_S^{-1}z^\dagger J_T\mathcal O^{n'}\subseteq\mathcal O^{n'}$. For all $b,b'\in\mathcal O^n$ and $c\in\mathcal O$ with $z(cb),z(cb')$ integral, also require that $c((yb)^\dagger J_T(yb')-(zb)^\dagger J_T(zb'))$ is integral. The resulting $v=\sum_{y\in C}c_y e_y$ lies in the span of vacua for lattices $\Lambda a^{-1}$ with $a\mathcal O^n$ self-dual for $J_S$.
3. For every such self-dual lattice, $a=gk$ for $g\in G_S$ and $k\in\mathrm{GL}_n(\mathcal O)$. Self-duality here means that $a^\dagger J_Sa$ and its inverse are integral.
4. For every $z,y$ with the integral Gram and the pair conditions of item 2, if $\operatorname{latIdx}(y)=\operatorname{latIdx}(z)$ then $y+\Lambda=hz+\Lambda$ for some $h\in K_T$.

The first item is the integral-Gram supplier, which combines the Cayley phase implication with the integral Gram criterion. [§7.4.3.34](#cayley-stabilizer-phase) derives the phase implication on the original lattice, and [§7.4.3.35](#integral-gram-recovery) constructs the integral shift. Apply item 1 to $x$, then form the extremal sum of item 2 at $z=x-\ell$. Item 4 will identify its terms of full height. The self-dual lattice factorization gives $a=gk$ with $g\in G_S$, $k\in\mathrm{GL}_n(\mathcal O)$, so $\Lambda a^{-1}=\Lambda g^{-1}$. Covariance sends any vacuum for this lattice back by $\omega(g^{-1},1)$ to an original vacuum, and the original vacuum space is $\mathbb C s$. Indeed the fixed integral translation characters just proved are trivial only on the zero class, whose line is $\mathbb C s$. Thus $v\in S_S$. The kernel inclusion $K_z\subseteq K_y$ gives $\operatorname{latIdx}(y)\le\operatorname{latIdx}(z)$ by the quotient surjection. In the equality case the integral-unitary Gram-class supplier gives $y+\Lambda=hz+\Lambda$ for some $h\in K_T$. Take $u$ to be the subsum of strictly lower height. Then $v-u\in W_O$, since $z+\Lambda=x+\Lambda$, and its $z$-component is $c_z e_z\ne0$. This supplies the witness for the lemma, which gives $M^{K_T}\subseteq S_S$.

*Proof of the first clause.* Put $D'=\operatorname{Mat}_{n\times n'}(L)$ and
$$
A(X)=J_T^{-1}X^\dagger J_S,\quad
A^{-1}(x)=(J_TxJ_S^{-1})^\dagger,\quad
\rho'(X)=\rho(A(X)),\quad\omega'(h,g)=\omega(g,h).
$$
Both $A$ and its inverse preserve integral matrices between the two sizes. The field data and $\psi$ stay the same, $J_S,J_T$ exchange roles and $\delta$ becomes $-\delta$, which is again a skew unit. The unramified, parity and character fields carry over. The sign in the translation law follows from
$$
H(A(X),A(Y))=\delta\operatorname{tr}(YJ_T^{-1}X^\dagger J_S),
\qquad
\overline{H(A(X),A(Y))}
=-\delta\operatorname{tr}(J_T^{-1}Y^\dagger J_SX)=H'(X,Y).
$$
Here $H'$ uses the swapped data and the trace can be cycled across the two rectangular sizes. Thus $B(A(X),A(Y))=B'(X,Y)$, and $A$ is additive and takes zero to zero. The unitary identities give $A(gXh^{-1})=hA(X)g^{-1}$, which transports the covariance law. The bijections on $D$ and its lattice preserve the set of vacua, the all-vacua spanning field and the cyclicity of the same $s$. Integral fixation follows from $\omega'(k_T,k_S)=\omega(k_S,k_T)$, and $s\ne0$ is unchanged. This verifies the adjoint exchange on the same $M$.

Apply the second clause to the swapped pair. Its right integral subgroup is the original $K_S$, and $\omega'(1,g)=\omega(g,1)$ gives exactly the original fixedness predicate. Its left orbit is $\omega'(h,1)s=\omega(1,h)s$. This proves $M^{K_S}\subseteq S_T$. The reverse inclusion follows from the commuting actions and vacuum fixity as before.

**Hand calculations in the smallest positive dimensions.** With either dimension zero, $D=0$ and cyclicity already forces $M=\mathbb C s$. The first possible nonzero parameter space is $(n,n')=(1,1)$. Both examples use this pair. Its full unitary groups are already integral, so their vacuum translates are all equal. The calculations still have nontrivial translation and stabilizer phases.

For the common model let $p$ be odd, $i^2=d$ with $d$ a nonsquare unit modulo $p$, $L=\mathbb Q_p(i)$, and $\mathcal O=\mathbb Z_p[i]$. The polynomial for $i$ stays irreducible modulo $p$, and the valuation on $L$ has uniformizer $p$ and residue field $\mathbb F_{p^2}$. Conjugation preserves the valuation and sends $i$ to $-i$, with $-2i$ a unit. Take $J_S=a$, $J_T=b$ in $\mathbb Z_p^\times$, $\delta=i$, $r=b/a$ and $\psi(z)=\chi((z+\bar z)/2)$, where $\chi$ is the additive character of $\mathbb Q_p$ obtained by exponentiating $2\pi i_{\mathbb C}$ times the finite negative-power part of its $p$-adic expansion. Thus $\chi$ kills $\mathbb Z_p$, and $\chi(c/p)=\zeta_p^{c\bmod p}$ for $c\in\mathbb Z_p$ and $\zeta_p=\exp(2\pi i_{\mathbb C}/p)$. Here $B(x,y)=ir(x\bar y-\bar x y)$.

Use one basis line for each $x+\mathcal O$, with symbols $e_x$ subject to $e_{x+u}=\psi(-B(x,u)/2)e_x$ for $u\in\mathcal O$. These relations are consistent because $B(\mathcal O,\mathcal O)/2$ is integral and fixed by conjugation. Define, on the symbols,
$$
s=e_0,\qquad
\rho(z)e_x=\psi(B(z,x)/2)e_{z+x},\qquad
\omega(g,h)e_x=e_{hxg^{-1}}.
$$
For a shift of $x$ by $u$, the change in the exponent in $\rho(z)e_{x+u}$ is $B(z,u)/2-B(z+x,u)/2=-B(x,u)/2$. Thus translations respect the relations. For $g,h$ of norm one, $v(g)=v(h)=1$ and multiplication by $hg^{-1}$ preserves $\mathcal O$ and $B$, so the action respects the relations too. Bilinearity gives the translation product and invariance of $B$ gives covariance. We have $e_x=\rho(x)s$, so the chosen vacuum is cyclic. The integral translation character calculation shows that $\mathbb C e_0$ is the entire vacuum space, which both groups fix. This verifies the all-vacua spanning and fixation fields of the same local model.

For any nonzero class write a representative $x=p^{-m}u$ with $m\ge1$ and $u\in\mathcal O^\times$. Set $t=p^{2m-1}i$ and $k=(1+t)/(1-t)$. Then $\bar k=k^{-1}$ and $(k-1)x\in\mathcal O$. The phase is given by
$$
\frac{B(x,(k-1)x)}2
=\frac{ir\, x\bar x(\bar k-k)}2
=\frac{-2dr\,u\bar u}{p(1-dp^{4m-2})}.
$$
Its numerator after multiplication by $p$ is a unit. On the line of $x$ the action of $\omega(1,k)$ is consequently a nontrivial $p$th root of unity. The action of $\omega(k^{-1},1)$ is the same. The projection of a fixed vector onto that line is fixed under its stabilizer, so its coefficient is zero. The scalar calculation treats every depth, and proves that both fixed spaces are exactly $\mathbb C e_0$ in these examples.

The named lattice implications can also be checked directly in these two models. A parameter satisfying the stabilizer phase condition must be integral by the formula above, so one can shift it to zero. Integral $z\bar z/a$ forces $z\in\mathcal O$. For such $z$ take $C=\{z\}$ and $c_z=1$, with $e_z=s$ already the vacuum for the standard lattice. A self-dual scalar matrix is an integral unit, so its factorization uses $g=1$. The kernel condition forces every comparison $y$ to be integral, and then $h=1$ gives the asserted equality of classes. The same reasoning applies to the exchanged numerical data.

**First calculation, right fixedness over $\mathbb Q_3$.** Let $(p,d,a,b)=(3,-1,1,1)$ and take $x=1/3$. Its height is $9$, since multiplication by $1/3$ gives image $3^{-1}\mathcal O/\mathcal O$. For $k=(1+3i)/(1-3i)$, the above quotient is $B(x,(k-1)x)/2=1/15$, and $\psi(-1/15)=\zeta_3$ because $-1/5\equiv1\pmod3$. The vector $w=3e_0$ is fixed on the right and has the opposite orbit expression
$$
w=2\omega(1,1)s+\omega(k,1)s.
$$
Under exchange, $A(X)=\bar X$, $\delta'=-i$ and $\omega'(k,1)=\omega(1,k)$. Therefore the same right fixedness becomes left fixedness in the swapped pair, and the expression reads $2\omega'(1,1)s+\omega'(1,k)s$.

**Second calculation, left fixedness over $\mathbb Q_5$.** Let $(p,d,a,b)=(5,2,2,3)$, take $x=1/5$ of height $25$, and put $g=(1+5i)/(1-5i)$. The quotient $B(x,(g-1)x)/2$ is $6/245$ with $6/49\equiv4\pmod5$. The old left action of $g$ sends $x$ to $g^{-1}x$ and multiplies its line by $\psi(6/245)=\zeta_5^4$. The exchange uses $A(X)=(2/3)\bar X$, so $X=3/10$ maps to $x$ and $A(gX)=g^{-1}x$. In the exchanged data $B'(X,(g-1)X)/2=-6/245$, and the new right action $\omega'(1,g)$ produces the same $\zeta_5^4$. The vector $w=-2e_0$ has the original opposite orbit expression $\omega(1,g)s-3\omega(1,1)s$. In the swapped pair it is $\omega'(g,1)s-3\omega'(1,1)s$. The two rank-one cases show explicitly why the exchange changes the parameter by an adjoint and the skew unit by a sign.

**Counterchecks.** For either calculated model $V$, let $M=V\oplus V$ with diagonal actions and $s=(e_0,0)$. The all-vacua spanning field survives because $(e_0,0)$ and $(0,e_0)$ are both vacua and their translates span their copies. The remaining `LocPair` laws hold componentwise, and $s$ is a nonzero vacuum. The four lattice implications still hold by the preceding rank-one verification, using $e_z=\rho(z)s$ in the first copy in item 2. The vector $(0,e_0)$ is fixed on both sides and lies outside both orbit spans of $s$.

The same example gives a failure if one replaces algebraic cyclicity by dense cyclicity. Enumerate lattice classes by $\mathbb N$, with zero first, and embed the first copy by sending its chosen basis to the standard basis of $\ell^2(\mathbb N)$. Partition $\mathbb N$ into disjoint infinite sets $I_j$ indexed by the classes and send basis vector $j$ of the second copy to the vector with coordinates $2^{-k-1}$ on the $k$th element of $I_j$ and zero elsewhere. Any nonzero finite combination of these second-copy images has infinite support, so the combined map is injective. Give $M$ its induced norm, keeping its original algebraic actions and spaces. The chosen vacuum translates densely because their image contains every finitely supported sequence, and the other original fields still hold. Each opposite orbit span is one-dimensional and closed, and $(0,e_0)$ is outside it. The auxiliary norm is used only for the replacement hypothesis of dense span. Under algebraic cyclicity the theorem gives a finite expression directly. Writing a norm closure in its conclusion would only assert membership in the closure and would omit the finite expression needed by the consumer.

**Use and provenance.** The assembly in `RhoMemOfMkEq.lean:250–256` puts the direct right-fixed proof in slot 2 and the exchanged proof in slot 1 of `HoweUnram.lean:8–19`. In `GenOf.lean:20–51`, one `LocData` supplies a single local pair, a nonzero cyclic vacuum, and maps $\iota_S,\iota_T$ into the two groups at the place. The action identity maps integrally fixed vectors to the hypotheses of the corresponding local slot. Inclusion of the Schwartz–Bruhat submodule into ambient functions sends each finite orbit sum to the corresponding sum on the same model vacuum. For slot 1 the generator maps by $\iota_T$, and for slot 2 it maps by $\iota_S$. The actual local chart, its vacuum and cyclicity, the action comparison and the local matching needed elsewhere remain explicit inputs. The details of the lattice suppliers and provenance are in [the §7.6.1 source entry](#vacuum-orbit-fixed-space-supply).

The archive proof is by Alpöge with Claude. Takeda’s author preprint arXiv:1206.3589v2 (7 July 2012), pp. 2–3 and §6 (pp. 19–22), explains the relation of self-dual tensor lattices and fixed vectors to the two classical lattice-model lemmas, with an additional focus on even residue characteristic. Shin’s author preprint, p. 12, §5.2 and Theorem 5.4, records the unramified spherical consequences of Howe’s theorem at the level of irreducibles and Hecke actions. These comparisons motivate the setting. The conditional finite-sum proof, two calculations and counterchecks here follow the specific A2 interface. [Takeda preprint](https://arxiv.org/abs/1206.3589) · [Shin preprint, p. 12](https://math.berkeley.edu/~swshin/modpTheta.pdf#page=12)

<a id="cayley-stabilizer-phase"></a>

#### 7.4.3.34 Cayley transport of the stabilizer phase

**Motivation.** A unitary element can fix a class $x+\Lambda$ and act on its translation line by a scalar. Triviality of these stabilizer scalars is the information available in the fixed-vector argument. The next lattice step takes a family of skew-hermitian trace tests. The Cayley argument gives a group element for each test and compares the two character arguments modulo fixed integral scalars.

**Example.** In the first calculation below, $x=\operatorname{diag}(1/3,3)$ and $C$ has two off-diagonal entries $12i$, with $i^2=-1$. The linear term of the displacement turns the target $-24$ into $24$. The actual stabilizer phase has argument $24/19$, so the comparison must account for $-432/19$. The denominator $19$ is a $3$-adic unit, even though $x$ has a denominator divisible by $3$.

**Definitions and hypotheses.** Let $L$ be a characteristic-zero field with the A2 multiplicative valuation $v$ valued in $\{0\}\cup\langle\gamma\rangle$, with $\gamma$ the specified generator below $1$. Let $\mathcal O=\{z:v(z)\le1\}$ and $\mathfrak m=\{z:v(z)<1\}$. Take $\varpi\in L$, a ring endomorphism $\sigma$ of $L$ and an odd natural number $q$. The hypothesis $\operatorname{IsUnramInv}(\varpi,\sigma,q)$ has the following seven clauses.
$$
\begin{gathered}
\sigma^2=1,\qquad v(\sigma z)=v(z)\ \text{for all }z,\qquad
\sigma\varpi=\varpi,\qquad v(\varpi)=\gamma,\\
\exists z\in\mathcal O\ \ v(\sigma z-z)=1,\qquad
2\le q,\qquad \#(\mathcal O/\mathfrak m)=q^2 .
\end{gathered}
$$
Write $\bar z=\sigma z$, $B^\dagger=(\bar B)^t$, and $\operatorname{sym}(z)=(z+\bar z)/2$. For arbitrary nonnegative sizes $n,n'$ let $J_S\in\mathrm{GL}_n(\mathcal O)$ and $J_T\in\mathrm{GL}_{n'}(\mathcal O)$ be hermitian. These integral groups require integral inverses. Take $\delta$ with $v(\delta)=1$ and $\bar\delta=-\delta$, and an additive character $\psi:L\to\mathbb C^\times$ with $\psi(a)=1$ for every $a\in\mathcal O$ with $\bar a=a$. The original lattice, integral unitary group and scalar pairing are
$$
\begin{aligned}
\Lambda&=\operatorname{Mat}_{n'\times n}(\mathcal O),\\
K_T&=\{h\in \mathrm{GL}_{n'}(\mathcal O):h^\dagger J_T h=J_T\},\\
H(x,e)&=\delta\operatorname{tr}_{n}(J_S^{-1}e^\dagger J_Tx).
\end{aligned}
$$
Here $H$ is `locH`, including its order of arguments. A square matrix is called small when all entries belong to $\mathfrak m$.

**Lemma (integral inverse).** If $Z$ is small, both $I-Z$ and $I+Z$ have determinants in $\mathcal O^\times$ and inverses over $\mathcal O$.

*Proof.* In $\operatorname{Mat}_{n'}(\mathcal O)$ reduce every entry of $I-Z$ modulo $\mathfrak m$. The diagonal entries become one, and every off-diagonal entry becomes zero. The determinant of the reduction is one, and determinant commutes with reduction by its polynomial formula. Thus the original determinant is a unit of the local ring $\mathcal O$. The cofactor formula gives a two-sided inverse over $\mathcal O$, whose image over $L$ is the unique inverse there. The same argument applied to $-Z$ handles $I+Z$. For size zero the determinant is the empty product $1$ and the matrix identities hold with the empty identity. This is the residue and inverse-lifting proof in `inv_one_sub`, followed by `inv_one_add`.

**Theorem (Cayley transport of the stabilizer phase) [Lean, read].** With the above data take any $x\in\operatorname{Mat}_{n'\times n}(L)$ and suppose
$$
\psi\bigl(\operatorname{sym}(H(x,hx-x))\bigr)=1
\quad\text{for all }h\in K_T\text{ with }hx-x\in\Lambda .
$$
Then for every $C\in\operatorname{Mat}_{n'}(L)$ with $C^\dagger=-C$, $v(C_{ij})<1$ for all $i,j$ and $Cx\in\Lambda$, one has
$$
\psi\Bigl(\operatorname{sym}\Bigl(\delta\operatorname{tr}_{n'}\bigl(C x J_S^{-1}x^\dagger\bigr)\Bigr)\Bigr)=1 .
$$
This is `CayleyPhase.cayley_phase` and its statement wrapper, `cayleyTransform_trivial_phase_skewHermitian`.

*Proof.* The residue field has positive odd cardinality $q^2$. If $2$ reduced to zero its characteristic would be two, and its additive group would be a finite vector space over $\mathbb F_2$ of positive dimension, of even order. Hence $2$ is a unit of $\mathcal O$, and $1/2$ is integral and fixed by $\sigma$. This makes the scalar integral in both divisions by two below. At the level of entries, a product of an integral matrix with a small matrix is small because every term in an entry sum belongs to the ideal $\mathfrak m$. A product of integral matrices is integral by the same argument with the subring $\mathcal O$. Adjoint preserves integral entries by valuation invariance.

Put $Y=J_T^{-1}C$ and $Z=Y/2$. We have $J_TY=C$. Taking the adjoint of $J_TJ_T^{-1}=I$ gives $(J_T^{-1})^\dagger J_T=I$, so
$$
Y^\dagger J_T=C^\dagger (J_T^{-1})^\dagger J_T=-C,\qquad
Z^\dagger J_T=-J_T Z,\qquad Z+Z=Y .
$$
Both $Y$ and $Z$ are small by the entrywise ideal calculation and the integrality of $J_T^{-1}$ and $1/2$.

Write $A_-=I-Z$, $A_+=I+Z$, $P=A_-^{-1}$ and $Q=A_+^{-1}$. The lemma supplies both inverses and all four left and right inverse identities over $\mathcal O$. The original $k=P A_+$ has inverse $Q A_-$, since
$$
(PA_+)(QA_-)=P(A_+Q)A_-=I,\qquad
(QA_-)(PA_+)=Q(A_-P)A_+=I .
$$
The two matrices are integral products and their inverse equations hold over $\mathcal O$, so they exhibit membership in the original `GLint`.

To see the unitary identity, put $J=J_T$. We have $A_-^\dagger J=J A_+$ and $A_+^\dagger J=J A_-$. Furthermore $P^\dagger A_-^\dagger=I$ from $A_-P=I$. Consequently
$$
P^\dagger J=P^\dagger J A_+Q=P^\dagger A_-^\dagger JQ=JQ .
$$
The matrices $A_+$ and $A_-$ commute because they are polynomials in $Z$. Their commutation gives
$Q A_-=Q A_- A_+ Q=Q A_+ A_- Q=A_- Q$.
Preserving the order of the factors across $J$ gives
$$
k^\dagger J k=A_+^\dagger P^\dagger J P A_+
=J A_- Q P A_+
=J Q (A_-P) A_+
=J .
$$
This places $k$ in the original subgroup $K_T$.

Next $k-I=P(A_+-A_-)=P(2Z)$. Since $A_-$ commutes with $2Z$, we have $P(2Z)=P(2Z)A_-P=P A_-(2Z)P=(2Z)P$. Also $P-I=PZ$ by $PA_-=I$. With $u=P(Zx)$, the original displacement is therefore
$$
e=kx-x=Y P x=Y(I+PZ)x=Yx+Yu .
$$
The entries of $Yx=J_T^{-1}(Cx)$ are integral, and $Zx=(Yx)/2$ is integral. Then $u$ is integral by the inverse lemma and $Yu$ is integral by the product rule. Thus $e\in\Lambda$, and the original stabilizer hypothesis applies to this $k$ and $e$.

For the trace calculation put $S=J_S^{-1}$ and $a=\delta\operatorname{tr}_{n'}(C x S x^\dagger)$. The ordered factor $Y^\dagger J_T=-C$ gives
$$
\begin{aligned}
H(x,e)
 &=\delta\operatorname{tr}_{n}\bigl(S(x^\dagger Y^\dagger+u^\dagger Y^\dagger)J_Tx\bigr)\\
 &=-\delta\operatorname{tr}_{n}(Sx^\dagger Cx)
    +\delta\operatorname{tr}_{n}(Su^\dagger(-Cx))\\
 &=-a+b,\qquad b=\delta\operatorname{tr}_{n}(Su^\dagger(-Cx)).
\end{aligned}
$$
For the last equality, take the $n\times n'$ matrix $Sx^\dagger$ and the $n'\times n$ matrix $Cx$. The trace of their product is $\sum_{i=1}^n\sum_{j=1}^{n'}(Sx^\dagger)_{ij}(Cx)_{ji}$. Switching the finite sums and commuting the scalar factors gives the trace in size $n'$ of $(Cx)Sx^\dagger$. This accounts for the full trace, including off-diagonal entries with unequal indices. The interchange uses scalar commutativity inside the sum and retains the displayed order of the matrix factors.

More explicitly, the error is
$$
b=-\delta\sum_{i=1}^n\sum_{\ell=1}^n\sum_{j=1}^{n'}
          S_{i\ell}\overline{u_{j\ell}}(Cx)_{ji}.
$$
Each entry factor lies in $\mathcal O$, and $v(\delta)=1$. Hence $b\in\mathcal O$, even if $x$ has nonintegral entries. Valuation invariance gives $\bar b\in\mathcal O$. The sum $b+\bar b$ is fixed by $\sigma^2=1$, and multiplication by $1/2$ keeps it fixed and integral. Thus $\psi(\operatorname{sym}(b))=1$ by the exact character hypothesis on fixed integral scalars. By additivity of $\operatorname{sym}$ the stabilizer relation now reads
$$
1=\psi(\operatorname{sym}(H(x,e)))
 =\psi(-\operatorname{sym}(a))\psi(\operatorname{sym}(b))
 =\psi(-\operatorname{sym}(a)).
$$
Finally $\psi(\operatorname{sym}(a))\psi(-\operatorname{sym}(a))=\psi(0)=1$, so $\psi(\operatorname{sym}(a))=1$, as asserted.

**Remarks.** Hermitian $J_S$ and skew $\delta$ are part of the statement used by the archive. In fact $(xJ_S^{-1}x^\dagger)^\dagger=xJ_S^{-1}x^\dagger$, so conjugating its trace product with $C$ changes the sign of the trace by adjoint reversal and cyclicity. Conjugating the factor $\delta$ changes the sign again, and $a$ is fixed. The original conclusion still uses $\operatorname{sym}(a)$. The corresponding error $b$ may have a nonzero skew part, as in the second calculation. Completeness and a nontrivial conductor test occur in the surrounding lattice model or Gram step.

##### Hand calculations

For both calculations take $L=\mathbb Q_p(s)$ with $s^2=d$, where $d$ is a unit whose residue is nonsquare, and put $\mathcal O=\mathbb Z_p[s]$, $\varpi=p$, $q=p$, $\sigma(s)=-s$ and $\delta=s$. To check the valuation description, scale any nonzero $a+bs$ by a power of $p$ so its two coefficients are integral and at least one is a unit. Its norm then reduces to a nonzero value in $\mathbb F_p$ by nonsquareness of $d$. The scaled element has its inverse in $\mathbb Z_p[s]$ by the norm formula. This gives uniformizer $p$, residue field $\mathbb F_p[t]/(t^2-d)$ and a valuation preserved by $\sigma$. The difference $\sigma(s)-s=-2s$ is a unit. Thus all seven unramified clauses hold. In both cases take
$$
\psi(z)=\chi_p\bigl((z+\sigma(z))/2\bigr),
$$
where $\chi_p(a)$ exponentiates $2\pi i_{\mathbb C}$ times the finite negative-power part of the $p$-adic expansion of $a$. This part represents $a$ modulo $\mathbb Z_p$ and is additive modulo $\mathbb Z$. In particular $\psi$ kills fixed integral scalars and $\psi(1/p)=\exp(2\pi i_{\mathbb C}/p)$. The lattice is the standard matrix lattice $\Lambda$ over $\mathcal O$ in each indicated size.

In both examples the original phase condition holds for **every** element of the original stabilizer. Set $G=xJ_S^{-1}x^\dagger$. For $h\in K_T$ we have
$$
H(x,(h-I)x)=\delta\operatorname{tr}\bigl((h-I)^\dagger J_TG\bigr).
$$
This follows by taking the adjoint of $(h-I)x$ and interchanging the rectangular factors under the trace. The displayed $G$ in each example is integral. Thus the right-hand side is integral and its symmetric half is fixed integral, yielding character value one.

**First calculation, a nondiagonal test over $\mathbb Q_3$.** Take $s=i$ with $i^2=-1$, $n=n'=2$ and
$$
J_S=\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad
J_T=\begin{pmatrix}1&0\\0&2\end{pmatrix},\qquad
x=\begin{pmatrix}1/3&0\\0&3\end{pmatrix},\qquad
C=\begin{pmatrix}0&12i\\12i&0\end{pmatrix}.
$$
The two forms and their inverses are integral hermitian. We have $G=J_S$ and $C^\dagger=-C$. Both off-diagonal entries of $C$ lie in $3\mathcal O$, and
$$
Cx=\begin{pmatrix}0&36i\\4i&0\end{pmatrix},\qquad
Y=\begin{pmatrix}0&12i\\6i&0\end{pmatrix},\qquad
Z=\begin{pmatrix}0&6i\\3i&0\end{pmatrix}.
$$
Here $J_T Z$ has both off-diagonal entries $6i$, whereas $Z J_T$ has off-diagonal entries $12i$ and $3i$. We have $Z^2=-18 I$, so $\det(I\pm Z)=19$, $P=(I+Z)/19$ and $Q=(I-Z)/19$. In the stipulated order the resulting matrix and its inverse are
$$
k=\frac1{19}\begin{pmatrix}-17&12i\\6i&-17\end{pmatrix},
\qquad
k^{-1}=\frac1{19}\begin{pmatrix}-17&-12i\\-6i&-17\end{pmatrix}.
$$
Indeed $Z^\dagger J_T=-J_T Z$ gives $k^\dagger J_T=J_T(-17I-2Z)/19$, and $(-17I-2Z)(-17I+2Z)=361I$. Thus $k^\dagger J_T k=J_T$ and both matrices are integral. Direct multiplication gives
$$
e=kx-x=\frac1{19}\begin{pmatrix}-12&36i\\2i&-108\end{pmatrix},
\qquad
u=PZx=\frac e2.
$$
The lower-left displacement has no denominator divisible by $3$, although the first column of $x$ does. Multiplication by $G$ moves the two off-diagonal entries of $C$ onto the diagonal, giving $CG=12iI$ and trace $24i$. For the stabilizer phase,
$$
J_S^{-1}e^\dagger J_T x
=\frac1{19}\begin{pmatrix}-12i&-648\\-4&-12i\end{pmatrix}.
$$
Consequently $a=i\operatorname{tr}(CG)=-24$ and $H(x,e)=24/19$. In the error product $-J_S^{-1}u^\dagger(Cx)$ both diagonal entries are $216i/19$, so $b=-432/19$. The scalars are fixed by $\sigma$ and $H(x,e)=-a+b$. Their symmetric halves are their original values, giving stabilizer phase $\chi_3(24/19)=1$, error phase $\chi_3(-432/19)=1$ and target phase $\chi_3(-24)=1$.

**Second calculation, a rectangular parameter over $\mathbb Q_5$.** Take $s=j$ with $j^2=2$, $n=2$, $n'=1$, and
$$
J_S=\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad
J_T=3,\qquad x=(1/5,\ 5),\qquad C=30j .
$$
Again the two forms and their inverses are integral hermitian. Here $G=2$, $C^\dagger=-C$, $C\in5\mathcal O$ and $Cx=(6j,150j)$. We obtain $Y=10j$, $Z=5j$ and
$$
P=-\frac{1+5j}{49},\qquad Q=-\frac{1-5j}{49},
\qquad
k=-\frac{51+10j}{49},\qquad k^{-1}=-\frac{51-10j}{49}.
$$
The inverses $P,Q$ follow from $1-Z^2=-49$. The norm of $k$ is $(51^2-2\cdot10^2)/49^2=1$, so it preserves $J_T=3$, and $k,k^{-1}$ are integral. Since $k-1=-(100+10j)/49$, multiplication gives
$$
e=kx-x=-\frac1{49}(20+2j,\ 500+50j),
\qquad
u=-\frac1{49}(10+j,\ 250+25j).
$$
Both lie in the original row lattice. Each diagonal term of $J_S^{-1}e^\dagger J_T x$ equals $3(\sigma(k)-1)$, so
$$
a=j(30j)\cdot2=120,\qquad
H(x,e)=6j(\sigma(k)-1)=\frac{120-600j}{49}.
$$
For the error, $(Cx)J_S^{-1}u^\dagger=-(3000j-600)/49$, hence $b=-j(Cx)J_S^{-1}u^\dagger=(6000-600j)/49$. The raw error has a nonzero $j$-part. Its symmetric half is $6000/49$, and the symmetric halves of $H(x,e)$ and $a$ are $120/49$ and $120$. The exact phase relation is $120/49=-120+6000/49$, which gives $\chi_5(120/49)=\chi_5(6000/49)=\chi_5(120)=1$.

##### Boundary calculations

Use the standard lattice of two-by-two matrices and set
$$
J_S=I,\qquad J_T=\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad
x=I,\qquad D=\begin{pmatrix}1&0\\0&-1\end{pmatrix},\qquad
C=2J_T D=\begin{pmatrix}0&-2\\2&0\end{pmatrix}.
$$
Then $C^\dagger=-C$, $Cx=C$ is integral and $G=I$ for either field below.

*Without strict smallness.* Take the same odd $3$-adic field, $\sigma,\delta,\psi$ as above. The stabilizer condition holds by the integral $G$ calculation. The entries $\pm2$ are units, and the constructed $Z=J_T^{-1}C/2=D$. Now $I-Z=\operatorname{diag}(0,2)$ and $I+Z=\operatorname{diag}(2,0)$, both singular. Reduction to the identity and the determinant-unit step fail. The target phase for this $C$ still equals one, since $\operatorname{tr}(C)=0$.

*With residue characteristic two.* Use $L=\mathbb Q_2(\omega)$ with $\omega^2+\omega+1=0$, $\mathcal O=\mathbb Z_2[\omega]$, $\varpi=2$, $q=2$, $\sigma(\omega)=-1-\omega$ and $\delta=1+2\omega$. The polynomial is irreducible modulo $2$. The norm of any integral element with nonzero residue in $\mathbb F_4$ is a unit, so the same scaling and inversion argument gives the stated valuation ring and valuation invariance. The difference $\sigma(\omega)-\omega=-\delta$ is a unit, and $\sigma(\delta)=-\delta$. Take $\psi(z)=\chi_2(z+\sigma(z))$, which kills the fixed integral scalars. The integral $G$ calculation gives integral $H=H(I,h-I)$ for every $h\in K_T$. Hence $\psi((H+\sigma(H))/2)=\chi_2(H+\sigma(H))=1$. Both nonzero entries of $C$ lie in $2\mathcal O$. But $Y=2D$ and $Z=D$ because $v(1/2)>1$. The same two singular matrices result, and $\operatorname{tr}(C)=0$ still. These two failures concern the prescribed construction.

**Use and provenance.** In `ExistsIntGramOfFixed.lean:23–34`, the stabilizer fixes a nonzero vector $\rho(x)s$, and the translation product with $hx-x\in\Lambda$ allows cancellation of that vector to yield the original phase condition. At lines 35–36 the wrapper `cayleyTransform_trivial_phase_skewHermitian` supplies the full family of tests for the same $x$ to `exists_integral_gram_of_phase_conditions` in `ExistsIntegralGramOfPhaseConditionsStatement.lean:7–18`. The latter uses its own additional conductor witness $\psi(\varpi^{-1}a)\ne1$ on some fixed integral $a$ and returns one $l\in\Lambda$ with integral $(x-l)J_S^{-1}(x-l)^\dagger$. [§7.4.3.35](#integral-gram-recovery) proves that Gram recovery. The fixed-vector wrapper returns that same witness to `RhoMemOfMkEq.lean:116`. The two vacuum-orbit spans use this chain through their existing direct and adjoint-transposed applications.

Levent Alpöge with Claude supplied the A2 proof. Takeda's author preprint arXiv:1206.3589v2, printed pp. 2–3 and §6, pp. 19–22, gives the lattice-model context for the two key local lemmas. Its printed p. 3 discusses the even-residue-characteristic issue and p. 21 states Conjectures 6.5 and 6.6. This comparison concerns the surrounding lattice model. The precise Cayley phase implication here follows the fixed A2 declarations. [Takeda preprint](https://arxiv.org/pdf/1206.3589v2) · [Journal edition](https://www.mathjournals.org/jrms/2014-029-003/2014-029-003-006.html)

[Fixed declarations and reading scope](../sources/SOURCES.md#ch07-cayley-phase-sources)

<a id="integral-gram-recovery"></a>

#### 7.4.3.35 Integral Gram recovery from the full phase family

**Motivation.** The Cayley step supplies a character value for every small skew-hermitian test sending $x$ into the lattice. The vacuum-orbit argument needs one representative of $x$ modulo that lattice whose Gram matrix is integral. A test at a pair of pole depths gives a bound involving the larger depth. This lets us assign the cross term to a row of smaller depth and cancel all the poles in one square completion.

**Example.** In the first calculation below the diagonal pole part has depths $2$ and $1$ at $3$. Its Gram entry $G_{12}=i/9$ has a pole. The tests force $9G_{12}$ to be integral, enough to assign the cross term to the row of depth $1$. The original matrix also has an integral row and undergoes both a row and a column change.

**Definitions.** Let $L$ be a characteristic-zero field with the A2 multiplicative discrete valuation $v$. Use $\operatorname{ord}(\varpi)=1$ for its additive normalization and $\operatorname{ord}(0)=+\infty$. Put $\mathcal O=\{z:v(z)\le1\}$ and $\mathfrak m=\{z:v(z)<1\}=\varpi\mathcal O$. The original $\operatorname{IsUnramInv}(\varpi,\sigma,q)$ requires that the ring endomorphism $\sigma$ satisfy $\sigma^2=1$, $v(\sigma z)=v(z)$ for all $z$, $\sigma\varpi=\varpi$, $v(\varpi)$ is the specified generator below $1$, some $z_0\in\mathcal O$ has $v(\sigma z_0-z_0)=1$, $q\ge2$, and $\#(\mathcal O/\mathfrak m)=q^2$. Assume $q$ is odd. Then $2$ is an integral unit since the residue field has odd cardinality. Write $\bar z=\sigma z$, $U^\dagger=(\bar U)^t$, $K=L^\sigma$, $\mathcal O_K=K\cap\mathcal O$, $T(z)=z+\bar z$, and $\operatorname{sym}(z)=T(z)/2$. An integral matrix has every entry in $\mathcal O$. The group $\mathrm{GL}_n(\mathcal O)$ requires integral entries for both the matrix and its inverse.

For arbitrary $n,n'\ge0$ put $\Lambda=\operatorname{Mat}_{n'\times n}(\mathcal O)$. Let $A$ be a hermitian $n\times n$ matrix and let $G_A(x)=xAx^\dagger$. Take $v(\delta)=1$, $\bar\delta=-\delta$, and an additive character $\psi:L\to\mathbb C^\times$. The full phase condition at $(x,A)$ is
$$
\forall C\in\operatorname{Mat}_{n'\times n'}(L),\qquad
\left.
\begin{gathered}
\bar C_{ij}=-C_{ji}\quad\text{for all }i,j,\\
v(C_{ij})<1\quad\text{for all }i,j,\\
(Cx)_{ij}\in\mathcal O\quad\text{for all }i,j
\end{gathered}
\right\}
\ \Longrightarrow\
\psi\bigl(\operatorname{sym}(\delta\operatorname{tr}_{n'}(C G_A(x)))\bigr)=1 .
\tag{1}
$$
For rectangular $U,V$ of complementary sizes, $\operatorname{tr}(UV)=\operatorname{tr}(VU)$ by exchanging the two finite index sums. With $G_A(x)$ hermitian and $C$ skew-hermitian, conjugation sends $\operatorname{tr}(CG_A(x))$ to $\operatorname{tr}(G_A(x)^\dagger C^\dagger)=-\operatorname{tr}(CG_A(x))$. Together with $\bar\delta=-\delta$, this makes the raw character argument fixed. Formula (1) keeps the symmetric half in the source.

**Theorem (integral Gram recovery from the full phase family) [Lean, read].** With these data suppose $J_S\in\mathrm{GL}_n(\mathcal O)$ is hermitian. Assume $\psi(a)=1$ for every $a\in\mathcal O_K$, and assume some $a_0\in\mathcal O_K$ has $\psi(\varpi^{-1}a_0)\ne1$. For every $x\in\operatorname{Mat}_{n'\times n}(L)$ satisfying (1) with $A=J_S^{-1}$ there is one $l\in\Lambda$ such that
$$
((x-l)J_S^{-1}(x-l)^\dagger)_{ij}\in\mathcal O
\quad\text{for every }i,j.
\tag{2}
$$
The hermitian integral form $J_T$ occurs in the preceding Cayley step supplying (1). The form input to the recovery theorem is $J_S$.

**Lemma (rectangular Smith approximation).** For every $x$ there are $P\in\mathrm{GL}_{n'}(\mathcal O)$ and $Q\in\mathrm{GL}_n(\mathcal O)$ with integral inverses $P',Q'$ and nonnegative row depths $a_i$ such that
$$
y=PxQ=D+F,\qquad F\in\Lambda,\qquad
D_{ij}=\begin{cases}\varpi^{-a_i}&i=j,\ a_i>0,\\0&\text{otherwise}.\end{cases}
\tag{3}
$$
Equality of indices in a rectangle refers to their numerical values.

*Proof.* For a nonzero rectangle choose an entry of largest multiplicative valuation and swap its row and column into the first position. Denote this matrix by $X$ and set $p=X_{11}$. Put $R_{i1}=X_{i1}/p$ for $i>1$, $S_{1j}=X_{1j}/p$ for $j>1$, and all other entries of these square matrices zero. The pivot is nonzero and maximal, so these ratios are integral even for a matrix with denominators. The supports give $R^2=S^2=0$, so $I-R,I-S$ have integral inverses $I+R,I+S$. In $Y=(I-R)X$ the first row is unchanged and $Y_{i1}=0$ for $i>1$. In $Y(I-S)$ the first column is unchanged and the $j$th column for $j>1$ is $Y_{\cdot j}-Y_{\cdot1}(X_{1j}/p)$. This clears the first row away from $p$ while leaving the lower right block of $Y$ in place. This is `Smith.clear`.

Apply the procedure to the smaller rectangle and extend its basis changes by the identity in the pivot position. The total left factor is the extended recursive factor times the row-clearer times the row swap. The right factor is the column swap times the column-clearer times the extended recursive factor. Their inverses reverse these orders. The zero matrix or a rectangle with either size zero uses identity factors. Induction gives an exact rectangular diagonal $z$ with entries $d_i$ at the available diagonal positions. This is `Smith.exists_diag`.

If $d_i\ne0$ has negative order, set $a_i=-\operatorname{ord}(d_i)$ and multiply that row by the unit $\varpi^{-a_i}/d_i$, with inverse $d_i/\varpi^{-a_i}$. For an integral or missing diagonal entry set $a_i=0$ and use row multiplier $1$. Adding these scalings to $P$ gives (3), with $F$ retaining the integral entries. This is `smith_int_approx`.

**Lemma (transport of the whole test family).** With $P,Q$ as in (3) and $A_0=Q'A(Q')^\dagger$, condition (1) at $(x,A)$ is equivalent to (1) at $(y,A_0)$. If $\psi$ kills $\mathcal O_K$, it is also equivalent to (1) at $(D,A_0)$.

*Proof.* For any test $C_0$ at $y$, use $C=P^\dagger C_0P$ at $x$. This matrix is skew-hermitian and small because $P,P^\dagger$ are integral and $\mathfrak m$ is an ideal. The equality $Cx=P^\dagger(C_0y)Q'$ proves integrality. Using $QQ'=I$ and $(Q')^\dagger Q^\dagger=I$ gives $G_{A_0}(y)=PG_A(x)P^\dagger$. A trace rotation gives
$$
\operatorname{tr}(C_0 G_{A_0}(y))=\operatorname{tr}(P^\dagger C_0P G_A(x)).
$$
The forward proof uses $P,Q'$ integral and $QQ'=I$, as in `phaseCondition_basisChange`. The integral inverses give the reverse using $C_0=(P')^\dagger CP'$ and the same argument, so the map is bijective on the eligible tests and preserves their arguments.

For any integral $F$, small $C$ has $CF$ integral, so $Cy$ is integral exactly when $C(y-F)$ is. Skew-hermiticity gives $y^\dagger C=-(Cy)^\dagger$. The difference of the traces at $y$ and $y-F$ is
$$
\operatorname{tr}(Cy A_0 F^\dagger)
+\operatorname{tr}(y^\dagger C F A_0)
-\operatorname{tr}(CF A_0 F^\dagger).
\tag{4}
$$
The middle term is a rectangular trace rotation. All three displayed products are integral using $Cy$, $y^\dagger C$, $CF$, $A_0$ and $F^\dagger$. Multiplication by $\delta$ and taking the symmetric half sends this integral difference into $\mathcal O_K$, since $\sigma$ preserves the valuation and $2$ is an integral unit. The two character values agree. Taking $F=y-D$ proves the assertion, following `ShiftPhase.shift` and `phase_shift`.

**Lemma (the conductor detects entries).** If $\psi(T(bw))=1$ for every $b\in\mathcal O$, the original conductor witness implies $w\in\mathcal O$.

*Proof.* The $\operatorname{IsUnramInv}$ witness gives $e=z_0/(z_0-\bar z_0)\in\mathcal O$ with $T(e)=1$. If $w$ is nonintegral, then $w\ne0$ and discreteness implies $\operatorname{ord}(\varpi w)\le0$. Thus $b=e a_0/(\varpi w)$ is integral and $T(bw)=\varpi^{-1}a_0$, a contradiction. This is the choice in `int_of_psi`, which also works without oddness.

**Proof of the theorem.** In the form used by `Square.gen`, take an integral hermitian $A$ and an integral $B$ with $AB=I$. Over the field, $A$ acts surjectively on a finite-dimensional space, so it is invertible and $BA=I$. This also applies to the one-sided inverse equations for the square basis changes. For the public statement take $A=J_S^{-1}$ and $B=J_S$. The inverse $A$ is hermitian by taking adjoints of the inverse equations. The argument for `Square.gen` uses the invertibility of $2$ supplied by odd $q$, and works over a field without assuming characteristic zero.

Apply (3) to $x$. The changed form is $A_0=Q'A(Q')^\dagger$ and its inverse is $B_0=Q^\dagger BQ$. For $A_0B_0$, cancel $(Q')^\dagger Q^\dagger=I$, then $AB=I$ and $Q'Q=I$. For $B_0A_0$, cancel $QQ'=I$, then $BA=I$ and $Q^\dagger(Q')^\dagger=I$. Thus both are integral and hermitian. The transport lemma gives (1) at $(D,A_0)$.

Let $I_D=\{i:i\text{ is a column index and }a_i>0\}$. Let $E$ have row $i$ equal to the $i$th coordinate row on $I_D$ and zero elsewhere. Put $s_i=1$ on $I_D$ and $0$ elsewhere, $\Delta=\operatorname{diag}(\varpi^{-a_i})$, $M=EA_0E^t$, and $G=G_{A_0}(D)$. The row description gives $D=\Delta E$, $D^\dagger=D^t$ and $EE^t=\operatorname{diag}(s_i)$. Thus $M$ is integral, hermitian and supported on $I_D\times I_D$, with
$$
G=\Delta M\Delta,\qquad G_{ij}=\varpi^{-a_i}M_{ij}\varpi^{-a_j}.
$$

For each pair $i,j$ take $m=\max(a_i,a_j,1)$ and for every $b\in\mathcal O$ use the test
$$
C=\delta\varpi^m(bE_{ij}+\bar b E_{ji}),
$$
where $E_{ij}$ is a square matrix unit of size $n'$. For $i=j$ both summands occur in the same entry. The conjugation rule for $\delta$ gives skew-hermiticity, and $m\ge1$ gives smallness. Multiplication by $D$ uses only rows $i,j$, whose entries have pole depths at most $a_i,a_j$, at most $m$. Therefore $CD$ is integral. The trace of $E_{ij}G$ is $G_{ji}$. As $G$ is hermitian and $\delta^2,\varpi$ are fixed, the argument in (1) is exactly $T(bw)$ for $w=\delta^2\varpi^m G_{ji}$. The conductor lemma and the unit $\delta$ give $\varpi^mG_{ji}\in\mathcal O$. Interchanging $i,j$ gives the same bound on $G_{ij}$. When $0<a_i\le a_j$, this says $\varpi^{-a_i}M_{ij}=\varpi^{a_j}G_{ij}\in\mathcal O$. When $a_i=0$, $M$ is integral. Thus
$$
a_i\le a_j\quad\Longrightarrow\quad\varpi^{-a_i}M_{ij}\in\mathcal O .
\tag{5}
$$

Order the pairs $(a_i,i)$ lexicographically. Define $t_{ij}=1$ if $(a_i,i)<(a_j,j)$, $t_{ii}=1/2$, and $t_{ij}=0$ otherwise. Then $t_{ij}+t_{ji}=1$ and $\bar t_{ij}=t_{ij}$. Set
$$
W_{ij}=t_{ij}\varpi^{-a_i}M_{ij},\qquad Z=WE,\qquad l'=ZB_0 .
$$
Equation (5) makes $W$ integral, including its diagonal, so $Z$ and $l'$ are integral. By $EE^t=\operatorname{diag}(s_i)$ and $M_{ji}=\bar M_{ij}$ the $(i,j)$ entries of $DZ^\dagger$ and $ZD^t$ are $s_i t_{ji}G_{ij}$ and $s_j t_{ij}G_{ij}$. On the support of $G$ both $s_i,s_j$ are one. Hence $DZ^\dagger+ZD^t=G$. The expansion uses $B_0^\dagger=B_0$ and both inverse equations.
$$
\begin{aligned}
(D-l')A_0(D-l')^\dagger
&=DA_0D^t-DA_0B_0Z^\dagger-ZB_0A_0D^t+ZB_0A_0B_0Z^\dagger\\
&=G-DZ^\dagger-ZD^t+ZB_0Z^\dagger
=ZB_0Z^\dagger .
\end{aligned}
\tag{6}
$$
The last product is integral. This is `SquareDiag.square_diag` with its prescribed $ZB_0$.

Finally take
$$
l=P'(F+l')Q',\qquad x-l=P'(D-l')Q'.
$$
The first product is integral. In the second identity $P'P=I$ and $QQ'=I$ act on their respective sides. Therefore
$$
(x-l)A(x-l)^\dagger
=P'\bigl((D-l')A_0(D-l')^\dagger\bigr)(P')^\dagger,
$$
which is integral by (6). The formulas cover empty sizes and no active rows, where $D,Z,l'$ vanish. The transports and witness are those of `Square.gen`, `exists_int_gram_of_phases`, and the wrapper `exists_integral_gram_of_phase_conditions`.

**Remark (exact loss without the conductor witness).** Keep the other hypotheses and define
$$
I_\psi=\{t\in K:\psi(tu)=1\text{ for every }u\in\mathcal O_K\}.
$$
This $\mathcal O_K$-submodule contains $\mathcal O_K$. Since $\varpi\in K$ has order one, every nonzero $t$ of order $k$ generates $\varpi^k\mathcal O_K$. A lower bound on the orders of nonzero elements of $I_\psi$ gives a least order, so $I_\psi=\varpi^{-r}\mathcal O_K$ for some integer $r\ge0$. Unbounded pole depths give $I_\psi=K$. The original witness is equivalent to $r=0$.

For $w\ne0$, the range of $T(bw)$ as $b$ varies over $\mathcal O$ is $\varpi^{\operatorname{ord}(w)}\mathcal O_K$. Inclusion follows from valuation invariance. Every fixed $u$ of order at least $\operatorname{ord}(w)$ is attained by $b=eu/w$, since $T(e)=1$. For finite $r$, the sparse tests therefore give $\operatorname{ord}(G_{ij})\ge-\max(a_i,a_j,1)-r$. These bounds also suffice for the full family. For active $i,j$, the column of $D$ supported on row $j$ forces $C_{ij}\in\varpi^{a_j}\mathcal O$, and the column supported on row $i$ and skew-hermiticity force $C_{ij}\in\varpi^{a_i}\mathcal O$. Thus each term $\delta C_{ij}G_{ji}$ has order at least $-r$. All terms outside active pairs vanish. The symmetric half belongs to $\varpi^{-r}\mathcal O_K$. In sum, for finite $r$ the full tests are equivalent to
$$
\operatorname{ord}(M_{ij})\ge \min(a_i,a_j)-r\qquad(i,j\in I_D).
\tag{7}
$$
If $I_\psi=K$, every $x$ passes the tests because their symmetric arguments lie in $K$. The transport lemma carries both claims to the original coordinates.

An integral Gram shift exists precisely when the inequalities in (7) hold with $r=0$, independently of the character. Sufficiency is (5)–(6). For necessity suppose an integral $l'$ makes $H=G_{A_0}(D-l')$ integral, and set $U=l'A_0$. Then
$$
G=H+DU^\dagger+UD^\dagger-l'A_0(l')^\dagger.
$$
The two cross terms at $(i,j)$ have pole depths at most $a_i$ and $a_j$, respectively. Hence $\varpi^{\max(a_i,a_j,1)}G_{ij}$ is integral. On active pairs this gives exactly (7) with $r=0$. An original integral shift transports to the diagonal by $l'=PlQ-F$, so the criterion applies to the same $x$.

In particular for every character trivial on $\varpi^{-1}\mathcal O_K$, take $n=n'=1$, $J_S=J_T=1$ and $x=\varpi^{-1}$. Every eligible scalar $C$ has $C\in\varpi\mathcal O$, so its symmetric trace argument lies in $\varpi^{-1}\mathcal O_K$ and its phase is one. For every integral $l$, however, $\operatorname{ord}((x-l)(x-l)^\dagger)=-2$. This includes characters nontrivial on $K$, for instance $\psi(z)=\chi_p(p\operatorname{sym}(z))$ on either field below. Equation (7) and its $r=0$ counterpart specify which individual matrices still admit recovery when the witness fails.

##### Hand calculations

In both examples take $L=\mathbb Q_p(s)$ with $s^2=d$ a nonsquare unit modulo $p$, $\sigma(s)=-s$, $\delta=s$, $\varpi=p$, $q=p$, and $\mathcal O=\mathbb Z_p[s]$. Indeed, after scaling a nonzero scalar by a power of $p$, its two coefficients are integral with at least one a unit. The norm of the scaled scalar reduces to a nonzero element because $d$ is nonsquare. The norm formula gives an integral inverse for the scaled scalar. This describes the valuation ring and makes $\operatorname{ord}(a+bs)=\min(\operatorname{ord}_p a,\operatorname{ord}_p b)$, with conjugation preserving order. Its residue field is $\mathbb F_p[t]/(t^2-d)$, and $\sigma(s)-s=-2s$ is a unit. These facts give all seven unramified clauses. Let $\chi_p$ send $a\in\mathbb Q_p$ to $\exp(2\pi i_{\mathbb C}\{a\}_p)$, where the finite negative-power part $\{a\}_p$ represents $a$ modulo $\mathbb Z_p$ and is additive modulo integers. Its kernel is exactly $\mathbb Z_p$. Use $\psi(z)=\chi_p(\operatorname{sym}(z))$. This character kills the fixed integers and has $\psi(1/p)=\exp(2\pi i_{\mathbb C}/p)\ne1$, so $a_0=1$. Take $J_T=I_{n'}$ if the data are viewed in the setting of the preceding section. In the matrices here $E_{ij}$ denotes a matrix unit in the stated square size, with indices starting at one.

**Residue characteristic $3$.** Let $s=i$ with $i^2=-1$, and take $n'=3$, $n=4$. With $A=J_S^{-1}$, use
$$
x=\begin{pmatrix}
2/9&0&2/9&0\\ 2/9&1/3&2/9&0\\ 0&0&1&0
\end{pmatrix},\quad
A=\begin{pmatrix}
7&3i&1&0\\ -3i&6&0&1\\ 1&0&0&0\\ 0&1&0&0
\end{pmatrix},\quad
J_S=\begin{pmatrix}
0&0&1&0\\0&0&0&1\\1&0&-7&-3i\\0&1&3i&-6
\end{pmatrix}.
$$
Both forms in the inverse pair are integral and hermitian. In $2\times 2$ blocks, $A$ has blocks $N,I,I,0$ and $J_S$ has blocks $0,I,I,-N$, so both inverse products are identities. The first pivot $2/9$ has maximal valuation. Subtract the first row from the second, subtract column one from column three, and scale row one by $1/2$. The lower-right rectangle after the first clear has diagonal entries $1/3,1$ and a zero last column. Thus
$$
P=\operatorname{diag}(1/2,1,1)(I_3-E_{21}),\quad
P'=(I_3+E_{21})\operatorname{diag}(2,1,1),\quad Q=I_4-E_{13},\quad Q'=I_4+E_{13}.
$$
Their two-sided inverses follow from the square-zero matrix units and the unit $2$. The row and column operations give
$$
y=\begin{pmatrix}1/9&0&0&0\\0&1/3&0&0\\0&0&1&0\end{pmatrix},\quad
D=\begin{pmatrix}1/9&0&0&0\\0&1/3&0&0\\0&0&0&0\end{pmatrix},\quad
F=y-D,\qquad a=(2,1,0).
$$
Multiplying in the order of the form transport gives
$$
A_0=\begin{pmatrix}N_0&I_2\\ I_2&0\end{pmatrix},\quad
B_0=\begin{pmatrix}0&I_2\\ I_2&-N_0\end{pmatrix},\quad
N_0=\begin{pmatrix}9&3i\\-3i&6\end{pmatrix}.
$$
In fact $Q'A(Q')^\dagger$ adds row three to row one and column three to column one, changing $7$ to $9$. The same block inverse check gives $B_0=Q^\dagger J_S Q$. In the diagonal calculation $M$ is $N_0$ in the upper-left block with zero third row and column. Therefore
$$
G=G_{A_0}(D)=\begin{pmatrix}1/9&i/9&0\\-i/9&2/3&0\\0&0&0\end{pmatrix},\qquad
G_{A_0}(y)=\begin{pmatrix}1/9&i/9&1/9\\-i/9&2/3&0\\1/9&0&0\end{pmatrix}.
$$

Every eligible normalized test is of the form
$$
C_0=i\begin{pmatrix}9u&9b&9c\\9\bar b&3v&3d_1\\9\bar c&3\bar d_1&3w\end{pmatrix},
\qquad u,v,w\in\mathbb Z_3,\quad b,c,d_1\in\mathbb Z_3[i].
$$
Indeed $C_0D$ divides column one by $9$ and column two by $3$. Combined with smallness and skew-hermiticity this gives exactly the displayed powers and coefficient sets. The integral $F$ gives the same tests at $y$, and in original coordinates they are exactly $C=P^\dagger C_0P$, with $Cx=P^\dagger(C_0y)Q'$. For the two normalized traces, multiplication gives the character arguments
$$
\delta\operatorname{tr}(C_0G)=-\bigl(u+2v+T(-ib)\bigr),\qquad
\delta\operatorname{tr}(C_0G_{A_0}(y))=-\bigl(u+2v+T(-ib)+T(c)\bigr).
$$
They are fixed integral for all the displayed coefficients, proving (1) for the original $x$. The second expression differs from the first by $-T(c)$, the translation correction in this example.

To see what the tests force, temporarily give the active block the entries $M_{11}=\alpha,M_{22}=\beta,M_{21}=\bar\gamma,M_{12}=\gamma$. The $u=1$ and $v=1$ tests alone, with other coefficients zero, give $\chi_3(-\alpha/9)=\chi_3(-\beta/3)=1$, so $\alpha/9,\beta/3\in\mathbb Z_3$. The $b=1,i$ tests give the fixed trace of $\bar\gamma/3$ and of $i\bar\gamma/3$, each up to the unit $-1$. For $\gamma=h+ki$ these are $2h/3,2k/3$. They force $\gamma/3\in\mathcal O$. In our block these three quotients are $1,2,i$. This recovers precisely the divisions needed in (5), while the Gram still has poles.

The half-selection assigns the $(2,1)$ term to row two. Now
$$
W=\begin{pmatrix}1/2&0&0\\-i&1&0\\0&0&0\end{pmatrix},\quad
Z=\begin{pmatrix}1/2&0&0&0\\-i&1&0&0\\0&0&0&0\end{pmatrix},\quad
l'=ZB_0=\begin{pmatrix}0&0&1/2&0\\0&0&-i&1\\0&0&0&0\end{pmatrix}.
$$
Here $ZD^t$ has top-left entries $(1/18,0;-i/9,1/3)$ and its adjoint is $DZ^\dagger$. Their sum is $G$. The upper-left block of $B_0$ vanishes, so $ZB_0Z^\dagger=0$. Returning to the original coordinates gives
$$
l=P'(F+l')Q'=\begin{pmatrix}0&0&1&0\\0&0&1-i&1\\0&0&1&0\end{pmatrix},\qquad
x-l=\begin{pmatrix}2/9&0&-7/9&0\\2/9&1/3&-7/9+i&-1\\0&0&0&0\end{pmatrix}.
$$
As a direct check, write the two column blocks of $x-l$ as $U,V$. Multiplication gives
$$
UNU^\dagger=
\begin{pmatrix}28/81&28/81+2i/9&0\\28/81-2i/9&82/81&0\\0&0&0\end{pmatrix},
\qquad UV^\dagger+VU^\dagger=-UNU^\dagger .
$$
Thus the original shifted Gram is zero.

**Residue characteristic $5$.** Let $s=j$ with $j^2=2$, $n'=2$, $n=3$, and take
$$
x=\begin{pmatrix}0&2&0\\1/5&1/5&0\end{pmatrix},\qquad
A=\operatorname{diag}(4,1,2),\qquad J_S=\operatorname{diag}(1/4,1,1/2).
$$
Swap the rows for the pivot $1/5$, then subtract column one from column two. The lower rectangle keeps the unit $2$. Thus with $P=P'=\begin{pmatrix}0&1\\1&0\end{pmatrix}$, $Q=I_3-E_{12}$ and $Q'=I_3+E_{12}$, we get
$$
y=\begin{pmatrix}1/5&0&0\\0&2&0\end{pmatrix},\quad D=\begin{pmatrix}1/5&0&0\\0&0&0\end{pmatrix},
\quad F=y-D,\quad a=(1,0).
$$
Congruence by $Q'$ and inverse congruence by $Q^\dagger$ give
$$
A_0=\begin{pmatrix}5&1&0\\1&1&0\\0&0&2\end{pmatrix},\qquad
B_0=\begin{pmatrix}1/4&-1/4&0\\-1/4&5/4&0\\0&0&1/2\end{pmatrix}.
$$
The $2\times 2$ block has determinant $4$ and direct block inversion gives the displayed integral inverse. Now $M=\operatorname{diag}(5,0)$, $G=\operatorname{diag}(1/5,0)$, and $G_{A_0}(y)=\begin{pmatrix}1/5&2/5\\2/5&4\end{pmatrix}$.

Every eligible normalized test is $C_0=5j\begin{pmatrix}u&b\\\bar b&v\end{pmatrix}$ with $u,v\in\mathbb Z_5$ and $b\in\mathbb Z_5[j]$. Smallness already forces all the displayed powers and $C_0D$ has first column $j(u,\bar b)^t$ and other columns zero. The original tests are precisely $C=P^\dagger C_0P=5j\begin{pmatrix}v&\bar b\\b&u\end{pmatrix}$. In fact
$$
Cx=j\begin{pmatrix}\bar b&\bar b+10v&0\\u&u+10b&0\end{pmatrix}.
$$
At $D$ the fixed argument is $2u$. At $y$ and hence at $x$ it is $2(u+2T(b)+20v)$. Both lie in $\mathbb Z_5$ for every eligible test. The $u=1$, $b=v=0$ test at $D$ reads $\chi_5(2M_{11}/5)=1$, so it forces $M_{11}/5\in\mathbb Z_5$. Here the quotient is one. There is no Gram restriction on the inactive row.

The diagonal half now gives $W=\operatorname{diag}(1/2,0)$, $Z=\begin{pmatrix}1/2&0&0\\0&0&0\end{pmatrix}$ and $l'=\begin{pmatrix}1/8&-1/8&0\\0&0&0\end{pmatrix}$. The two cross terms both equal $\operatorname{diag}(1/10,0)$, and $ZB_0Z^\dagger=\operatorname{diag}(1/16,0)$. In original coordinates this gives
$$
l=P'(F+l')Q'=\begin{pmatrix}0&2&0\\1/8&0&0\end{pmatrix},\qquad
x-l=\begin{pmatrix}0&0&0\\3/40&1/5&0\end{pmatrix}.
$$
The $(2,2)$ entry of its Gram is $4(3/40)^2+(1/5)^2=1/16$ and every other entry is zero. This integral Gram is nonzero.

**Use and provenance.** In `ExistsIntGramOfFixed.lean:23–34` the nonzero vector $\rho(x)s$ supplies the scalar cancellation that yields the original stabilizer phase. At lines 35–36 the existing Cayley implication supplies (1) at the same $x$, and the Gram wrapper receives `LocPair.psi_ne` as its separate conductor witness. The wrapper returns the lattice element and entrywise Gram conclusion to `exists_int_gram_of_fixed_alt`. At `RhoMemOfMkEq.lean:116–128`, the proof takes this same $l$, uses its Gram at $x-l$ at line 117, and uses integrality of $l$ to identify its height and the translated lattice classes. Both vacuum-orbit branches consume this construction through the original and adjoint-exchanged data.

Levent Alpöge with Claude supplied the fixed Lean proof. Takeda's author preprint arXiv:1206.3589v2 gives the conductor convention on printed p. 3 and the surrounding lattice-model setting in §6, pp. 19–22, with its two general conjectures on p. 21. The Smith and square-completion proof here follows the fixed A2 declarations. The hand calculations and the weakened-conductor analysis are textbook additions. [Takeda preprint](https://arxiv.org/pdf/1206.3589v2) · [Journal edition](https://www.mathjournals.org/jrms/2014-029-003/2014-029-003-006.html)

[Fixed declarations and reading scope](../sources/SOURCES.md#ch07-gram-recovery-sources)

## 7.5 Remarks and formalization notes

### 7.5.1 Honest audit of formalization scope in P17: `structure` bundles, `UnusedSlot72`, and unread cones

The [split-place supply for Proposition 7.3f](#split-place-supply-for-proposition-73f) identifies the local representation input separately from the vacuum-span and tensor-matching interfaces. [§7.4.3.33](#fixed-vectors-opposite-vacuum-orbit) proves both inert-place fixed-space inclusions with the local lattice inputs listed in [§7.6.1](#vacuum-orbit-fixed-space-supply).

Reading the actual Lean source of node `P17` brings two essential realities into sharp focus [Expository]:

1. **How hypotheses are packaged vs. discharged:** Inside `SiegelEisensteinSecondTermHypotheses.lean`,
   `LiftConvContGrowth.lean`, `IntegrableThetaKernelProduct.lean`, `ThetaChainUpwardLiftHeckeParamTransferred.lean`,
   and `ThetaChainUpwardInductionFixedMetric.lean` — all of which we read in full and verified free of
   `sorry` (`R3` / `[Lean, read]`) — major representation-theoretic theorems (`CuspRapidDecay`,
   `SiegelWeilUnitaryConvergent`, `CasselmanWallach`, `HoweUnram`, `ThetaIntegralsAgree`, `LocalMatching`,
   `StepUp`) appear **as `structure` fields or explicit theorem hypotheses**! Where are those `Prop`
   fields actually *proved* in the archive? One layer higher up the assembly chain, in
   `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/EveryCharacterOfLiteratureOfVWin.lean:215,810`
   (`P2` / `P18`, import cone **151,285 modules**) [Lean], which proves `every_character_of_literature_of_vWin`
   from `OpenLiteratureStatements` and passes the proved `Prop` terms into
   `every_character_of_theta_integrals_local_matching`!
   - Thus every `GlobalTheory.Published.*` field of `UnitaryGroupThirdPlaceHypotheses` *is* formally
     inhabited somewhere inside the 175,187-file archive with zero axioms beyond Lean's standard three
     `[Lean]`, `[Community]`;
   - **however**, nobody (including us) has read the 151,285-module proof cone behind those `Prop`s,
     and — as noted in `notes/proof-map.md` (node `P18`) and Chapter 13 — whether each custom `Prop`
     definition `GlobalTheory.Published.<Name>` faithfully states the published theorem of that name
     remains `[Open]` until audited declaration by declaration!
2. **A fossil inside `UnitaryGroupThirdPlaceHypotheses` (`UnusedSlot72`):** Look at line 74 of
   `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/BernsteinUnitaryProductIrreducible.lean`:
   ```lean
   siegelEisensteinContinuation : GlobalTheory.Published.SiegelEisensteinContinuation
   siegelEisensteinSimplePole : _root_.GlobalTheory.Published.UnusedSlot72
   schurOrthogonalitySquareIntegrable : GlobalTheory.Published.SchurOrthogonalitySquareIntegrable
   ```
   Field #52, named `siegelEisensteinSimplePole`, has type `GlobalTheory.Published.UnusedSlot72`
   (`:74`) [Lean, read] — and indeed `SiegelEisensteinSecondTermHypotheses.lean` never projects
   `P.siegelEisensteinSimplePole`! Like `ErrorFormsWeakWindowsFalse.lean` in Chapter 5, this unused
   field is harmless to logical soundness (if a hypothesis of an implication is proved — even as `True` —
   and never used, the conclusion is unaffected), while illustrating vividly why human mathematical
   digestion must inspect definitions rather than trusting field names!

### 7.5.2 Structural map of the rest of Part II (Chapters 8–11)

Look back at lines 29–31 of `topDesWin` (`src/Development/AutomorphicArithmetic/CharacterBoxes/DesWin.lean:11–31`, Step 3 of Theorem 7.4 above):
```lean
have hD := aD hT hDG aE (divinN_of_hypV Fm h0 (hV Fm (h2 Fm hc.1.1)) aN aZ)
exact ⟨Fm, h2 Fm hc.1.1, aGL hT hDG hCh ⟨aG, aS hT, aI, hD, ...⟩⟩
```
That two-line proof term is the **table of contents for Chapters 8–11** [Lean, read]:

- **Chapter 8 (`P8`, Divisibility at inert primes):** Opens `hDIV` / `LinkDIVt` (`src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/TopShape.lean:47`)
  and `WeilJacquetShalikaLaw.Conclusion1` (`src/Formalism/SharpRestriction/GrowthBounds/WeilJacquetShalikaLaw.lean:97` [Lean]),
  explaining why at primes of the host inert in $K = \mathbb Q(\sqrt{-d})$, supersingular CM evaluation
  and $p$-adic analysis of the $m$ theta kernels force the columns of the chain to vanish modulo high
  powers of $p$.
- **Chapter 9 (`P9`–`P10`, Heights, slopes, and near-orthogonality):** Opens `SlopeIneq`
  (`src/Formalism/HarderNarasimhan/Statement.lean:91` [Lean]), `aG : LinkG Fm`, `aS hT : LinkS Fm C0`
  (`src/Formalism/SharpRestriction/GlobalTheoremInputs.lean:138,152` [Lean]), and `aGL : LinkGLOBAL`,
  showing how Chowla–Selberg periods, Siegel–Minkowski mass ratios (`hU`, `hG`), and Rallis/Bessel
  inner products make distinct chain words nearly orthogonal ($\text{defect} \le \exp(-x^{\varepsilon/8})$)
  and assemble `ChainTied`.
- **Chapter 10 (`P11`, Congruence modules to Tate–Shafarevich groups):** Opens `aN : LinkN Fm`
  (`src/Formalism/SharpRestriction/GlobalTheoremInputs.lean:45` [Lean]), `CutCoreUnit.main`
  (`src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GlobalCongruenceCountOfRootDifferenceUnit.lean:44` [Lean]),
  and `divinN_of_hypV` (`src/Development/AutomorphicArithmetic/CharacterBoxes/DivinNOfHypV.lean:117` [Lean]),
  bounding the excess congruence loss of each lift via Fitting ideals on generalized matrix algebras
  in terms of Selmer and $Ш^1\bigl(G_{E,S_\ell}, \mathbb Q_\ell/\mathbb Z_\ell(-e)\bigr)$ lengths.
- **Chapter 11 (`P12`, The window bound `VWin`):** Opens `hV : VWin` (`vwin_of_row`,
  `src/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ThresholdArguments/DenseThresholdCases/VwinOfRow.lean:4` [Lean],
  90% of the archive by import cone), splitting $Ш^1$ into $\ell = 2$, minus (Euler systems / Bernoulli
  numbers), and plus ($U(3)$ congruences and residually reducible modularity) parts.

### 7.5.3 Masullo's counterpart

Readers comparing the two November 2026 manuscripts will notice that **Chapter 2 of Masullo's draft
is titled "Adelic $\theta$-functions" (pp. 57–116)** [Paper; Masullo p. 57]. Despite the identical
word, **Masullo's $\theta$-functions are a completely different mathematical object from the
unitary-pair theta kernels of this chapter** (`notes/proof-map.md`, node `P17`) [Expository]:

- In **Section 2.2 ("Global adelic $\theta$-functions", pp. 74–97, specifically Lemma 2.2.2.1 on
  pp. 77–78)**, Masullo associates to a one-variable Schwartz–Bruhat function $f \in \mathcal S(\mathbb A_F)$
  on the adele ring of a number field $F$ its multiplicative $F^\times$-orbit sum on the idele group
  $\mathrm{GL}_1(\mathbb A_F)$ [Paper; Masullo pp. 74, 77–78]:
  $$\Psi_F(f)(g, x) := \sum_{\xi \in F^\times} f\bigl(g(\xi + x)\bigr), \qquad (g, x) \in \mathrm{GL}_1(\mathbb A_F) \times \mathbb A_F,$$
  calling the $F^\times$-invariant function $g \mapsto \Psi_F(f)(g, 0) = \sum_{\xi \in F^\times} f(g\xi)$
  on the idele class group $C_F = \mathrm{GL}_1(\mathbb A_F) / F^\times$ a "global adelic $\theta$-function"
  (whose global idelic Mellin transform in his Chapter 3, pp. 122–127, produces the Hecke $L$-functions
  of Tate's thesis `[Tate1967]`) [Paper; Masullo pp. 74–78, 122–127].
- Notice what is **absent** in Masullo's Chapter 2: there is no symplectic space $W$, no quadratic or
  Hermitian norm form $\langle \xi, \xi \rangle$ in the exponent (his sum is linear in $\xi \in F^\times$,
  corresponding in classical terms to the degenerate hyperbolic dual pair $(\mathrm{GL}_1, \mathrm{GL}_1)$
  inside $\mathrm{Sp}_2$, i.e. ordinary Tate–Poisson summation $\sum_{\xi \in F} f(g\xi) = \lvert g \rvert_F^{-1}\sum_{\xi \in F} \widehat{f}(g^{-1}\xi)$!),
  no higher-rank unitary groups $U(X_j)$, no Howe correspondence, and no chain of lifts!

---

## 7.6 Lean counterpart for this chapter

Every Lean declaration in the first table below was read in full, proof body included (`R3` / `[Lean, read]`).
Declarations in the second table are cross-chapter interfaces (`P8`–`P16`, `P18`) read at statement
level (`R2` / `[Lean]`) and opened in Chapters 8–13.

### 7.6.1 Weil-tensor models, kernel convergence, spectral transfer, and P17 $\to$ P4 assembly (nodes P17, P7, P4)

| Declaration | File:line | Mathematical content / role in Sections 7.3–7.4 | Tag |
|---|---|---|---|
| `AE`, `UA`, `ht`, `qht`, `IsStd`, `gauss`, `eps`, `Base`, `Spc`, `HasSig`, `IsCartan`, `Spc.IsHerm`, `Spc.IsSkew`, `Plane.IsAdapted`, `stepFac`, `StepBeta`, `StepAlpha`, `LocalMatching`, `ThetaIntegralsAgree` | `src/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/WeilTensorModels.lean:20,48,57,59,98,125,131,140,160,172,175,182,192,532,552,559,571,581,585` | Definition 7.3(1) & Example 7.2: adelic unitary groups, heights, local Gauss/$\varepsilon$-factors, Hermitian/skew-Hermitian lattice spaces, Witt hyperbolic-plane splitting, local matching, and rank-$+2$ $L$-factor step identities. | [Lean, read] |
| `GlobalTheory.ThKBasic.theta_kernel_basic_properties`, `GlobalTheory.T.theta_kernel_fundamental_properties` | `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/ThetaKernelFundamentalProperties.lean:14,42` | Definition 7.2(2) & Theorem 7.2(3): continuity, $U(V)(F) \times U(V')(F)$-invariance, and moderate growth of global pair theta kernels from `isUSplitting`. | [Lean, read] |
| `GlobalTheory.Unf.LiftRapid.lift_conv_cont_growth` | `src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LiftConvContGrowth.lean:22` | Theorem 7.2(3): uniform envelope $\lvert\theta_\Phi(g,h) G(h)\rvert \le C 2^A B_A \mathrm{ht}_S(g)^A$ from moderate growth $\times$ rapid decay, proving $L^1(\mathcal F_T)$-integrability, continuity, automorphy, and moderate growth of $\Theta_\Phi(G)$. | [Lean, read] |
| `GlobalTheory.CuspThetaConvX.integrableOn_theta_kernel_mul_cusp_form`, `GlobalTheory.T.twisted_theta_kernel_mul_cusp_form_integrableOn` | `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/TwistedThetaKernelMulCuspFormIntegrableOn.lean:12,34` | Theorem 7.2(3): fiberwise $L^1$ integrability of twisted theta kernel times cusp form along grid steps $i < m$. | [Lean, read] |
| `det_bl`, `lintegral_bl`, `inner_eq`, `integrable_core`, `GlobalTheory.T.integrable_theta_kernel_product` | `src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableThetaKernelProduct.lean:27,52,83,131`; `src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableThetaKernelProductStatement.lean:15` | Theorem 7.2 (remark): unimodular Haar invariance under block-unipotent shifts and 4-factor Tonelli (`Fub4`) integrability of composite kernel products. | [Lean, read] |
| `UpperTheory.One.M.pairLift_of_howeDuality_bernstein_alt` | `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/PairLiftOfHoweDualityBernstein.lean:17` | Proposition 7.3(2): local split-place parameter transfer $\sigma \mapsto \sigma \boxplus \mu_i[t]$ (`speh`) for $r < t$ via `theta_lift_general_linear`. | [Lean, read] |
| `GlobalTheory.StepRule.rulePar_of_pairPar`, `rulePar_step` | `src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FirstOccurrenceRuleThetaChainStepBothDirections.lean:21,58` | Proposition 7.3(1): `FarFrom` gap $\ge (t+3)/2$ avoids the singular locus $(t+1)/2$ and gives bidirectional archimedean theta step rules. | [Lean, read] |
| `PiLocalization₂.val_autCusp`, `rankY_succ`, `GlobalTheory.ChainOnto.upPar_of_transfer` | `src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaChainUpwardLiftHeckeParamTransferred.lean:26,42,46` | Proposition 7.3(2): rank recursion $r_{k+1} = r_k + t$ and global off-$S$ spherical Hecke parameter transfer across upward theta integral `Step.up`. | [Lean, read] |
| `exists_tprod_ne_zero_of_cc`, `ip_unique`, `thetaChain_upward_induction_fixed_metric`, `chainUp_of` | `src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaChainUpwardInductionFixedMetric.lean:14,25,41,71` | Proposition 7.3(3): Schur uniqueness of metrics on pure tensors and $m$-step chain induction proving $\mathrm{ip}(y, x_k) = \mathrm{ip}_0(\Theta y, u)$ and `IsPar x_k (chainPar c B k)`. | [Lean, read] |
| `NonEndoscopicHypothesesAlt`, `GlobalTheory.Fc.S0.UnitaryGroupThirdPlaceHypotheses`, `geometricLemma` | `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/BernsteinUnitaryProductIrreducible.lean:12,22,83` | Definition 7.3(2) & Section 7.5.1: 60-field `Prop` bundle of named literature inputs (including `UnusedSlot72` at `:74`). | [Lean, read] |
| `EventuallyAtAllPoints`, `LiftsCondition`, `CoversCondition`, `LiftLambdaBound`, `CovolumeBoundOfX` | `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/LiftLambdaBound.lean:18,26,29,37,60` | Definition 7.3: lift/cover predicates along $i < m$ and covolume bound `CovolumeBoundOfX`. | [Lean, read] |
| `GlobalTheory.Fc.HypsAlt` | `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/Hyps.lean:22` | Definition 7.3(3): 46-field `Type 1` bundle (`𝒜`, `σ`, `cT`, `c30`, `cIc`, plus 41 clauses) of definite/indefinite theta-lift families and row/period/mass properties. | [Lean, read] |
| `UpperTheory.Lit.nonempty_hyps_definite_side_of_closed_bound`, `every_character_of_theta_integrals_local_matching` | `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/SiegelEisensteinSecondTermHypotheses.lean:44,69` | Theorem 7.4 (Step 1): constructs `Nonempty (HypsAlt ...)` from Howe/Siegel–Weil, local matching, covolume bounds, and `RecTExists`, and deduces `EveryCharacter` given `VWin`. | [Lean, read] |
| `UpperTheory.Top.shape_closed_link_n_of_green`, `UpperTheory.Top.shapeWin` | `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/TopShape.lean:33`; `src/Development/AutomorphicArithmetic/CharacterBoxes/ShapeWin.lean:27` | Theorem 7.4 (Step 2): wires `Green` and `HypsAlt` into `DesignExists` and the nine `Closed` chain links (`LinkDIVt`, `LinkEta`, `LinkIRR`, `LinkG`, `LinkS`, `LinkGLOBAL`, …). | [Lean, read] |
| `UpperTheory.Top.topDesWin` | `src/Development/AutomorphicArithmetic/CharacterBoxes/DesWin.lean:11` | Theorem 7.4 (Step 3) & Section 7.5.2: combines `DesignExists`, the nine `Closed` links, and `divinN_of_hypV` (`VWin`) to prove `FamilyClassConnected`. | [Lean, read] |
| `UpperTheory.Top.TopG`, `hypV_of_cls`, `eFamC_of_cls`, `zeroFreeAll_of_topG` | `src/Development/AutomorphicArithmetic/CharacterBoxes/ZeroFreeAllOfTopG.lean:12,16,19,26` | Definition 7.3(4) & Theorem 7.4 (Step 4): defines `TopG` and combines `TopG` + `supplyChi` + `level_gm_le_on_family_scales` + `formB` to prove `ZeroFreeAll`. | [Lean, read] |
| `UpperTheory.Top.zero_free_all_of_green_v_win`, `every_character_of_green_v_win` | `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/TopPlug.lean:12,16` | Theorem 7.4 (Step 4): plugs `Green`, `VWin`, and `Nonempty HypsAlt` into `zeroFreeAll_of_topG` and `imprimitive`. | [Lean, read] |

#### Split-place supply for Proposition 7.3f

The archive is A2, joined SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. The paths below are relative to its `lean/` directory.

- **Definitions.** The oscillator formula, pairing and normalized product are in `src/Development/AbelianVarietyTheory/Definitions/Foundations/MatrixMeasurableSpace.lean:40–45`, `src/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsParahoricVec.lean:14–19` and `src/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/IsSubquotientDetRepParInd.lean:367–368`. The latter file gives the uniformizer convention at lines 129–143 and the spherical subquotient definition at 529–530. Speh and the product, determinant, twist and Frobenius rules are at `src/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ExistsReadingLaws.lean:83–103`.
- **Actual local path [Lean, read] (R3).** The call at `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/PairLiftOfHoweDualityBernstein.lean:35–39` uses `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/ThetaLiftGeneralLinear.lean:9–10`, then `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/GlThetaLiftIsClosed.lean:8` and `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/ThetaLiftGlOfZelevinskyClassification.lean:9–13`. The latter applies `Mix.top` for irreducibility and `lift_of_irr` for identification. Their bodies are at `src/Development/AutomorphicArithmetic/ThetaCorrespondence/GeneralLinearGroups/ImportsAlt.lean:19–56` and `src/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/MingZel.lean:17–44`. The interface takes a general unitary-product hypothesis. The proof term ignores that argument and proves the needed special case from the geometric lemma, Bernstein–Zelevinsky finiteness and Zelevinsky polynomiality.
- **Rank descent and germs [Lean, read] (R3 for the listed bodies).** The ball identity and contraction are assembled in `src/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/ValLeOneOfLc.lean:382–460`, with rank localization in `src/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/MemBallMSelf.lean:134–194`. Germ extraction, uniqueness and propagation occur at `src/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/MeasurableSetBallM.lean:347–405`, `src/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/GermUnique.lean:137–157` and `src/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/RepInvApply.lean:33–75`. The covariance and induced map are at `src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/GermIntegrals/RealPowerProductEqOne.lean:56–133` and `src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/GermIntegrals/LFrob.lean:26–78`.
- **Input boundary [Lean].** The textbook statement assumes the irreducibility conclusion of `Mix.top`. That body packages the determinant representation using smoothness and unitarity of the character, uses smooth irreducible unitarisable input on the first block, and applies `nolow` with $r<t$ to rule out the lowest determinant-block exponent in the relevant off-diagonal cell. Its further inputs `geometricLemmaFiltration_unconditional`, `BernsteinZelevinskyFiniteness`, `zelevinskyPolynomialRing_of_parts`, `ss`, `cellone`, `detjac`, `nolow`, Jacquet exactness and support transfer are outside this subsection's read upgrade. The ball basis, normal form, measure covariance and support-localization dependencies retain their prior levels. The spherical classification and exactness of parabolic induction are classical inputs to the textbook parameter calculation.
- **The two matching interfaces.** `HoweUnram` at `src/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/HoweUnram.lean:8–19` asks for fixed vectors on each side to lie in the opposite orbit span of a nonzero cyclic vacuum in a `LocPair`. Its producer is `howeUnram_holds` at `src/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RhoMemOfMkEq.lean:250–256`, using `fixed_mem_span` and the hermitian-adjoint swap. The direct proof and its exchanged use are traced in [the vacuum-orbit entry below](#vacuum-orbit-fixed-space-supply). `LocalMatching` in `src/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/WeilTensorModels.lean:581–583` concerns matched data for an `IsTriple`. The split representation identification above uses `ThetaPair`. The distinct split label consumer at `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/LocalComponentMatchesOfHoweDuality.lean:65–94` also calls the split-GL theorem, then applies the product, determinant and inverse-twist rules.
- **Spherical calculation [Expository].** The lattice double-coset proof evaluates the spherical Hecke character in textbook normalization. The archive consumer reads its local parameters through `RecLawsH`.

#### Single-cell supply for Proposition 7.3g

All paths start at the root of A2, SHA-256 9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc. [Archive provenance](../sources/SOURCES.md#1-the-lean-archive-primary-source)

| Archive path and lines | Declaration or role | Reading |
|---|---|---|
| lean/src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/ThetaLiftGlOfZelevinskyClassification.lean:9–13 | Actual construction of the geometry argument to Mix.top | [Lean, read] caller |
| lean/src/Development/AutomorphicArithmetic/ThetaCorrespondence/GeneralLinearGroups/ImportsAlt.lean:19–56 | Same geometry passed to cellone and nolow | [Lean] context |
| lean/src/Development/AutomorphicArithmetic/ThetaCorrespondence/GeneralLinearGroups/MCellone.lean:22–32, 59–90 | Both fields of the geometry package | [Lean] context |
| lean/src/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GeometricLemmaOfFiltration.lean:8–12 | Pairs filtration and cell multiplicity | [Lean, read] wrapper |
| lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetOfInducedFiltration.lean:98–107 | Composition with the two transports | [Lean, read] assembly, R3 in §7.4.3.4 |
| lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviIntersectionConjugate.lean:20–97, 123–212 | Induction and coinvariant transport, cell_equiv and cell_iso | [Lean, read] R3 for the direct bodies, using the named subgroup, continuity and modulus interfaces |
| lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CellLeviTensorDecomposition.lean:44–119, 226–302 | Quotient conjugation and induced conjugation | [Lean, read] R3 for cellFunctor_congr, jacJ_relJac and relInd_congr |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaJacquetCell.lean:73–85, 137–232, 370–385, 455–535 | Volume ratio, compact-modulo-A support, stabilized evaluation and covariance | [Lean] R2 for full supplier |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaNormal.lean:57–98, 128–145, 278–351 | Normalization character and normalized inducing action | [Lean, read] paired-root comparison and twist assembly. See [§7.4.3.31](#74331-recovering-the-cell-modulus-from-integral-matrices-and-diagonal-powers) for the diagonal producers and integral reduction. |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemma.lean:31–79 | Twist on sections and coefficient change | [Lean] normalization reference |
| lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BernsteinZelevinskyGeometricLemma.lean:63–83 | Graded kernel and surjectivity, then normalization | [Lean, read] assembly, R3 in §7.4.3.4 |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaCellSurjective.lean:81–164, 241–489, 586 | bumpFun, exists_bump_permGL, exists_cellJacquet_bump, cellJacquetMap_surjective | [Lean, read] R3 in §7.4.3.3; see the bump and kernel supply below |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaCellKernel.lean:49, 192 | exists_avgOver_cellFun_eq_zero, exists_sub_mem_ker_of_cellJacquet_eq_zero | [Lean, read] R3 in §7.4.3.3; see the bump and kernel supply below |
| lean/src/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/NotInSupportOfSubsingleton.lean:17–84 | Model.evalOne and Model.evalOne_bijective | [Lean, read] R3 |
| lean/src/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsEmbeddingParIndOfJacquetNontrivial.lean:13–62 | Unit evaluation turns a Jacquet quotient into an embedding | [Lean, read] R3, taking Jacquet finite length as input |
| lean/src/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsEmbeddingParIndOfJacquetNontrivialStatement.lean:14–15 | Alias consumed by L_jacq | [Lean, read] wrapper |
| lean/src/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsCuspidalSupportIrreducibleSmoothGL.lean:22–24 | L_jacq and L_tens | [Lean] context |
| lean/src/Development/AutomorphicArithmetic/ThetaCorrespondence/GeneralLinearGroups/MFront.lean:67–71 | Mix.front calls CuspEmbed.main with hG | [Lean] context |
| lean/src/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LanglandsClassificationCuspidalSupport.lean:102–119, 141–164 | Noncuspidal branch uses L_jacq and L_tens | [Lean] context |
| lean/src/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/ExistsCellOfIsSubquotient.lean:344–357 | Determinant embedding illustrates unit evaluation | [Lean] application |
| lean/src/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GeometricLemmaCellSemisimplificationGL.lean:59–122 | CellSemis.cellSemisimplification, column induction exactness and finite-length multiplicity | [Lean, read] R3 in §7.4.3.6; see the cell-constituent supply below |

The auxiliary transport premises include block_count_reindex_equivs, levi_refinement_block_order, levi_refinement_parabolic, levi_equiv_continuous, levi_double_coset_intersection and refined_block_order_compat. The read tags cover the cited bodies with these premises as interfaces. Proposition 7.3g proves the isomorphism on the cell and takes the ambient relative support identification as a hypothesis.

#### Bump and kernel supply for Theorems 7.3l and 7.3n

All paths start at the root of A2, SHA-256 9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc. File hashes: GeometricLemmaCellSurjective.lean 4ab724f7619b12ee8560bddbd1ded8720b687894827518ac1a208ae73747eaac, GeometricLemmaCellKernel.lean d0b7d3c552fa3501e3ad0b5e8643f3995bfab3c6a2ba3d631b2cb19fcefa231d, GeometricLemmaJacquetCell.lean d81c00dd165210d9065719d3b4bbfa2aa11d3db89b2bff4609b1364cbaec7cef.

| Archive path and lines | Declaration or role | Textbook item | Reading |
|---|---|---|---|
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaCellSurjective.lean:81–83, 87–157 | bumpFun, bumpFun_apply, bumpFun_eq_zero, bumpFun_mem | Definition of the covariant bump and Lemma 7.3h | [Lean, read] R3 |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaCellSurjective.lean:199–225 | exists_level_near_permGL | Lemma 7.3i, using the orbit-map openness statement as interface | [Lean, read] R3 |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaCellSurjective.lean:20–53 | exists_nonneg_avgOver | Lemma 7.3j | [Lean, read] R3 |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaCellSurjective.lean:241–289 | exists_bump_permGL | Description of the bump on $wQ$ in the proof of Lemma 7.3k | [Lean, read] R3 |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaCellSurjective.lean:306–474 | exists_cellJacquet_bump | Lemma 7.3k | [Lean, read] R3 |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaCellSurjective.lean:490–551 | cellJacquetMap_parabolicInd, indRep_mem_range_cellJacquetMap, exists_bump_mem_range | Translated bumps | [Lean, read] R3 |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaCellSurjective.lean:560–576 | eq_on_cellDoubleCoset | Agreement rule on $Ds(L\cap K_J)$ | [Lean, read] R3 |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaCellSurjective.lean:586–815 | cellJacquetMap_surjective | Theorem 7.3l, including the finite subtraction (the inner induction at lines 687–804) | [Lean, read] R3 |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaCellKernel.lean:38–43, 49–138 | coinvariantsKer_mono, exists_avgOver_cellFun_eq_zero | Lemma 7.3m | [Lean, read] R3 |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaCellKernel.lean:146–190 | avgOver_mul_right_of_normalizes, avgFinite_comp_mul_left, avgOver_permGL_mul_mul | Substitution $k\mapsto t^{-1}kt$ in the proof of Theorem 7.3n | [Lean, read] R3 |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaCellKernel.lean:192–349 | exists_sub_mem_ker_of_cellJacquet_eq_zero | Theorem 7.3n, with the explicit difference formula at lines 328–349 | [Lean, read] R3 |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaJacquetCell.lean:21–23, 73–75, 106–107, 137–140, 167–170, 223–241, 316–329, 529–532 | IsCellCompact, cellNorm, cellFun, CellSupp, cellEv, cellJacquet, cellJacquet_eq_cellEv, cellJacquet_eq_zero, cellJacquetMap | Definitions and the converse in Theorem 7.3n | [Lean, read] R3 |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaJacquetCell.lean:148–157 | exists_cellSupp | Existence of a support level | [Lean, read] R3 in §7.4.3.5 (Theorem 7.3v), with its ambient supply exists_unipotentCompactG_support at GeometricLemmaCompact.lean:224–309 |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaAverage.lean:39, 60–61, 246–250, 261 | rightStab, avgOver, avgOver_eq_sum_translates, sub_avgOver_mem_span | Finite averages and the difference formula | [Lean, read] bodies in [§7.4.3.28](#74328-why-compact-subgroup-averaging-needs-no-topology-on-the-representation-space) |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaCount.lean:84–88, 172–177, 205–208 | avgOver_eq_smul_avgOver_inf, relIndex_smul_avgOver_eq, avgOver_eq_zero_of_le | Two-level comparison of averages in Lemma 7.3m and Theorem 7.3n | [Lean, read] bodies in [§7.4.3.28](#74328-why-compact-subgroup-averaging-needs-no-topology-on-the-representation-space) |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaCompact.lean:57–58, 81–83 | unipotentCompactG, unipotentCompactG_eq | The levels $N_e$ | [Lean, read] definition |
| lean/src/GroundTheory/AutomorphicForms/InductionParabolicLocal.lean:33–34 | rankTorus | The block-scalar torus elements $t_e$ | [Lean, read] definition |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaCellGroups.lean:60–64, 90–91, 164–165, 300–303 | cellUnipotent, cellLeviParabolic, cellRepA, exists_congruence_fixed, exists_finset_levi_eq_mul | $A$, $D$, $\theta$, smooth fixed levels, the finite set $T$ | [Lean] definitions read; the two existence statements named |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaOrbit.lean:75–80 | exists_nhds_inter_doubleCoset_subset | Orbit-map openness used in Lemma 7.3i | [Lean, read] R3 in §7.4.3.5; isOpenMap_doubleCoset reduces it to Mathlib's isOpenMap_smul_of_sigmaCompact, which is named |
| lean/src/GroundTheory/AutomorphicForms/InductionJacquet.lean:27–31 | exists_mem_coinvariantsKer | Finitely many relations in Lemma 7.3m | [Lean, read] R3 |
| lean/src/GroundTheory/AutomorphicForms/SmoothRep.lean:331, 342, 353 | fixedProj, fixedProj_apply_of_mem_coinvariantsKer, fixedProj_eq_iff | Unique fixed projection in Lemma 7.3m | [Lean, read] projection interfaces and complement construction in [§7.4.3.29](#74329-why-fixed-vectors-complement-the-coinvariant-relations) |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaFiltration.lean:189–195 | supportedIn | $\mathcal I_Y$ | [Lean, read] definition |
| lean/src/GroundTheory/AutomorphicForms/InductionParabolic.lean:81–82, 99–104 | inflateTwist, mem_parabolicIndSpace | Sections and $\tau$ | [Lean, read] definition |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaGraded.lean:175, 240–246, 265 | gradedJacquetMap, gradedJacquetMap_eq_zero_iff, gradedJacquetMap_surjective | Graded consumer interface | [Lean, read] R3 in §7.4.3.4 |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaUnnormalized.lean:82–84 | Consumption of both supplies | Assembly | [Lean, read] R3 in §7.4.3.4 |
| lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BernsteinZelevinskyGeometricLemma.lean:67–69 | Consumption of both supplies | Assembly | [Lean, read] R3 in §7.4.3.4 |

The frame hypotheses hYo, hCY, hYP and hYQ of the declarations are the four conditions on $Y$ in the definitions of §7.4.3.3. Theorem 7.3l uses all four; Theorem 7.3n uses hYo, hCY and hYQ. Smoothness of $\sigma$ enters Theorem 7.3l through exists_congruence_fixed and Lemma 7.3m through isSmooth_cellRepA. The reading is of the proof bodies against the named interfaces; it is not a kernel check, and no Lean was compiled for this subsection.

#### Borel elimination and parabolic cell coverage

| A2 path under `lean/src/GroundTheory/AutomorphicForms/` | Declaration | Use |
|---|---|---|
| `FiniteBruhat.lean:11–29,33–52` | `borel`, `mem_borel_iff`, `permGL` and its entry and product formulas | [Lean, read] Upper triangular subgroups and column-to-row permutation action |
| `FiniteBruhat.lean:61–81,90–234` | `exists_borel_of_isUpperTriangular`, the two rank-one product formulas, `RowsReduced`, `rowsReduced_step` | [Lean, read] Least nonzero pivot, column clearing on the right, row clearing on the left and preservation of older pivots |
| `FiniteBruhat.lean:236–287` | `exists_eq_mul_permGL_of_rowsReduced`, `exists_mem_doubleCoset_permGL` | [Lean, read] Inversion of the pivot permutation and the two Borel witnesses |
| `Iwasawa.lean:19–34` and `GeometricLemmaCells.lean:304–341` | `blockUpper`, `mem_blockUpper`, `conj_permGL_mem_blockUpper_iff`, `exists_permGL_mem_doubleCoset` | [Lean, read] Independent sorts and the original-coordinate witnesses in $P\dot vQ$ |
| `GeometricLemmaCells.lean:343–355`, `GeometricLemmaFiltration.lean:113–151` and `GeometricLemmaUnnormalized.lean:54–69` | `mem_doubleCoset_of_cellRank_eq`, `exists_cellEnumeration` and the last support union | [Lean, read] Inherited from §7.4.3.4 with the coverage call traced in §7.4.3.26 |

#### Borel uniqueness and the double-coset quotient

The A2 paths below start at `lean/src/GroundTheory/AutomorphicForms/`. The indicated production bodies have local author-level R3. [Pinned sources](../sources/SOURCES.md#ch07-borel-uniqueness)

| Declaration | A2 lines | Role |
|---|---|---|
| `borel_diag_ne_zero`, `perm_eq_one_of_forall_le` | `FiniteBruhat.lean:54–59,83–88` | [Lean, read] The nonzero diagonal provides an inequality at each selected entry. The finite index sum forces equality. |
| `eq_of_permGL_mem_doubleCoset` | `FiniteBruhat.lean:289–310` | [Lean, read] A permutation representative in a Borel double coset equals its label. |
| `doubleCoset_permGL_injective`, `bruhat_decomposition` | `FiniteBruhat.lean:312–320,322–325` | [Lean, read] Common membership forces equal labels, and §7.4.3.26 supplies existence. |
| `pairwise_disjoint_doubleCoset_permGL`, `bijective_mk_permGL`, `permGL_injective` | `FiniteBruhat.lean:331–337,339–350,352–356` | [Lean, read] Pairwise empty intersections, the bijection onto the quotient and injectivity into matrices. |
| `bruhatCell`, `mem_doubleCoset_bruhatCell`, `bruhatCell_eq_iff`, `bruhatCell_permGL`, `bruhatCell_mul_mul` | `WhittakerCells.lean:282–306` | [Lean, read] Choose the label by coverage and characterize it by the common-member theorem. |
| `rowsFrom`, `colsTo`, `llRank`, `bruhatCell_eq_iff_llRank` | `WhittakerCells.lean:15–20,314–323` | [Lean] Southwest rank definition and the separate Borel rank interface. Its inputs are `llRank_eq_llRank_bruhatCell` and `perm_eq_of_llRank`. |

#### Filtration supply for Theorems 7.3o–7.3r

All paths start at the root of A2, SHA-256 9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc. [Archive provenance](../sources/SOURCES.md#1-the-lean-archive-primary-source) File hashes: GeometricLemmaCells.lean ba853ff3a312edc142e82a0c78a4cb9b656067dcfd515b86a12e0b7e48117b1e, GeometricLemmaFiltration.lean 4bad875c57ee45fad3e72e893119c7f287102018ac2deaa58246fd019f835dc6, GeometricLemmaGraded.lean df9a16e4b81679afaf56539824b6a2a1fb75afd6128c535bbed3f8cd77aa99fb, BernsteinZelevinskyGeometricLemma.lean 12244c79a749899a52ae1525c5b279ff4a00b51d64955661ecdbba43e8ce6a55, JacquetOfInducedFiltration.lean 7800f6b0ef5dab1e2a0a70eb13446167073175ba0b883117dbb23f2c02a4beda.

| Archive path and lines | Declaration or role | Textbook item | Reading |
|---|---|---|---|
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaCells.lean:18–75 | exists_mul_mul_eq_one_of_rank, isOpen_setOf_le_rank | Openness of rank conditions in Theorem 7.3o(3) | [Lean, read] R3 |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaCells.lean:85–155 | cellRank, submatrix_mul_of_mem_blockUpper, mul_submatrix_of_mem_blockUpper, isUnit_det_submatrix_of_mem_blockUpper, cellRank_mul_mul, cellRank_of_mem_doubleCoset | Rank array and Theorem 7.3o(1) | [Lean, read] R3 |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaCells.lean:163–302 | cellRank_permGL, permGL_mem_blockUpper, permGL_mem_doubleCoset_of_card | Theorem 7.3o(2): counts and fibre matching | [Lean, read] R3 |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaCells.lean:304–355 | conj_permGL_mem_blockUpper_iff, exists_permGL_mem_doubleCoset, mem_doubleCoset_of_cellRank_eq | Theorem 7.3o(2): reduction to the Borel case; rank arrays determine cells | [Lean, read] R3 |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaCells.lean:363–449 | cellHeight, cellRank_eq_zero_of_lt, cellRank_eq_of_le, cellRank_clip, cellRank_eq_of_le_of_cellHeight_le, isOpen_setOf_le_cellRank, closure_doubleCoset_subset, cellHeight_of_mem_doubleCoset | Height and Theorem 7.3o(3) | [Lean, read] R3 |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaFiltration.lean:18–105 | cellUnion, cellUnion_zero, cellUnion_mono, cellUnion_succ, cellUnion_of_cover, isOpen_cellUnion, closure_inter_cellUnion_succ, disjoint_cellUnion | Theorem 7.3o(4) | [Lean, read] R3 |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaFiltration.lean:113–179 | exists_cellEnumeration, closure_doubleCoset_subset_of_antitone | Height enumeration; Theorem 7.3o(4) | [Lean, read] R3 |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaFiltration.lean:189–253 | supportedIn, supportedIn_le_comap, jacquetFiltration, jacquetFiltration_mono, jacquetFiltration_empty, jacquetFiltration_univ, jacquetFiltration_le_comap | $\mathcal I_Y$, the image filtration $V_j$ and its stability | [Lean, read] R3 |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaGraded.lean:19–139 | avgOver_mem_supportedIn, cellJacquet_avgOver, cellJacquet_eq_zero_of_mk_eq_zero | Lemma 7.3p, the exactness step | [Lean, read] R3 |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaGraded.lean:143–194 | jacquetSupported, jacquetSupported_surjective, ker_jacquetSupported_le, cellJacquetMap_eq_of_jacquetSupported_eq, gradedJacquetMap, gradedJacquetMap_apply | Theorem 7.3q(1) | [Lean, read] R3 |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaGraded.lean:206–269 | gradedJacquetMap_jacquetRep, gradedJacquetMap_eq_zero_of_mem, gradedJacquetMap_eq_zero_iff, gradedJacquetMap_surjective | Theorem 7.3q(1)–(2) | [Lean, read] R3 |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaUnnormalized.lean:21–86 | cellUnion_mul_mem, exists_filtration_jacquetModule_parabolicInd | Unnormalized assembly, parallel to the main path | [Lean, read] R3 |
| lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BernsteinZelevinskyGeometricLemma.lean:24–104 | filtration_of_cellEnumeration, normalized_piece, geometricLemma_uniform | Theorem 7.3r, Steps 1–3 | [Lean, read] R3 |
| lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BernsteinZelevinskyGeometricLemmaStatement.lean:12–13 | bernstein_zelevinsky_geometric_lemma | Forwarding to geometricLemma_uniform | [Lean, read] wrapper |
| lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetOfInducedFiltration.lean:30–107 | equivComp, jacquetOfInducedFiltration | Theorem 7.3r, Step 4 | [Lean, read] R3 for the assembly; the coordinate transports it calls are named |
| lean/src/CompanionTheory/AutomorphicTheory/TemperedLocalSpectra/LocalGeometry/Imports.lean:5–6 | CompanionTheory.Geo.geometricLemmaFiltration | Forwarding | [Lean, read] wrapper |
| lean/src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeometricLemmaFiltrationUnconditional.lean:7–8 | geometricLemmaFiltration_unconditional | Forwarding | [Lean, read] wrapper |
| lean/src/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GeometricLemmaOfFiltration.lean:8–12 | geometricLemma_of_filtration | Pairing with the cell semisimplification | [Lean, read] wrapper |
| lean/src/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/ExistsCellOfIsSubquotient.lean:83–100, 149–178, 205–207 | cellFunctor, SizeMatrix, JacquetOfInducedFiltration, CellSemisimplification, GeometricLemma | Statement of Theorem 7.3r | [Lean, read] definitions |
| lean/src/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/ExistsCellOfIsSubquotient.lean:236–277 | jhMult_eq, exists_cell_of_isSubquotient | Theorem 7.3r, Step 5, and its extraction | [Lean, read] R3 |
| lean/src/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/NontrivialOfIrreducible.lean:109–150 | jhMult_of_le, jhMult_filtration | Additivity of extended multiplicities in $\mathbb N_\infty$ | [Lean, read] R3 (jhMult_of_le via jhMult_exact in §7.4.3.6) |
| lean/src/Development/AutomorphicArithmetic/ThetaCorrespondence/GeneralLinearGroups/MCellone.lean:22–109 | cellone_offdiag, jacquet_multiplicity_single_cell, Mix.cellone | Use of jhMult_eq and cellSemisimplification in Mix.cellone | [Lean, read] R3 in §7.4.3.6 |
| lean/src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/ThetaLiftGlOfZelevinskyClassification.lean:9–13 | thetaLift_gl_of_zelevinsky_classification | Passes the package to Mix.top | [Lean, read] caller |
| lean/src/GroundTheory/AutomorphicForms/InductionJacquet.lean:27–41 | exists_mem_coinvariantsKer | Lemma 7.3p(3) | [Lean, read] R3 |
| lean/src/GroundTheory/AutomorphicForms/InductionJacquet.lean:46–73 | exact_coinvariantsMap | General exactness, not called by the filtration | [Lean, read]; not on this path |
| lean/src/GroundTheory/AutomorphicForms/InductionParabolic.lean:49–52, 143–148, 200–208 | invSqrtModular, jacquetRep, jacquetRep_mk, exact_jacquetMap | Normalized action of $L$; general exactness, not called | [Lean] definitions and statements read |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaJacquetCell.lean:137–157, 243–249, 289–298, 316–329 | CellSupp, exists_cellSupp, exists_cellSupp_pair, cellJacquet_parabolicInd, cellJacquet_eq_zero | Support levels and equivariance in Lemma 7.3p and Theorem 7.3q | [Lean, read]; ambient supplier read in §7.4.3.5 |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaCellGroups.lean:217–221 | exists_unipotentCompactG_of_isCompact | A compact subgroup of $N$ lies in a level | [Lean, read]; entryBound_of_isCompact read in §7.4.3.5 |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaCompact.lean:224–309 | exists_unipotentCompactG_support | Ambient support supply | [Lean, read] R3 in §7.4.3.5 |
| lean/src/GroundTheory/AutomorphicForms/InductionParabolicLocal.lean:33–34, 152–154 | rankTorus, exists_compactOpen_unipotentRadical | Levels $t_e$; compact open exhaustion of $N$ | [Lean, read] definition; exists_compactOpen_unipotentRadical R3 in §7.4.3.5 |
| lean/src/GroundTheory/AutomorphicForms/InductionParabolicGroups.lean:210 | blockRank | Cumulative block ranks | [Lean, read] definition |
| lean/src/GroundTheory/AutomorphicForms/FiniteBruhat.lean:262–287 | exists_mem_doubleCoset_permGL | Borel coverage | [Lean, read] R3 in [§7.4.3.26](#74326-how-gaussian-elimination-produces-double-coset-representatives) |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemma.lean:46–79 | indTwistHom, indCongrHom, indTwistHom_surjective, indCongrHom_injective, indCongrHom_surjective | Normalization in Step 3 | [Lean] statements read |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaAverage.lean:60–61, 184, 253, 286, 353 | avgOver, avgOver_comp_mul_right, avgOver_mem, avgOver_avgOver, avgFinite_of_isOpen | Averaging identities | [Lean, read] bodies in [§7.4.3.28](#74328-why-compact-subgroup-averaging-needs-no-topology-on-the-representation-space) |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaCount.lean:17, 223 | avgOver_eq_zero_of_forall, avgOver_map_mulEquiv | Averaging identities | [Lean, read] bodies in [§7.4.3.28](#74328-why-compact-subgroup-averaging-needs-no-topology-on-the-representation-space) |

The coordinate transports called by `jacquetOfInducedFiltration` are exists_strict_block_order, levi_block_homeomorph, induction_reindex_equiv, jac_equiv_jacquetRep_comp_levi_equiv, parabolicInd_equiv_levi_transport, jacquet_module_equiv, filtration_transport_equiv, double_coset_block_matrix, permutation_block_counts, exists_perm_block_matrix and isSmooth_comp_continuous; levi_intersection_conjugate and cell_levi_tensor_decomposition are `cell_iso` and `cellFunctor_congr`, read for their direct bodies in §7.4.3.2. The reading checks proof bodies against the named interfaces. It is not a kernel check, and no Lean was compiled for this subsection.

#### Level and support supply for Theorem 7.3v

All paths start at the root of A2, SHA-256 9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc. [Archive provenance](../sources/SOURCES.md#1-the-lean-archive-primary-source) File hashes: GeometricLemmaCompact.lean 037179b586350e838591aa64ef4c781f01ec9345c3d94eed4fec4f4491b7c754, GeometricLemmaCellGroups.lean bc9e6813f0b22053587c60c5f83e6d7508002b6788dafd710f71db21485b2a68, InductionParabolicLocal.lean 214bad1b169daebaa35dd8a051acb6f8fe6f1efada7fb44d867af7510282cb0d, GLnLattice.lean 7327514e6626b5a00981769249be1fd2307901c333eb21ee5b16b10e95061441, GeometricLemmaOrbit.lean ab6a0f5ca775ad6bf192bc5ffec53bcd29914300568a5a75cba358e9128d7d07, GeometricLemmaJacquetCell.lean d81c00dd165210d9065719d3b4bbfa2aa11d3db89b2bff4609b1364cbaec7cef, AdmissibleInduction.lean 5fae832b931fa818e48464fd00329ff4324f4ca4e4db50eeb596b745fda145f3.

| Archive path and lines | Declaration or role | Textbook item | Reading |
|---|---|---|---|
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaCompact.lean:22–49 | EntryBound, EntryBound.mul, entryBound_of_isCompact, EntryBound.leviProj | Lemma 7.3s | [Lean, read] R3 |
| lean/src/GroundTheory/AutomorphicForms/GLnLattice.lean:338–376 | eventually_pow_mul_mem, exists_pow_mul_mem_of_isCompact | Lemma 7.3s(2): increasing open cover of a compact set | [Lean, read] R3 |
| lean/src/GroundTheory/AutomorphicForms/InductionParabolicLocal.lean:33–34, 53–60, 71–165 | rankTorus, rankTorus_conj_apply, isClosed_unipotentRadical, rankTorus_conj_apply_mem, unipotentCompact, mem_unipotentCompact, isOpen_unipotentCompact, isCompact_unipotentCompact, mem_unipotentCompact_of_bound, exists_compactOpen_unipotentRadical | Lemma 7.3t(1)–(3) and (5) for finite sets | [Lean, read] R3 |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaCompact.lean:57–145 | unipotentCompactG, unipotentCompactG_le, mem_unipotentCompactG, isCompact_unipotentCompactG, unipotentCompactG_eq, isOpen_conj_integralGL, mem_unipotentCompactG_of_bound, unipotentCompactG_mono | Lemma 7.3t(1)–(3) | [Lean, read] R3 |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaCellGroups.lean:217–260 | exists_unipotentCompactG_of_isCompact, conj_mem_unipotentCompactG, exists_compactOpen_subgroupOf, isClosed_cellUnipotent | Lemma 7.3t(4)–(5) | [Lean, read] R3 |
| lean/src/GroundTheory/AutomorphicForms/InductionParabolic.lean:263–269 | rankTorus_commute | Lemma 7.3t(4) | [Lean, read] R3 |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaJacquetCell.lean:21–65 | IsCellCompact, isCellCompact_unipotentCompactG, IsCellCompact.exists_le, IsCellCompact.map_conj | Lemma 7.3t(5) for conjugated compact open subgroups | [Lean, read] R3 |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaCompact.lean:154–222 | isClopen_support_parabolicInd, exists_isCompact_support_doubleCoset | Proposition 7.3u, Steps 1, 2 and 5 | [Lean, read] R3 |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaOrbit.lean:75–131 | exists_nhds_inter_doubleCoset_subset, exists_isCompact_subset_doubleCoset | Proposition 7.3u, Steps 3 and 4 | [Lean, read] R3 |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaOrbit.lean:40–73 | isOpenMap_doubleCoset | Openness of the orbit map onto a locally closed double coset | [Lean, read] reduction to Mathlib's isOpenMap_smul_of_sigmaCompact, which is named |
| lean/src/GroundTheory/AutomorphicForms/AdmissibleInduction.lean:67–75 | exists_blockUpper_mul_integralGL' | Iwasawa decomposition in Step 5 | [Lean, read] reduction to the sorted case exists_blockUpper_mul_integralGL, read in [§7.4.3.23](#74323-from-an-integral-lattice-basis-to-ordered-iwasawa-decomposition) |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaCompact.lean:224–309 | exists_unipotentCompactG_support | Theorem 7.3v(1)–(2): the factorization and the level of four summed bounds | [Lean, read] R3 |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaJacquetCell.lean:137–157, 243–249 | CellSupp, CellSupp.mono, exists_cellSupp, exists_cellSupp_pair | Theorem 7.3v(2) and (4) | [Lean, read] R3 |
| lean/src/GroundTheory/AutomorphicForms/InductionParabolicGroups.lean:99–118, 165–182, 210–220 | leviProj, leviProj_apply, leviProj_of_mem_levi, mem_unipotentRadical_iff_leviProj, conj_mem_unipotentRadical, blockRank, blockRank_lt, blockRank_eq | Levi projection and cumulative ranks | [Lean] definitions and statements read |
| lean/src/GroundTheory/AutomorphicForms/GLnLocal.lean:38–62, 144–168 | integralGL, mem_integralGL_iff, isOpen_integralGL, isCompact_integralGL | $K_0$ is a compact open subgroup | [Lean] definitions and statements read |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaJacquetCell.lean:177–218, 251–285, 316–329, 455–510 | cellEv_eq_of_le, exists_cellEv_eventually, cellJacquet_add, cellJacquet_smul, cellJacquet_eq_zero, cellJacquet_mul_left | Consumers: the cell map, linearity, the converse in Theorem 7.3n, covariance under $D$ | [Lean, read] call sites of the level supplies |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaGraded.lean:34–76, 90–139 | cellJacquet_avgOver, cellJacquet_eq_zero_of_mk_eq_zero | Consumers: Lemma 7.3p(2)–(3) | [Lean, read] R3 from §7.4.3.4; call sites at lines 43, 48, 96 and 136 re-read |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaCellKernel.lean:49–138, 192–349 | exists_avgOver_cellFun_eq_zero, exists_sub_mem_ker_of_cellJacquet_eq_zero | Consumers: Lemma 7.3m and Theorem 7.3n | [Lean, read] R3 from §7.4.3.3; call sites at lines 61, 75, 78, 223 and 226 re-read |
| lean/src/GroundTheory/AutomorphicForms/GeometricLemmaCellSurjective.lean:396, 447 | calls of exists_cellSupp | Consumer: Lemma 7.3k | [Lean, read] R3 from §7.4.3.3; call sites re-read |

The named inputs of this supply are Mathlib's open mapping theorem `isOpenMap_smul_of_sigmaCompact` (Mathlib.Topology.Algebra.Group.OpenMapping) and the Mathlib compactness lemmas used by the finite and directed subcovers. Every file hash above agrees with the copy of the same path extracted from the archive. The reading checks proof bodies against the named interfaces. It is not a kernel check, and no Lean was compiled for this subsection.

#### Cell-constituent supply for Theorem 7.3z

All paths start at the root of A2, SHA-256 9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc. [Archive provenance](../sources/SOURCES.md#1-the-lean-archive-primary-source) File hashes: GeometricLemmaCellSemisimplificationGL.lean 1d259a287da5057bcf83ab1dadbfe135eea5a20ed98677cac78b59b93825544d, AdditiveFamilyFunctionDeterminedConstituents.lean 75179f812d499a728616fd917d22617ab9548bf4f094e93b32469b81a4db9034, JordanHolderMultNormalisedInductionExact.lean cb71f6730472bc8af0b5d4c3a287364062a09711cc203082ef4e45ab1599e1b3, PiTensorSmoothRepsExactEachFactor.lean d6bb59fd6afddeea397bdea050b63d0700eedb3470892028b7a692df1316325b, PiTensorDoublyIndexedSwapBlocksEquiv.lean d335e8e7513f0a0bea455b1a8256f4547d8a8f4c6c3584f1e46dfb600ff972dd, JhMultSubAddQuot.lean 799d099bf917df17361b01ca3a71da9e79062418f6b1aaa19ba045b7d97f1093, SmIndCoinvariants.lean 24d4ecbb46c635a21c7a76f65530373b732f88d0b7932771a16712e0a1b42205, InductionContragredient.lean 11adff6acc2ab0ba31346321a86db86b298425006ba13aa52feb7cd5c6d35b73, IwahoriProjSurjective.lean d62c028e1813c19e5cc6fb8aec3a7c8a7fac063c11ab3f5d657afb1718eeaf40, ExistsOpenNormalisedSubgroupSubset.lean 87a94613917b1cefb500876b8dde9614d76ed42602486950c890802996f78fc5, LeviIntegralFacts.lean 5b02c6c81cd937f5187e42af1ab7472d6469d58c14b8a41e85dd74f7ef2625ae, PiExteriorTensorFlattenedIndexEquivNested.lean 2c1af0957bcf954794f0d78fe7fc9c4479a23d019ea2b95ff870399205e5eedb.

| Archive path and lines | Declaration or role | Textbook item | Reading |
|---|---|---|---|
| lean/src/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/IsUnitarisableOfCharIff.lean:60–119, 120–150, 173–241, 267–302 | IsSubquotient, HasFiniteLength, subQuot, OccursTimes, jhMult, piTensor, IsSmoothChar, isSmooth_twist, IsSubquotient.isSmooth, isSmooth_piTensor, smIndMap | Definitions of extended multiplicity in $\mathbb N_\infty$, finite length, smooth exterior tensor and induced intertwiners | [Lean, read] R3 |
| lean/src/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SmRep.lean:10–33 | SmRep, SmRep.ofIrr | Smooth representation bundle | [Lean, read] R3 |
| lean/src/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JhMultSubAddQuot.lean:13–86, 93–226, 229–296 | exists_factor, subMap, subComap, Step, step_iff, occurs_of_finset, occurs_zero, step_dichotomy, step_map, step_comap, occurs_add, jhMult_exact, jhMult_sub_add_quot, Step.not_le, jhMult_ne_top, jhMult_ne_zero_iff | Lemma 7.3w(1), (2), (5): step dichotomy, concatenation, exact additivity in $\mathbb N_\infty$, finiteness bound | [Lean, read] R3 |
| lean/src/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/NontrivialOfIrreducible.lean:17–156, 163–286 | jhMult_congr_left, jhMult_congr_right, nontrivial_of_irreducible, IsSubquotient.nonempty_equiv, jhMult_self, isIrreducible_subQuot, jhMult_of_le, topEquiv, jhMult_of_subsingleton, jhMult_filtration, IrrRep, IrrCl, finite_constituents, cls, cls_apply_cl, cls_exact, IrrRep.hasFiniteLength | Lemma 7.3w(1), (3), (5), (6) and Grothendieck-group comparison; upgrades jhMult_of_le from §7.4.3.4 | [Lean, read] R3 |
| lean/src/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/HasFiniteLengthOfIsIrreducible.lean:19–93 | IrreducibleAdmissible, JacquetFiniteLength, InductionFiniteLength, InductionContragredient, BernsteinZelevinskyFiniteness, hasFiniteLength_iff_wellFounded, hasFiniteLength_of_isIrreducible | Finiteness bundle statement and well-foundedness equivalence | [Lean, read] definitions and transport lemmas |
| lean/src/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PiTensorSmoothRepsExactEachFactor.lean:12–114 | piTensorHom, piTensorMap_add_eq_id, piTensor_exact_position | Lemma 7.3x(1): linear splitting on one factor and multilinear update identity | [Lean, read] R3; wrapper at PiTensorSmoothRepsExactEachFactorStatement.lean:9 |
| lean/src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PiExteriorTensorFlattenedIndexEquivNested.lean:17–76 | tprod_tprod_update_sigma, curryML, sigBasis, nestBasis, sigmaCurry, sigmaCurry_eq_lift, sigmaCurry_tprod | Flattened-to-nested tensor equivalence in Lemma 7.3x(2) | [Lean, read] R3 |
| lean/src/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PiTensorDoublyIndexedSwapBlocksEquiv.lean:16–87 | sigmaPairSwap, exists_pairCurry, exists_pairSwap, exists_pairCurrySwap, piTensor_swapBlocks_equiv | Lemma 7.3x(2): doubly indexed block swap | [Lean, read] R3; wrapper at PiTensorDoublyIndexedSwapBlocksEquivStatement.lean:9 |
| lean/src/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JordanHolderMultNormalisedInductionExact.lean:21–108 | smIndMap_injective, exists_smIndMap_eq, exists_normalised_pi, isSmoothChar_relDeltaHalf, relInd_surjective, jhMult_relInd_exact | Lemma 7.3x(3): pointwise kernel exactness and surjectivity of column induction | [Lean, read] R3; wrapper at JordanHolderMultNormalisedInductionExactStatement.lean:9 |
| lean/src/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SmIndCoinvariants.lean:14–40, 65–80 | smIndMap_bump, mem_of_bump, map_mem_fixed, smInd_coinvariants (first conjunct `.1`) | Lemma 7.3x(3): reduction of surjectivity to bumps on $P_{\mathrm{col}}J$ (second conjunct `.2` unused on this path) | [Lean, read] R3 |
| lean/src/Development/AbelianVarietyTheory/Proofs/TwistedOperators/InductionContragredient.lean:20–169 | cell, isOpen_cell, cell_cases, extFun, extInd, bump, bump_mul, bump_zero, mem_span_bump | Lemma 7.3x(3): finite decomposition into right $K_L$-translated bumps over $K_L/H_K$ | [Lean, read] R3 |
| lean/src/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IwahoriProjSurjective.lean:16–50 | exists_fixed_map_eq | Lemma 7.3x(3): equal-weight average over the finite $(P_{\mathrm{col}}\cap J)$-orbit | [Lean, read] R3 |
| lean/src/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOpenNormalisedSubgroupSubset.lean:12–45 | exists_open_normalised_subgroup_subset | Lemma 7.3x(3): open subgroups of $\mathrm{GL}_n(\mathcal O)$ normalized by $\mathrm{GL}_n(\mathcal O)$ | [Lean, read] reduction to Mathlib's ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one, which is named |
| lean/src/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LeviIntegralFacts.lean:17–118 | nabs_det_eq_one, levi_integral_facts | Lemma 7.3x(3): closedness of parabolics, continuity of Levi projection, forwarding of Iwasawa decomposition | [Lean, read] R3 for the assembly. See [§7.4.3.10](#74310-local-iwasawa-decomposition-for-normalized-induction) for Iwasawa and the compact-open supply |
| lean/src/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdditiveFamilyFunctionDeterminedConstituents.lean:19–177 | jhMult_rep_rep, sub, quo, congr_equiv, one_coord₂, additive_family_expand | Proposition 7.3y: well-founded single-coordinate and active-set inductions | [Lean, read] R3; wrapper at AdditiveFamilyFunctionDeterminedConstituentsStatement.lean:9 |
| lean/src/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GeometricLemmaCellSemisimplificationGL.lean:25–122 | relIndEquiv, jhMult_relInd_of_subsingleton, subsingleton_piTensor, CellSemis.cellSemisimplification | Theorem 7.3z(1)–(2): full cell constituent multiplicity proof | [Lean, read] R3; wrapper at GeometricLemmaCellSemisimplificationGLStatement.lean:7 |
| lean/src/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PiExteriorTensorSmoothIrreducibleIsIrreducibleStatement.lean:9 | piExteriorTensor_smoothIrreducible_isIrreducible | Exterior tensor of smooth irreducibles is irreducible | [Lean, read] R3 in §7.4.3.7; see the exterior-tensor classification supply below |
| lean/src/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsEquivPiExteriorTensorBlockLeviStatement.lean:9 | exists_equiv_piExteriorTensor_blockLevi | Exhaustion of block-Levi irreducibles by exterior tensors | [Lean, read] R3 in §7.4.3.7; see the exterior-tensor classification supply below |
| lean/src/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TensorProductDeterminesFactorClassesStatement.lean:9 | tensor_product_determines_factor_classes | Exterior tensor product determines factor classes | [Lean, read] R3 in §7.4.3.7; see the exterior-tensor classification supply below |
| lean/src/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RelativeJacquetFunctorPiTensorEquivStatement.lean:9 | relative_jacquet_functor_piTensor_equiv | Factorwise commutation of $\operatorname{relJac}_f$ with exterior tensor | [Lean] statement read; body named |
| lean/src/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NormalisedInductionProductParabolicPiTensorStatement.lean:9 | normalised_induction_product_parabolic_piTensor | Factorwise commutation of $\operatorname{relInd}_g$ with exterior tensor | [Lean] statement read; body named |
| lean/src/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/NonemptyEquivOfRangeEq.lean:27–49 | equivOfBijective, compEquiv, piTensorEquiv | Equivariant isomorphism helpers called in Step 3 | [Lean, read] R3 |
| lean/src/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/IsSubquotientDetRepParInd.lean:257–275, 321–324, 367–392 | jac, isSmooth_jac, multiProd, prod₂, jac₂_detRep | Normalized Jacquet, column product and determinant Jacquet formulas (Examples 10–11) | [Lean, read] R3 |
| lean/src/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/ExistsCellOfIsSubquotient.lean:23–101, 144–179, 236–271, 321–357 | relParab, relUnip, relProj, relDeltaHalf, swapBlocks, relJac, relInd, cellFunctor, GrothGL.unit, CellSemisimplification, jhMult_eq, exists_cell_of_isSubquotient, nonempty_jac_det_equiv | Definitions, Theorem 7.3z(3) subquotient extraction and $\mathrm{GL}_0$/determinant checks | [Lean, read] R3 |
| lean/src/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GeometricLemmaOfFiltration.lean:8–12 | geometricLemma_of_filtration | Pairs filtration with cellSemisimplification | [Lean, read] wrapper |
| lean/src/Development/AutomorphicArithmetic/ThetaCorrespondence/GeneralLinearGroups/MCellone.lean:22–109 | cellone_offdiag, jacquet_multiplicity_single_cell, Mix.cellone | Consumer: off-diagonal cell elimination and diagonal multiplicity $1$ | [Lean, read] R3, with parInd_jac_placing and prodIrrEquiv as interfaces |
| lean/src/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsSubquotientCompMulSingle.lean:18–218 | cell_diag, isSubquotient_comp_mulSingle, exists_of_cell, offdiag_eq_zero, jhMult_jac_multiProd | Consumer: diagonal cell isomorphism and disjoint-support off-diagonal vanishing | [Lean, read] R3, with cuspidal-support uniqueness interfaces named |
| lean/src/Development/AutomorphicSpectrum/Proofs/GlobalProofs/InducedCellSemisimplification.lean:6–7 | Glob.cellSemisimplification | Instantiation with bernstein_zelevinsky_finiteness | [Lean, read] wrapper |

Every file hash above agrees with the copy of the same path extracted from `lean.tar.gz`. The reading checks proof bodies against the named interfaces. It is not a kernel check, and no Lean was compiled for this subsection.

#### Factorwise exchange supply for Theorem 7.3ag

| Archive file and lines | Role | Status |
|---|---|---|
| RelativeJacquetFunctorPiTensorEquiv.lean:24–160 | Two quotient maps, inverse identities and equivariance with the inverse half-character | [Lean, read] R3 |
| RelativeJacquetPiExteriorTensorEquivNormalized.lean:15–74 | Representative selection and multilinear descent, used in the reverse quotient map | [Lean, read] R3 for this range |
| NormalisedInductionProductParabolicPiTensor.lean:19–287 | Product-form separation, fixed-value span, evaluation, surjectivity and normalization | [Lean, read] R3 |
| ExistsInvariantForm.lean:12–60; IwahoriProjSurjective.lean:16–50 | Compact averaging of a scalar form and finite orbit averaging of a slot | [Lean, read] R3 for these ranges |
| InductionContragredient.lean:28–109, 123–168 | Bumps and finite-level expansion | [Lean, read] direct supply |
| IsSubquotientDetRepParInd.lean:197–271; ExistsCellOfIsSubquotient.lean:24–87 | Determinant exponents, twist signs, product projection and transpose | [Lean, read] direct supply |
| GeometricLemmaCellSemisimplificationGL.lean:25–34, 107–122 | Pointwise coefficient transport and the two exchange calls | [Lean, read] inherited consumer |
| Local Iwasawa, compact-open and open normal levels | Local inputs to surjectivity | See [§7.4.3.9](#7439-open-normal-levels-in-compact-groups) and [§7.4.3.10](#74310-local-iwasawa-decomposition-for-normalized-induction) for the read ranges and remaining interfaces |

#### Exterior-tensor classification supply for Theorem 7.3ad

All paths start at the root of A2, SHA-256 9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc. [Archive provenance](../sources/SOURCES.md#1-the-lean-archive-primary-source) File hashes: PiExteriorTensorSmoothIrreducibleIsIrreducible.lean c7d1b5fb38a9f9bb1d9ce8cda6d4b3b3052704ef8f2927651cb4a39800deaab7, ExistsEquivPiExteriorTensorBlockLevi.lean 7e8d581b784e9afb3bd0e90933c028cbf05e5bad5cf638d7b810be49bfc27f6d, TensorProductDeterminesFactorClasses.lean fbd6b904a8d17565a52b353b42f62678fda40150ed23d7a34686eb0c0c199a43, SchurAdmissible.lean e147bdfbbaf72d42586f1912d744d50c3dd1bc663a1bcc076deab9c0e770fcb3, SchurAdmissibleAlt.lean 867df98f68ec45775229095b49046f7459af6406ec2d1ebdf3d88d6adf61c8c4, ParabolicInductionTensorProductHasFiniteLength.lean 1e3a31acc8f94a48ddce78ed678249e2f93ba9ea43d1d45748e3c55a4792fa70, ExistsInSupportOfMultiProd.lean 861a7023be57a91a13d20877b8b608f5dc4840e809c2f717666f6d9edaaa569d, ExistsEquivExteriorTensorOfIrreducibleProdRep.lean 59ee1891efd828351754168cf05c7aae20072ba6ebc2815d33f45013314826ac, InjectiveTensorLiftEquivariantMapsOfIrreducible.lean 743a7bbc26aa83eeb459dde53878b450f3e7f0efba6b2563de945dca59c92bed, ExistsIrreducibleSmoothQuotient.lean 65e1379a68366881fc60f4b9f2feea3430fb3192bd4c86ae145cad7059212f07, IsIrreducibleSecondFactorOfIrreducibleProduct.lean 95941c7424104e240927152e756becff643204be4353dabc3c08cdd3bd6d5308, ExistsIsLocCompAndIsLocLoc.lean 934a0fdc0c5fec169ba57797c5723515dc8e106f6f560938f8b04c7f97c86676, NonemptyEquivOfRangeEq.lean 80c29f346425b818d690cb48e1d7304399a04e81e26d10c8b056374cc39cc893, ContractMultilinearApply.lean 5e41e89a4d4b90ec65528b2c18d1cfe667c3de7691573297140b0ed8fdfd3040, ContractsTensorProductChain.lean a5cee332c6b65763fc8768647f76ffb3b900499d711671afde2e99747b14b0a6, IsIrreducibleIffOfLinearEquiv.lean c5516e9c1503104e71b8a7e9e3f5db6ddd03e1ade53fd557abf44c76646729c4.

| Archive path and lines | Declaration or role | Textbook item | Reading |
|---|---|---|---|
| lean/src/Development/AbelianVarietyTheory/Definitions/Foundations/SmoothPartStable.lean:19–26, 73–76 | fixed, twKer, IsSmooth, IsAdmissible | Definitions of fixed subspaces, coinvariant kernels, smoothness and admissibility | [Lean, read] R3 |
| lean/src/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SchurAdmissible.lean:7–69 | SchurAdmissibility.schur_admissible | Lemma 7.3aa(1): eigenvalue on $N^{K\cap\operatorname{stab}_\pi(v)}$ over $\mathbb C$ and eigenspace irreducibility | [Lean, read] R3; forwarded by SchurAdmissibleAlt.lean:17–18 |
| lean/src/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ParabolicInductionTensorProductHasFiniteLength.lean:25–208, 209–222 | piTensor_mulSingle_eq_map, exists_mem_adjoin_eq, piTensor_isIrreducible_of_schur, multiProd_hasFiniteLength | Lemma 7.3aa(2): Jacobson density on $\mathbb C[\rho_a(\Gamma_a)]$, coordinate stabilizer subalgebras and rank-one tensor projections; finite-length consumer | [Lean, read] R3 |
| lean/src/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsInSupportOfMultiProd.lean:32–42 | ProdSupport.nontrivial_piTensor | Lemma 7.3aa(2): dual-functional separation of pure tensors for nontriviality | [Lean, read] R3 |
| lean/src/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PiExteriorTensorSmoothIrreducibleIsIrreducible.lean:15–25 | ExtTensorIrr.piTensor_isIrreducible | Lemma 7.3aa(3): projects `(hBZ k).1` and feeds `schur_admissible` into `piTensor_isIrreducible_of_schur` | [Lean, read] R3; wrapper at PiExteriorTensorSmoothIrreducibleIsIrreducibleStatement.lean:9–10 |
| lean/src/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ContractMultilinearApply.lean:21–65 | contractMultilinear, contract, contract_tprod | Definition and pure-tensor formula for off-$j$ multilinear contraction | [Lean, read] R3 |
| lean/src/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TensorProductDeterminesFactorClasses.lean:17–98 | contr, contr_tprod, exists_contr_ne_zero, contr_mulSingle, tprod_update_mulSingle, cl_eq_of_piTensor_equiv | Lemma 7.3ab(1)–(3): tensor-basis separation, single-coordinate equivariance and unconditional factor-class uniqueness | [Lean, read] R3; wrapper at TensorProductDeterminesFactorClassesStatement.lean:9–10 |
| lean/src/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/NonemptyEquivOfRangeEq.lean:323–423 | exists_normal_fix, isCompl_fixed_twKer, idem, idem_mem, idem_of_mem, idem_eq_zero_iff, idem_eq_cosetSum | Proposition 7.3ac(1): characteristic-$0$ coset-sum projector $V=V^K\oplus V(K)$ on compact subgroups | [Lean, read] R3 |
| lean/src/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsLocCompAndIsLocLoc.lean:21–113 | mem_fix, stab, nullPart, nullPart_act, nullPart_comm, le_nullPart, eq_zero_of_mem_nullPart, exists_irred | Proposition 7.3ac(1)–(2): $H$-null part commutation and minimal $\dim_{\mathbb C}(W\cap V^K)$ extraction of an admissible irreducible subrepresentation | [Lean, read] R3 |
| lean/src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InjectiveTensorLiftEquivariantMapsOfIrreducible.lean:12–121 | eq_zero_of_sum_intertwining_apply_eq_zero, lift_subtype_injective | Proposition 7.3ac(3): injectivity of $\operatorname{Hom}_H(\rho,\tau|_{1\times H})\otimes_{\mathbb C}Y\to X$ via last-coordinate projection and Schur scalars | [Lean, read] R3 |
| lean/src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEquivExteriorTensorOfIrreducibleProdRep.lean:18–176 | homSpace, commute_apply, apply_pair, homRep, evMap, diffMap, homRep_eq_of_apply_eq, exists_equiv_extTensor | Proposition 7.3ac(3): smoothness via single-point difference map, irreducibility and evaluation isomorphism | [Lean, read] R3 |
| lean/src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIrreducibleSmoothQuotient.lean:16–95 | exists_irreducible_smooth_quotient | Theorem 7.3ad(1): coatom quotient of a nontrivial Noetherian smooth representation | [Lean, read] R3 |
| lean/src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsIrreducibleSecondFactorOfIrreducibleProduct.lean:82–94 | continuous_leviProj | Theorem 7.3ad(1): matrix-entry continuity of the parabolic Levi projection | [Lean, read] R3 |
| lean/src/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsIrreducibleIffOfLinearEquiv.lean:19–43 | isIrreducible_iff_of_linearEquiv, isIrreducible_iff_of_equiv | Proposition 7.3ac(4): order-isomorphism transport of subrepresentations along surjective group maps | [Lean, read] R3 |
| lean/src/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContractsTensorProductChain.lean:11–58 | exists_piTensor_succ_equiv, exists_piTensor_succ_equiv_map | Proposition 7.3ac(4): inductive tensor splitting $\bigl(\bigotimes_{j<n}F_{j+1}\bigr)\otimes F_0\xrightarrow{\sim}\bigotimes_{j<n+1}F_j$ | [Lean, read] R3 |
| lean/src/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsEquivPiExteriorTensorBlockLevi.lean:26–339 | FinFixed, FinFixed.comp, finiteDimensional_fixed_of_hasFiniteLength, exists_fixed_smInd_apply_one, exists_extTensor, exists_piTensor_fin, exists_piTensor, finFixed_levi, exists_equiv_piTensor_levi | Proposition 7.3ac(4) and Theorem 7.3ad(1): single-tube fixed-space transfer via `(hBZ k).1` and `(hBZ k).2.2.1`, two-factor step and finite-product induction | [Lean, read] R3; wrapper at ExistsEquivPiExteriorTensorBlockLeviStatement.lean:9–10 |
| lean/src/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GeometricLemmaCellSemisimplificationGL.lean:90–117 | $P$, $\Theta$, `hΘi`, `hΘs` inside `CellSemis.cellSemisimplification` | Theorem 7.3ad(2)–(3): assembly of $\Theta_c$ and $\Theta$ and preimage reindexing in Theorem 7.3z | [Lean, read] inherited from §7.4.3.6; exterior-tensor suppliers upgraded to R3 here |
| lean/src/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ThresholdArguments/DenseThresholdCases/TypesNZeroPTensor.lean:22–55; CuspidalBlockLeviSemisimple.lean:10–57; ExistsBijectiveOfIsSubquotient.lean:94–106, 176–196; ExistsSubquotientJacquetModuleOfSupercuspidalSup.lean:100–106 | step_tensor_alt, isSemisimple_restrict_mid, isIrreducible_extTensor, exists_extTensor_equiv_of_quotient_jac₂, finiteRing_sq_sub_mul_sq_eq_of_card | Downstream consumers of `exists_equiv_piTensor_levi` and `piTensor_isIrreducible_of_schur` | [Lean, read] R3 for the exterior-tensor call sites and surrounding proofs (imported interfaces named) |
| Mathlib at pin 0df444a3: RingTheory/SimpleModule/Basic.lean:568–577; LinearAlgebra/Eigenspace/Triangularizable.lean:63–66; LinearAlgebra/PiTensorProduct/Basis.lean:33–55; RingTheory/SimpleModule/Rank.lean:17–21 | jacobson_density, Module.End.exists_eigenvalue, Basis.piTensorProduct, isSimpleModule_iff_finrank_eq_one | Pinned Mathlib algebra/linear-algebra lemmas called by Lemma 7.3aa, Lemma 7.3ab and Proposition 7.3ac | [Lean, read] R3 at pin 0df444a3 (`spectrum.nonempty_of_isAlgClosed_of_finiteDimensional` named) |

Every file hash above agrees with the copy of the same path extracted from `lean.tar.gz`. The reading checks proof bodies against the named interfaces. It is not a kernel check, and no Lean was compiled for this subsection.

#### Small-box kernel separation supply

A2 joined archive SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. The proof bodies in the first table are read at local R3. The later tables identify the forwarding declarations, consumers and the pinned Mathlib infrastructure. Each A2 file digest is from a byte comparison with the archive. Lean v4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` are the archive pins. [Source and attribution record](../sources/SOURCES.md#chapter-7-74317--mirabolic-small-box-kernel-separation)

| Declaration | File and actual lines | Role | SHA-256 |
|---|---|---|---|
| `eq_zero_of_forall_twKer` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothMirabolicKernelEqZero.lean:17–36` | Passes from the two kernel tests to all row parameters, fixes the vector and selects the common level. | `8740cca61ae1848bee91e64b6443de4f9455894eb744bbcbba4254ec92127011` |
| `box`, `mem_box`, `box_antitone`, `chi`, `chi_apply`, `chiOn`, `unipMir`, `coe_unipMir`, `exists_unipMir`, `mem_chi_zero`, `mem_chi_row` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnipMir.lean:14–92` | Column realization and transport of both families of relation generators. | `e218e9e37c7294304c75e493555afa7d0a2a2d994607e66aef3437491189495a` |
| `det_updateRow_one'`, `exists_GL_lastRow_eq` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsInvertibleMatrixLastLineGiven.lean:7–27` | Uses a nonzero coordinate, a column swap and a one-row determinant. | `f48b27f23858a051e3f2928e07ee184770cea4c07580157002bc666171878e24` |
| `continuous_colMat_toAdd`, `continuous_unipMir`, `isSmooth_comp_unipMir` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicRestrictionUnipotentSmooth.lean:12–34` | Matrix and inverse entries are continuous, hence open stabilizers pull back. | `0661d0e243aa61c7075d46c6f0ccbc76feb96df7a7eda34ce6272341b68efe97` |
| `exists_box_subset_of_mem_nhds`, `exists_box_fixed` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothVectorFixedBySmallBox.lean:9–32` | Finite product neighborhoods, then a level dominating the coordinate levels. | `7aae56979443dabb33e9018893d1d9ecd457b89b9144ae77e2dc23c692cd3c0f` |
| `exists_mem_twKer_box` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedInvariantSmallBoxes.lean:7–39` | Exhaustion and span induction give all levels at or below the witness. | `dfff3590bfbda6474430f607548eb85c78a920a393bdd9063d504f6e5c8c979c` |
| `chi_eq_on_box`, `twKer_chiOn_le`, `exists_box_forall_chi` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UniformTwistedInvarianceOnBall.lean:12–61` | Parameter neighborhoods from the conductor bound; finite subcover and a lower bound on its levels. | `77b6b527d02cc2f7d309e02b208719eaec6b3ddca62b61ebb0314253ca13af19` |
| `sum_out_refine`, `sum_out_mul_right`, `twOrbit`, `stabKer`, `twOrbit_mul_right`, `twOrbit_gen`, `twOrbit_add`, `twOrbit_smul`, `isOpen_stabKer`, `finiteIndex_stabKer`, `exists_sum_eq_zero`, `mem_twKer_iff_average` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemTwKerIffAverage.lean:14–49,55–94,100–207` | Translation, span induction, common finer quotient; the final iff includes the converse and representative independence. fourier_finite calls exists_sum_eq_zero. | `1e2905d83b5b2771dc94d0734b46c55b43f6dbc2debeefc1ca4f7cb3bcbabc74` |
| `eq_zero_of_orthogonal`, `coe_box_eq`, `isCompact_box`, `isOpen_box`, `dotProduct_mem_valBall`, `chi_eq_one`, `isOpen_ker_chiOn`, `ev`, `ev_mul`, `ev_eq_one`, `sum_ev_eq_zero`, `exists_chi_ne_one`, `fourier_finite` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedKernelOfSmallBoxCharacter.lean:16–50,58–177,181–235` | Finite refinements, annihilator and its separating row, character cancellation by translating labels, and assembly. | `dd87f1d9ad5d803040afe18b09c1c9144aebd418743b916b8027734d971ca576` |
| `hasBasis_nhds_zero_valBall`, `eq_one_of_forall_norm_sub_one_lt`, `setOf_norm_sub_one_lt_mem_nhds`, `IsTrivialOn`, `IsTrivialOn.mono`, `exists_isTrivialOn`, `exists_le_of_isTrivialOn`, `addCharConductor`, `bddBelow_isTrivialOn`, `isTrivialOn_addCharConductor`, `isTrivialOn_iff`, `not_isTrivialOn_addCharConductor_sub_one`, `isTrivialOn_mulShift_iff`, `isTrivialOn_mulShift_iff_mem` | `lean/src/GroundTheory/LocalFields/LocalFourierChar.lean:16–32,48–79,81–136` | Trivial ball, exact conductor and one-coordinate duality. | `99caf1b53ebcd1f4c4222d4f4d44eaa9072a644a756e8aadfc2585d965da819c` |
| `norm_sq_sub_one_ge`, `eq_one_of_forall_norm_pow_two_pow_sub_one_lt`, `eq_one_of_sq_mem` | `lean/src/GroundTheory/GlobalFields/TateThesis/NoSmallSubgroups.lean:10–49` | Supplies the small-neighborhood argument; the prose uses the unit-circle angle version. | `6ba05d2c9de5c67749fcfbbfe32163bb5fae4cae622adb4fd893481f947a8da5` |
| `mem_valBall_iff_le_ord`, `mem_valBall_ord`, `ord_inv`, `mem_valBall_zero_iff`, `coe_valBall_zero`, `smul_valBall`, `isCompact_valBall`, `exists_mem_valBall_neg_nat` | `lean/src/GroundTheory/LocalFields/LocalFourierHaar.lean:22–41,60–88` | Ball scaling, compactness, and exhaustion. | `be4f997956eda9d125972f2d779ebc375321eaaa699f7bd9bae4395c634b54a7` |
| `valBall`, `mem_valBall`, `valBall_antitone`, `mul_mem_valBall`, `isOpen_valBall`, `isClosed_valBall`, `valBall_mem_nhds`, `tendsto_zero_iff_valBall` | `lean/src/GroundTheory/LocalFields/PadicLogSeries.lean:24–39,50–67,79–94` | Valuation and topology of the actual balls. | `c35523c4c37e5565c294b36e182508790f9669a66d067c3be2f66382a7bf8e77` |

**Delegations and consumers**

| Declaration | File and actual lines | Role | SHA-256 |
|---|---|---|---|
| `smooth_mirabolic_kernel_eq_zero` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothMirabolicKernelEqZeroStatement.lean:6–7` | R2 forwarding to the read production. | `0818695224100b21f21ffbb653a4436d8d4e5bf2ebb7a33d89340929b28f63d4` |
| `exists_invertible_matrix_last_line_given` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsInvertibleMatrixLastLineGivenStatement.lean:7–8` | R2 forwarding to the read production. | `53224e1787b01798e1e5b0adfed52e6a4c99bee088578ceae957b4e86ef03176` |
| `mirabolic_restriction_unipotent_smooth` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicRestrictionUnipotentSmoothStatement.lean:7–8` | R2 forwarding to the read production. | `03e52f7e038af1499bb5cefc50ea9daa391995272c89602c8e684ff2a11445d3` |
| `smooth_vector_fixed_by_small_box` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothVectorFixedBySmallBoxStatement.lean:7–8` | R2 forwarding to the read production. | `6a4604b3cd76ac83369b1d0f99c68a0349b22783b505453cf06a690f641bc751` |
| `twisted_invariant_small_boxes` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedInvariantSmallBoxesStatement.lean:7–8` | R2 forwarding to the read production. | `0463e8ea0d9e2b03b3142004825086fd98aef55434175679515f39c8428c572f` |
| `uniform_twisted_invariance_on_ball` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UniformTwistedInvarianceOnBallStatement.lean:7–8` | R2 forwarding to the read production. | `f7015099bdbfd43720edcbc87970b379f69dbf47b6cab4e4dffef65c965189f9` |
| `twisted_kernel_of_small_box_character` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedKernelOfSmallBoxCharacterStatement.lean:7–8` | R2 forwarding to the read production. | `124479b7548a303d6955ae5f25d1a58cd77bd31d1605d93f0b93613fd7247604` |
| `twKer`, `TwJacquet`, `Jacquet`, `IsSmooth` | `lean/src/Development/AbelianVarietyTheory/Definitions/Foundations/SmoothPartStable.lean:21–26,73` | R2 definitions. | `592fad187e9468878f81c31007aea0129c7d3a8b8c8a7f5f892de8c316fa864f` |
| `eLast`, `Mir`, `colMat`, `unip`, `MirU`, `unipEquiv`, `glEmb`, `twAct` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/UnipApplyCastSuccLast.lean:14–29,53–92,121–128,143–160` | R2 matrix and quotient definitions and supporting identities. | `522b048c5ae41c58c4c337afd83ad3ca6c2a76fd21fcb00857fdd4582efb562b` |
| `mem_Mir_iff`, `levi`, `MirUin`, `chrV`, `mirChar`, `glEmb_mul_unip'`, `mirChar_eq`, `psiMinus`, `levi_stab`, `phiMinus` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/ColMatMulGlEmbMat.lean:14–17,39–51,65–86,138–170` | R2 conventions; matrix conjugation and stabilizing subgroup confirmed. | `3b2624c11354687759a16f73eaa9c00352138f2a448f51aa24157f7826d321f7` |
| `colFix`, `derUnip`, `derUnipM`, `whitCharFrom`, `derChar`, `derCharM` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/UnipotentDerivatives/DerUnipLeUnipB.lean:14–78` | R2 grouped kernel and one-based translation. | `88fcf4932cb37b71d319847d8b3e8b43636e6b8a770218e0802b0fd2b176f53a` |
| `mir_zero_eq_one`, `twKer_eq_bot_of_forall_eq_one`, `nontrivial_quot_of_not_mem`, `continuous_glEmb`, `continuous_levi_comp_subtype`, `exists_derivative_nontrivial` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsNontrivialDerivative.lean:18–43,49–60,64–95` | Inherited R3 induction and immediate call at line 85. | `39686a08f0439e1a06c9ee078291e0c1b1e3cca731a668efdd41954ac00a7a59` |
| `mirabolic_twisted_kernel_derivative_zero` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicTwistedKernelDerivativeZeroStatement.lean:6–7` | R2 named order-one equality. | `89789e391f7effe56881b63ae07ae6aa905424eedf4749b9a8ef83c4bad04c11` |
| `twisted_jacquet_phi_minus_equiv` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedJacquetPhiMinusEquivStatement.lean:6–7` | R2 named one-step linear equivalence. | `d2b4ae2c1fe4a253b22a2c2a281122fea3a52449b4ccc6aadce0435f63208352` |
| `twisted_action_smooth` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedActionSmoothStatement.lean:6–7` | R2 named general quotient smoothness; textbook proof for the present action. | `933d3bc538d26934af2f5eafdf6db0f30f601dce9299357d8e6de62b91d9ab15` |
| `iterPhi_twJacquet_equiv` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedJacquetIteratedPhiEquiv.lean:9–19` | R2 comparison interface for this section; the comparison itself remains a named supply. | `ab727a28b5755e5059b3ddf08adadd1c6713fe778613386ddaedd9207343efa2` |
| `IsTop`, `exists_isTop`, `isTop_pos`, `topProd_of` | `lean/src/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CentralProducts/SubquotientBounds/LeOfSubsingletonSubQuot.lean:266–290,374–419` | Inherited local R3; actual existence call at line 283, same-source audit covers the conditional proof. | `7205b20a6936ce25ca351580a395445b0214d40e475a84bd45e2773aa127924f` |
| `bern_of` | `lean/src/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CentralProducts/BernOf.lean:14–17` | Inherited consumer of topProd_of. | `e71923a1ea76f611e37464334cc019fb4048c1112b78346fe5aab567e13189bc` |
| `Rank induction and bern_of_parts` | `lean/src/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CentralProducts/UnitarisableHypotheses/NormEqOneOfUnitarisable.lean:260–300` | Inherited consumer, proof inherited. | `009b9bb83c3feb9cc79b128bdd0ad4069311b1dd8aa833f81d6b7ef1797dd05c` |
| `Use of exists_derivative_nontrivial` | `lean/src/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/CuspidalGenericity/Direct.lean:11` | Separate direct call. | `9b20f23fdfb16f44c5b7238d0f154f9086d244681d9ba951920d202af44dc9e0` |
| `fourier` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicFourierExpansion.lean:74–95` | R2 boundary. Separate parameter-box production for Chapter 12. | `797db87d9f1d99989b0b1ff8aca0b5b8a8d4de469f20169e7416ecc7ae062252` |
| `Call to MirFourier.fourier` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InvariantPairingMirabolicVanishing.lean:59–71` | R2 scope boundary with Chapter 12 pairing conductor. | `98b7a0b8c246a155fb7efd85328b1728f35c05ea4377290ac653315463e14979` |

**Pinned Mathlib proof reading**

| Declaration | File and actual lines | Role | SHA-256 |
|---|---|---|---|
| `quotient_finite_of_isOpen` | `Mathlib/Topology/Algebra/OpenSubgroup.lean:282–303` | Compact quotient with discrete topology, hence finite. | `acb578afcb63960092eabfa79d1a49741a99ef3051130a2c134e5c65b62bef67` |
| `fintypeQuotientOfFiniteIndex`, `finiteIndex_of_finite_quotient`, `finiteIndex_iInf` | `Mathlib/GroupTheory/Index.lean:402–413,435–456,710–725,749–765` | Finite intersections via quotient embeddings and finite cardinalities. | `13e9e7c4892b39faaeb35aa203e9c006c9c88f1f0739126329fd4b5ee170cdda` |
| `quotientEquivProdOfLE'`, `quotientEquivProdOfLE` | `Mathlib/GroupTheory/Coset/Basic.lean:350–387` | Fibres of the finer coset quotient have equal size. | `061ee6615263ad34be37cca89a19671730e77fe13737e547ba062e9bf89df399` |


#### Mirabolic quotient comparison supply

A2 by Levent Alpöge with Claude. The joined archive SHA-256 is `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. Each A2 file in the table was compared byte for byte with its archived member. The toolchain is Lean v4.33.1, and Mathlib is pinned at `0df444a360eaa60ab8c11dca51a86af692955474`. The Mathlib entries link directly to that revision. Local R3 refers to reading the specific proof bodies and deriving the formulas in §7.4.3.18. The rows for `Statement` give forwarding edges, and the consumer rows give actual use sites. The rest of each consumer's proof dependency tree keeps its previous read status.

| Declaration | File and lines | File SHA-256 |
|---|---|---|
| `mem_MirUin_iff_mem_derUnipM` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicTwistedKernelDerivativeZero.lean:10–41` | `83994ece3673ef9e0e670470e0fa3d537192c17f444f6f562daab92c055e49f5` |
| `derCharM_self_apply` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicTwistedKernelDerivativeZero.lean:43–51` | `83994ece3673ef9e0e670470e0fa3d537192c17f444f6f562daab92c055e49f5` |
| `twKer_MirUin_eq_derUnipM` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicTwistedKernelDerivativeZero.lean:53–65` | `83994ece3673ef9e0e670470e0fa3d537192c17f444f6f562daab92c055e49f5` |
| `twKer_twAct_eq_map` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedJacquetPhiMinusEquiv.lean:15–56` | `f1d70298cddceb63c0a315473dd783928156e78396f07ade3ec3d8b8564a38b3` |
| `twJacquet_twAct_equiv` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedJacquetPhiMinusEquiv.lean:58–66` | `f1d70298cddceb63c0a315473dd783928156e78396f07ade3ec3d8b8564a38b3` |
| `mem_colFix_iff` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedJacquetPhiMinusEquiv.lean:74–86` | `f1d70298cddceb63c0a315473dd783928156e78396f07ade3ec3d8b8564a38b3` |
| `glEmbMat_castSucc_castSucc` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedJacquetPhiMinusEquiv.lean:88–90` | `f1d70298cddceb63c0a315473dd783928156e78396f07ade3ec3d8b8564a38b3` |
| `glEmbMat_castSucc_last` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedJacquetPhiMinusEquiv.lean:92–94` | `f1d70298cddceb63c0a315473dd783928156e78396f07ade3ec3d8b8564a38b3` |
| `glEmbMat_last_castSucc` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedJacquetPhiMinusEquiv.lean:96–98` | `f1d70298cddceb63c0a315473dd783928156e78396f07ade3ec3d8b8564a38b3` |
| `glEmbMat_last_last` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedJacquetPhiMinusEquiv.lean:100–102` | `f1d70298cddceb63c0a315473dd783928156e78396f07ade3ec3d8b8564a38b3` |
| `derCharM_apply` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedJacquetPhiMinusEquiv.lean:110–113` | `f1d70298cddceb63c0a315473dd783928156e78396f07ade3ec3d8b8564a38b3` |
| `colFix_anti` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedJacquetPhiMinusEquiv.lean:121–122` | `f1d70298cddceb63c0a315473dd783928156e78396f07ade3ec3d8b8564a38b3` |
| `MirUin_step` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedJacquetPhiMinusEquiv.lean:124–143` | `f1d70298cddceb63c0a315473dd783928156e78396f07ade3ec3d8b8564a38b3` |
| `levi_step` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedJacquetPhiMinusEquiv.lean:151–217` | `f1d70298cddceb63c0a315473dd783928156e78396f07ade3ec3d8b8564a38b3` |
| `derUnipM_decomp` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedJacquetPhiMinusEquiv.lean:225–278` | `f1d70298cddceb63c0a315473dd783928156e78396f07ade3ec3d8b8564a38b3` |
| `phiMinus_twJacquet_equiv` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedJacquetPhiMinusEquiv.lean:282–290` | `f1d70298cddceb63c0a315473dd783928156e78396f07ade3ec3d8b8564a38b3` |
| `iterPhi_twJacquet_equiv` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedJacquetIteratedPhiEquiv.lean:9–19` | `ab727a28b5755e5059b3ddf08adadd1c6713fe778613386ddaedd9207343efa2` |
| `mirProj_eq_one_of_mem` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicCellStructureData.lean:16–22` | `99d3134de7210c42805388ee833ebc30d8a9bf80ca41e7656d58b6f87ebac5f9` |
| `mem_of_mirProj_eq_one'` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicCellStructureData.lean:24–43` | `99d3134de7210c42805388ee833ebc30d8a9bf80ca41e7656d58b6f87ebac5f9` |
| `mirUin_normal` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicCellStructureData.lean:45–47` | `99d3134de7210c42805388ee833ebc30d8a9bf80ca41e7656d58b6f87ebac5f9` |
| `eLast` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/UnipApplyCastSuccLast.lean:14–15` | `522b048c5ae41c58c4c337afd83ad3ca6c2a76fd21fcb00857fdd4582efb562b` |
| `Mir` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/UnipApplyCastSuccLast.lean:16–25` | `522b048c5ae41c58c4c337afd83ad3ca6c2a76fd21fcb00857fdd4582efb562b` |
| `colMat` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/UnipApplyCastSuccLast.lean:27–28` | `522b048c5ae41c58c4c337afd83ad3ca6c2a76fd21fcb00857fdd4582efb562b` |
| `colMat_mul_colMat` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/UnipApplyCastSuccLast.lean:30–37` | `522b048c5ae41c58c4c337afd83ad3ca6c2a76fd21fcb00857fdd4582efb562b` |
| `unip` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/UnipApplyCastSuccLast.lean:53–63` | `522b048c5ae41c58c4c337afd83ad3ca6c2a76fd21fcb00857fdd4582efb562b` |
| `unip_apply_castSucc_last` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/UnipApplyCastSuccLast.lean:65–69` | `522b048c5ae41c58c4c337afd83ad3ca6c2a76fd21fcb00857fdd4582efb562b` |
| `MirU` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/UnipApplyCastSuccLast.lean:79` | `522b048c5ae41c58c4c337afd83ad3ca6c2a76fd21fcb00857fdd4582efb562b` |
| `unipEquiv` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/UnipApplyCastSuccLast.lean:81` | `522b048c5ae41c58c4c337afd83ad3ca6c2a76fd21fcb00857fdd4582efb562b` |
| `vecMul_eLast` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/UnipApplyCastSuccLast.lean:83–85` | `522b048c5ae41c58c4c337afd83ad3ca6c2a76fd21fcb00857fdd4582efb562b` |
| `MirU_le_Mir` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/UnipApplyCastSuccLast.lean:87–98` | `522b048c5ae41c58c4c337afd83ad3ca6c2a76fd21fcb00857fdd4582efb562b` |
| `glEmbMat` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/UnipApplyCastSuccLast.lean:100–101` | `522b048c5ae41c58c4c337afd83ad3ca6c2a76fd21fcb00857fdd4582efb562b` |
| `glEmb` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/UnipApplyCastSuccLast.lean:126` | `522b048c5ae41c58c4c337afd83ad3ca6c2a76fd21fcb00857fdd4582efb562b` |
| `twAct` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/UnipApplyCastSuccLast.lean:143–162` | `522b048c5ae41c58c4c337afd83ad3ca6c2a76fd21fcb00857fdd4582efb562b` |
| `mem_Mir_iff` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/ColMatMulGlEmbMat.lean:14–17` | `3b2624c11354687759a16f73eaa9c00352138f2a448f51aa24157f7826d321f7` |
| `blockMat` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/ColMatMulGlEmbMat.lean:19–20` | `3b2624c11354687759a16f73eaa9c00352138f2a448f51aa24157f7826d321f7` |
| `blockMat_mul` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/ColMatMulGlEmbMat.lean:22–29` | `3b2624c11354687759a16f73eaa9c00352138f2a448f51aa24157f7826d321f7` |
| `mirabolicProjection` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/ColMatMulGlEmbMat.lean:31–37` | `3b2624c11354687759a16f73eaa9c00352138f2a448f51aa24157f7826d321f7` |
| `levi` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/ColMatMulGlEmbMat.lean:39` | `3b2624c11354687759a16f73eaa9c00352138f2a448f51aa24157f7826d321f7` |
| `MirUin` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/ColMatMulGlEmbMat.lean:41` | `3b2624c11354687759a16f73eaa9c00352138f2a448f51aa24157f7826d321f7` |
| `chrV` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/ColMatMulGlEmbMat.lean:43–46` | `3b2624c11354687759a16f73eaa9c00352138f2a448f51aa24157f7826d321f7` |
| `mirChar` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/ColMatMulGlEmbMat.lean:48–50` | `3b2624c11354687759a16f73eaa9c00352138f2a448f51aa24157f7826d321f7` |
| `glEmbMat_mul_colMat` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/ColMatMulGlEmbMat.lean:52–58` | `3b2624c11354687759a16f73eaa9c00352138f2a448f51aa24157f7826d321f7` |
| `colMat_mul_glEmbMat` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/ColMatMulGlEmbMat.lean:60–63` | `3b2624c11354687759a16f73eaa9c00352138f2a448f51aa24157f7826d321f7` |
| `glEmb_mul_unip'` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/ColMatMulGlEmbMat.lean:65–72` | `3b2624c11354687759a16f73eaa9c00352138f2a448f51aa24157f7826d321f7` |
| `mulVec_last_of_mem` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/ColMatMulGlEmbMat.lean:74–80` | `3b2624c11354687759a16f73eaa9c00352138f2a448f51aa24157f7826d321f7` |
| `mirChar_eq` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/ColMatMulGlEmbMat.lean:82–91` | `3b2624c11354687759a16f73eaa9c00352138f2a448f51aa24157f7826d321f7` |
| `levi_normalises` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/ColMatMulGlEmbMat.lean:127–134` | `3b2624c11354687759a16f73eaa9c00352138f2a448f51aa24157f7826d321f7` |
| `psiMinus` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/ColMatMulGlEmbMat.lean:138–140` | `3b2624c11354687759a16f73eaa9c00352138f2a448f51aa24157f7826d321f7` |
| `levi_stab` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/ColMatMulGlEmbMat.lean:148–163` | `3b2624c11354687759a16f73eaa9c00352138f2a448f51aa24157f7826d321f7` |
| `phiMinus` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/ColMatMulGlEmbMat.lean:167–170` | `3b2624c11354687759a16f73eaa9c00352138f2a448f51aa24157f7826d321f7` |
| `MRep` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/ColMatMulGlEmbMat.lean:197–203` | `3b2624c11354687759a16f73eaa9c00352138f2a448f51aa24157f7826d321f7` |
| `phiM` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/ColMatMulGlEmbMat.lean:207–208` | `3b2624c11354687759a16f73eaa9c00352138f2a448f51aa24157f7826d321f7` |
| `iterPhi` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/ColMatMulGlEmbMat.lean:212–214` | `3b2624c11354687759a16f73eaa9c00352138f2a448f51aa24157f7826d321f7` |
| `derivM` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/ColMatMulGlEmbMat.lean:218–220` | `3b2624c11354687759a16f73eaa9c00352138f2a448f51aa24157f7826d321f7` |
| `resM` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/ColMatMulGlEmbMat.lean:224–225` | `3b2624c11354687759a16f73eaa9c00352138f2a448f51aa24157f7826d321f7` |
| `deriv` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/ColMatMulGlEmbMat.lean:229–231` | `3b2624c11354687759a16f73eaa9c00352138f2a448f51aa24157f7826d321f7` |
| `colFix` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/UnipotentDerivatives/DerUnipLeUnipB.lean:14–29` | `88fcf4932cb37b71d319847d8b3e8b43636e6b8a770218e0802b0fd2b176f53a` |
| `derUnip` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/UnipotentDerivatives/DerUnipLeUnipB.lean:31` | `88fcf4932cb37b71d319847d8b3e8b43636e6b8a770218e0802b0fd2b176f53a` |
| `unipB_le_Mir` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/UnipotentDerivatives/DerUnipLeUnipB.lean:35–44` | `88fcf4932cb37b71d319847d8b3e8b43636e6b8a770218e0802b0fd2b176f53a` |
| `derUnip_le_Mir` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/UnipotentDerivatives/DerUnipLeUnipB.lean:46–47` | `88fcf4932cb37b71d319847d8b3e8b43636e6b8a770218e0802b0fd2b176f53a` |
| `derUnipM` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/UnipotentDerivatives/DerUnipLeUnipB.lean:49` | `88fcf4932cb37b71d319847d8b3e8b43636e6b8a770218e0802b0fd2b176f53a` |
| `whitCharFrom` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/UnipotentDerivatives/DerUnipLeUnipB.lean:59–68` | `88fcf4932cb37b71d319847d8b3e8b43636e6b8a770218e0802b0fd2b176f53a` |
| `derChar` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/UnipotentDerivatives/DerUnipLeUnipB.lean:72–73` | `88fcf4932cb37b71d319847d8b3e8b43636e6b8a770218e0802b0fd2b176f53a` |
| `derCharM` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/UnipotentDerivatives/DerUnipLeUnipB.lean:77–78` | `88fcf4932cb37b71d319847d8b3e8b43636e6b8a770218e0802b0fd2b176f53a` |
| `unipB_mul_apply` | `lean/src/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/NonemptyEquivMultiProdOne.lean:565–588` | `a25c4167d0d342508d3fde846dca96b02fbc316efb8186ac509c4c5069f42388` |
| `twKer` | `lean/src/Development/AbelianVarietyTheory/Definitions/Foundations/SmoothPartStable.lean:21–22` | `592fad187e9468878f81c31007aea0129c7d3a8b8c8a7f5f892de8c316fa864f` |
| `TwJacquet` | `lean/src/Development/AbelianVarietyTheory/Definitions/Foundations/SmoothPartStable.lean:24` | `592fad187e9468878f81c31007aea0129c7d3a8b8c8a7f5f892de8c316fa864f` |
| `Jacquet` | `lean/src/Development/AbelianVarietyTheory/Definitions/Foundations/SmoothPartStable.lean:26` | `592fad187e9468878f81c31007aea0129c7d3a8b8c8a7f5f892de8c316fa864f` |
| `IsSmooth` | `lean/src/Development/AbelianVarietyTheory/Definitions/Foundations/SmoothPartStable.lean:73` | `592fad187e9468878f81c31007aea0129c7d3a8b8c8a7f5f892de8c316fa864f` |
| `stabSub` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedActionSmooth.lean:8–20` | `06c03b7762ad6f4855867670a8c43022678839ea64a719b9427fc2bad420b695` |
| `twAct_isSmooth` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedActionSmooth.lean:22–37` | `06c03b7762ad6f4855867670a8c43022678839ea64a719b9427fc2bad420b695` |
| `continuous_glEmb` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsNontrivialDerivative.lean:49–57` | `39686a08f0439e1a06c9ee078291e0c1b1e3cca731a668efdd41954ac00a7a59` |
| `continuous_levi_comp_subtype` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsNontrivialDerivative.lean:59–60` | `39686a08f0439e1a06c9ee078291e0c1b1e3cca731a668efdd41954ac00a7a59` |
| `exists_derivative_nontrivial` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsNontrivialDerivative.lean:64–95` | `39686a08f0439e1a06c9ee078291e0c1b1e3cca731a668efdd41954ac00a7a59` |
| `isSmooth_iterPhi` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsSmoothIterPhi.lean:74–77` | `cacad5bb76d1cc329ffe18420bdca55dd6853ee16fbb302cef4759304a2ae8bc` |
| `isSmooth_resM` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsSmoothIterPhi.lean:79–80` | `cacad5bb76d1cc329ffe18420bdca55dd6853ee16fbb302cef4759304a2ae8bc` |
| `isSmooth_deriv` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsSmoothIterPhi.lean:82–84` | `cacad5bb76d1cc329ffe18420bdca55dd6853ee16fbb302cef4759304a2ae8bc` |
| `iterPhi_derUnip` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsSmoothIterPhi.lean:86–93` | `cacad5bb76d1cc329ffe18420bdca55dd6853ee16fbb302cef4759304a2ae8bc` |
| `phi_vanish` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsSmoothIterPhi.lean:95–110` | `cacad5bb76d1cc329ffe18420bdca55dd6853ee16fbb302cef4759304a2ae8bc` |
| `deriv_nontrivial` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsSmoothIterPhi.lean:112–118` | `cacad5bb76d1cc329ffe18420bdca55dd6853ee16fbb302cef4759304a2ae8bc` |
| `twAct_equiv` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeTwistedIso.lean:18–32` | `df7490383026205bed9b0a01f7015d1a904971d7f4a6d285a059c8604dc67d0d` |
| `twKer_twist` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeTwistedIso.lean:34–39` | `df7490383026205bed9b0a01f7015d1a904971d7f4a6d285a059c8604dc67d0d` |
| `twAct_twist` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeTwistedIso.lean:41–50` | `df7490383026205bed9b0a01f7015d1a904971d7f4a6d285a059c8604dc67d0d` |
| `det_of_last` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeTwistedIso.lean:56–65` | `df7490383026205bed9b0a01f7015d1a904971d7f4a6d285a059c8604dc67d0d` |
| `det_uin` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeTwistedIso.lean:67–77` | `df7490383026205bed9b0a01f7015d1a904971d7f4a6d285a059c8604dc67d0d` |
| `det_levi` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeTwistedIso.lean:79–88` | `df7490383026205bed9b0a01f7015d1a904971d7f4a6d285a059c8604dc67d0d` |
| `dpowM_uin` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeTwistedIso.lean:107–109` | `df7490383026205bed9b0a01f7015d1a904971d7f4a6d285a059c8604dc67d0d` |
| `dpowM_levi` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeTwistedIso.lean:111–114` | `df7490383026205bed9b0a01f7015d1a904971d7f4a6d285a059c8604dc67d0d` |
| `phiM_mtw` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeTwistedIso.lean:151–156` | `df7490383026205bed9b0a01f7015d1a904971d7f4a6d285a059c8604dc67d0d` |
| `psiG_mtw` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeTwistedIso.lean:158–159` | `df7490383026205bed9b0a01f7015d1a904971d7f4a6d285a059c8604dc67d0d` |
| `miso_iterPhi` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeTwistedIso.lean:161–164` | `df7490383026205bed9b0a01f7015d1a904971d7f4a6d285a059c8604dc67d0d` |
| `iterPhi_mtw` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeTwistedIso.lean:166–169` | `df7490383026205bed9b0a01f7015d1a904971d7f4a6d285a059c8604dc67d0d` |
| `iterN_iso` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeTwistedIso.lean:171–181` | `df7490383026205bed9b0a01f7015d1a904971d7f4a6d285a059c8604dc67d0d` |
| `derivB_iso_tw` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeTwistedIso.lean:183–201` | `df7490383026205bed9b0a01f7015d1a904971d7f4a6d285a059c8604dc67d0d` |
| `dpow` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/LeibnizDerivatives/HighestDerivProd.lean:25` | `8c6083feee77bcfccea79fd29aa27addb90fb8e3e4e20b6d548697f912209e69` |
| `tw` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/LeibnizDerivatives/HighestDerivProd.lean:27` | `8c6083feee77bcfccea79fd29aa27addb90fb8e3e4e20b6d548697f912209e69` |
| `derivB` | `lean/src/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/LeibnizDerivatives/HighestDerivProd.lean:31–33` | `8c6083feee77bcfccea79fd29aa27addb90fb8e3e4e20b6d548697f912209e69` |
| `dpowM` | `lean/src/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/LeibnizOrders/ProdGPn.lean:13` | `f905f4b8cc46f795b5c5a15a20646f721278461c9f22e1630993ffdfebb75879` |
| `mtw` | `lean/src/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/LeibnizOrders/ProdGPn.lean:15` | `f905f4b8cc46f795b5c5a15a20646f721278461c9f22e1630993ffdfebb75879` |
| `phiN` | `lean/src/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/LeibnizOrders/ProdGPn.lean:21` | `f905f4b8cc46f795b5c5a15a20646f721278461c9f22e1630993ffdfebb75879` |
| `psiN` | `lean/src/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/LeibnizOrders/ProdGPn.lean:23` | `f905f4b8cc46f795b5c5a15a20646f721278461c9f22e1630993ffdfebb75879` |
| `iterN` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SubsingletonOfGiso.lean:24–26` | `6021eb5eae7e1e3aae40a6952eb7a2497b695f13eb1d01fb6a55d27928b017c7` |
| `dN` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SubsingletonOfGiso.lean:28` | `6021eb5eae7e1e3aae40a6952eb7a2497b695f13eb1d01fb6a55d27928b017c7` |
| `dG` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SubsingletonOfGiso.lean:30–32` | `6021eb5eae7e1e3aae40a6952eb7a2497b695f13eb1d01fb6a55d27928b017c7` |
| `dN_equiv` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzFunctionsEmbedCuspidalDerivative.lean:110–115` | `c15c368ecba5314a03f085c6a93ed74451569ef34e5301b1694df31e8440b4e3` |
| `dN_gres_vanish` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzFunctionsEmbedCuspidalDerivative.lean:117–126` | `c15c368ecba5314a03f085c6a93ed74451569ef34e5301b1694df31e8440b4e3` |
| `IsTop` | `lean/src/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CentralProducts/SubquotientBounds/LeOfSubsingletonSubQuot.lean:266–268` | `7205b20a6936ce25ca351580a395445b0214d40e475a84bd45e2773aa127924f` |
| `exists_isTop` | `lean/src/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CentralProducts/SubquotientBounds/LeOfSubsingletonSubQuot.lean:270–278` | `7205b20a6936ce25ca351580a395445b0214d40e475a84bd45e2773aa127924f` |
| `isTop_pos` | `lean/src/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CentralProducts/SubquotientBounds/LeOfSubsingletonSubQuot.lean:280–290` | `7205b20a6936ce25ca351580a395445b0214d40e475a84bd45e2773aa127924f` |
| `topProd_of` | `lean/src/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CentralProducts/SubquotientBounds/LeOfSubsingletonSubQuot.lean:374–419` | `7205b20a6936ce25ca351580a395445b0214d40e475a84bd45e2773aa127924f` |
| `bern_of` | `lean/src/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CentralProducts/BernOf.lean:14–17` | `e71923a1ea76f611e37464334cc019fb4048c1112b78346fe5aab567e13189bc` |
| `exists_nd_pos` | `lean/src/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CentralProducts/UnitarisableHypotheses/NormEqOneOfUnitarisable.lean:132–139` | `009b9bb83c3feb9cc79b128bdd0ad4069311b1dd8aa833f81d6b7ef1797dd05c` |
| `norm_dpow_sc` | `lean/src/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CentralProducts/UnitarisableHypotheses/NormEqOneOfUnitarisable.lean:141–145` | `009b9bb83c3feb9cc79b128bdd0ad4069311b1dd8aa833f81d6b7ef1797dd05c` |
| `prod_irreducible` | `lean/src/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CentralProducts/UnitarisableHypotheses/NormEqOneOfUnitarisable.lean:260–289` | `009b9bb83c3feb9cc79b128bdd0ad4069311b1dd8aa833f81d6b7ef1797dd05c` |
| `bern_of_parts` | `lean/src/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CentralProducts/UnitarisableHypotheses/NormEqOneOfUnitarisable.lean:295–300` | `009b9bb83c3feb9cc79b128bdd0ad4069311b1dd8aa833f81d6b7ef1797dd05c` |
| `mirabolic_twisted_kernel_derivative_zero` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicTwistedKernelDerivativeZeroStatement.lean:6–7` | `89789e391f7effe56881b63ae07ae6aa905424eedf4749b9a8ef83c4bad04c11` |
| `twisted_jacquet_phi_minus_equiv` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedJacquetPhiMinusEquivStatement.lean:6–7` | `d2b4ae2c1fe4a253b22a2c2a281122fea3a52449b4ccc6aadce0435f63208352` |
| `twisted_jacquet_iterated_phi_equiv` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedJacquetIteratedPhiEquivStatement.lean:6–7` | `60fa5b29e26d052d1604dce9c623e3c1cdd74e337b031e48f075bf5f54ad3b91` |
| `twisted_action_smooth` | `lean/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedActionSmoothStatement.lean:6–7` | `933d3bc538d26934af2f5eafdf6db0f30f601dce9299357d8e6de62b91d9ab15` |
| `toolchain` | `lean/lean-toolchain:1` | `3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71` |
| `Mathlib_pin` | `lean/lake-manifest.json:6–13` | `fee57ee9ed399d0a638ca955e5ad40a37a36eeb9b6dfd9f5964114fa7bbe4774` |
| `quotientQuotientEquivQuotientAux` | [`Mathlib/LinearAlgebra/Isomorphisms.lean:162–167`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/Isomorphisms.lean#L162-L167) | `066aff7066c3e026c0d1b6f50aa0da0ec23ac97a4ed65852d618a110eed644e7` |
| `quotientQuotientEquivQuotientAux_mk_mk` | [`Mathlib/LinearAlgebra/Isomorphisms.lean:176–177`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/Isomorphisms.lean#L176-L177) | `066aff7066c3e026c0d1b6f50aa0da0ec23ac97a4ed65852d618a110eed644e7` |
| `quotientQuotientEquivQuotient` | [`Mathlib/LinearAlgebra/Isomorphisms.lean:181–189`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/Isomorphisms.lean#L181-L189) | `066aff7066c3e026c0d1b6f50aa0da0ec23ac97a4ed65852d618a110eed644e7` |
| `liftQ` | [`Mathlib/LinearAlgebra/Quotient/Basic.lean:120–129`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/Quotient/Basic.lean#L120-L129) | `6aeb8997201b309ea0409493e446acf748688865db89096dcdd5cdf1fae0eca5` |
| `comap_map_mkQ` | [`Mathlib/LinearAlgebra/Quotient/Basic.lean:163–164`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/Quotient/Basic.lean#L163-L164) | `6aeb8997201b309ea0409493e446acf748688865db89096dcdd5cdf1fae0eca5` |
| `mapQ` | [`Mathlib/LinearAlgebra/Quotient/Basic.lean:174–179`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/Quotient/Basic.lean#L174-L179) | `6aeb8997201b309ea0409493e446acf748688865db89096dcdd5cdf1fae0eca5` |
| `Quotient.eq` | [`Mathlib/LinearAlgebra/Quotient/Defs.lean:78–82`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/Quotient/Defs.lean#L78-L82) | `ddb08efd66c7dd6f5e142ac3e1edc1189ea30de276f1e78f4193d6ee80676fb3` |
| `Quotient.mk_eq_zero` | [`Mathlib/LinearAlgebra/Quotient/Defs.lean:97–98`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/Quotient/Defs.lean#L97-L98) | `ddb08efd66c7dd6f5e142ac3e1edc1189ea30de276f1e78f4193d6ee80676fb3` |
| `linearMap_qext` | [`Mathlib/LinearAlgebra/Quotient/Defs.lean:247–249`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/Quotient/Defs.lean#L247-L249) | `ddb08efd66c7dd6f5e142ac3e1edc1189ea30de276f1e78f4193d6ee80676fb3` |
| `quotEquivOfEq` | [`Mathlib/LinearAlgebra/Quotient/Defs.lean:252–261`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/Quotient/Defs.lean#L252-L261) | `ddb08efd66c7dd6f5e142ac3e1edc1189ea30de276f1e78f4193d6ee80676fb3` |
| `quotEquivOfEq_mk` | [`Mathlib/LinearAlgebra/Quotient/Defs.lean:264–267`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/Quotient/Defs.lean#L264-L267) | `ddb08efd66c7dd6f5e142ac3e1edc1189ea30de276f1e78f4193d6ee80676fb3` |

#### Normalized Jacquet finite-length supply

A2 by Levent Alpöge with Claude. Joined SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. Lean v4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Each cited file matches its member in the archive. R3 records a local proof-body reading. R2 records an interface, definition or forwarding call in this section. R1 would record a path only. The grades below describe source reading. Kernel replay and independent review are separate evidence.

| Archive file and lines | Declaration or role | Reading | File SHA-256 |
|---|---|---|---|
| `lean/src/Development/AutomorphicSpectrum/Proofs/GlobalProofs/JacquetModuleFiniteLength.lean:18–67` | Order/equality, parabolics, radicals, Levi projection and surjection, scalar untwist | R3 | `e1d510073e5f7ce8140f7219410f7791153ed74d3b44c2f908862536f0d8b084` |
| `lean/src/Development/AutomorphicSpectrum/Proofs/GlobalProofs/JacquetModuleFiniteLength.lean:69–96,100–132` | hasFiniteLength_jacU_of_labelling and jacquetFiniteLength, full production bodies | R3 | `e1d510073e5f7ce8140f7219410f7791153ed74d3b44c2f908862536f0d8b084` |
| `lean/src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InductionFiniteLength.lean:16–39,48–86,98–119,131–157` | Twist, quotient length, same-block entries, coinvariant transport and matrix reindexing actually called | R3 | `56a5d935db40fb5aaba3b6ab2f4afaa2b4c8ced265258db164c61b1a5d1f1d09` |
| `lean/src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InductionFiniteLength.lean:159–189,193–233` | Relabel helper and alternate jacquetFiniteLength_of_standard: removes empty blocks, passes to contiguous positive sizes and assumes StandardFunctorsFiniteLength | R3 off the chosen path | `56a5d935db40fb5aaba3b6ab2f4afaa2b4c8ced265258db164c61b1a5d1f1d09` |
| `lean/src/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/HasFiniteLengthOfIsIrreducible.lean:19–53,62–93` | Bundle and quantifiers, well-foundedness and surjective pullback equivalence | R3 | `5b369804b54bd82aaf25583e38d121a3f1b56f119df9ac1da52267f8d9d0697d` |
| `lean/src/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/IsSubquotientDetRepParInd.lean:197–224,228–246,253–275` | Determinant exponents, companion modulus and normalized functors | R3 | `633bdfbc117fc7f2998f717c505babeb271dc9d05d71083767d85f2693b2ff0e` |
| `lean/src/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/IsUnitarisableOfCharIff.lean:117–118` | Companion finite length over the monoid algebra | R2 definition | `9c6732789e931a9e55e5fc43e4d5e798ef3e0370ee79e39bf56a173f09d5a6d8` |
| `lean/src/Development/AbelianVarietyTheory/Definitions/Foundations/SmoothPartStable.lean:19–26,73–76` | Smoothness, admissibility and character-1 twKer | R2 definitions | `592fad187e9468878f81c31007aea0129c7d3a8b8c8a7f5f892de8c316fa864f` |
| `lean/src/GroundTheory/AutomorphicForms/FiniteLength.lean:23–56,65–106,112–124` | Relative subquotient exactness and Frobenius detection, finite test family, irreducible reduction and final production | R3 | `b34e3a945ef6bf2dc9d64638449278796296a204be3c1389ac51dc8b5d255234` |
| `lean/src/GroundTheory/AutomorphicForms/FiniteLengthSeries.lean:19–117,230–267` | Simple quotients from covers, length in exact pairs, induction along the series | R3 | `3aecb698f6cbcea6510247f49a02771d605d7b111231ffac37afdbf13844cbe1` |
| `lean/src/GroundTheory/AutomorphicForms/FiniteLengthLattice.lean:12–53,80–108,114–165` | Chain conditions, injection and surjection, filtration detection | R3 | `1c5831ece6075f3d767109d005f234935799c77fccfd1be8fc2f8e3283412e23` |
| `lean/src/GroundTheory/AutomorphicForms/FiniteLengthSubquotient.lean:19–81,90–179,190–244,252–356` | Subquotient calculus, first nonzero filtration step, coinvariant detection via a cyclic quotient | R3 | `999b4964c5ce3b0cd150bef89b599416138f78d9a0498eda99065a8617b72917` |
| `lean/src/GroundTheory/AutomorphicForms/FiniteLengthJacquet.lean:23–76,85–111` | Order-preserving rank compression, radical congruence, exactness on injections and quotients | R3 | `ccbd5b9a359374826120f0bfd9613b2266f1a946df0d24636a61756e5428df41` |
| `lean/src/GroundTheory/AutomorphicForms/FiniteLengthCuspidal.lean:19–53` | Matching types, cuspidal subquotient extraction and finite associated Jacquet modules | R3 | `8c7c65a2916eda257f276dcaf32b2851fe165d3075364c55a736c1031ea19025` |
| `lean/src/GroundTheory/AutomorphicForms/FiniteLengthPieces.lean:19–36,42–74,84–274,280–328` | Zero cells, matching-cell evaluation and inverse, block count | R3 | `69b0a9f31ab814fe66b57ee57c6c789a421e2bd69a0d5168d04a667d12b15cf5` |
| `lean/src/GroundTheory/AutomorphicForms/FiniteLengthLevi.lean:20–68,78–115,124–193,241–287,289–331,337–429` | Central action, evaluation vanishing, cyclic cuspidal quotient and no surjection from a proper-induction cell | R3 | `bb13ff0e18a2a27874123af573ea568919c431c7d5ffa2714ec813f03cefebf3` |
| `lean/src/GroundTheory/AutomorphicForms/GeometricLemma.lean:55–107` | Normalized graded maps, surjectivity and exact kernels for smooth inducing data | R3 normalization assembly | `ea2c11f7fa563b64c2b95c5f89f1374e3d07bd19c27c7703ad9bc3a9d1014f67` |
| `lean/src/GroundTheory/AutomorphicForms/GeometricLemmaUnnormalized.lean:41–84` | Underlying finite Bruhat filtration supply | Inherited local R3 within §7.4.3.4 | `e45c0c7868be8d144eec809761ee106d437940ccdc183b6beb9ed747857cc999` |
| `lean/src/GroundTheory/AutomorphicForms/GeometricLemmaNormal.lean:203–218` | Diagonal inner modular comparison for the geometric lemma | Named input in this section, local R3 in [§7.4.3.31](#74331-recovering-the-cell-modulus-from-integral-matrices-and-diagonal-powers) | `4a74bf636387b6c737d699d592a2b5b8420a715cd07f00a76a931a5729a25764` |
| `lean/src/GroundTheory/AutomorphicForms/InductionParabolic.lean:19–69,81–108,118–208,218–261` | GroundTheory induction, radical action, smoothness, normalization, exactness and Frobenius | R3 | `53ec98ade3b0dc31a9f18a52dc46f90288629b059b52efd17c3c26f3eec80119` |
| `lean/src/GroundTheory/AutomorphicForms/MeasuresParabolic.lean:65–77,175–181,531–565` | Closedness and parabolic modular character, determinant on the radical for monotone labels | R3 local formulas | `a1da1a0d132aa12df9ad630c7a21a070552f0dfbc302ead0b7563920bb6cb521` |
| `lean/src/GroundTheory/AutomorphicForms/InductionParabolicLocal.lean:33–54,71–81,119–165,169–180` | Uniformizer diagonal scaling, closed radical, compact-open containment of arbitrary finite subsets | R3 | `214bad1b169daebaa35dd8a051acb6f8fe6f1efada7fb44d867af7510282cb0d` |
| `lean/src/GroundTheory/AutomorphicForms/LeviStagesExact.lean:19–57,69–93` | Closed relative radical and relative exactness | R3 | `4f72c3e6ebff8342c51a83f61c51a7a9e1f6724b0c5fab10b1b1630f84ce0e3b` |
| `lean/src/GroundTheory/AutomorphicForms/InductionJacquet.lean:19–73,82–97` | Finite relation support, averaging and action on coinvariant generators | R3 | `9b8cba343b97377c840144d08ad6072b966127288a1e9388b6d5a51ce4fb5c34` |
| `lean/src/GroundTheory/AutomorphicForms/LeviStagesJacquet.lean:25–45,135–181,309–366` | Refinement, multiplicative modulus and normalized transit of the two relation quotients | R3 | `c9c2b92c662d41a8d5ec76cca96386da6b13f5f5c1509938c235a9c774543726` |
| `lean/src/GroundTheory/AutomorphicForms/LeviStagesInduction.lean:392–396` | Normalized relative Frobenius, composition of evaluation and quotient adjunction | R3 call, underlying evaluation formula explained | `5544dce14390abeee4dcf6f132cc0b87c540f5843682ab05ca3d194c4dc7a0ec` |
| `lean/src/GroundTheory/AutomorphicForms/JacquetAdmissible.lean:56–117,264–315,317–360,370–411,413–463` | Maximal proper submodule, finite generation, maximal label and cuspidal induction embedding | R3 | `b6ed97d5c45627de2864cf95b0897f23ae95d96c2df90695faf1885f512425b4` |
| `lean/src/GroundTheory/AutomorphicForms/FiniteLengthLeviJacquet.lean:129–224,238–314` | Relative Iwasawa generation and maximal refinement embedding | R3 | `20ca0c583e60f7249ac4cc39416e3b6cac2a9d4e2b16b62a94f1291993565067` |
| `lean/src/GroundTheory/AutomorphicForms/AdmissibleInduction.lean:67–78` | Permutation sorting for Iwasawa and closed Levi | R3 call | `5fae832b931fa818e48464fd00329ff4324f4ca4e4db50eeb596b745fda145f3` |
| `lean/src/GroundTheory/AutomorphicForms/Iwasawa.lean:358–374` | Iwasawa for monotone labels | Production proof in [§7.4.3.23](#74323-from-an-integral-lattice-basis-to-ordered-iwasawa-decomposition), consumed here | `32b87c267acff3a22d0f22e6def7de8aa216c980efd4d8a2c4a82aac8d4c1a1f` |
| `lean/src/GroundTheory/AutomorphicForms/CuspidalAdmissible.lean:195–197,271–481` | Cuspidal vanishing definition, separate admissibility field and its Cartan gap argument | R2 named for this theorem | `96b1f41cf306f27f53c31b2c7ed2f933e8dcd186bc2cb0370798c7ef4d6c7793` |
| `lean/src/GroundTheory/AutomorphicForms/SmoothRepSchur.lean:140–187` | Smooth complex irreducible on a second-countable topological group has scalar central action | R3 application, algebraic Schur supply named | `d5219d9176aa1ec2f076a90cf9fd216c1ac54e2754ebec0ed29d243b17ee3894` |
| `lean/src/GroundTheory/AutomorphicForms/SupercuspidalCoefficients.lean:62–74` | Supercuspidal vanishing definition and compact-mod-centre support interface | R2 | `33e9d467b4947c368bdcbb3c3c7cda94ba041b5eb21839992df940402f4f426b` |
| `lean/src/GroundTheory/AutomorphicForms/CuspidalSplittingProjective.lean:22–56,195–236` | Same-central-character projective lift and injective extension, coefficient-sum applications | R2 deeper theorem | `3857a9a8ae195f80c08cbdd50b41d1142c04a015bb12ceee2d970258792f1f8b` |
| `lean/src/GroundTheory/AutomorphicForms/CuspidalSplittingIsotypic.lean:401–426` | Isotypic complement and no quotient of kernel, used by FiniteLengthLevi | R3 assembly, complement constituents named | `22553afa97016fea534c37c3b36a0231800335662d86e0fa7558b71efccbe501` |
| `lean/src/GroundTheory/AutomorphicForms/InductionParabolic.lean:273–317` | Admissible fixed-vector surjectivity for compact open subgroups with Iwahori factorization | [Lean, read] · R3 outside length chain in [§7.4.3.24](#74324-jacquets-lemma-and-admissibility-at-congruence-level) | `53ec98ade3b0dc31a9f18a52dc46f90288629b059b52efd17c3c26f3eec80119` |
| `lean/src/GroundTheory/AutomorphicForms/IwahoriFactorization.lean:486–511,521–524` | Uniform central contraction at congruence level and fixed-class lifting | [Lean, read] · R3 outside length chain in [§7.4.3.24](#74324-jacquets-lemma-and-admissibility-at-congruence-level) | `47b038cfa80b157560af82d1d628ffe9b0b1c92fb6f062863174299b5b9ff106` |
| `lean/src/GroundTheory/AutomorphicForms/AdmissibleFiniteLength.lean:20–44` | Admissibility of the normalized Jacquet module of an admissible input | [Lean, read] · R3 outside length chain in [§7.4.3.24](#74324-jacquets-lemma-and-admissibility-at-congruence-level) | `3b4b9b189c10a03cb702d6bfd557491f93159d28c0699f62b5d8879ed616a24b` |
| `lean/src/GroundTheory/AutomorphicForms/IwahoriFactorization.lean:441–482,528–531` | Entrywise contraction on the two radicals and fixed-class lifting for the standard Iwahori with monotone labels | [Lean, read] · R3 in [§7.4.3.24](#74324-jacquets-lemma-and-admissibility-at-congruence-level) | `47b038cfa80b157560af82d1d628ffe9b0b1c92fb6f062863174299b5b9ff106` |
| `lean/src/GroundTheory/AutomorphicForms/InductionJacquet.lean:135–197,201–285` | Finite averaging of a representative and the translation argument on the finite-dimensional image | [Lean, read] · R3 in [§7.4.3.24](#74324-jacquets-lemma-and-admissibility-at-congruence-level) | `9b8cba343b97377c840144d08ad6072b966127288a1e9388b6d5a51ce4fb5c34` |
| `lean/src/Development/AutomorphicSpectrum/Proofs/GlobalProofs/JacquetModuleFiniteLengthStatement.lean:5–6` | GlobalTheory.T.jacquet_module_finite_length forwards to the bridge | R2 wrapper | `3a0a7a23b07f028708e874d63a3626ccd8ca5503cf0203d15d8dbf7df297f18a` |
| `lean/src/Development/AutomorphicSpectrum/Proofs/GlobalProofs/BernsteinZelevinskyFiniteness.lean:3–11` | Second-field assembly and the other three producers | R3 assembly | `6c90d506a3bd5fe50a51fde89069cf3b2dad65a54b1bbdcc622131dfbf640aa5` |
| `lean/src/Development/AutomorphicSpectrum/Proofs/GlobalProofs/BernsteinZelevinskyFinitenessStatement.lean:5–6` | Public finiteness bundle forwarding | R2 wrapper | `45f24ed5dac97a0e22f00aa9ef24d351da8fadd087d7b3a64f1734cc9fbadfe8` |
| `lean/src/Development/AutomorphicSpectrum/Proofs/GlobalProofs/InducedCellSemisimplification.lean:6–7` | Glob.cellSemisimplification instantiates the BZ bundle | R2 call | `9ed05bc9c550d1b796a470208c51f9666a41017673b9ea6bcf532ce0aa51c4fc` |
| `lean/src/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GeometricLemmaCellSemisimplificationGL.lean:59–89,90–122` | Row length, product support, classification preimage and exact-additive expansion | Inherited local R3, new field trace | `1d259a287da5057bcf83ab1dadbfe135eea5a20ed98677cac78b59b93825544d` |
| `lean/src/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/NontrivialOfIrreducible.lean:202–234` | Finite support and finite-length class consumers | Inherited local R3 | `edb7565dd1908ad144297c27c0ed485a7d7326a631b3f7b4c81d69747afd35ab` |
| `lean/src/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsSubquotientCompMulSingle.lean:69–218` | Extraction and support comparison consumers, including multiplicity sum | Inherited scope | `3af392d4556bfe5a2c44855b74860ae59ad49160b28a51044fc7bdd5e928d05b` |

#### Lower-derivative form and shell supply

All archive paths start at `lean/` within A2 (SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`). Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` supplies the scalar determinant, real-power rules, finite-dimensional kernel argument and order-closed limit rule. [Archive provenance](../sources/SOURCES.md#1-the-lean-archive-primary-source)

| Declaration and location | Scope | Use | File SHA-256 |
|---|---|---|---|
| `derivPos_of` · `src/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/UnitaryHypotheses/NabsDetScalar.lean:116–203` | R3 | Complete producer. See the breakdown below. | `b7ec2680e0f7789fe6cc8e4a2225bbb165f4ca7f0059ce9f25ce8ece3be4ffb1` |
| `derDict` · `src/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/UnitaryHypotheses/QIterSurjective.lean:143–157` | R3 local connector | Surjectivity, kernel and equivariance in one map. | `02e1edd89bf6adcb87088d0cb8642ef38f16313c40b8a6a74c895446fd2b788f` |
| `chain_ne_of` · `src/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/UnitaryHypotheses/TwistedKernelFormsNonvanishing.lean:118–128` | R3 | Higher proper relation space forces a nonzero next diagonal. | `6aebd90e9f3d67156e6f14041e47906b20703098dc0ff915e7f261fe196b8317` |
| `chain_lvl` · `src/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/UnitaryHypotheses/IsLatticeStandardLattice.lean:118–131` | R3 | Inductively verify each level. | `d42f028fad3b34220bceecd780f140955d16533b0a3072be1e065521c8e539da` |
| `chain_rad` · `src/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/UnitaryHypotheses/AtomEqZero.lean:69–97` | R3 | Diagonal-zero implication at each valid level. | `aaf632c3feeb379b35e568be843608c2f84f61d57852bd949ddc69ee538eabe0` |
| `atom_eq_zero` · `src/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/UnitaryHypotheses/AtomEqZero.lean:112–123` | R3 | USplit forces the scalar coefficient to vanish. | `aaf632c3feeb379b35e568be843608c2f84f61d57852bd949ddc69ee538eabe0` |
| `dpow_val` · `src/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/UnitaryHypotheses/TopMain.lean:34–39` | R3 | Twist as a positive real power in complex units, using Complex.ofReal_cpow. | `c2559901909478c0946a754971688d5e6b71792243645de89132b75eed2f0714` |
| `psd_left_zero` · `src/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/PositiveShells/PsdLeftZero.lean:13–39` | R3 | Expand the diagonal at a perturbed isotropic vector. | `bb565af579dc032fe3e158f52a65fd91aaaca745eaff3cd0a1fa680cecb77e6f` |
| `uShell` · `src/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/PositiveShells/PsdLeftZero.lean:41–170` | R3 | Full local averaging, recurrence, zero limit and left-kernel argument. | `bb565af579dc032fe3e158f52a65fd91aaaca745eaff3cd0a1fa680cecb77e6f` |
| `derKer_le` · `src/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/PositiveShells/ContinuousColElVal.lean:352–404` | R3 | Clear the first free column, preserving the remaining character. | `fd0be3a52becb36f5c029da14a88de549f09b65d457b463cbeb1e3d94d86af56` |
| `ball_pow_mono, exists_mem_ball, tendsto_ball` · `src/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/PositiveShells/ExistsMemBall.lean:325–365` | R3 | Cofinality by rank-one valuation bounds and compactness. | `3e9e4f9aeacd16417b48f4454b6032c8fae13a623c26e419edd26f08a22d30ab` |
| `isAdmissible_derivB` · `src/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/SubquotientEigenvectors/ExistsEigenOfSubquot.lean:51–59` | R3 local assembly | Order zero uses irreducible admissibility, positive order also uses derivative smoothness, finite length and admissibility from constituents. | `2b30162abe0d4016323896027f088b4a18ccd71cd41feee5919d8236ecd58fbc` |
| `uEig` · `src/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/SubquotientEigenvectors/ExistsEigenOfSubquot.lean:79–99` | R3 | Lift a nonzero subquotient vector into a compact-open fixed space and use its finite dimension. | `2b30162abe0d4016323896027f088b4a18ccd71cd41feee5919d8236ecd58fbc` |
| `Final.derivPos` · `src/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/DerivPos.lean:15–16` | R3 routing | Second projection supplies the seven lower inputs via uAsm, retaining ThmB as the sole argument at this interface. | `1ae1fe27574c3045d49a05c3906771a34db86a55aedfdf7d1a1f043f45afc026` |
| `All.bernAt, All.bernsteinUnitaryProductIrreducible` · `src/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/BernsteinExponentBounds/BernAll.lean:23–27` | R2 routing | Takes Final.derivPos with ThmB, the separate highest interface and LeibnizOrd. | `0430265267fd09d8ca24fa5da8a6bbb56a8e8e70fed2e90ff787957ca298fb04` |
| `fac_bound` · `src/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CentralProducts/PositiveProducts/PosProdOf.lean:23–85` | R2 inherited consumer | At 54–73, positive non-highest order supplies a nonzero central-character subrepresentation as a subquotient to hP, then rescales the strict bound. | `43ca3cfe9fb353bbb8094a912e2f79eee2a1f512f280cb07ba696defec3c189d` |

The full decomposition into ordinary and twisted parts uses the named `UAtom`, `UDens`, `USplit` and `ULift` constructions. The relative admissibility and the pairing proportionality retain their named inputs. The wrapper `uAsm` feeds `UAdm` to `DerivTop` and `UEig` to `DerivPos`. The explicit call through `uEig` uses `uAdm`. Source reading is at author level. Kernel replay, declaration-level Main reachability and external peer review are pending.

<a id="vacuum-orbit-fixed-space-supply"></a>

#### Inert-place supply for the two vacuum-orbit spans

- **Local data and statement [Lean, read].** `LocPair`, `locH` and `LocVac` are at `src/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/NormalFam.lean:163–187`. `HoweUnram` in `src/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/HoweUnram.lean:8–19` requires the same nonzero cyclic vacuum in both slots.
- **Production [Lean, read], local R3.** In `src/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RhoMemOfMkEq.lean:107–132,145–240,250–256`, `step` builds the highest-orbit witness, `fixed_mem_span` applies finite height descent, and `howeUnram_holds` fills slot 2 directly and slot 1 after the hermitian-adjoint exchange. The exchange body is in `src/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnramifiedLocalDualPairSwapHermitianAdjoint.lean:137–194`.
- **Actual use [Lean, read], local R3.** `gen_of` in `src/Development/WeilBound/ThetaLifts/SphericalLattices/GenOf.lean:13–51` takes one `LocData`. Lines 30–40 carry the right orbit through the right group map. Lines 41–51 carry the left orbit through the left group map. Both paths use that model's vacuum.
- **Cayley phase supply [Lean, read], local R3.** The integral inverse, the original stabilizer element and the integral trace error are derived in [§7.4.3.34](#cayley-stabilizer-phase). The output is the test family used by the separate Gram criterion. The 3 December same-source preliminary review accepted five selected Cayley conclusions within the stated hypotheses. Different-source final review is [Open]. [Fixed declarations](../sources/SOURCES.md#ch07-cayley-phase-sources)
- **Integral Gram recovery [Lean, read], local R3.** The full Cayley family and the separate conductor witness give one integral shift in [§7.4.3.35](#integral-gram-recovery). Its shifted Gram is used at `RhoMemOfMkEq.lean:117`. [Fixed declarations](../sources/SOURCES.md#ch07-gram-recovery-sources)
- **Named supplies [Lean], R2 in this reading.** The finite Gram-class sum, the self-dual lattice factorization and the equal-height integral-unitary comparison supply items 2–4 in [§7.4.3.33](#fixed-vectors-opposite-vacuum-orbit). The local chart, the selected vacuum and its cyclicity are separate supplies used to instantiate the theorem. The source record gives the fixed declarations, ranges and dependencies. [Declaration and literature map](../sources/SOURCES.md#ch07-vacuum-orbit-sources)
- **Textbook contribution [Expository].** The finite-support proof, two rank-one calculations and cyclicity counterexamples follow the fixed A2 definitions. Author-level reading applies to the listed interface and production bodies. The 3 December same-source preliminary review accepted five selected conclusions of §7.4.3.33 under its named inputs. Different-source final review, Lean replay and reachability from Main are [Open].

### 7.6.2 Cross-chapter interfaces referenced in the Part II roadmap (nodes P8–P12, P15–P16, P18)

| Declaration | File:line | Role in Chapters 8–13 | Tag |
|---|---|---|---|
| `Formalism.MainNotions.WeilJacquetShalikaLaw.Conclusion1` | `src/Formalism/SharpRestriction/GrowthBounds/WeilJacquetShalikaLaw.lean:97` | Chapter 8 (`P8`): inert-prime $p$-adic divisibility of theta-chain columns. | [Lean] |
| `Formalism.HN.SlopeIneq` | `src/Formalism/HarderNarasimhan/Statement.lean:91` | Chapter 9 (`P9`): Bost's slope inequality on Hermitian lattices. | [Lean] |
| `Formalism.MainNotions.LinkN`, `LinkG`, `LinkS` | `src/Formalism/SharpRestriction/GlobalTheoremInputs.lean:45,138,152` | Chapters 9–10 (`P10`–`P11`): congruence-to-$Ш^1$ link, gain link, and near-orthogonality of word periods. | [Lean] |
| `UpperTheory.Top.HypV`, `divinN_of_hypV` | `src/Development/AutomorphicArithmetic/CharacterBoxes/DivinNOfHypV.lean:10,117` | Chapter 10 (`P11`): converts `HypV` (`VWin`) and `LinkN` into the divisibility congruence budget. | [Lean] |
| `UpperTheory.One.vwin_of_row` | `src/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ThresholdArguments/DenseThresholdCases/VwinOfRow.lean:4` | Chapter 11 (`P12`): proves `VWin` from Galois representations `Row0b`. | [Lean] |
| `UpperTheory.Zero.LLC.RecTExists` | `src/Development/AutomorphicArithmetic/Foundations/LocalLanglands/IsRecTOfIsRec.lean:78` | Chapter 12 (`P15`): partial local Langlands map passed into `SiegelEisensteinSecondTermHypotheses`. | [Lean] |
| `GlobalTheory.GLq.Green`, `green_of_regular` | `src/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LabelDatum.lean:108`; `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumRangeEqRoots.lean:225` | Chapter 13 (`P16`): Green's cuspidal character classification for $\mathrm{GL}_d(\mathbb F_g)$ ($g$ prime). | [Lean] |
| `OpenLiteratureStatements`, `every_character_of_literature_of_vWin` | `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/EveryCharacterOfLiteratureOfVWin.lean:215,810` | Chapter 13 (`P18`): instantiates the named literature `Prop` slots in a 151,285-module cone (literature-matching fidelity `[Open]`). | [Lean] |

**Summary of the chapter.** Classical Poisson summation (Lemma 7.1) endows lattice sums of Schwartz
functions under the Weil representation of a reductive dual pair $(U(V), U(V')) \subset \mathrm{Sp}(W)$
with two commuting automorphic invariance groups `[Jacobi1829]`, `[Weil1964]`, `[Howe1979]` [Expository].
Under explicit sigma-finiteness and Tonelli $L^1$-domination hypotheses — satisfied automatically on
compact definite unitary quotients $[U(X_j)]$ and via moderate-growth $\times$ rapid-decay cancellation
on non-compact quotients (`lift_conv_cont_growth`, Theorem 7.2) [Lean, read] — iterating $m$ bilinear
theta lifts composes their kernels and equates the $m$-step upward inner product $\langle y, x_m \rangle$
to the downward seesaw pairing $\langle \Theta y, u \rangle$ while adjoining one non-interlacing
spectral block $\mu_j[t]$ per step (`HCIn.hc`, `thetaChain_upward_induction_fixed_metric`,
Proposition 7.3) [Lean, read]. In node `P17`, `nonempty_hyps_definite_side_of_closed_bound`,
`shape_closed_link_n_of_green`, `topDesWin`, and `every_character_of_green_v_win` (Theorem 7.4) [Lean, read]
assemble the definite-unitary chain families `HypsAlt` from 60 named literature `Prop` slots
(`UnitaryGroupThirdPlaceHypotheses`, audited honestly in Section 7.5.1) and wire them to `TopG` and
`EveryCharacter`, leaving four concrete arithmetic links — inert-prime divisibility (`P8`), slopes and
near-orthogonality (`P9`–`P10`), congruence modules (`P11`), and `VWin` (`P12`) — for Chapters 8–11.
