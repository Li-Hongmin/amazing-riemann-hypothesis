# Chapter 14. Masullo's trace-formula route

> **Status tags used in this chapter:** `[Paper; Masullo p. …]` for definitions, statements,
> equations, and author footnotes read directly in Alessandro Maria Masullo's 940-page draft
> *The Music of the Primes* (`sha256 e039d3f6…97bf5`); `[Paper; remark p. …]` for Alpöge's four-page
> note; `[Lean, read]` for cross-references to declarations in Alpöge's archive verified in earlier
> chapters and the specified Mathlib declarations in §14.4.2; `[Community]` for public community
> audits, Zenodo notes, and formalization repositories
> (`mccorvie/riemann-masullo`, Prove2Me, Lean Zulip); `[Expository]` for classical harmonic-analytic
> background, hand-worked examples, and our own functional-analytic derivations; `[Open]` for
> unresolved analytic gaps, unreviewed repair proposals, and unwritten sections.

In Chapters 1 through 13 we followed a single machine-checked spine: Levent Alpöge and Claude's
175,187-file Lean 4 archive proving the Riemann Hypothesis and the Generalized Riemann Hypothesis for
all Dirichlet $L$-functions over $\mathbb Q$ by transporting Stepanov's auxiliary-vanishing method
to chains of $m \asymp \sqrt{x}$ definite unitary theta lifts. Roughly five hours after that archive
went online on 20 November 2026, a second, completely independent manuscript appeared on Ravi Vakil's
blog: **Alessandro Maria Masullo's 940-page human-written draft *The Music of the Primes*** [Paper;
Masullo p. 1] `[Community]`.

Masullo's draft aims higher in generality — targeting the **Generalized Riemann Hypothesis for all
unitary Hecke characters of all number fields $F$** [Paper; Masullo p. 6] — and uses **none** of the
machinery of Parts II and III of this book. There are no unitary dual pairs, no supersingular CM
formal groups, no Arakelov lattice slopes, no Hecke congruence modules, no Galois representations,
and no Tate–Shafarevich groups. Instead, Masullo works entirely over the **abelian idele class group
$C_F = \mathbb A_F^\times / F^\times$** (`GL_1`), combining Tate's 1950 thesis `[Tate1967]`, Weil's
explicit formula `[Weil1952]`, Grothendieck's theory of nuclear locally convex spaces
`[Grothendieck1955]`, and strip-weighted **Hardy–Sobolev Hilbert completions** $W_I^{s,2}(C_F)$
indexed by compact intervals $I = [-\alpha, \alpha] \subset \mathbb R$ [Paper; Masullo pp. 11–16,
395–520].

At the same time, Masullo's manuscript arrives in the opposite verification state from Alpöge's
archive:

1. By the author's own acknowledgements [Paper; Masullo p. 6], the PDF was released hurriedly before a
   planned year of polishing with Brian Conrad; Section 12.3 is an empty heading ("*Include section*",
   fn. 1) [Paper; Masullo p. 514], and **Chapter 13 ("Zeros of Hecke $L$-functions", pp. 521–522)**,
   where GRH is meant to be deduced from the Main Trace Formula (`Theorem 12.5.1.1`, p. 519), is a
   two-page placeholder whose main theorem `Theorem 13.3.1.2` carries the footnote *"Insert
   statement"* [Paper; Masullo p. 522].
2. Within hours of release, independent readers and formalizers identified a concrete functional-analytic
   obstruction in **Chapter 10 ("Trace Formula: Spectral Side")**: on **p. 451 after `(10.3.1.18)`**
   (and again in the strip case on **p. 463 at `(10.4.2.24)`**, resting on **Terminology 10.2.1.2(2),
   p. 444**), the proof assumes that normalizing a spectral Markushevich basis of zero-eigenmodes in
   $W_I^{s,2}\mathcal H_F$ automatically bounds its biorthogonal dual functionals uniformly across all
   zeros [Paper; Masullo pp. 444, 451, 463] `[Community]`. Because vertical pairs of critical-line
   zeros of $\zeta(s)$ come arbitrarily close together, individual biorthogonal functionals blow up at
   least inversely with zero spacing. While Yan Ru Pei (`doi:10.5281/zenodo.24409811`) proposed an
   unreviewed finite-rank window bypass on the **single critical line $I = \{0\}$** `[Community]`, the
   **positive-width strip $I = [-\alpha, \alpha]$ ($\alpha > 0$)** required to filter off-line zeros in
   Theorem 12.5.1.1 remains **unrepaired** `[Open]`.

Understanding **both** why Masullo's architectural idea is so natural and **why the entire logical
weight of GRH compresses into strip-independent geometric traces versus strip-nuclear spectral
expansions** is an unforgettable lesson in analytic number theory and functional analysis. We build
that understanding from the ground up.

---

## 14.1 Motivation: from Tate's thesis and Weil's explicit formula to topological strip filtering

### 14.1.1 Tate's idelic zeta integral and why zeros appear as cohomological quotients

Let $F$ be an algebraic number field of degree $d = [F : \mathbb Q] = r_1 + 2r_2$, with adele ring
$\mathbb A_F$, idele group $\mathrm{GL}_1(\mathbb A_F) = \mathbb A_F^\times$, idele norm
$\lvert \cdot \rvert_F : \mathbb A_F^\times \to \mathbb R_{>0}$, idele class group
$C_F := \mathbb A_F^\times / F^\times$, and norm-one compact subgroup
$C_F^1 := \ker(\lvert \cdot \rvert_F : C_F \to \mathbb R_{>0})$ `[Tate1967]`, `[RamakrishnanValenza1999]`
[Expository]. Choosing a splitting of $\lvert \cdot \rvert_F$ identifies
$$C_F \cong C_F^1 \times \mathbb R_{>0},$$
so unitary continuous characters $\chi : C_F^1 \to S^1$ extend canonically to $C_F$, and arbitrary
quasi-characters of $C_F$ have the form $\chi \cdot \lvert \cdot \rvert_F^z$ for $z \in \mathbb C$
(`[Hecke1920]`, `[Tate1967]`).

In Tate's 1950 thesis `[Tate1967]`, one starts with a Schwartz–Bruhat function $f \in \mathcal S(\mathbb A_F)$
and forms its idelic Mellin transform (zeta integral) along $g \in \mathbb A_F^\times$:
$$Z(f, \chi \lvert \cdot \rvert_F^s) := \int_{\mathbb A_F^\times} f(g)\,\chi(g)\,\lvert g \rvert_F^s\,d^\times g
\qquad (\Re s > 1).$$
On factorizable functions $f = \otimes_v f_v$, the integral factors into local Euler factors
$\prod_v Z_v(f_v, \chi_v \lvert \cdot \rvert_v^s) = \Lambda(s, \chi) \cdot E_f(s, \chi)$, where
$\Lambda(s, \chi)$ is the completed Hecke $L$-function (including $\Gamma$-factors at $v \mid \infty$)
and $E_f(s, \chi)$ is entire! How did Tate prove meromorphic continuation and the functional equation
$\Lambda(s, \chi) = \Lambda(1 - s, \overline{\chi})$? By folding the integral over $\mathbb A_F^\times / F^\times = C_F$
and applying **adelic Poisson summation** $\sum_{\xi \in F} f(g\xi) = \lvert g \rvert_F^{-1} \sum_{\xi \in F} \widehat{f}(g^{-1}\xi)$:
if $f$ lies in the **polar hyperplane intersection**
$$\mathcal S_0(\mathbb A_F) := \bigl\{f \in \mathcal S(\mathbb A_F) : f(0) = 0 \text{ and } \widehat{f}(0) = 0\bigr\}$$
(`Definition 2.2.4.4`, [Paper; Masullo p. 91]), both boundary terms $\xi = 0$ disappear! Then the
folded sum on $C_F$,
$$\Phi_F(f)(g) := \sum_{\xi \in F^\times} f(g\xi) \qquad (g \in C_F),$$
decays **faster than every power of $\lvert g \rvert_F$ both as $\lvert g \rvert_F \to \infty$ and as
$\lvert g \rvert_F \to 0^+$** (`Lemma 2.2.2.1`, `Theorem 2.2.3.2`, and `Theorem 2.2.3.4`, [Paper; Masullo pp. 77,
82–83]), so its shifted Mellin transform along the critical line $\Re z = \frac{1}{2}$ (`s` centered
at $0$),
$$\mathcal M\bigl(\lvert \cdot \rvert_F^{1/2} \Phi_F(f)\bigr)(\chi, s)
= \int_{C_F} \lvert g \rvert_F^{1/2}\,\Phi_F(f)(g)\,\chi(g)\,\lvert g \rvert_F^s\,d\mu(g)
= Z\bigl(f, \chi \lvert \cdot \rvert_F^{s + 1/2}\bigr),$$
is an **entire function of $s \in \mathbb C$** that **vanishes at $s_0$ whenever
$\Lambda(s_0 + \tfrac{1}{2}, \chi) = 0$** (to at least the multiplicity $N(s_0 + \tfrac{1}{2}, \chi)$
of the zero of $\Lambda$)!

Now look at the quotient idea that launches spectral approaches to RH (`[Deninger1993]`, `[Connes1999]`,
`[Meyer2005]`, and Masullo `§1.2.1`, [Paper; Masullo pp. 13–15]) [Expository]:

- Inside the space $\mathcal S_E(C_F)$ of smooth functions on $C_F$ of rapid ("exponential/Gaussian")
  decay at both ends $\lvert g \rvert_F \to 0^+$ and $\lvert g \rvert_F \to \infty$, Mellin transforms
  are arbitrary entire functions of rapid vertical decay in strips (denoted $AS(\mathbb C)$ on each
  $\chi$-sector).
- The subspace of functions coming from $\lvert \cdot \rvert_F^{1/2}\Phi_F(\mathcal S_0(\mathbb A_F))$
  consists — on the Mellin side — **precisely of those entire functions divisible by the completed (or
  $S$-stripped) $L$-function $L(s + \tfrac{1}{2}, \chi)$**!
- Therefore, in the **quotient space**
  $$\mathcal H_F \;:=\; \mathcal S_E(C_F) \,\Big/\, \overline{\lvert \cdot \rvert_F^{1/2}\,\Phi_F\bigl(\mathcal S_0(\mathbb A_F)\bigr)},$$
  every non-zero of $L(s + \tfrac{1}{2}, \chi)$ is **killed**, while every zero
  $\rho = \tfrac{1}{2} + s_0$ of multiplicity $N(\rho)$ survives as an $N(\rho)$-dimensional
  Jordan block of the $C_F$-translation action, spanned by the generalized eigenmodes
  $\chi(g)\,\lvert g \rvert_F^{s_0}\,(\log \lvert g \rvert_F)^m$ for $0 \le m < N(\rho)$!

### 14.1.2 Why Weil/Connes need positivity, whereas Masullo tries to filter by strips

Pause and ask the classic skeptic's question (`[Weil1952]`, `[Selberg1956]`, `[Bombieri2000]`)
[Expository]: *if $\mathcal H_F$ already realizes the zeros of $L(s, \chi)$ as the spectrum of $C_F$
acting on a quotient vector space, why didn't Tate's thesis prove the Riemann Hypothesis in 1950?*

Because $\mathcal S_E(C_F)$ is a **Fréchet space**, not a Hilbert space! On $\mathcal S_E(C_F)$,
computing the trace of a convolution operator $A(\varphi) = \int_{C_F} \varphi(g)\,\rho(g)\,d\mu(g)$
($\varphi \in C_c^\infty(C_F)$) merely reproduces **Weil's classical explicit formula** (`[Weil1952]`;
`Theorem B.4.4.7`, [Paper; Masullo p. 623]):
$$\sum_{\rho} \widehat{\varphi}\bigl(\rho - \tfrac{1}{2}\bigr)
\;=\; \text{(archimedean + prime-power geometric terms of }\varphi\text{)},$$
in which **every** nontrivial zero $\rho \in \{\,0 < \Re \rho < 1\,\}$ — whether on $\Re \rho = \frac{1}{2}$
or off it! — contributes cleanly to the left-hand side! Look at the two classic ways mathematicians
have tried to force $\Re \rho = \frac{1}{2}$ out of that identity [Expository]:

1. **The Weil–Connes positivity route (`[Weil1952]`, `[Connes1999]`, `[Meyer2005]`):** Complete the
   space in a **single $L^2$ Hilbert norm on the critical line** ($\Re s = 0$, i.e. $\Re \rho = \frac{1}{2}$),
   or pass to an absorptive/virtual representation `[Meyer2005]`. In Connes's noncommutative-geometric
   trace formula `[Connes1999]`, restricting to the $L^2$ Hilbert space *automatically* discards off-line
   zeros from the Hilbert spectrum (yielding an unconditional trace formula for the **critical-line
   zeros alone**!), **provided** one switches from a quotient to a subspace/cutoff limit — at the
   price that proving *all* zeros were captured becomes equivalent to establishing **Weil positivity**
   $W(\varphi \ast \varphi^\ast) \ge 0$!
2. **Masullo's strip-completion route (`§1.1.3`, `§1.4.6`, `§1.4.8`, [Paper; Masullo pp. 11–12, 30–31]):**
   Masullo explicitly **renounces Weil's positivity criterion** (`§1.4.6`, p. 30: *"Weil's Positivity
   Criterion is not used"*) [Paper; Masullo p. 30]. Instead, for **every** compact interval
   $I = [-\alpha, \alpha] \subset \mathbb R$ ($\alpha \ge 0$) and Sobolev order $s \ge 2[F : \mathbb Q]$,
   he completes $\mathcal S_E(C_F)$ and its quotient $\mathcal H_F$ inside the **strip-weighted
   Hardy–Sobolev Hilbert space** $W_I^{s,2}(C_F)$ (`§1.1.3`, pp. 11–12), whose weight
   $\max\bigl\{\lvert g \rvert_F^{-2\alpha},\, \lvert g \rvert_F^{2\alpha}\bigr\}\,(1 + \lvert \log\lvert g \rvert_F \rvert^2)^{s/2}$
   admits an eigenmode $\chi(g)\lvert g \rvert_F^{z}$ into the continuous dual **if and only if
   $\Re z \in I = [-\alpha, \alpha]$**, i.e., **if and only if the zero $\rho = \tfrac{1}{2} + z$ lies
   in the closed strip $\tfrac{1}{2} - \alpha \le \Re \rho \le \tfrac{1}{2} + \alpha$**!

Now watch the punchline of Masullo's strategy (`§1.4.8`, p. 31, and `Theorem 12.5.1.1`, p. 519)
[Paper; Masullo pp. 31, 519]:

- On the **spectral side** (Chapter 10), computing the trace of $A(\varphi)$ ($\varphi \in D(C_F)$
  vanishing pointwise on the norm-$1$ subgroup $C_F^1$, written $\varphi(C_F^1) = 0$, i.e. radially
  $\varphi(1) = 0$) on the quotient Hilbert/Banach space $W_I^{s,2}\mathcal H_F$ sums **only over zeros in the strip $\Re \rho \in \bigl[\tfrac{1}{2} - \alpha,\, \tfrac{1}{2} + \alpha\bigr]$**!
- On the **geometric side** (Chapters 11–12), Masullo resolves the quotient $\mathcal H_F$ by
  periodic "orbital Schauder bases" indexed by prime ideals $\mathfrak p$ (`Ch. 11`) plus an $S$-local
  residual integral (`§12.4`), and claims (`Theorem 12.5.1.1`, p. 519) that for every $\alpha \in (0, \tfrac{1}{2})$
  (or any compact $I = [-\alpha, \alpha]$), **the geometric trace evaluates to the exact same
  $\alpha$-independent Weil explicit-formula distribution**!
- If that equality held for **every** $\alpha > 0$, then shrinking $\alpha$ from $\frac{1}{2}$ down
  toward $0^+$ could never drop a zero along the way — forcing every zero in $0 < \Re \rho < 1$ to
  lie on $\Re \rho = \frac{1}{2}$!

Even before checking a single lemma, a functional analyst's radar lights up at once: *in a strip
identity where the right-hand side is independent of $\alpha > 0$ and the left-hand side sums over
zeros in $\bigl[\frac{1}{2} - \alpha, \frac{1}{2} + \alpha\bigr]$, 100% of the mathematical difficulty
of GRH has been compressed into two analytical claims — (A) that the convolution operator on the
quotient $W_I^{s,2}\mathcal H_F$ is genuinely nuclear/trace-class with trace equal to the sum over
zeros in $\frac{1}{2} + I$, and (B) that the geometric kernel surgery in $W_I^{s,2}$ commutes with
taking traces without picking up hidden boundary residues from zeros outside $\frac{1}{2} + I$!*

### 14.1.3 Essential distinction: Masullo's $\mathrm{GL}_1$ adelic $\theta$-sum versus Chapter 7's Weil oscillator $\theta$-kernel

Because both routes prominently feature the phrase **"theta function"**, let us prevent a fatal
terminological confusion right away (`notes/proof-map.md`, node `P17`) [Expository]:

| Feature | Alpöge–Claude Chapter 7 $\theta$-kernel | Masullo Chapter 2 "adelic $\theta$-function" |
|---|---|---|
| Underlying group | Reductive dual pair $U(X_{j-1}) \times U(X_j) \subset \mathrm{Sp}_{2N}(\mathbb A_F)$ `[Weil1964]`, `[Howe1979]` | Multiplicative group $\mathrm{GL}_1(\mathbb A_F) = \mathbb A_F^\times$ acting linearly on $\mathbb A_F$ `[Tate1967]` [Paper; Masullo p. 77] |
| Formula | $\Theta_\Phi(g, h) = \sum_{v \in V(F)} \bigl(\omega(g, h)\Phi\bigr)(v)$ where $\omega$ is the **quadratic/Hermitian Weil oscillator representation** | $\Psi_F(f)(g, 0) = \sum_{\xi \in F^\times} f(g\xi)$, a **purely linear multiplicative $F^\times$-orbit sum** (`(2.2.2.1)`, p. 77) |
| Why classical $\sum e^{-\pi n^2 t}$ appears | Because $n \mapsto n^2$ is the **norm form of a rank-$1$ quadratic space**, transformed by $\mathrm{Mp}_2(\mathbb R)$! | Only if one manually plugs a Gaussian $f_\infty(x) = e^{-\pi x^2}$ into $f(t^{1/2}\xi)$ (`t` replaced by $t^{1/2}$); $g \mapsto g\xi$ itself has **no quadratic form** and **no $\mathrm{SL}_2$ modularity**! |
| Role in the proof | Transfers automorphic forms up a chain of $m \asymp \sqrt{x}$ higher-rank unitary groups $U(X_0) \to \cdots \to U(X_m)$ (`P7`, `P17`) | Generates the principal divisor submodule $\Phi_F(\mathcal S_0(\mathbb A_F)) \subset \mathcal S_E(C_F)$ whose Mellin transform carries $L(s + \tfrac{1}{2}, \chi)$ (`Chs. 2–3`) |

---

## 14.2 Worked examples

Let us make every piece of Masullo's machinery completely concrete by computing three worked examples
by hand: (1) an explicit $\mathrm{GL}_1(\mathbb A_{\mathbb Q})$ $\theta$-sum for the odd character
$\chi_{-4}$ together with Masullo's dilated-group toy model $\mathbb R_{>0}/\gamma^{\mathbb Z}$;
(2) a clean analytical model showing how strip-independence of a trace would force zero-freeness via
Masullo's one-sided test family $\varphi_z(t) = t^{-z}\mathbf{1}_{t > 1}$; and (3) a four-line
hand proof of why **Terminology 10.2.1.2(2) (p. 444)** fails on close critical-line zeros [Expository].

### 14.2.1 Hand calculation of $\Psi_{\mathbb Q}(f)(g, 0)$ for $\chi_{-4}$ and the dilated-group toy model $\mathbb R_{>0}/\gamma^{\mathbb Z}$

**Part A: Rational and $2$-adic $\mathrm{GL}_1$ $\theta$-sums (`Lemma 2.2.2.1`, p. 77).** Take
$F = \mathbb Q$, so $\mathbb A_{\mathbb Q} = \mathbb R \times \mathbb A_{\mathbb Q, f}$ and
$$C_{\mathbb Q} = \mathbb A_{\mathbb Q}^\times / \mathbb Q^\times \;\cong\; \mathbb R_{>0} \times \widehat{\mathbb Z}^\times,$$
because every nonzero rational idele $g = (g_\infty, (g_p)_p) \in \mathbb A_{\mathbb Q}^\times$ can be
multiplied by a unique $\xi \in \mathbb Q^\times$ (`|\xi|_\infty = \prod_p |g_p|_p` and appropriate
sign) so that $\xi g = (t, u)$ with $t = \lvert g \rvert_{\mathbb Q} \in \mathbb R_{>0}$ and
$u = (u_p)_p \in \widehat{\mathbb Z}^\times = \prod_p \mathbb Z_p^\times$!

First, test the unramified even Schwartz–Bruhat function
$f_{\mathrm{even}}(x_\infty, x_f) = e^{-\pi x_\infty^2} \prod_p \mathbf{1}_{\mathbb Z_p}(x_p)$ at
$g = (t, 1) \in \mathbb R_{>0} \times \widehat{\mathbb Z}^\times$: a nonzero rational $\xi \in \mathbb Q^\times$
satisfies $u_p \xi = \xi \in \mathbb Z_p$ for every prime $p$ if and only if $\xi = n \in \mathbb Z \setminus \{0\}$,
giving
$$\Psi_{\mathbb Q}(f_{\mathrm{even}})\bigl((t, 1), 0\bigr)
= \sum_{n \in \mathbb Z \setminus \{0\}} e^{-\pi (t n)^2}
= 2 \sum_{n = 1}^\infty e^{-\pi n^2 t^2} = \vartheta(t^2) - 1.$$
Look at why $n^2$ appeared in the exponent: **only because we chose $f_\infty(x_\infty) = e^{-\pi x_\infty^2}$!**
If instead we pick the non-Gaussian Schwartz function $f_\infty(x_\infty) = (1 - 2\pi x_\infty^2)e^{-\pi x_\infty^2}$
(satisfying $f_\infty(0) = 1 \neq 0$, or better, the polar-free difference $f_1(x_\infty) = x_\infty^2 e^{-\pi x_\infty^2} - \frac{1}{2\pi}\widehat{\dots}$),
$\Psi_{\mathbb Q}(f)\bigl((t, 1), 0\bigr) = \sum_{n \neq 0} f_\infty(t n)$ scales $n$ **linearly**
as $t n$, with Mellin transform $\int_0^\infty t^s \bigl(\sum_{n \ge 1} f_\infty(t n)\bigr)\frac{dt}{t} = \zeta(s) \int_0^\infty t^s f_\infty(t)\frac{dt}{t}$!

Even cleaner, take the odd Dirichlet character $\chi_{-4} \bmod 4$ ($\chi_{-4}(1) = 1$, $\chi_{-4}(3) = -1$),
viewed as a continuous character of $\widehat{\mathbb Z}^\times \twoheadrightarrow (\mathbb Z/4\mathbb Z)^\times$
via its $2$-adic component $\chi_2 : \mathbb Z_2^\times \to \{\pm 1\}$ (`\chi_2(1 + 4\mathbb Z_2) = +1`,
`\chi_2(3 + 4\mathbb Z_2) = -1`). Choose the factorizable Schwartz–Bruhat function
$$f_{\chi_{-4}}(x_\infty, (x_p)_p) := x_\infty e^{-\pi x_\infty^2} \cdot
\bigl(\mathbf{1}_{1 + 4\mathbb Z_2}(x_2) - \mathbf{1}_{3 + 4\mathbb Z_2}(x_2)\bigr) \cdot
\prod_{p \ge 3} \mathbf{1}_{\mathbb Z_p}(x_p).$$
Check three facts by hand:

1. **Automatic membership in $\mathcal S_0(\mathbb A_{\mathbb Q})$ (`Def. 2.2.4.4`, p. 91):** At
   $x = 0$, $f_\infty(0) = 0 \cdot e^0 = 0$, and on the Fourier side $f_\infty$ is odd so
   $\widehat{f}_\infty(0) = \int_{\mathbb R} x e^{-\pi x^2}\,dx = 0$ (and at $p = 2$,
   $\int_{\mathbb Z_2} (\mathbf{1}_{1+4\mathbb Z_2} - \mathbf{1}_{3+4\mathbb Z_2})\,dx_2 = \frac{1}{4} - \frac{1}{4} = 0$
   too!). Thus **no pole-killing subtraction at $0$ or $\widehat{0}$ is needed** when $\chi$ is nontrivial!
2. **Evaluation of $\Phi_{\mathbb Q}(f_{\chi_{-4}})(t, u)$ on $C_{\mathbb Q} \cong \mathbb R_{>0} \times \widehat{\mathbb Z}^\times$:**
   For $(t, u) \in \mathbb R_{>0} \times \widehat{\mathbb Z}^\times$, a rational $\xi \in \mathbb Q^\times$
   has $u_p \xi \in \mathbb Z_p$ for all $p \ge 3$ and $u_2 \xi \in \mathbb Z_2^\times$ if and only if
   $\xi = n \in \mathbb Z$ is an **odd integer**! Moreover, since $\mathrm{sgn}(n)\cdot n = \lvert n \rvert$
   and $\chi_2(-1) = -1 = \mathrm{sgn}(-1)$, pairing positive and negative odd integers $n = \pm(2k+1)$
   gives
   $$\Phi_{\mathbb Q}(f_{\chi_{-4}})(t, u)
   = \sum_{\substack{n \in \mathbb Z \\ n\text{ odd}}} (t n) e^{-\pi t^2 n^2} \chi_2(u_2 n)
   = 2\,\chi_2(u_2) \sum_{k = 0}^\infty (-1)^k (2k + 1)\,t\,e^{-\pi (2k + 1)^2 t^2}!$$
3. **Critical-line Mellin transform (`§1.2.1`, p. 13):** Multiply by $\lvert g \rvert_{\mathbb Q}^{1/2} = t^{1/2}$
   and integrate against $\overline{\chi_2(u_2)}\,t^s\,\frac{dt}{t}\,du$:
   $$\int_{C_{\mathbb Q}} t^{1/2}\,\Phi_{\mathbb Q}(f_{\chi_{-4}})(t, u)\,\overline{\chi_2(u_2)}\,t^s\,\frac{dt}{t}\,du
   = 2 \sum_{k = 0}^\infty \frac{(-1)^k}{(2k + 1)^{s + 1/2}} \int_0^\infty w^{s + 3/2} e^{-\pi w^2}\,\frac{dw}{w}
   = \pi^{-(s + 3/2)/2}\,\Gamma\Bigl(\frac{s + 3/2}{2}\Bigr)\,L\Bigl(s + \tfrac{1}{2},\, \chi_{-4}\Bigr)!$$
   Since $\Gamma\bigl(\frac{s + 3/2}{2}\bigr)$ has **no zeros anywhere in $\mathbb C$** and no poles on
   $\Re s > -\frac{3}{2}$, the zeros of this Mellin transform in the strip $-\frac{1}{2} < \Re s < \frac{1}{2}$
   are **with exact multiplicity** the nontrivial zeros of $L(s + \tfrac{1}{2}, \chi_{-4})$!

**Part B: Masullo's dilated-group toy model $G = \mathbb R_{>0} / \gamma^{\mathbb Z}$ (`§1.2.8`, pp. 16–17, and `Ch. 4`, pp. 155–220).**
Where do Masullo's "orbital Schauder bases" and vanishing prime-shell traces (`Theorem 11.3.2.1`, p. 495)
come from? Fix a prime $p$ (so $\gamma = p > 1$), and look at a single multiplicative periodic quotient
$G_p := \mathbb R_{>0} / p^{\mathbb Z} \cong \mathbb R / (\log p)\mathbb Z$ under $u = \log t$
[Paper; Masullo pp. 16–17] [Expository]!

On the circle $\mathbb R / (\log p)\mathbb Z$ of circumference $\log p$:

- The characters $\mathbf{e}_m(t) := t^{2\pi i m / \log p} = e^{2\pi i m u / \log p}$ ($m \in \mathbb Z$)
  form an orthogonal basis of $L^2(G_p, \frac{dt}{t\log p})$ and an unconditional Schauder basis of
  $C^\infty(G_p)$. Notice what those exponents $s_m = \frac{2\pi i m}{\log p}$ are: **they are the
  exact poles of the local Euler factor $(1 - p^{-s})^{-1}$!**
- Now take any smooth compactly supported test function $\varphi \in C_c^\infty(\mathbb R_{>0})$
  supported **strictly inside the open fundamental interval $(1, p)$** (so $\varphi(p^k) = 0$ for
  **every** $k \in \mathbb Z$, matching Masullo's shell-indentation condition around the identity!),
  and let $A_p(\varphi)$ act on $L^2(G_p)$ by convolution $(A_p(\varphi)\psi)(t) = \int_0^\infty \varphi(y)\,\psi(t/y)\,\frac{dy}{y}$.
- Each basis mode $\mathbf{e}_m$ is an eigenvector of $A_p(\varphi)$ with eigenvalue
  $\lambda_m = \int_0^\infty \varphi(y)\,y^{-2\pi i m / \log p}\,\frac{dy}{y} = \widehat{\Phi}\bigl(\frac{m}{\log p}\bigr)$
  (where $\Phi(u) := \varphi(e^u)$ is supported strictly inside $(0, \log p)$!). By the **classical
  Poisson summation formula** on $\mathbb R$:
  $$\operatorname{Tr}_{L^2(G_p)}\bigl(A_p(\varphi)\bigr)
  = \sum_{m \in \mathbb Z} \lambda_m
  = (\log p) \sum_{k \in \mathbb Z} \Phi(k \log p)
  = (\log p) \sum_{k \in \mathbb Z} \varphi(p^k) \;=\; 0!$$
  And what if $\varphi$ is supported on $(1, \infty)$ without vanishing at $p^k$ ($k \ge 1$)? Then
  $(\log p)\sum_{k \ge 1} \varphi(p^k)$ is the **exact prime-power sum at $p$ in Weil's explicit
  formula**! In Chapter 11 (`pp. 475–496`), Masullo tries to lift this one-prime circle calculation
  simultaneously across all primes $\mathfrak p$ of $F$!

### 14.2.2 Functional-analytic strip model: why $\alpha$-independence of the geometric side carries 100% of GRH

Suppose someone hands you the statement of **Main Theorem 12.5.1.1** ([Paper; Masullo pp. 519–520]):
for a fixed unitary character $\chi$ of $C_{\mathbb Q}^1$ (say $\chi = \chi_{-4}$, so $L(s, \chi_{-4})$
is entire and $\delta(\chi) = 0$), every compact symmetric strip $I = [-\alpha, \alpha]$ ($\alpha > 0$),
and every smooth compactly supported radial test function $\varphi \in C_c^\infty(\mathbb R_{>0})$
satisfying **pointwise vanishing at the identity shell $\varphi(1) = 0$** (the radial specialization of
$\varphi(C_F^1) = 0$, i.e. $\varphi\rvert_{C_F^1} \equiv 0$; [Paper; Masullo pp. 28, 30, 35, 514, 519]),
$$\sum_{\substack{\rho :\, \Lambda(\rho, \chi) = 0 \\ \lvert \Re \rho - 1/2 \rvert \le \alpha}}
N(\rho)\,\mathcal M(\varphi^\vee)\bigl(\rho - \tfrac{1}{2}\bigr)
\;=\; \mathcal W_{\mathrm{geom}}(\varphi),$$
where $\mathcal M(\psi)(s) = \int_0^\infty \psi(t)\,t^s\,\frac{dt}{t}$, $\varphi^\vee(t) = \varphi(t^{-1})$,
and **$\mathcal W_{\mathrm{geom}}(\varphi)$ does not depend on $\alpha$** (`§1.4.2–1.4.5`, [Paper;
Masullo pp. 28–30]) [Expository]!

Let us check by hand why **that single $\alpha$-independence assertion immediately implies GRH for
$L(s, \chi)$**! Suppose toward a contradiction that $\Lambda(s, \chi)$ had an off-line zero
$\rho_0 = \frac{1}{2} + \beta_0 + i\gamma_0$ with $0 < \beta_0 < \frac{1}{2}$. Pick two strip widths
$0 < \alpha_1 < \beta_0 < \alpha_2 < \frac{1}{2}$ such that no zero of $\Lambda(s, \chi)$ lies on the
boundary lines $\Re s = \frac{1}{2} \pm \alpha_1$ or $\Re s = \frac{1}{2} \pm \alpha_2$. Subtracting
the purported trace identity at $I_1 = [-\alpha_1, \alpha_1]$ from the one at $I_2 = [-\alpha_2, \alpha_2]$
**cancels $\mathcal W_{\mathrm{geom}}(\varphi)$ identically** ($\mathcal W_{\mathrm{geom}} - \mathcal W_{\mathrm{geom}} = 0$!)
and leaves
$$\sum_{\substack{\rho :\, \Lambda(\rho, \chi) = 0 \\ \alpha_1 < \lvert \Re \rho - 1/2 \rvert \le \alpha_2}}
N(\rho)\,\int_0^\infty \varphi(t)\,t^{1/2 - \rho}\,\frac{dt}{t} \;=\; 0$$
for **every** $\varphi \in C_c^\infty(\mathbb R_{>0})$ satisfying $\varphi(1) = 0$!

Now plug in Masullo's one-sided smooth cutoff family (`§1.4.2`, [Paper; Masullo pp. 28–29])
**or** an explicitly zero-mean radial difference kernel [Expository]:
- **Masullo's one-sided cutoff family (`pp. 28–29`):** Because $\varphi(1) = 0$ is a **pointwise**
  condition at $t = 1$ (needed on `p. 514` `(12.4.1.3)` to annihilate the divergent diagonal term
  $\varphi(1)\log(\lambda\lambda')$), any smooth cutoff $\varphi_{R, \varepsilon, z}(t) := \chi_{R,\varepsilon}(t)\,(t^{-z}\mathbf{1}_{t > 1} * \rho_\varepsilon)(t)$
  supported strictly inside $(1 + \varepsilon, R) \subset (1, \infty)$ satisfies $\varphi_{R,\varepsilon,z}(1) = 0$
  **identically**! Letting $R \to \infty$ for $\Re z > \alpha_2$ (justified on the finite vertical strip
  $\alpha_1 < \lvert \Re\rho - \frac{1}{2} \rvert \le \alpha_2$ by rapid vertical decay of
  $\widehat{\rho}_\varepsilon$ and $N(T+1) - N(T) = O(\log(\lvert T \rvert + 2))$) evaluates
  $\int_1^\infty t^{-z} t^{1/2 - \rho}\frac{dt}{t} = \frac{1}{z - (1/2 - \rho)}$, giving
  $$F(z) \;:=\; \sum_{\alpha_1 < \lvert \Re \rho - 1/2 \rvert \le \alpha_2} \frac{N(\rho)\,\widehat{\rho}_\varepsilon(\rho - \tfrac{1}{2})}{z - (1/2 - \rho)} \;=\; 0 \qquad (\forall\,\Re z > \alpha_2)!$$
- *(Sanity check — even under an added zero-mean constraint $\int_0^\infty \psi(t)\frac{dt}{t} = 0$):*
  If one further restricts to test functions of **zero multiplicative integral** on $\mathbb R_{>0}$,
  one replaces $t^{-z}\mathbf{1}_{t > 1}$ by the genuinely zero-mean difference
  $$\psi_z^{\mathrm{zm}}(t) \;:=\; \Bigl(t^{-z} - \frac{1}{z}\,t^{-1}\Bigr)\,\mathbf{1}_{t > 1}
  \qquad \Bigl(\int_1^\infty \psi_z^{\mathrm{zm}}(t)\,\frac{dt}{t} = \frac{1}{z} - \frac{1}{z} = 0\text{ for }\Re z > 0\Bigr),$$
  supported in $(1, \infty)$ after one-sided smoothing on $(1 + \varepsilon, R)$ with zero mean preserved;
  since $\int_1^\infty t^{-1} t^{1/2 - \rho}\frac{dt}{t} = \frac{1}{1 - (1/2 - \rho)}$ for
  $\lvert \Re\rho - \frac{1}{2} \rvert < \frac{1}{2} < 1$, the resulting identity is
  $$F_{\mathrm{zm}}(z) \;:=\; \sum_{\alpha_1 < \lvert \Re \rho - 1/2 \rvert \le \alpha_2} N(\rho)\,\widehat{\rho}_\varepsilon\bigl(\rho - \tfrac{1}{2}\bigr)\Bigl(\frac{1}{z - (1/2 - \rho)} - \frac{1}{z\bigl(1 - (1/2 - \rho)\bigr)}\Bigr) \;=\; 0 \qquad (\forall\,\Re z > \alpha_2)!$$
Look at $F(z)$ (or $F_{\mathrm{zm}}(z)$ for $z \neq 0$): it is meromorphic on $\mathbb C$ with simple
poles at $z = \frac{1}{2} - \rho \neq 0$ and vanishes identically on the half-plane $\Re z > \alpha_2$.
By **analytic continuation**, $F(z) \equiv 0$ (and $F_{\mathrm{zm}}(z) \equiv 0$) on $\mathbb C$, so its
residue at $z_1 = \beta_0 - i\gamma_0 \neq 0$ (corresponding to the reflected zero
$1 - \overline{\rho}_0 = \frac{1}{2} - \beta_0 + i\gamma_0$, where $z_1 - (\frac{1}{2} - (1 - \overline{\rho}_0)) = 0$)
must vanish:
$$N(1 - \overline{\rho}_0)\,\widehat{\rho}_\varepsilon(-\beta_0 + i\gamma_0) = 0.$$
Choosing $\varepsilon > 0$ small enough that $\widehat{\rho}_\varepsilon(-\beta_0 + i\gamma_0) \neq 0$
forces $N(1 - \overline{\rho}_0) = N(\rho_0) = 0$, contradiction! (Indeed, by the evening of 20
November, David Loeffler reported formalizing in Lean 4 that RH follows from Masullo's stated
`Theorem 12.5.1.1` `[Community]`.)

And **why** did that proof feel "too easy"? Because **subtracting $I_1$ from $I_2$ assumed that
both sides of Theorem 12.5.1.1 exist and agree with the same $\mathcal W_{\mathrm{geom}}(\varphi)$!**
In reality, changing the space from $W_{I_2}^{s,2}$ to $W_{I_1}^{s,2}$ changes the topology in which
the quotient $\mathcal H_F$ is completed; if an off-line zero $\rho_0$ existed between $I_1$ and $I_2$,
shifting the contour of a Mellin trace from $\Re s = \alpha_2$ to $\Re s = \alpha_1$ would cross the
pole at $\rho_0 - \frac{1}{2}$ and **change the geometric integral by that exact residue** — unless one
has rigorously proved both spectral nuclearity on $W_I^{s,2}\mathcal H_F$ and strip-invariance of the
geometric trace!

### 14.2.3 Four-line hand proof of biorthogonal blow-up on close zeros (refuting Terminology 10.2.1.2(2), p. 444)

Let us now verify by hand the exact functional-analytic error on **p. 444** and **p. 451** of
Masullo's draft (`chapters/02-the-story-so-far.md`, `[Community]`) [Expository].

On **p. 444** (`Terminology 10.2.1.2`, [Paper; Masullo p. 444]), Masullo considers a Markushevich
basis $\{x_m\}_{m \in M}$ with biorthogonal dual functionals $\{f_m\}_{m \in M} \subset E_\beta'$
($f_m(x_n) = \delta_{m,n}$). After defining $\{x_m\}$ to be *normalized* if $\{x_m\}$ is bounded in $E$
and bounded away from $0$, item `(2)` asserts verbatim that *if $\{x_m\}$ is normalized, then
$\{f_m\} \subset E_\beta'$ is also normalized (in particular, **uniformly bounded in norm**)* — and on
**p. 451 after `(10.3.1.18)`** (`Theorem 10.3.1.1`, [Paper; Masullo p. 451]) and **p. 463 at
`(10.4.2.24)`** ([Paper; Masullo p. 463]), the proof invokes that uniform bound $\lVert \psi_{\chi, t, m} \rVert \le C$
across all critical-line (or strip) zeros $\rho = \frac{1}{2} + it$ to make the nuclear series
$\sum_\rho \lvert \widehat{\varphi}(\rho - \frac{1}{2}) \rvert\,\lVert \eta_\rho \rVert \cdot \lVert \psi_\rho \rVert$
converge!

Why is `Terminology 10.2.1.2(2)` false even in a $2$-dimensional Euclidean plane $\mathbb C^2$? Take
$x_1 = (1, 0)$ and $x_2 = (\cos\theta,\, \sin\theta)$ for a small angle $\theta \in (0, \frac{\pi}{2})$.
Both vectors have **exact unit norm** $\lVert x_1 \rVert = \lVert x_2 \rVert = 1$ (bounded and bounded
away from $0$!), yet their unique biorthogonal dual vectors in $\mathbb C^2$ are
$$f_1 = \bigl(1,\, -\cot\theta\bigr), \qquad f_2 = \bigl(0,\, \csc\theta\bigr),
\qquad\text{so}\qquad
\lVert x_2 \rVert \cdot \lVert f_2 \rVert = \frac{1}{\sin\theta} \;\xrightarrow{\;\theta \to 0^+\;}\; +\infty!$$

Now carry out the **exact same calculation** directly inside Masullo's $0$-line Sobolev dual space
$W_{\{0\}}^{-s, 2}(\mathbb R_{>0})$! Watch Masullo's exponent convention carefully (`§1.1.3` p. 11,
`Definition 9.1.1.1` `(9.1.1.3)` p. 396 — *"related to our $s$ by doubling"* — and `Proposition 10.2.1.3`
p. 443, [Paper; Masullo pp. 11, 396, 443]): under the logarithmic coordinate $u = \log t \in \mathbb R$
($\frac{dt}{t} = du$), Masullo's **squared** $W_{\{0\}}^{-s,2}$ norm integrates against **`(1 + u^2)^{-s/2}`**
(matching standard Sobolev space $H^{-s/2}(\mathbb R)$, convergent for **$s > 1$**!), so the dual
eigenmode $t \mapsto t^{it}$ corresponds in unweighted $L^2(\mathbb R)$ to
$$\eta_t(u) \;:=\; e^{i t u}\,(1 + u^2)^{-s/4} \;\in\; L^2(\mathbb R) \qquad (s > 1).$$
Let us check **both** Masullo's minimal degree $s = 2[\mathbb Q : \mathbb Q] = 2$ and the smooth-derivative
regime $s > 3$ by hand [Expository]:

1. **Exact Gram-overlap blow-up at $s = 2$ ($s > 1$):** At $s = 2$, $(1 + u^2)^{-s/2} = (1 + u^2)^{-1}$,
   so $\lVert \eta_t \rVert_{-2, 2}^2 = \int_{-\infty}^\infty \frac{du}{1 + u^2} = \pi$ (whereas
   $\int_{-\infty}^\infty \frac{u^2\,du}{1 + u^2} = +\infty$), and for any two critical-line zeros
   $\frac{1}{2} + i t_1, \frac{1}{2} + i t_2$ ($\Delta t := t_2 - t_1 > 0$) residue calculus at $u = i$
   gives $\langle \eta_{t_1}, \eta_{t_2} \rangle_{-2,2} = \int_{-\infty}^\infty \frac{e^{-i\Delta t\,u}}{1 + u^2}\,du = \pi\,e^{-\Delta t}$!
   By the two-vector Gram bound of Section 14.2.1 with $\lvert \cos\theta \rvert = e^{-\Delta t}$, any
   biorthogonal functional $\psi_{t_2}$ satisfies
   $$\lVert \eta_{t_2} \rVert_{-2, 2} \cdot \lVert \psi_{t_2} \rVert_{2, 2}
   \;\ge\; \frac{1}{\sqrt{1 - e^{-2\Delta t}}} \;\sim\; \frac{1}{\sqrt{2\,\Delta t}} \;\longrightarrow\; +\infty \qquad (\Delta t \to 0^+)!$$
2. **Universal derivative bound for every $s > 3$:** For any $s > 3$, both $\eta_t$ and
   $\partial_t \eta_t(u) = i u\,e^{i t u}(1 + u^2)^{-s/4}$ lie in $L^2(\mathbb R)$, and Euler's Beta
   integral ($u = \tan\theta$, $du = \sec^2\theta\,d\theta$) gives:
   $$\lVert \eta_t \rVert_{-s,2}^2 = \int_{-\infty}^\infty \frac{du}{(1 + u^2)^{s/2}}
   = \frac{\sqrt{\pi}\,\Gamma\bigl(\tfrac{s - 1}{2}\bigr)}{\Gamma\bigl(\tfrac{s}{2}\bigr)},
   \qquad
   \bigl\lVert \partial_t \eta_t \bigr\rVert_{-s,2}^2 = \int_{-\infty}^\infty \frac{u^2\,du}{(1 + u^2)^{s/2}}
   = \frac{\sqrt{\pi}\,\Gamma\bigl(\tfrac{s - 3}{2}\bigr)}{2\,\Gamma\bigl(\tfrac{s}{2}\bigr)}
   = \frac{\lVert \eta_t \rVert_{-s,2}^2}{s - 3}!$$
   Pause to admire that exact identity: **for every $s > 3$ and $t \in \mathbb R$, $\lVert \eta_t \rVert_{-s,2}$
   is independent of $t$ and $\lVert \partial_t \eta_t \rVert_{-s,2} = \frac{\lVert \eta_t \rVert_{-s,2}}{\sqrt{s - 3}}$!**
   (At $s = 4$, $(1 + u^2)^{-s/2} = (1 + u^2)^{-2}$, $\int_{-\infty}^\infty \frac{du}{(1+u^2)^2} = \frac{\pi}{2} = \int_{-\infty}^\infty \frac{u^2\,du}{(1+u^2)^2}$,
   and $\sqrt{s - 3} = \sqrt{4 - 3} = 1$!)

Now let $\frac{1}{2} + i t_1$ and $\frac{1}{2} + i t_2$ ($t_1 < t_2$, spacing $\Delta t := t_2 - t_1 > 0$)
be **any two distinct simple critical-line zeros of $\zeta(s)$**, and for $s > 3$ let $\psi_{t_2}$ be
**any** continuous linear functional on the quotient Hilbert space biorthogonal to the zero modes
($\langle \psi_{t_2}, \eta_{t_2} \rangle = 1$ and $\langle \psi_{t_2}, \eta_{t_1} \rangle = 0$). By
Cauchy–Schwarz and $\eta_{t_2} - \eta_{t_1} = \int_{t_1}^{t_2} \partial_t \eta_\tau\,d\tau$:
$$1 = \bigl\lvert \langle \psi_{t_2},\, \eta_{t_2} - \eta_{t_1} \rangle \bigr\rvert
\le \lVert \psi_{t_2} \rVert_{s,2} \int_{t_1}^{t_2} \bigl\lVert \partial_t \eta_\tau \bigr\rVert_{-s,2}\,d\tau
= \frac{\Delta t}{\sqrt{s - 3}}\,\lVert \eta_{t_2} \rVert_{-s,2}\,\lVert \psi_{t_2} \rVert_{s,2},$$
which rearranges in one line to:
$$\lVert \eta_{t_2} \rVert_{-s,2} \cdot \lVert \psi_{t_2} \rVert_{s,2} \;\ge\; \frac{\sqrt{s - 3}}{t_2 - t_1}!$$
Look at what happens as $T \to \infty$: by the Riemann–von Mangoldt formula and Selberg's positive-proportion
theorem (`[Selberg1956]` / classical critical-line zero counting), $\zeta(\tfrac{1}{2} + it)$ has
$\gg T \log T$ critical-line zeros on $[0, T]$, so by the pigeonhole principle infinitely many pairs of
adjacent critical-line zeros satisfy $\Delta t = t_{k+1} - t_k \ll \frac{1}{\log T} \to 0$! (Even at
low height, real ball-arithmetic isolation of close $\zeta$-zeros with $\Delta \gamma \approx 0.0377$
already forces the norm product above $20.4$ in Masullo's exact $s = 4$ norm, closely matching our
one-line $L^2(\mathbb R)$ bound $\frac{\sqrt{4 - 3}}{0.0377} \approx \mathbf{26.5}$; see
`chapters/02-the-story-so-far.md` `[Community]`.) Hence **no finite constant $C$ can ever bound
$\lVert \eta_\rho \rVert \cdot \lVert \psi_\rho \rVert$ across all zeros of $\zeta(s)$**!

---

## 14.3 Exact definitions from Masullo's manuscript

We now record the precise objects defined across Chapters 1–13 of *The Music of the Primes*, citing
Masullo's exact section and printed page numbers `[Paper; Masullo p. …]`.

### 14.3.1 Adelic $\theta$-sums, polar hyperplanes, and the Fundamental Divisor Exact Sequence (`Chs. 1–3`)

**Definition 14.1 (Adelic $\theta$-operator, polar hyperplanes, and the quotient $\mathcal H_F$, `§1.2.1` pp. 13–15, `Lemma 2.2.2.1` p. 77, `Def. 2.2.4.4` p. 91).**
Let $F$ be a number field with adele ring $\mathbb A_F$, idele class group $C_F = \mathrm{GL}_1(\mathbb A_F)/F^\times$,
norm-one subgroup $C_F^1$, and character space $\Omega(C_F) := \operatorname{Hom}_{\mathrm{cont}}(C_F, \mathbb C^\times) \cong \widehat{C_F^1} \times \mathbb C$
(writing $c = \chi \lvert \cdot \rvert_F^{\sigma(c) + i t(c)}$ with unitary $\chi \in \widehat{C_F^1}$
and real part $\sigma(c) \in \mathbb R$):

1. **Averaging over $F^\times$-orbits (`Lemma 2.2.2.1`, `(2.2.2.1)`, [Paper; Masullo p. 77], and $\Phi_F$, [Paper; Masullo p. 81]).**
   For $f \in \mathcal S(\mathbb A_F)$, $g \in \mathrm{GL}_1(\mathbb A_F)$, and $x \in \mathbb A_F$, set
   $$\Psi_F(f)(g, x) := \sum_{\xi \in F^\times} f\bigl(g(\xi + x)\bigr),
   \qquad
   \Phi_F(f)(g) := \Psi_F(f)(g, 0) = \sum_{\xi \in F^\times} f(g\xi).$$
   By $F^\times$-invariance in $g$, $\Phi_F(f)$ descends to a continuous function on $C_F$.
2. **Global polar hyperplanes (`Definition 2.2.4.4`, [Paper; Masullo p. 91]).** Set
   $$\mathcal S_0(\mathbb A_F) := \bigl\{f \in \mathcal S(\mathbb A_F) : f(0) = 0 \text{ and } \widehat{f}(0) = 0\bigr\},$$
   and let $H_{0,\mathrm{cont}}(F^\times, \mathcal S_0(\mathbb A_F))$ denote the Hausdorff continuous
   $F^\times$-coinvariant space induced by $\Phi_F\rvert_{\mathcal S_0(\mathbb A_F)}$.
3. **Fundamental Divisor Exact Sequence (`§1.2.1`, `(1.2.1.1)`, [Paper; Masullo pp. 13–14]).** Inside
   the space $\mathcal S_E(C_F)$ of smooth functions on $C_F$ with super-exponential/Gaussian decay in
   $\log\lvert g \rvert_F$, multiplication by $\lvert \cdot \rvert_F^{1/2}$ embeds the image of
   $\Phi_F(\mathcal S_0(\mathbb A_F))$ into $\mathcal S_E(C_F)$, defining the topological quotient
   $\mathcal H_F$ via
   $$0 \longrightarrow \lvert \cdot \rvert_F^{1/2}\,H_{0,\mathrm{cont}}\bigl(F^\times, \mathcal S_0(\mathbb A_F)\bigr)
   \longrightarrow \mathcal S_E(C_F) \longrightarrow \mathcal H_F \longrightarrow 0.$$
   On each $\chi$-isotypic component ($\chi \in \widehat{C_F^1}$), the Mellin transform centered at
   $\frac{1}{2}$ maps this exact sequence to (`§1.2.1`, [Paper; Masullo p. 13]):
   $$0 \longrightarrow \Lambda\bigl(s + \tfrac{1}{2}, \chi\bigr)\,\bigl(s^2 - \tfrac{1}{4}\bigr)^{\delta(\chi)}\mathcal O(\mathbb C) \cap AS(\mathbb C)
   \longrightarrow AS(\mathbb C) \longrightarrow \prod_{z :\, \Lambda(z + 1/2, \chi) = 0} \mathbb C^{N(z + 1/2, \chi)} \longrightarrow 0,$$
   where $\delta(\chi) = 1$ if $\chi\rvert_{C_F^1} = \mathbf{1}$ and $0$ otherwise [Paper; Masullo p. 13].

### 14.3.2 Weil's principal value operators, Structure Theorems I–V, and Polar Multiplicities (`Chs. 3–7`)

To relate the global quotient $\mathcal H_F$ to individual finite primes $\mathfrak p$, Masullo restricts
from $\mathbb A_F$ to $S$-adeles $\mathbb A_{F, S}$ for finite sets of places $S \supset S_\infty$
(`Chs. 5–7`, [Paper; Masullo pp. 221–380]):

**Definition 14.2 (Weil principal value operators and polar multiplicities, `§3.4` p. 143, `§5.2` p. 230, `§5.3` pp. 240, 264, `§7.1` p. 324).**

1. **Weil's Identity (`Theorem 3.4.1.1`, `(3.4.1.6)`, [Paper; Masullo p. 143]) and local transition operators $PV_v$ (`§5.3`, [Paper; Masullo pp. 240, 264]).**
   At an unramified non-Archimedean place $v$ with uniformizer $\pi_v$ and residue cardinality
   $q_v = \lvert \mathcal O_{F_v} / (\pi_v) \rvert$, the difference operator
   $(PV_v f_v)(x_v) := f_v(x_v) - f_v(\pi_v^{-1} x_v)$ multiplies the local Tate zeta integral by
   $(1 - \chi_v(\pi_v) q_v^{-s}) = L_v(s, \chi_v)^{-1}$, stripping the local Euler factor $L_v(s, \chi_v)$
   from $\Lambda(s, \chi)$ when passing from $S \cup \{v\}$ down to $S$ (`Structure Theorems I–V`,
   `Theorem 5.2.1.1` p. 230 through `Ch. 6` p. 296) [Paper; Masullo pp. 230–298].
2. **Polar Multiplicities (`Theorem 7.1.3.2`, [Paper; Masullo p. 324], summarized as `Theorem 1.7.1.1`, [Paper; Masullo p. 35]).**
   For a finite set of places $S \supset S_\infty$, the $S$-incomplete reciprocal Euler product
   $\prod_{v \in S} L_v(s, \chi_v)^{-1}$ (or rather the $S$-local zeta meromorphic family) has poles on
   vertical lines controlled as follows:
   - At any finite place $v \in S_f$, the poles of $L_v(s, \chi_v) = (1 - \chi_v(\pi_v) q_v^{-s})^{-1}$
     lie on $\Re s = 0$ spaced vertically by $\frac{2\pi i}{\log q_v}$. Because **$\log p_1$ and $\log p_2$
     are $\mathbb Q$-linearly independent for distinct rational primes $p_1 \neq p_2$**, at most
     $[F : \mathbb Q]$ finite places $v \in S_f$ (those lying above the **same** rational prime $p$!)
     can ever share a pole at the same non-central point $s_0 \neq 0$, bounding the combined finite-place
     polar multiplicity at any point by $[F : \mathbb Q]$ (and including $S_\infty$ at $s_0 = 0$, below
     $2[F : \mathbb Q]$) [Paper; Masullo pp. 35, 324]!
   - This bound is why Masullo imposes the **Sobolev regularity threshold $s \ge 2[F : \mathbb Q]$** in
     Chapters 10–12 (`Theorem 10.3.1.1` p. 448, `Theorem 12.5.1.1` p. 519, and `§14.1` p. 533): an
     $(m - 1)$-st derivative functional $\delta^{(m-1)}$ on $\mathbb R$ belongs to standard $H^{-\sigma}(\mathbb R)$
     for $\sigma > m - \frac{1}{2}$, i.e., in Masullo's doubled parameter $W^{-s,2}$ ($s = 2\sigma$)
     whenever **$s > 2m - 1$**, so choosing $s \ge 2[F : \mathbb Q]$ accommodates all non-central local
     polar derivatives up to order $[F : \mathbb Q]$!

<a id="hardy-sobolev-strip-setup"></a>

### 14.3.3 Strip-weighted Hardy–Sobolev spaces $W_I^{s,2}(C_F)$ and Spectral Markushevich Bases (`Chs. 9–10`)

**Definition 14.3 (Hardy–Sobolev spaces and spectral bases, `§1.1.3` pp. 11–12, `Def. 9.1.1.1` p. 396, `§9.2` pp. 403–418, `§10.2` pp. 438–447).**
Let $I = [a, b] \subset \mathbb R$ be a compact interval (most importantly the critical line $I = \{0\}$
when $a = b = 0$, or the symmetric strip $I = [-\alpha, \alpha]$ for $\alpha > 0$), and let $s \ge 0$:

1. **Hardy–Sobolev norm on $C_F$ (`§1.1.3`, [Paper; Masullo pp. 11–12], and `§9.2`, [Paper; Masullo pp. 403–414]).**
   Define $W_I^{s,2}(C_F)$ (written $W_I^s(C_F)$ in Chapter 9) as the completion of smooth rapidly
   decaying functions under the weighted Sobolev norm coupled to $\log\lvert g \rvert_F$ (and
   vertical derivatives along $\widehat{C_F^1}$, weighted by $w$ in `Def. 9.1.1.1`, p. 396): on each
   fixed $\chi$-isotypic sector ($\chi \in \widehat{C_F^1}$, identifying $C_F / C_F^1 \cong \mathbb R_{>0}$),
   its norm has the shape [Paper; Masullo pp. 11–12]
   $$\lVert \phi \rVert_{s, I}
   \;:=\; \left(\int_{C_F} \lvert \phi(g) \rvert^2\,\max\bigl\{\lvert g \rvert_F^{2a},\, \lvert g \rvert_F^{2b}\bigr\}\,\bigl(1 + \lvert \log\lvert g \rvert_F \rvert^2\bigr)^{s/2}\,d\mu(g)\right)^{1/2}$$
   (defined on Mellin transforms via Paley–Wiener conditions on the strip $a < \Re z < b$ with $H^{s/2}$
   boundary traces on $\Re z = a$ and $\Re z = b$ in `Theorem 9.2.1.2` p. 404 and `§9.2.2` p. 411; in
   `Proposition 9.2.1.8` `(9.2.1.28)` on p. 409, Masullo pairs $W_I^s(\mathbb R_{>0}) \times W_I^{-s}(\mathbb R_{>0})$
   by inverting the weight $w_{I,s}^{-1}$ without negating $I$).
   Completing the Fundamental Divisor Exact Sequence in this topology produces the Hilbert/Banach
   quotient $W_I^{s,2}\mathcal H_F$ (and character fibers $W_I^{s,2}\mathcal H_F(\chi)$) (`§10.1`,
   [Paper; Masullo pp. 433–437]).
2. **Spectral Markushevich basis (`Proposition 10.2.1.3` p. 443, `Terminology 10.2.1.2` p. 444, `Theorem 10.2.2.1` p. 446).**
   For each character zero $c = \chi \lvert \cdot \rvert_F^{\sigma(c) + i t(c)} \in \Omega(C_F)$ of
   $\Lambda(z, \chi)$ whose real part satisfies $\sigma(c) \in \frac{1}{2} + I$ (i.e.
   $\sigma(c) - \frac{1}{2} \in I$), and each integer $0 \le m < N_s(c)$ (where
   $N_s(c) = \min\bigl\{N(c),\ \lfloor (s - 1)/2 \rfloor + 1\bigr\}$ at `(10.3.1.4)` on `p. 448` is the
   truncated spectral multiplicity allowed by Sobolev parameter $s > 2m + 1$), the dual space $(W_I^{s,2}\mathcal H_F)'$
   contains the generalized eigenfunctional
   $$\eta_{c, m}(g) := \chi(g)\,\lvert g \rvert_F^{\sigma(c) - 1/2 + i t(c)}\,\bigl(\log\lvert g \rvert_F\bigr)^m,$$
   paired with Mellin Taylor-coefficient functionals $\psi_{c, m}$ evaluating derivatives of
   $\mathcal M(\phi) / \Lambda(\cdot + \frac{1}{2}, \chi)$ at $z = \sigma(c) - \frac{1}{2} + i t(c)$
   (`§10.2`, [Paper; Masullo pp. 443–447]).

### 14.3.4 Shell stratification, diagonal smoothening, Main Theorem 12.5.1.1, and placeholder Chapter 13 (`Chs. 11–13`)

**Definition 14.4 (Shell partition, $H$-indentations, and Main Theorem 12.5.1.1, `§11.3.1` pp. 492–494, `§12.1–12.2` pp. 498–513, `§12.5` pp. 519–520, `§13.3` pp. 521–522).**

1. **Divisorial shell stratification (`§11.3.1`, [Paper; Masullo pp. 492–494]).** Masullo partitions
   the non-Archimedean ideles according to the finite set $P_k$ of places where $\lvert g_v \rvert_v \neq 1$
   ("divisorial shells" $\alpha_k = \mathbf{1}_{\mathrm{GL}_1(\mathbb A_F)_{P_k}}$), expressing the
   quotient projection kernel as an alternating inclusion–exclusion sum over prime-power shells (`Ch. 11`)
   plus an $S$-local remainder (`Ch. 12`).
2. **Idelic Lebesgue differentiation and $H$-indentations (`Def. 12.1.1.1` p. 498, `Def. 12.2.1.3` p. 506).**
   Because individual shell kernels have jump discontinuities along norm spheres $\lvert g \rvert_F = N(\mathfrak p)^k$,
   Masullo restricts to test functions $\varphi \in D(C_F)$ satisfying **pointwise vanishing along the
   unit-norm subgroup** $\varphi(C_F^1) = 0$ (meaning $\varphi\rvert_{C_F^1} \equiv 0$, i.e. radially
   $\varphi(1) = 0$, killing the singular term $\varphi(1)\log(\lambda\lambda')$ in `(12.4.1.3)` on
   p. 514; see `Theorem 12.5.1.1`, p. 519) and defines diagonal traces by excising small neighborhoods
   ("$H$-indentations") around the
   diagonal before letting the indentation shrink (`§12.1–12.2`, [Paper; Masullo pp. 498–513]; note
   that `§12.3`, *"Putting the pieces together: global to $S$-local deconstruction of the geometric
   kernel"*, is an empty heading on **p. 514** with footnote 1 *"Include section"*!).
3. **The Main Trace Formula (`Theorem 12.5.1.1`, [Paper; Masullo pp. 519–520]).** Let $F$ be a number
   field, let $\varphi \in D(C_F)$ be a smooth compactly supported test function satisfying
   $\varphi(C_F^1) = 0$, let $I = [-\alpha, \alpha] \subset \mathbb R$ ($\alpha \ge 0$), and let
   $s \ge 2[F : \mathbb Q]$. Masullo states (`pp. 519–520`) that $A(\varphi)$ acting on
   $W_I^{s,2}\mathcal H_F$ defines a trace whose **spectral side** (summing over
   $\Omega(C_F)_I := \{c \in \Omega(C_F) : \sigma(c) \in \frac{1}{2} + I\}$) equals an **$\alpha$-independent
   geometric side** built from archimedean local Weil distributions $W_v(\varphi)$ ($v \mid \infty$)
   and non-Archimedean prime-power sums $-\sum_{\mathfrak p}\sum_{n \neq 0} \log N(\mathfrak p)\,N(\mathfrak p)^{-\lvert n \rvert / 2}\dots$
   [Paper; Masullo pp. 519–520]!
4. **Placeholder Chapter 13 (`Theorem 13.3.1.1` and `Theorem 13.3.1.2`, [Paper; Masullo pp. 521–522]).**
   Chapter 13 occupies only two pages (`pp. 521–522`): `§13.1` and `§13.2` are one-line headings;
   `Theorem 13.3.1.1` (`p. 522`, carrying footnote 1 *"Correct statement."*) restates `Theorem 12.5.1.1` with multiplicity
   $N_{\mathrm{spec}}(c) = \min\{N(c), [F : \mathbb Q]\}$; the line *"Upon combining Theorem 13.3.1.1
   and Theorem ??, we obtain the following:"* leads to an empty **`Theorem 13.3.1.2 (Divisor of
   $L(s, \chi)$)`** carrying footnote 2 *"Insert statement"* and footnote 3 *"State and prove the Main
   Theorems, also explaining how to deduce them by approximation $\varphi \to e^{-s\lvert\log(t)\rvert}$
   as $\operatorname{Re}(s) > 1$"* [Paper; Masullo p. 522].

---

## 14.4 Lemmas, proof architecture, and anatomy of the Chapter 10 spectral gap

Let us now examine the three genuine mathematical mechanisms inside Masullo's manuscript — and then
dissect with surgical precision **where the proof breaks in Chapter 10 and why Pei's critical-line
window argument does not rescue the positive-width strip $I = [-\alpha, \alpha]$**.

### 14.4.1 Why $a = \frac{1}{2}$ is forced on the geometric side (`§1.2.3` p. 16 and `§12.4.1` pp. 517–518)

In Chapter 5 of this book, we saw that Alpöge's archive produces the critical exponent $\frac{1}{2}$
by choosing chain length $m \asymp \sqrt{x}$ to balance $x/m + m$. Where does $\frac{1}{2}$ come from
in Masullo's route?

Look at Masullo's $S$-local Connes–Meyer trace calculation (`§1.2.3`, [Paper; Masullo p. 16], and
`§12.4.1`, `(12.4.1.17)`, [Paper; Masullo pp. 517–518], building on `[Connes1999]` and `[Meyer2005]`)
[Expository]: suppose one had tried to embed $\Phi_F(\mathcal S_0(\mathbb A_F))$ into $\mathcal S_E(C_F)$
with a general power $\lvert \cdot \rvert_F^a$ ($a \in \mathbb R$) instead of $\lvert \cdot \rvert_F^{1/2}$!
On a finite set of places $S \supset S_\infty$, the $S$-local integral kernel formed from pairing a
Schwartz function $f_S(x)$ against its $S$-Fourier transform $\widehat{f}_S(y)$ along multiplicative
Haar measure $d\mu_S(x) = \lvert x \rvert_{F, S}^{-1}\,d\nu_S(x)$ ($d\nu_S$ = additive Haar measure on
$\mathbb A_{F, S}$) carries the prefactor $\lvert x \rvert_{F, S}^a \lvert y \rvert_{F, S}^a$. When
one restricts that kernel to the **diagonal $x = y$** to compute its trace against $d\mu_S(x)$, the
measure becomes:
$$\lvert x \rvert_{F, S}^a \cdot \lvert x \rvert_{F, S}^a \, d\mu_S(x)
\;=\; \lvert x \rvert_{F, S}^{2a - 1}\,d\nu_S(x)!$$
Look at the exponent $2a - 1$: **if and only if $a = \frac{1}{2}$** does $\lvert x \rvert_{F, S}^{2a - 1} = 1$,
turning multiplicative Haar measure $d\mu_S(x)$ into **exact additive Haar measure $d\nu_S(x)$**, on
which additive Fourier/Plancherel inversion ($\int f_S \overline{g_S}\,d\nu_S = \int \widehat{f}_S \overline{\widehat{g}_S}\,d\nu_S$)
holds! Any other shift $a \neq \frac{1}{2}$ inserts a singular or growing power $\lvert x \rvert_{F, S}^{2a - 1}$
that destroys additive Fourier duality at $0$ and $\infty$ [Paper; Masullo pp. 16, 517–518]!

### 14.4.2 Poisson summation and jumps on the local logarithmic lattice

**Motivation.** The logarithm turns the multiplicative progression of powers of a prime norm
$q$ into the equally spaced grid $(log q)\mathbb Z$. Reading a test function on that grid and
reading its Mellin transform at frequencies spaced by $2\pi/\log q$ are two ways of evaluating
the same periodization. Masullo uses this classical mechanism in Proposition B.4.1.2.
Lemma 14.1 below gives the support cutoff for the arithmetic samples. The question here is
how those samples agree with the frequency calculation, including what a jump does to a
sample. [Paper; Masullo pp. 608–610] [Expository]

**A smooth compactly supported example.** Over $\mathbb Q$ with trivial character, put $a=\log 2$,
$c=3a/2$, and define the radial test by
$$
 B(v)=\begin{cases}\exp(1-1/(1-v^2)),& |v|<1,\\0,& |v|\ge 1,\end{cases}
 \qquad \varphi(t)=B((\log t-c)/a).
$$
Every derivative at $v=\pm1$ vanishes because the exponential tends to zero faster than every
power of $1-v^2$. Thus $\varphi$ is smooth, with support $[\sqrt{2},4\sqrt{2}]$ and
$\varphi(1)=0$. In the norm convention of Lemma 14.1 a uniformizer has norm $p^{-1}$, so
$k\ge 0$ contributes zero. With $j=-k>0$ a nonzero sample requires
$$
 \tfrac12\log 2<j\log p<\tfrac52\log 2
 \qquad\Longleftrightarrow\qquad \sqrt{2}<p^j<4\sqrt{2}.
$$
The endpoints have value zero. The cutoff in Lemma 14.1 can be taken to be $R=4\sqrt{2}$.
Since $5<4\sqrt{2}<6$, the complete list is $2,3,4,5$ (the terms following $4$ at $p=2$,
$3$ at $p=3$ and $5$ at $p=5$ are $8,9,25$). At $2$ and $4$ the bump arguments are
$-1/2$ and $1/2$, giving $e^{-1/3}$ in both cases. Write
$$v_3=\log 3/a-3/2,\qquad v_5=\log 5/a-3/2.$$
The signed contributions in the normalization of Lemma 14.1 are

| $p^j$ | $(p,k)$ | $-\log(p)\,p^{-j/2}\varphi(p^j)$ |
|---|---|---|
| $2$ | $(2,-1)$ | $-a e^{-1/3}/\sqrt{2}$ |
| $3$ | $(3,-1)$ | $-(\log 3)\exp(1-1/(1-v_3^2))/\sqrt{3}$ |
| $4$ | $(2,-2)$ | $-a e^{-1/3}/2$ |
| $5$ | $(5,-1)$ | $-(\log 5)\exp(1-1/(1-v_5^2))/\sqrt{5}$ |

Each is strictly negative. The $p^{-j/2}$ factor comes from the prescribed prime-power
weight. In this one-sided model it can be incorporated into the smooth function
$g(u)=e^{-u/2}\varphi(e^u)$ on the logarithmic axis. This function vanishes for $u\le 0$.
The signed contribution at $p$ is then $-h\sum_{j\in\mathbb Z} g(jh)$ with $h=\log p$.
[Expository]

**Periodization and Fourier conventions.** For a compactly supported function $g$ on
$\mathbb R$ and $h>0$, write
$$
 P_hg(x)=\sum_{j\in\mathbb Z}g(x+jh),\qquad
 \widehat g(\xi)=\int_{\mathbb R} g(u)e^{-2\pi i\xi u}\,du,\qquad
 c_m=\frac1h\int_0^h P_hg(x)e^{-2\pi i m x/h}\,dx .
$$
The first sum is locally finite and reindexing makes it $h$-periodic. The factor $1/h$
comes from the probability measure on a period of the circle. For a function $\psi$
of the multiplicative variable, let $\Phi(s)=\int_0^\infty\psi(t)t^s\,dt/t$. Substituting
$t=e^u$ gives $dt/t=du$ and $\widehat{\psi\circ\exp}(\xi)=\Phi(-2\pi i\xi)$.
[Expository]

**Classical Poisson lemma.** For $g\in C_c^2(\mathbb R)$ and $h>0$, the Fourier series
below converges absolutely and uniformly in $x$, and
$$
 P_hg(x)=\frac1h\sum_{m\in\mathbb Z}\widehat g(m/h)e^{2\pi i m x/h}.
$$

**Proof.** On $[0,h]$ only finitely many translates intersect the support. Integrate
each term, put $u=x+jh$, and use $e^{2\pi i mj}=1$. The intervals tile the line up to
endpoints, so
$$
 h c_m=\sum_{j\in\mathbb Z}\int_{jh}^{(j+1)h}g(u)e^{-2\pi i m u/h}\,du
       =\widehat g(m/h).
$$
For nonzero $\xi$, integrate by parts twice on an interval containing the support in
its interior. Both boundary terms vanish and
$$
 \widehat g(\xi)=\frac{\widehat{g''}(\xi)}{(2\pi i\xi)^2},
 \qquad |\widehat g(\xi)|\le\frac{\lVert g''\rVert_1}{(2\pi|\xi|)^2}.
$$
The zero-frequency term is the integral of $g$. Since $\sum_{m\ne 0}m^{-2}$ converges,
the series with coefficients $c_m$ converges uniformly to a continuous periodic
function. Integrating that series term by term and using orthogonality gives exactly
the coefficients $c_m$. The [circle reconstruction theorem](#14421-fourier-completeness-on-the-circle-and-pointwise-reconstruction)
identifies the two continuous functions pointwise from these coefficients.
This proves the identity. $\square$ [Expository]

At $x=0$ the factor $h$ in the prime contribution cancels the factor $1/h$ in the lemma.
For the bump above, this gives the signed frequency expression
$$
 -h\sum_{j\in\mathbb Z}g(jh)
 =-\sum_{m\in\mathbb Z}\widehat g(m/h)
 =-\sum_{m\in\mathbb Z}\mathcal M(\varphi)(-1/2-2\pi i m/h).
$$
Here $\mathcal M(\varphi)(s)=\int_0^\infty\varphi(t)t^s\,dt/t$. The real shift
$-1/2$ comes from $e^{-u/2}$, the negative imaginary sign from the Fourier convention,
and the outer minus sign from the prime contribution. Absolute convergence also
allows $m\mapsto-m$. For example, at $p=2$ this sum is
$-a e^{-1/3}(1/\sqrt 2+1/2)$. [Expository]

**Correspondence with Mathlib.** At the archive's Mathlib pin
`0df444a360eaa60ab8c11dca51a86af692955474`,
`Real.fourierCoeff_tsum_comp_add` (lines 52–100) identifies the coefficient at unit
period. Its hypothesis is summability of the sup norms of the translates on every
compact set. The proof bounds multiplication by the unit-modulus Fourier character,
exchanges sum and integral, and rejoins the translated intervals using integrability
on the line. `Real.tsum_eq_tsum_fourier` (lines 103–117) assumes in addition summability
of the sampled transforms as an unordered family. It lifts the continuous
periodization to the circle, applies the coefficient identity, and evaluates
`has_pointwise_sum_fourier_series_of_summable`. The latter uses the circle's
$L^2$ Fourier basis and uniform convergence for summable coefficients. In our proof
local finiteness supplies the first hypothesis and the derivative estimate supplies
the second. [Section 14.4.2.1](#14421-fourier-completeness-on-the-circle-and-pointwise-reconstruction) gives the production proof for the circle basis.
Applying the unit-period statement to $y\mapsto g(hy)$ at $x/h$
recovers the factor $1/h$ by change of variables. These are read classical
declarations [Lean, read]. The imported circle $L^2$ completeness is read below [Lean, read]. General summation and
integration machinery remain named library inputs [Lean]. The chapter
has no corresponding Alpöge–Claude P node.
[Mathlib, `PoissonSummation.lean`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Fourier/PoissonSummation.lean#L52-L117)
· [Mathlib, `AddCircle.lean`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Fourier/AddCircle.lean#L480-L507)

**Non-smooth boundary values.** For a compactly supported piecewise $C^1$ function $g$
with finitely many breakpoints and finite one-sided limits of the function and its
derivative, $P_hg$ is piecewise $C^1$ on the circle. Finite periodization still gives
$c_m=h^{-1}\widehat g(m/h)$, since changing finitely many point values leaves the
integrals unchanged. The classical pointwise Fourier convergence theorem gives
$$
 \lim_{M\to\infty}\sum_{|m|\le M}c_m e^{2\pi i m x/h}
 =\frac{P_hg(x-)+P_hg(x+)}{2}
 =\sum_{j\in\mathbb Z}\frac{g((x+jh)-)+g((x+jh)+)}{2}.
$$
This is the classical literature input used in Masullo's proof at (B.4.1.11)–(B.4.1.13).
For $\theta>1$, take $h=\log\theta$ and
$g(u)=e^{\lambda u/h}\psi(e^u)$, where $e^\lambda=\chi(\theta)$.
At $x=0$ the one-sided values acquire the factor $\chi(\theta)^j$ and
$\widehat g(m/h)=\Phi((\lambda-2\pi i m)/h)$. Reversing the symmetric index
$m\mapsto-m$ gives the plus sign in (B.4.1.7). This calculation treats the positive
logarithmic period and compact support. The jump theorem here is a literature
citation. [Paper; Masullo pp. 608–610]
[Masullo, pp. 608–610](https://math216.wordpress.com/wp-content/uploads/2026/11/the-music-of-the-primes.pdf#page=608)

Masullo's own example (B.4.1.8)–(B.4.1.9) takes $\psi=\mathbf{1}_{[1,2]}$,
$h=\log 2$, and trivial character. The only lattice samples with nonzero one-sided
averages are at $1$ and $2$, each with weight $1/2$. Their sum times $h$ is $h$.
On the frequency side $\Phi(s)=(2^s-1)/s$ takes the value $h$ at zero and vanishes at
all other points of $2\pi i\mathbb Z/h$. Any assigned values at the two endpoints
give the same Fourier coefficients. This particular frequency series is finite.
In general the piecewise integration by parts bound is only $O(1/|m|)$, and the
jump theorem uses symmetric partial sums. [Paper; Masullo p. 608] [Expository]

For smooth approximations $g_\varepsilon$ tending to $g$ in $L^1$, every fixed
Fourier coefficient converges. An $\varepsilon$-independent summable
majorant of the sampled coefficients would justify passing to the limit in the
whole series. For symmetric partial sums it also suffices to control their tails
uniformly in $\varepsilon$ at the point of evaluation. On the sampling side a common
compact support reduces passage to the limit to finitely many sample values.
For example, take a nonnegative even smooth bump of integral one supported in
$[-1,1]$, and dilate it to $[-\varepsilon,\varepsilon]$ preserving its integral.
In the convolution at a jump, each half of this bump has mass $1/2$. After
rescaling to $[-1,1]$, dominated convergence gives half the left limit and half
the right limit. This sampling
argument gives the limit of the smooth identities in that model. An identification
with the symmetric Fourier limit of $g$ can then use the jump theorem directly.
[Expository]

**Application boundary.** Yi Cao's issue #1358 reports an annihilating cutoff and a
vanishing indentation integral in the printed proof on pp. 495–496. Those concern
the construction of the orbital trace. Applying the scalar formula there would
require a justified reduction to a local periodization and control of the trace
limits. The orbital-trace application of Theorem 11.3.2.1 remains [Open].
[Issue #1358](https://github.com/mccorvie/riemann-masullo/issues/1358) [Community]

**Lemma 14.1 (Why unramified primes outside the support of $\varphi$ vanish on the geometric side, `Proposition B.4.1.2` p. 608 and `Theorem 11.3.2.1` p. 495).**
*Let $\varphi \in D(C_F)$ have compact support on $C_F$, so there exists $R > 1$ such that
$\varphi(g) = 0$ whenever $\lvert g \rvert_F \notin [R^{-1}, R]$. For any prime ideal $\mathfrak p$ of
$\mathcal O_F$ with norm $N(\mathfrak p) > R$ (and unramified for $\varphi$), the classical prime-power
explicit-formula contribution of $\mathfrak p$ to $\varphi$ is identically zero:*
$$-\log N(\mathfrak p) \sum_{k \in \mathbb Z \setminus \{0\}} N(\mathfrak p)^{-\lvert k \rvert / 2}\,\varphi_{\chi}(\mathfrak p^k) \;=\; 0.$$
[Expository] / [Paper; Masullo pp. 495, 608]

*Proof.* Since $N(\mathfrak p) > R > 1$, for every nonzero integer $k \in \mathbb Z \setminus \{0\}$
the idele norm of $\mathfrak p^k$ satisfies either $\lvert \mathfrak p^k \rvert_F = N(\mathfrak p)^{-k} < R^{-1}$
($k \ge 1$) or $\lvert \mathfrak p^k \rvert_F = N(\mathfrak p)^{\lvert k \rvert} > R$ ($k \le -1$),
lying strictly outside the compact norm support $[R^{-1}, R]$ of $\varphi$! On the spectral/orbital
side (`Proposition B.4.1.2`, p. 608, and `Theorem 11.2.2.1` / `11.3.2.1`, pp. 490, 495), Masullo
interprets this vanishing via the periodic Schauder expansion over the local Euler poles
$s_{m, \mathfrak p} = \frac{2\pi i m}{\log N(\mathfrak p)}$ (just as in our toy example of Section
14.2.1 Part B), aiming to reduce the infinite product of primes to the finite set $S$ of places where
$N(\mathfrak p) \le R$ or $\varphi$ ramifies (`pp. 495–496, 520`). $\square$

#### 14.4.2.1 Fourier completeness on the circle and pointwise reconstruction

The [Wiener inversion companion](14-wiener-inversion.md) uses this normalization for absolutely summable two-sided coefficients. It proves that a nowhere-zero Fourier sum has an absolutely summable reciprocal and characterizes density of integer translates in the coefficient norm.

The [Whittaker–Shannon sampling and aliasing](WHITTAKER_SHANNON_SAMPLING_TEXTBOOK_EN.md) companion uses this completeness on a fundamental interval in frequency.

The coefficient calculation in §14.4.2 gives the same coefficients for
the periodization and its uniformly convergent series. To identify the
two functions, we need the characters to detect every nonzero difference.
Orthonormality alone would detect only the projection onto their closed span.

**An average by hand.** Let $h>0$ and $e_m(x)=\exp(2\pi i m x/h)$ on
$X_h=\mathbb R/h\mathbb Z$. For the polynomial $1+2e_1+e_{-2}$, the
symmetric frequency cutoffs at $0,1,2$ give $1$, $1+2e_1$, and
$1+2e_1+e_{-2}$. Their average is $1+\frac43e_1+\frac13e_{-2}$.
The constant occurs in all three sums, frequency $1$ occurs in two, and
frequency $-2$ occurs in one. The uniform error is $4/3$ by the triangle
inequality with equality at $x=0$. In general, averaging the first $N$
cutoffs multiplies frequency $m$ by $1-|m|/N$ when $|m|<N$ and removes
all other frequencies. This weighting produces a positive kernel.

**Definitions.** Use probability Haar measure $d\mu_h=dx/h$ on one period
and put
$$
 c_m(F)=\int_{X_h}F\,\overline{e_m}\,d\mu_h,\qquad
 S_M F=\sum_{|m|\le M}c_m(F)e_m,\qquad
 \sigma_N F=\frac1N\sum_{M=0}^{N-1}S_M F .
$$
These integrals exist for $F\in L^2(\mu_h)$ by Cauchy–Schwarz and depend
only on its almost-everywhere class. The trigonometric polynomials are
the finite complex linear combinations of the $e_m$.

**Density lemma.** The trigonometric polynomials are dense in $C(X_h)$
in the supremum norm and in $L^2(\mu_h)$ in the norm of that space.

**Proof.** For $N\ge1$ define the Fejér kernel and expand its square:
$$
 K_N(t)=\frac1N\left|\sum_{j=0}^{N-1}e_j(t)\right|^2
       =\sum_{|m|<N}(1-|m|/N)e_m(t).
$$
Indeed, there are $N-|m|$ pairs of indices with difference $m$.
Integration over a period gives $\int e_m\,d\mu_h=0$ for $m\ne0$ by
the exponential antiderivative and gives $1$ for $m=0$. Thus $K_N\ge0$
and $\int K_N\,d\mu_h=1$. The geometric sum gives
$$
 K_N(t)=\frac{\sin^2(\pi Nt/h)}{N\sin^2(\pi t/h)}
 \qquad (t\notin h\mathbb Z),
$$
with value $N$ at the origin of the circle. Translating and reversing
the integration variable in each term of the finite expansion yields
$\sigma_N F(x)=\int K_N(t)F(x-t)\,d\mu_h(t)$.

Given continuous $F$ and $\varepsilon>0$, uniform continuity supplies
$0<\delta<h/2$ such that $|F(x-t)-F(x)|<\varepsilon$ when the
distance of $t$ to $h\mathbb Z$ is less than $\delta$. On the
complement, using a representative in $[-h/2,h/2]$, the geometric
sum formula bounds $K_N$ by $1/(N\sin^2(\pi\delta/h))$. Subtract
$F(x)\int K_N\,d\mu_h$ and split the integral. This gives
$$
 \|\sigma_N F-F\|_\infty
 \le \varepsilon+\frac{2\|F\|_\infty}{N\sin^2(\pi\delta/h)}.
$$
Hence the polynomial averages converge uniformly to $F$.

For the second assertion, approximate an $L^2$ function by simple
functions, using truncation followed by quantization of the real and
imaginary parts. For a measurable set $A$, regularity of circle measure
gives a compact $C\subset A$ and an open $U\supset A$ with
$\mu_h(U\setminus C)<\eta$, taking a Borel representative if needed.
There is a continuous $v$ valued in $[0,1]$ equal to $1$ on $C$ and
$0$ outside $U$. For nonempty $C$ and $X_h\setminus U$ use
$d(x,X_h\setminus U)/(d(x,X_h\setminus U)+d(x,C))$, with $d$ the
circle distance to a set. If either set is empty, the corresponding
constant $0$ or $1$ suffices. Then
$\|\mathbf 1_A-v\|_2^2\le\mu_h(U\setminus C)<\eta$. Finite linear
combinations give continuous approximants to simple functions.
Finally $\|F-P\|_2\le\|F-P\|_\infty$ for continuous $F$ and a
polynomial $P$, by the probability normalization. This transfers
the uniform density to $L^2$. $\square$

**Reconstruction theorem.** If two functions in $L^2(\mu_h)$ have the
same Fourier coefficients, they agree almost everywhere. If both have
continuous representatives, those representatives agree at every
point. In particular, if $F\in C(X_h)$ and $\sum_{m\in\mathbb Z}|c_m(F)|$
is finite, its Fourier series converges absolutely and uniformly to $F$.

**Proof.** Integrating $\overline{e_j}e_k=e_{k-j}$ gives the
orthonormality relations. If $D$ is the difference of two functions
with identical coefficients, it is orthogonal to every polynomial.
For polynomials $P$ tending to $D$ in $L^2$,
$\|D\|_2^2=\langle D-P,D\rangle$ with the convention that the inner
product is conjugate linear in its first slot. Its absolute value is
bounded by $\|D-P\|_2\|D\|_2$. Consequently $D=0$ in $L^2$.
If a continuous representative of $D$ had a nonzero value, continuity
would give an open arc on which its modulus was bounded below by a
positive constant. Every such arc has positive $\mu_h$ measure, which
contradicts zero $L^2$ norm.

In the summable case the bound $\|c_m(F)e_m\|_\infty=|c_m(F)|$ gives
a continuous uniform sum. Integration against each character
commutes with uniform convergence by finiteness of $\mu_h$. By
orthonormality the sum has coefficients $c_m(F)$. Continuous
uniqueness identifies it with $F$ at every point. For §14.4.2 take
$F=P_hg$ and use the coefficient and summability estimates already
proved there. Substitution of $c_m(F)=\widehat g(m/h)/h$ recovers the
stated pointwise identity, including at $x=0$. $\square$

**A sawtooth by hand.** Let $B(x)=x/h-1/2$ for $0<x<h$ and set
$B(0)=1$ on the circle. The mean coefficient is zero. For $m\ne0$ put
$u=x/h$ and integrate by parts:
$$
 \begin{aligned}
 c_m(B)
 &=\int_0^1 (u-\tfrac12)e^{-2\pi i m u}\,du\\
 &=\left[-\frac{(u-\tfrac12)e^{-2\pi i m u}}{2\pi i m}\right]_0^1
   +\frac{1}{2\pi i m}\int_0^1e^{-2\pi i m u}\,du
 =-\frac{1}{2\pi i m}.
 \end{aligned}
$$
Thus $\sum_m|c_m(B)|=\frac1\pi\sum_{m\ge1}1/m=\infty$,
and pairing terms gives
$$
 S_M B(x)=-\frac1\pi\sum_{m=1}^M\frac{\sin(2\pi m x/h)}{m}.
$$
At the seam $x=0$ every partial sum is zero, the average of the two
one-sided limits. For $x$ in any closed subinterval of $(0,h)$,
geometric summation bounds the sums of $e_m(x)$ over every finite
consecutive block by $2/|1-e_1(x)|$, uniformly on the subinterval.
Summation by parts from $m=p$ through $q$ then bounds the exponential
tail with weights $1/m$ by $2/(p|1-e_1(x)|)$: the bound multiplies
$1/q+\sum_{m=p}^{q-1}(1/m-1/(m+1))=1/p$. The sine series
therefore has a continuous limit on each such interval.

To identify that limit, $S_M F$ is the orthogonal projection onto
the span of $\{e_m:|m|\le M\}$. Its $L^2$ error is at most that of
any polynomial in this span, by the Pythagorean identity. Density
gives $\|F-S_M F\|_2\to0$ for every $F\in L^2$. For $B$, the
limit on each closed subinterval of $(0,h)$ consequently agrees
with $B$ there, by uniqueness of the restricted $L^2$ limit and
continuity on the interior. Thus the symmetric sums converge to
$B$ almost everywhere and fail to recover its prescribed value
at $0$. Their everywhere pointwise limit has a jump, so convergence
on the whole circle cannot be uniform. This example also shows why
pointwise convergence of symmetric sums can coexist with divergence
of the series of absolute values.

**Convergence and the pinned proof.** Norm convergence in $L^2$
concerns equivalence classes. Almost-everywhere convergence of an
entire sequence is a pointwise assertion outside a null set and
does not follow from the projection estimate alone. Everywhere
pointwise convergence specifies all values, while uniform convergence
bounds the error simultaneously at all points. The Fejér estimate
gives uniform convergence of the averages for continuous $F$.
The reconstruction theorem gives uniform convergence of the original
Fourier series under the additional absolute summability hypothesis.

The following declaration ranges all refer to the archive manifest's
Mathlib pin `0df444a360eaa60ab8c11dca51a86af692955474`.
The Fejér proof and sawtooth are textbook arguments [Expository].
The pinned proof uses the following steps.

- `AddCircle.haarAddCircle` (85–90), `fourier` (123–125),
  `fourier_coe_apply` (132–138), `fourierCoeff` (298–299), and
  `fourierCoeff_eq_intervalIntegral` (303–310) give the probability
  measure, positive phase in synthesis and negative phase in analysis.
  Lean's period `T` is $h$ here. [Lean, read]
  [`Mathlib/Analysis/Fourier/AddCircle.lean`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Fourier/AddCircle.lean#L84-L310)
- `fourierSubalgebra` (199–207) adjoins the characters and uses
  conjugation $e_m\mapsto e_{-m}$ on the generators.
  `fourierSubalgebra_coe` (211–221) proves that the generated
  algebra is already the span, since $e_0=1$ and
  $e_m e_n=e_{m+n}$. In `fourierSubalgebra_separatesPoints`
  (231–237), $e_1$ separates circle points because
  $e_1(x)=e_1(y)$ implies $x-y\in h\mathbb Z$.
  `fourierSubalgebra_closure_eq_top` (240–242) invokes complex
  Stone–Weierstrass and `span_fourier_closure_eq_top` (245–248)
  transports that closure identity to the linear span. [Lean, read]
  [`AddCircle.lean`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Fourier/AddCircle.lean#L199-L248)
- `span_fourierLp_closure_eq_top` (261–269) maps the dense span
  through the continuous linear map taking continuous functions to
  their $L^p$ classes. Its range is dense for finite $p$, so the
  closure of the image contains that range. Mapping the span gives
  precisely the span of `fourierLp` (252–253). In
  `orthonormal_fourier` (272–283), the diagonal integral has mass
  one. Off the diagonal, translation by $h/(2(k-j))$ negates
  $e_{k-j}$ and preserves the integral, so the integral vanishes.
  [Lean, read]
  [`AddCircle.lean`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Fourier/AddCircle.lean#L250-L283)
- `fourierBasis` (411–412) passes those two proofs to
  `HilbertBasis.mk`. The resulting basis vectors are `fourierLp 2`
  by `coe_fourierBasis` (417–418). In `fourierBasis_repr`
  (423–430), the coordinate inner product integrates the conjugate
  character, which agrees almost everywhere with the conjugate
  of the continuous representative. The coordinates are therefore
  the Fourier coefficients. `hasSum_fourier_series_L2` (433–436)
  now applies Hilbert basis expansion, yielding $L^2$ convergence
  over finite sets of frequencies. [Lean, read]
  [`AddCircle.lean`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Fourier/AddCircle.lean#L407-L436)
- `fourierCoeff_toLp` (485–488) preserves the coefficients under
  passage to the $L^2$ class. `hasSum_fourier_series_of_summable`
  (494–500) obtains a sum in the sup norm by summability of the
  term norms. It uses `ContinuousMap.hasSum_of_hasSum_Lp`
  (190–194) to compare that sum with the $L^2$ sum. The comparison
  maps the uniform limit into $L^2$, uses uniqueness of the norm
  limit there, and applies `ContinuousMap.toLp_injective`
  (178–180) under positivity on open sets. Finally,
  `has_pointwise_sum_fourier_series_of_summable` (504–506)
  applies the bounded evaluation map at $x$. This is the result
  consumed by `Real.tsum_eq_tsum_fourier` (103–117) at unit period.
  [Lean, read]
  [`AddCircle.lean`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Fourier/AddCircle.lean#L485-L506)
  · [`Mathlib/MeasureTheory/Function/LpSpace/ContinuousFunctions.lean`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/LpSpace/ContinuousFunctions.lean#L178-L194)
  · [`Mathlib/Analysis/Fourier/PoissonSummation.lean`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Fourier/PoissonSummation.lean#L103-L117)

[§14.4.2.2](#14422-stoneweierstrass-for-the-circle-character-algebra) reads the
general Stone–Weierstrass proof used in this chain, and
[§14.4.2.3](#14423-continuous-functions-are-dense-in-l2-of-the-circle) reads the
dense-range proof `ContinuousMap.toLp_denseRange`. The Hilbert-space
machinery retains [Lean] at this reading boundary. The section gives
the circle-specific approximation and uniqueness arguments above
[Expository]. [`ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints`, `Mathlib/Topology/ContinuousMap/StoneWeierstrass.lean`, line 401](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/ContinuousMap/StoneWeierstrass.lean#L401)
· [`ContinuousMap.toLp_denseRange`, `Mathlib/MeasureTheory/Function/ContinuousMapDense.lean`, lines 361–365](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/ContinuousMapDense.lean#L361-L365)
· [`HilbertBasis.hasSum_repr`, `Mathlib/Analysis/InnerProductSpace/l2Space.lean`, lines 446–447](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/InnerProductSpace/l2Space.lean#L446-L447)
· [`HilbertBasis.mk`, same file, lines 540–541](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/InnerProductSpace/l2Space.lean#L540-L541)

**Companion on convergence.** The summable Fourier coefficients above give a
uniform tail. For a given family of continuous real functions with pointwise
order and a continuous pointwise limit, compactness gives a uniform tail by
[Dini's theorem](14-dini-monotone-limits.md). The companion compares pointwise,
$L^2$, supremum-norm and operator-norm convergence at the corresponding
Chapter 14 arguments. [Expository]

**Companion on a second density criterion.** Stone–Weierstrass below proves density through
an algebra that separates points. The [Müntz–Szász companion](14-muntz-szasz-power-density.md) proves
density of a span of powers $1,x^{\lambda_1},x^{\lambda_2},\dots$ with $\lambda_n\to\infty$,
which is not an algebra, by an exact $L^2$ distance: a Cauchy determinant gives
$d_2(x^q,\Pi_N)^2=(2q+1)^{-1}\prod_{n\le N}((q-\lambda_n)/(q+\lambda_n+1))^2$, so the span is dense
exactly when $\sum 1/\lambda_n$ diverges, and Szász's derivative shift lifts the $L^2$ statement to
the uniform norm. It consumes the interval Weierstrass theorem of §14.4.2.2.1 and the $L^2$
density of §§14.4.2.3 and 14.4.2.5, and explains why the exponential/Mellin picture of the result
has no bearing on zeros of $\zeta$. [Expository]

#### 14.4.2.2 Stone–Weierstrass for the circle character algebra

**Motivation.** The library proof behind the circle Fourier basis starts
in the uniform norm. Why does the finite character span approximate
every continuous function? Its multiplication law makes it an algebra,
and its conjugation law lets us turn a complex separator into a
real-valued one. In the real uniform closure we can then take maxima
and minima, which lets us patch local estimates on the compact circle.

**Example 1 (a continuous function of infinite Fourier support).**
Write $X=\mathbb R/h\mathbb Z$ with $h>0$ and $z=e^{2\pi i x/h}$ for the
unit-circle coordinate. Take $F(x)=(2-z^{-1})^{-1}$. This is continuous
since $|2-z^{-1}|\ge 1$. Let $P_N=\frac12\sum_{j=0}^N (z^{-1}/2)^j$.
Multiplying by $2-z^{-1}$ telescopes to give
$F-P_N=(z^{-1}/2)^{N+1}/(2-z^{-1})$. Hence
$\|F-P_N\|_\infty=2^{-(N+1)}$, with equality at $z=1$.
To see why the series never terminates, suppose $(2-z^{-1})P=1$ for
a nonzero Laurent polynomial $P$ whose least and greatest exponents
are $a$ and $b$. The product has a nonzero term of degree $a-1$ from
$-z^{-1}P$ and one of degree $b$ from $2P$. The powers are linearly
independent on the circle: integrating $z^k$ over one period gives zero
for $k\ne 0$ and one for $k=0$ with normalized measure. Thus both
extreme degrees would have to be zero, forcing $a=1>b=0$.

**Example 2 (analytic polynomials and a missing frequency).**
Let $Q(z)=\sum_{j=0}^N a_jz^j$. These polynomials contain the constants,
are closed under multiplication and separate points via $z$, but
conjugation takes $z$ to $z^{-1}$. Here is the uniform obstruction.
For $m\ge1$ put $L_m(G)=h^{-1}\int_0^h z^m G(x)\,dx$. Then
$|L_m(G)|\le\|G\|_\infty$ and $L_m(Q)=0$, since
$h^{-1}\int_0^h e^{2\pi i (m+j)x/h}\,dx=0$ for every $j\ge0$.
On the other hand $L_m(z^{-m})=1$. Therefore
$\|z^{-m}-Q\|_\infty\ge1$, and $Q=0$ attains the bound. Every uniform
limit of analytic polynomials still has $L_m=0$ for each $m\ge1$.
For the first example the same calculation on $P_N$ and uniform
convergence give $L_m(F)=2^{-(m+1)}$ for every $m\ge1$. So the obstruction
also applies to that continuous function of infinite Fourier support.

**Definition (the star algebra and its real part).**
Let $K$ be a compact Hausdorff space. A unital complex star subalgebra
$A$ of $C(K,\mathbb C)$ contains the constant $1$ and is closed under
complex linear combinations, pointwise multiplication and pointwise
conjugation. It separates points if for each $x\ne y$ some $f\in A$
satisfies $f(x)\ne f(y)$. Write $I(u)(x)=u(x)$, viewed as a complex
number, for the real-to-complex inclusion and set
$B=\{u\in C(K,\mathbb R): I(u)\in A\}$. This is a unital real
subalgebra. In the pinned proof, $B$ is obtained by restricting scalars
to $\mathbb R$ and then taking the comap, or inverse image, along the
continuous algebra homomorphism induced by the scalar inclusion.
The complex theorem also uses the same inclusion as a continuous
real-linear map.

**Lemma (real separators and uniform approximation).** If $A$ separates
points, so does $B$. Every unital point-separating real subalgebra of
$C(K,\mathbb R)$ is uniformly dense. Consequently, $A$ is uniformly dense
in $C(K,\mathbb C)$.

**Proof.** Given $x\ne y$, choose a complex separator $f\in A$ and put
$g=f-f(y)1$. The constant is available by unitality and complex scalar
multiplication. Conjugation gives $\overline g\in A$, and multiplication
gives $g\overline g\in A$. Its real-valued function $|g|^2$ belongs
to $B$, is zero at $y$, and is strictly positive at $x$. This is the
norm-square construction in the pinned realification lemma.

Let $B$ now be any unital point-separating real subalgebra and set
$D=\overline B$ for the sup norm. Continuity of the algebra operations
makes $D$ a closed real subalgebra. For $u\in D$, its range lies
in $[-\|u\|_\infty,\|u\|_\infty]$. By [interval Weierstrass](#144221-bernstein-polynomials-and-interval-weierstrass-approximation),
for any $\eta>0$ there is a real polynomial $p$ uniformly within
$\eta$ of $|t|$ on that interval. The zero-norm case gives $|u|=0$
directly. Substituting $u$ into $p$ gives $p(u)\in D$ using constants
and multiplication, and $\|p(u)-|u|\|_\infty<\eta$. Thus $|u|\in D$.
In the source this substitution is expressed by bounding the codomain
of $u$, approximating on that interval, and pulling the polynomial
approximants back along the bounded continuous map. Now $D$ contains
both pointwise extrema of $u,v\in D$, since the minimum and maximum
are $(u+v-|u-v|)/2$ and $(u+v+|u-v|)/2$, respectively.

Take $w\in C(K,\mathbb R)$ and $\varepsilon>0$. The empty-space case
is immediate since it has only one function. For each $x,y\in K$
choose $g_{xy}\in B$ interpolating $w$ at $x$ and $y$. When $x=y$ use
the constant $w(x)$. When $x\ne y$, choose $s\in B$ separating them
and take
$g_{xy}=w(y)1+\frac{w(x)-w(y)}{s(x)-s(y)}(s-s(y)1)$.
This is the strong separation condition used by the lattice proof.

For fixed $x$, the open sets
$U_{xy}=\{t:g_{xy}(t)>w(t)-\varepsilon\}$ cover $K$, because
$y\in U_{xy}$. Choose a finite nonempty subcover indexed by $Y_x$.
The pointwise maximum $H_x=\max_{y\in Y_x}g_{xy}$ belongs to $D$,
satisfies $H_x(x)=w(x)$ and is strictly above $w-\varepsilon$
everywhere. Next the open sets $V_x=\{t:H_x(t)<w(t)+\varepsilon\}$
cover $K$, since each contains $x$. Choose a finite nonempty subcover
indexed by $E$. The pointwise minimum $P=\min_{x\in E}H_x$ is in $D$.
At any $t$ every term in this minimum is above $w(t)-\varepsilon$, and
at least one term is below $w(t)+\varepsilon$. Hence
$|P(t)-w(t)|<\varepsilon$ at every point. Its continuous error attains
its maximum by compactness, so $\|P-w\|_\infty<\varepsilon$. Varying
$\varepsilon$ and using closedness gives $w\in D$. This explains why
the finite maximum comes first and the finite minimum second.

Returning to the real part $B$ of $A$, its density means
$I(C(K,\mathbb R))\subseteq\overline A$: the inclusion is isometric
and sends each approximant in $B$ into $A$. For $F=u+iv$, choose
$b,c\in B$ within $\varepsilon/2$ of $u,v$ respectively. Then
$I(b)+iI(c)\in A$ and its distance from $F$ is less than
$\varepsilon$. In the source, continuity of $I$ gives the closure
inclusion through the image of the comap, followed by addition and
scalar multiplication of the two real-valued parts in the closure. $\square$

**Corollary (circle character density).** For $h>0$, any
$F\in C(\mathbb R/h\mathbb Z,\mathbb C)$ and $\varepsilon>0$ admit a
finite sum $P=\sum_{m\in S}a_m e_m$, where $e_m(x)=e^{2\pi i m x/h}$
and $S\subset\mathbb Z$, with $\|F-P\|_\infty<\varepsilon$.

**Proof.** The quotient is compact, as the image of $[0,h]$, and
Hausdorff, since $h\mathbb Z$ is closed. The span is the unital
algebra generated by the characters: $e_0=1$ and
$e_me_n=e_{m+n}$, so products introduce only other characters.
Conjugation sends $e_m$ to $e_{-m}$ and conjugates the coefficients.
Finally $e_1(x)=e_1(y)$ implies that representatives differ by
a multiple of $h$, so $e_1$ separates the quotient points. Apply
the lemma to this star subalgebra. In particular, the real separator
built from $e_1$ at $y$ is
$|e_1(x)-e_1(y)|^2=2-e_1(x)\overline{e_1(y)}-e_{-1}(x)e_1(y)$,
an explicit real trigonometric polynomial. $\square$

**Notes on the proof and its consumer.** The finite-cover argument
is textbook exposition [Expository]. The proof-body correspondence
below is [Lean, read] at Mathlib pin
`0df444a360eaa60ab8c11dca51a86af692955474`, fixed by the archive
manifest. The archive bundle SHA-256 is
`9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`.

| File and lines at the pin | Role | Reading |
|---|---|---|
| [`Mathlib/Topology/ContinuousMap/StoneWeierstrass.lean:64–160`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/ContinuousMap/StoneWeierstrass.lean#L64-L160) | `attachBound`, polynomial substitution, pullback into the closure and the absolute-value formulas for the extrema. | Read here |
| [`StoneWeierstrass.lean:165–279`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/ContinuousMap/StoneWeierstrass.lean#L165-L279) | `sublattice_closure_eq_top` uses two finite subcovers. `subalgebra_topologicalClosure_eq_top_of_separatesPoints` applies it to the closed real algebra. | Read here |
| [`StoneWeierstrass.lean:369–437`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/ContinuousMap/StoneWeierstrass.lean#L369-L437) | `Subalgebra.SeparatesPoints.rclike_to_real` uses the shifted norm square. `ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints` transports the real closure through the inclusion and recombines the two parts over an `RCLike` scalar field. | Read here |
| [`Mathlib/Analysis/Fourier/AddCircle.lean:199–269`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Fourier/AddCircle.lean#L199-L269) | The character star algebra, its equality with the span, separation by `fourier 1`, the actual complex Stone–Weierstrass call, and transfer of the dense span into $L^p$. | Inherited from §14.4.2.1 |
| [`Mathlib/Topology/ContinuousMap/Weierstrass.lean:83–86`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/ContinuousMap/Weierstrass.lean#L83-L86) | `continuousMap_mem_polynomialFunctions_closure` and its interval Weierstrass supply, read in [§14.4.2.2.1](#144221-bernstein-polynomials-and-interval-weierstrass-approximation). | [Lean, read] |
| `StoneWeierstrass.lean:277–278,420–422` | The real lattice step uses `Subalgebra.SeparatesPoints.strongly` to interpolate two prescribed values. The complex step uses `Submodule.topologicalClosure_map`, `Submodule.map_comap_le` and `Submodule.topologicalClosure_mono` to send the real closure into the ambient closure. | Named inputs [Lean] |

Bernstein supplies the interval polynomial membership used by
`comp_attachBound_mem_closure` on the range of the same function.
Pullback gives absolute value in the closure, and the absolute-value
formulas give the two lattice operations. The two-cover argument and
complexification use the separate named inputs in the table.

For the connection to Poisson, use the
[preceding $L^2$ and pointwise consumer](#14421-fourier-completeness-on-the-circle-and-pointwise-reconstruction).
Its dense-range step sends the uniform result into $L^2$ of normalized
Haar measure, using $\|P-F\|_2\le\|P-F\|_\infty$ on continuous
functions. Thus a continuous difference with zero Fourier coefficients
is orthogonal to a dense span, vanishes in $L^2$, and vanishes
everywhere by positivity of Haar measure on nonempty open arcs.
In the existing Poisson argument, the difference is the
periodization minus the continuous sum of its absolutely summable
Fourier series. This gives precisely the uniqueness used there.
The pinned consumer passes through `ContinuousMap.toLp_denseRange`
and `HilbertBasis.hasSum_repr` before identifying the continuous
representative. The measure-density proof is read in
[§14.4.2.3](#14423-continuous-functions-are-dense-in-l2-of-the-circle); the
Hilbert-expansion proof remains a named input [Lean]. The real-strip trace application
retains its [Open] status.

##### 14.4.2.2.1 Bernstein polynomials and interval Weierstrass approximation

**Motivation.** To take the pointwise absolute value of a function in a
uniformly closed real algebra, it suffices to approximate $|t|$ by real
polynomials on an interval containing the function's range. The interval
theorem supplies the approximation used in the [circle Stone–Weierstrass proof](#14422-stoneweierstrass-for-the-circle-character-algebra).
Bernstein's construction makes the polynomials directly from the values of
the target function on a grid. The same weighted average gives a degree
bound even when the target has a corner.

**First examples.** At degree one the two weights are $1-x$ and $x$, so
the approximant joins the endpoint values by a straight line. For $f(x)=x^2$
this gives $x$ and the largest error is $1/4$. For $g(x)=|x-1/2|$ it gives
the constant $1/2$. At degree two the weights are $(1-x)^2$, $2x(1-x)$
and $x^2$. The corner function takes the values $1/2,0,1/2$ on the
three grid points, so its approximant is $1/2-x+x^2$ and has value
$1/4$ at the corner. We will derive the errors at every degree.

**Definition.** Write $I=[0,1]$. For $n\ge0$ and $0\le k\le n$, set
$$
 b_{n,k}(x)=\binom nk x^k(1-x)^{n-k},
 \qquad z_{n,k}=\begin{cases} k/n,&n\ge1,\\0,&n=0.\end{cases}
$$
For $f\in C(I,\mathbb R)$ the Bernstein polynomial and its restriction
to $I$ are both denoted by
$$
 B_nf(x)=\sum_{k=0}^{n} f(z_{n,k})\,b_{n,k}(x).
$$
The coefficients $f(z_{n,k})$ are constants, so the expression is a
polynomial of degree at most $n$. The factors with exponent zero are
$1$, including at an endpoint. The pinned `bernstein.z` uses totalized
real division, which gives $0/0=0$ in the sole index at $n=0$. Thus
$B_0f$ is the constant $f(0)$. At $x=0$ only $k=0$ survives, so
$B_nf(0)=f(0)$ for every $n$. At $x=1$ only $k=n$ survives, giving
$B_nf(1)=f(1)$ for $n\ge1$. At $n=0$ the value there is still $f(0)$.
[Lean, read] [Weights, nodes and evaluations](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Bernstein.lean#L60-L167)

**Lemma (mass, mean and variance).** For $x\in I$ the weights are
nonnegative and sum to one. For $n\ge1$,
$$
 \sum_{k=0}^n z_{n,k}b_{n,k}(x)=x,\qquad
 \sum_{k=0}^n (x-z_{n,k})^2 b_{n,k}(x)=\frac{x(1-x)}{n}.
$$

**Proof.** On $I$ the factors $x$ and $1-x$ are nonnegative. The
binomial theorem gives $\sum b_{n,k}(x)=(x+1-x)^n=1$, including
$n=0$. For the two moments, begin with the identity in independent
variables $u,v$,
$$
 (u+v)^n=\sum_{k=0}^n\binom nk u^k v^{n-k}.
$$
Differentiate in $u$ before substituting $u=x$, $v=1-x$. Multiply
the first derivative by $u$ and the second by $u^2$ to obtain
$$
 \sum_{k=0}^n k b_{n,k}(x)=nx,\qquad
 \sum_{k=0}^n k(k-1)b_{n,k}(x)=n(n-1)x^2.
$$
The first identity at $n=0$ has two zero sides. In the second
identity both sides vanish for $n=0,1$, so evaluating the second
derivative never requires a negative power. Dividing the first
identity by $n>0$ gives the mean. Since $k^2=k(k-1)+k$,
$$
 \sum_{k=0}^n (nx-k)^2 b_{n,k}(x)
 = n^2x^2-2nx(nx)+n(n-1)x^2+nx=nx(1-x).
$$
Divide by $n^2$ to obtain the normalized variance. In the formal
proof the center-square identity holds first as a polynomial identity
over a commutative ring. Its evaluation and division by $n^2$ are
separate steps in `bernstein.variance`. [Lean, read]
[Polynomial identities](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Polynomial/Bernstein.lean#L273-L391) · [Normalized variance](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Bernstein.lean#L105-L124)

**Theorem (uniform Bernstein approximation).** For every $f\in C(I,\mathbb R)$,
$B_nf$ converges uniformly to $f$. More explicitly, let
$C_f=\max_{x,y\in I}|f(y)-f(x)|$ and
$\omega_f(\delta)=\sup\{|f(y)-f(x)|:x,y\in I,\ |x-y|<\delta\}$
for $\delta>0$. For every $n\ge1$ and every $\delta>0$,
$$
 |B_nf(x)-f(x)|\le
 \omega_f(\delta)+\frac{C_f x(1-x)}{n\delta^2}\quad(x\in I).
$$
For any $\varepsilon>0$, choose $\delta>0$ so that
$|x-y|<\delta$ implies $|f(y)-f(x)|<\varepsilon/2$. Every integer
$n\ge1$ with $n>2C_f/(\varepsilon\delta^2)$ then has
$\|B_nf-f\|_\infty<\varepsilon$.

**Proof.** Compactness of $I\times I$ makes $C_f$ finite and compactness
of $I$ makes $f$ uniformly continuous. The mass identity rewrites the
error as $\sum_{k=0}^n b_{n,k}(x)(f(z_{n,k})-f(x))$. The triangle
inequality and nonnegativity put its absolute value below the sum of
the individual weighted absolute differences. Split the indices into
$S=\{k:|z_{n,k}-x|<\delta\}$ and its complement. On $S$, bound the
differences by $\omega_f(\delta)$ and enlarge the sum of weights to
one. On the complement each difference is at most $C_f$ and
$1\le (x-z_{n,k})^2/\delta^2$. Its contribution is bounded by
$$
 C_f\sum_{k\notin S}b_{n,k}(x)
 \le \frac{C_f}{\delta^2}\sum_{k\notin S}(x-z_{n,k})^2 b_{n,k}(x)
 \le \frac{C_f}{\delta^2}\sum_{k=0}^n(x-z_{n,k})^2 b_{n,k}(x)
 =\frac{C_f x(1-x)}{n\delta^2}.
$$
The near sum is at most $\varepsilon/2$ and the last expression
is uniformly at most $C_f/(n\delta^2)<\varepsilon/2$ for the stated
choice of $n$. This proves the strict norm bound, since both upper
bounds are independent of $x$.

**How the estimate appears in Lean.** The pinned
`bernsteinApproximation_uniform` treats a real locally convex
topological vector space $E$ with its continuous addition and scalar
multiplication. For a convex zero-neighborhood $U$, its gauge
$\gamma_U(v)$ is the infimum of positive $r$ with $v\in rU$.
Lines 182–197 reduce convergence to eventually having
$\gamma_U(B_nf(x)-f(x))<1$ at every $x$. For $E=\mathbb R$ take
$U=(-\varepsilon,\varepsilon)$, so $\gamma_U(v)=|v|/\varepsilon$.
Lines 198–217 bound the gauge differences on the compact product,
use uniform continuity at gauge threshold $1/2$, then choose $n\ne0$
with $C/(\delta^2 n)<1/2$. Here $C$ is any upper bound obtained by
compactness; in this specialization one may take $C=C_f/\varepsilon$.
Lines 220–234 use mass one, gauge subadditivity and positive
homogeneity before splitting the sum. Lines 235–246 enlarge the near
sum of weights to one. Lines 247–270 insert the square divided by
$\delta^2$ on the complement, enlarge to the full variance sum, then
use $x\le1$ and $1-x\le1$. This is the bound used for convergence in
the source. The sharper $x(1-x)\le1/4$ follows by completing the
square and will be useful for the examples. [Lean, read]
[Pinned convergence proof](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Bernstein.lean#L182-L270)

**Theorem (closed-interval Weierstrass).** For all real $a,b$ the
subalgebra of real polynomial restrictions to $[a,b]$ has closure
$C([a,b],\mathbb R)$ in the uniform norm. Thus for every
$f\in C([a,b],\mathbb R)$ and every $\varepsilon>0$ there is a
real polynomial $p$ with $\|p|_{[a,b]}-f\|_\infty<\varepsilon$.

**Proof.** For $I$, every $B_nf$ belongs to `polynomialFunctions I`:
each summand is the restriction of the Bernstein polynomial
multiplied by the constant polynomial $f(z_{n,k})$. The uniform limit
therefore lies in the closure. This is `polynomialFunctions_closure_eq_top'`.

For $a<b$ let $d=b-a$. The normalization `iccHomeoI` is
$\phi(t)=(t-a)/d$ and its inverse is $\psi(x)=dx+a$. The inequalities
$0\le t-a\le d$ on $[a,b]$ and $a\le dx+a\le b$ on $I$ show the
maps take values in the claimed intervals. The two affine formulas
compose to the identity. The source uses $Wf=f\circ\psi$ with inverse
$F\mapsto F\circ\phi$. Each preserves the uniform norm by surjectivity
of the corresponding affine map, and $W$ preserves the algebra
operations. If $f$ is a restriction of a polynomial $p$, then $Wf$
is a restriction of $p\circ\psi$. Conversely if $Wf=q|_I$ for a
polynomial $q$, then $f=(q\circ\phi)|_{[a,b]}$. That is the
polynomial-subalgebra comap equality. Taking inverse images by $W$
commutes with closure: every neighborhood of $f$ maps to a neighborhood
of $Wf$, and conversely, so intersection with a subalgebra is
equivalent to intersection with its inverse image. Applying this to
the unit-interval closure gives the claimed interval closure. The
transport carries the actual approximants to
$$
 P_n(t)=\sum_{k=0}^n f(a+d z_{n,k})\,b_{n,k}\bigl(\phi(t)\bigr),
 \qquad \|P_n-f\|_{\infty,[a,b]}=\|B_n(Wf)-Wf\|_{\infty,I}.
$$
In particular $P_0=f(a)$, $P_n(a)=f(a)$ for every $n$, and
$P_n(b)=f(b)$ for $n\ge1$.

For $a=b$ the constant polynomial $f(a)$ agrees everywhere on the
singleton. For $b<a$ the domain is empty, so all restrictions and
the sole continuous function agree. The source handles these two
possibilities by its subsingleton branch for $b\le a$.
`continuousMap_mem_polynomialFunctions_closure` rewrites the closure
to the top subalgebra by `polynomialFunctions_closure_eq_top` and
concludes membership. [Lean, read]
[Closure and membership](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/ContinuousMap/Weierstrass.lean#L35-L86) · [Affine map](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/UnitInterval.lean#L543-L557) · [Polynomial comap](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/ContinuousMap/Polynomial.lean#L172-L207)

**Explicit error theorem.** For $n\ge1$, the quadratic and the corner
have the following uniform errors:
$$
 B_n(x\mapsto x^2)(x)=x^2+\frac{x(1-x)}n,\qquad
 \|B_n(x\mapsto x^2)-(x\mapsto x^2)\|_\infty=\frac1{4n}.
$$
For $g(x)=|x-1/2|$ and $m=\lfloor n/2\rfloor$,
$$
 0\le B_ng(x)-g(x)\le \sqrt{\frac{x(1-x)}{n}},
 \qquad
 \|B_ng-g\|_\infty=2^{-n}\binom{n-1}{m}\le\frac1{2\sqrt n}.
$$
To obtain error strictly below $\varepsilon>0$, a sufficient degree
for the quadratic is $\lfloor 1/(4\varepsilon)\rfloor+1$.
For the corner a sufficient degree is
$\lfloor 1/(4\varepsilon^2)\rfloor+1$. At degree zero the two
approximants are respectively $0$ and $1/2$, with uniform errors
$1$ and $1/2$.

**Proof for the quadratic.** Inserting the sampled squares in the
original sum and using the two unnormalized moments gives
$$
 B_n(x\mapsto x^2)(x)
 =\frac{1}{n^2}\sum_{k=0}^n [k(k-1)+k]b_{n,k}(x)
 =\frac{n(n-1)x^2+nx}{n^2}
 =x^2+\frac{x(1-x)}{n}.
$$
The difference is nonnegative and $x(1-x)=1/4-(x-1/2)^2$ attains
its maximum at $1/2$. The degree-zero error follows from $f(0)=0$
and $f(1)=1$.

**Proof for the corner.** The mean identity and the triangle inequality
give $g(x)\le\sum b_{n,k}(x)g(z_{n,k})=B_ng(x)$. The reverse triangle
inequality bounds $|g(z_{n,k})-g(x)|$ by $|z_{n,k}-x|$. Cauchy–Schwarz
for the finite weighted sum gives
$$
 B_ng(x)-g(x)
 \le \sum_{k=0}^n b_{n,k}(x)|z_{n,k}-x|
 \le \sqrt{\sum_{k=0}^n b_{n,k}(x)}\,
      \sqrt{\sum_{k=0}^n b_{n,k}(x)(z_{n,k}-x)^2}
 =\sqrt{x(1-x)/n}.
$$
For the exact maximum write $s_+=\max(s,0)$ and use
$|s|=-s+2s_+$. On $[0,1/2]$, the affine part $1/2-x$ is reproduced
by the mass and mean, so the error is
$2\sum_{k=0}^n b_{n,k}(x)(k/n-1/2)_+$. This sum is nondecreasing in
$x$. Indeed, differentiation gives
$b'_{n,k}=n(b_{n-1,k-1}-b_{n-1,k})$, with weights outside the index
range taken as zero. This follows by the product rule and
$k\binom nk=n\binom{n-1}{k-1}$ and
$(n-k)\binom nk=n\binom{n-1}{k}$. The derivative of the sum is
$n\sum_{j=0}^{n-1} b_{n-1,j}(x)(c_{j+1}-c_j)$ with
$c_j=(j/n-1/2)_+$, so it is nonnegative. The symmetry
$b_{n,k}(1-x)=b_{n,n-k}(x)$ and the symmetry of the samples
give the same error at $x$ and $1-x$. Thus it attains its maximum
at $1/2$. Evaluating there makes every weight $2^{-n}\binom nk$.
The positive-part formula yields
$$
 B_ng(1/2)=2^{-n}\sum_{k=m+1}^n \frac{2k-n}{n}\binom nk
 =2^{-n}\sum_{k=m+1}^n
   \left(\binom{n-1}{k-1}-\binom{n-1}{k}\right)
 =2^{-n}\binom{n-1}{m}.
$$
The same binomial identities justify the middle equality and the
last sum telescopes. The sufficient degrees follow by making the
two upper bounds strictly less than $\varepsilon$. At $n=0$ the
constant $1/2$ has its largest error at the corner. [Expository]

**What the hypotheses do.** On the compact interval $I$, the step
$f(x)=\mathbf 1_{[1/2,1]}(x)$ has uniform distance exactly $1/2$
from the real polynomials. If a polynomial has uniform error $E$,
its continuity and the left-hand limit force $|p(1/2)|\le E$, while
the value at $1/2$ forces $|p(1/2)-1|\le E$. Hence $E\ge1/2$, and the
constant $1/2$ attains the bound. If compactness is dropped, the
continuous bounded function $f(x)=\sin(1/x)$ on $(0,1)$ has uniform
distance exactly $1$ from the polynomials. The points with reciprocals
$\pi/2+2\pi j$ and $3\pi/2+2\pi j$ tend to zero and give values
$1$ and $-1$. Every polynomial tends to $p(0)$ on both sequences,
so its error is at least
$\max(|p(0)-1|,|p(0)+1|)\ge1$. The zero polynomial attains $1$.
[Expository]

**Return to the absolute-value closure.** Let $X$ be compact,
$A\subset C(X,\mathbb R)$ a unital real subalgebra, and $u\in A$.
The source uses $M=\|u\|_\infty$ and
`attachBound` to regard the same function as
$\widetilde u:X\to[-M,M]$. For $M>0$ the normalized coordinate is
$x=(t+M)/(2M)$ and $|t|=2M g(x)$. Thus the polynomials
$$
 Q_n(t)=2M B_ng\bigl((t+M)/(2M)\bigr)
$$
have uniform error at most $M/\sqrt n$ on $[-M,M]$ for $n\ge1$.
Given $\eta>0$, $\lfloor M^2/\eta^2\rfloor+1$ suffices for strict
error below $\eta$. For $M=0$ the zero polynomial agrees on the
singleton. Pullback along $\widetilde u$ can only decrease the
sup norm of the error, and $Q_n\circ\widetilde u$ belongs to $A$
by polynomial evaluation at $u$. More generally the actual
`comp_attachBound_mem_closure` calls
`continuousMap_mem_polynomialFunctions_closure` on any real
continuous function $p$ on $[-M,M]$ and uses continuity of
right composition to carry its closure membership to $A$.
`abs_mem_subalgebra_closure` instantiates that call with $p(t)=|t|$,
giving $|u|\in\overline A$. The [Stone–Weierstrass argument](#14422-stoneweierstrass-for-the-circle-character-algebra)
uses this for $u-v$ in the extrema formulas. It applies the same
statement to the closed algebra when the functions already belong
to $\overline A$. [Lean, read]
[Actual consumer](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/ContinuousMap/StoneWeierstrass.lean#L64-L160)

**Classical sources.** Bernstein's note gives the same grid polynomial
for a continuous function on $[0,1]$, splits the payoff into nearby and
distant samples and obtains a uniform tail by Bernoulli's theorem.
The pinned proof cites Beals, §7D, for the variance-based route.
The corner value $2^{-n}\binom{n-1}{m}$ is $1/n$ times the classical
mean absolute deviation of a binomial count with parameter $1/2$, whose
closed form Berend and Kontorovich trace to de Moivre
([2013, p. 1254, eq. (1)](https://www.cs.bgu.ac.il/~karyeh/sharp-mad.pdf)).
The explicit calculations use the same grid polynomials. For the
subsequent consumers, see [the circle density proof](#14423-continuous-functions-are-dense-in-l2-of-the-circle),
[the Urysohn construction](#14424-urysohn-cutoffs-with-finite-measure)
and [the Hilbert expansion](01-statement-and-fidelity.md#1228-hilbert-expansion-and-the-norm-behind-poisson-summation).
[Bernstein, pp. 1–2](https://nonagon.org/ExLibris/sites/default/files/pdf/Bernstein-1912.pdf) · [Source ledger](../sources/SOURCES.md#chapter-14-bernstein-polynomials-and-interval-weierstrass)

The [Dini companion](14-dini-monotone-limits.md#return-to-chapter-14) compares
this explicit variance estimate with the finite-cover argument for an already
specified monotone family. The quadratic example above satisfies both sets of
hypotheses. [Expository]

#### 14.4.2.3 Continuous functions are dense in $L^2$ of the circle

**Motivation.** The uniqueness argument that closes the Poisson proof in
§14.4.2.1 needs the trigonometric polynomials to be dense in $L^2(\mu_h)$,
not only in $C(X_h)$. [§14.4.2.2](#14422-stoneweierstrass-for-the-circle-character-algebra)
proved uniform density. The passage from uniform to $L^2$ density has two
parts. The first is the one-line inequality $\|F\|_2\le\|F\|_\infty$ for a
probability measure. The second is the statement that every $L^2$ function
is an $L^2$ limit of continuous functions. The second part is where
measure theory enters, and it was left as a named library input in both
preceding subsections. This subsection expands it, following the pinned
Mathlib proof of `ContinuousMap.toLp_denseRange` step by step, and checks
each topological and measure-theoretic hypothesis against the circle.

**Why the norm inequality alone is not enough.** Write $X_h=\mathbb R/h\mathbb Z$
with probability Haar measure $\mu_h$, and let $A\subset X_h$ be a closed
arc of length $h/2$. For any continuous $v$, the two one-sided limits of
$\mathbf 1_A$ at an endpoint of the arc are $0$ and $1$, while $v$ has a
single value there. Hence $\|\mathbf 1_A-v\|_\infty\ge\frac12$. No uniform
approximation argument, and in particular no consequence of
$\|F\|_2\le\|F\|_\infty$, can reach $\mathbf 1_A$. The inequality shows
that the $L^2$ closure of the trigonometric polynomials contains $C(X_h)$,
and nothing more. The claim that $C(X_h)$ is itself $L^2$ dense is a
statement about the measure. The Mathlib file header records the same
obstruction for $p=\infty$: the indicator of $[0,\infty)$ on $\mathbb R$
has no continuous approximants in $L^\infty$ [Lean, read].

**Example 1 (a continuous cap on an arc).** Take $h=1$, so $\mu_1$ is
Lebesgue measure on $[0,1)$, and $A=[\frac14,\frac34]$. For
$0<\delta<\frac18$ define the cap $v_\delta$ to be $1$ on
$[\frac14+\delta,\frac34-\delta]$, to be $0$ outside
$(\frac14-\delta,\frac34+\delta)$, and to be linear on the two ramps of
width $2\delta$ in between. This is the Urysohn function for the closed
set $s=[\frac14+\delta,\frac34-\delta]$ inside the open set
$u=(\frac14-\delta,\frac34+\delta)$. On the outer half of each ramp the
error is $v_\delta$ itself, which runs linearly from $0$ to $\frac12$, and
on the inner half the error is $1-v_\delta$, which runs from $\frac12$ to
$0$. Each of the four half-ramps has length $\delta$ and contributes
$$
 \int_0^{\delta}\Bigl(\frac{t}{2\delta}\Bigr)^2dt=\frac{\delta}{12},
 \qquad\text{so}\qquad
 \|\mathbf 1_A-v_\delta\|_2^2=\frac{\delta}{3}.
$$
The proof below bounds this error by $\mu_1(u\setminus s)^{1/2}=(4\delta)^{1/2}$,
since $|\mathbf 1_A-v_\delta|\le\mathbf 1_{u\setminus s}$ pointwise. For
$\delta=\frac1{48}$ the exact error is $\frac1{12}$ and the bound is
$\frac1{\sqrt{12}}\approx0.289$. A midpoint quadrature with $2\cdot10^5$
cells reproduces $\frac1{144}$ for the squared error. The uniform error
stays at $\frac12$ for every $\delta$.

**Example 2 (a two-step function).** Still with $h=1$, let
$f=2\cdot\mathbf 1_{[0,\frac14)}-\mathbf 1_{[\frac12,\frac34)}$, a simple
function with two disjoint steps. Approximate each indicator by a cap
with ramp half-width $\delta<\frac18$ as in Example 1 and add the results
with the coefficients $2$ and $-1$. The ramps of the two caps are disjoint,
so the two errors are orthogonal in $L^2$, and
$$
 \|f-g_\delta\|_2^2=4\cdot\frac{\delta}{3}+1\cdot\frac{\delta}{3}=\frac{5\delta}{3}.
$$
The triangle inequality alone gives the weaker bound
$2\sqrt{\delta/3}+\sqrt{\delta/3}=\sqrt{3\delta}$. For $\delta=\frac1{300}$
the exact error is $\sqrt{1/180}\approx0.0745$ and the triangle bound is
$0.1$. To bring the error below $\frac1{10}$ it suffices to take
$\delta<\frac{3}{500}$. The pinned proof does not use orthogonality. It
halves the target error at each addition, which is what the triangle
estimate records.

**Definitions (the hypotheses of the pinned theorem).** Let $\alpha$ be a
topological space with its Borel $\sigma$-algebra and let $\mu$ be a
measure on it. The space is *normal* if any two disjoint closed sets have
disjoint open neighbourhoods. The measure is *outer regular* if for every
Borel $A$ and $r>\mu(A)$ there is an open $U\supseteq A$ with $\mu(U)<r$.
It is *weakly regular* if in addition every open $U$ satisfies
$\mu(U)=\sup\{\mu(F):F\subseteq U\text{ closed}\}$. It is *regular* if it
is finite on compact sets, outer regular, and every open $U$ satisfies
$\mu(U)=\sup\{\mu(K):K\subseteq U\text{ compact}\}$. In an
$\mathrm R_1$ space, where the closure of a compact subset of an open set
stays inside that open set, a regular measure is weakly regular, because
the closure of an inner compact is an inner closed set of no smaller
measure. These are the classes `OuterRegular`, `WeaklyRegular` and
`Regular` of the pinned `Mathlib/MeasureTheory/Measure/Regular.lean`,
lines 308–326, and the instance `Regular.weaklyRegular` at lines 341–346
[Lean, read].

For a normed space $E$ and $p\in[1,\infty)$, write $\mathcal L^p$ for the
strongly measurable functions $f\colon\alpha\to E$ with
$\int\|f\|^p\,d\mu<\infty$ and $L^p$ for its quotient by almost-everywhere
equality. For finite $\mu(X)$, `BoundedContinuousFunction.toLp`
sends every bounded continuous function to its $L^p$ class.
On a compact space `ContinuousMap.toLp` composes this map with the
inclusion into bounded continuous functions. Both are continuous
linear maps under the library's Borel, second-countability, and
scalar-action hypotheses. With infinite total measure, an individual
bounded continuous function must first satisfy the $L^p$ membership
condition. See [§14.4.2.4](#14424-urysohn-cutoffs-with-finite-measure).
[Pinned definitions](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/LpSpace/ContinuousFunctions.lean#L49-L144).

**The circle satisfies every hypothesis.** The following table aligns the
instance arguments of `ContinuousMap.toLp_denseRange` with the circle
$X_h$, the field $E=\mathbb C$, the exponent $p=2$ and the measure
$\mu_h=$ `haarAddCircle`.

| Hypothesis in Lean | Where it holds for the circle |
|---|---|
| `[CompactSpace α]` | `AddCircle.compactSpace` (`Mathlib/Topology/Instances/AddCircle/Real.lean:33`): the quotient is the image of a compact interval. |
| `[NormalSpace α]` | $X_h$ is Hausdorff because $h\mathbb Z$ is closed in $\mathbb R$, and a compact Hausdorff space is normal: `NormalSpace.of_compactSpace_r1Space` (`Mathlib/Topology/Separation/Regular.lean:523–525`) separates two disjoint compact sets. |
| `[MeasurableSpace α] [BorelSpace α]` | The Borel structure of the circle. Instance supply retained [Lean]. |
| `[μ.WeaklyRegular]` | Two routes. `haarAddCircle` is `addHaarMeasure ⊤` (`AddCircle.lean:85–87`), and Haar measure is regular (`regular_haarMeasure`, additive version by `to_additive`, `Mathlib/MeasureTheory/Measure/Haar/Basic.lean:550–557`), hence weakly regular by the instance above. Alternatively, any finite measure on a metrizable space is weakly regular (`WeaklyRegular.of_pseudoMetrizableSpace_of_isFiniteMeasure`, `Regular.lean:1072–1076`). The statement of either instance is read; the bodies are retained [Lean]. |
| `[IsFiniteMeasure μ]` | `haarAddCircle` is a probability measure (`AddCircle.lean:89–90`). |
| `[SecondCountableTopologyEither α E]` | $E=\mathbb C$ is second countable. |
| `[Fact (1 ≤ p)]`, `hp : p ≠ ∞` | $p=2$. |

Only the `NormalSpace`, `OuterRegular` and `WeaklyRegular` hypotheses are
used for the indicator construction, along with the Borel and normed-space
interfaces and finiteness of the measure of the set being approximated.
Compactness makes every continuous function bounded. Global finiteness
supplies the full-domain `toLp` maps used in the range statement.

**Lemma A (small sets have small indicator norm).** Let $p\in(0,\infty)$,
$c\in E$ and $\varepsilon>0$. There is $\eta>0$ such that every measurable
$s$ with $\mu(s)\le\eta$ satisfies $\|c\,\mathbf 1_s\|_{L^p}\le\varepsilon$.

**Proof.** The norm equals $\|c\|\,\mu(s)^{1/p}$, and $t\mapsto\|c\|t^{1/p}$
is continuous at $0$ with value $0$. Choose $\eta$ so that
$\|c\|\eta^{1/p}\le\varepsilon$ and use monotonicity in $\mu(s)$. This is
`exists_eLpNorm_indicator_le` (`Mathlib/MeasureTheory/Function/LpSpace/Indicator.lean:39–59`),
which handles $p=0$ separately and proves the continuity claim from the
continuity of real powers at zero [Lean, read]. $\square$

**Lemma B (inner approximation by closed sets).** Let $\mu$ be a finite
measure on a metric space with its Borel $\sigma$-algebra. For every Borel
set $A$ and $\eta>0$ there is a closed $F\subseteq A$ with
$\mu(A\setminus F)<\eta$ and an open $U\supseteq A$ with
$\mu(U\setminus A)<\eta$.

**Proof.** Call a Borel set *good* if it has both properties for every
$\eta$. The empty set uses empty inner and outer sets. A nonempty closed set $F$ is good: take $F$ itself inside, and outside take
$U_n=\{x:d(x,F)<1/n\}$, open with $\bigcap_nU_n=F$ because $F$ is closed.
Continuity from above for the finite measure $\mu$ gives $\mu(U_n)\to\mu(F)$.
The complement of a good set is good, since complements exchange closed
with open and $A^c\setminus U^c=U\setminus A$. For a countable union indexed by $n=1,2,\ldots$,
$A=\bigcup_nA_n$ of good sets, choose closed $F_n\subseteq A_n$ and open
$U_n\supseteq A_n$ with errors below $\eta2^{-n-1}$. Then $U=\bigcup U_n$
is open and $\mu(U\setminus A)\le\sum\mu(U_n\setminus A_n)<\eta/2$. The
union $\bigcup F_n$ need not be closed, but $\mu(A\setminus\bigcup_{n\le N}F_n)$
decreases to $\mu(A\setminus\bigcup F_n)<\eta/2$ as $N\to\infty$ by
continuity from above, so a finite union of the $F_n$ serves as the closed
inner set. Good sets therefore form a $\sigma$-algebra containing the
closed sets, hence all Borel sets. $\square$

In the pinned library this is split. Outer approximation is
`MeasurableSet.exists_isOpen_sdiff_lt` (`Regular.lean:385–390`), which takes
an open $U$ with $\mu(U)<\mu(A)+\eta$ from outer regularity and subtracts
the finite measure of $A$ [Lean, read]. Inner approximation is
`MeasurableSet.exists_isClosed_sdiff_lt` (`Regular.lean:1036–1041`), which
assumes only `WeaklyRegular` and finite $\mu(A)$ and quotes the lemma
`exists_isClosed_lt_add` from the inner regularity of measurable sets by
closed sets. That inner regularity is produced from weak regularity by
`InnerRegularWRT.weaklyRegular_of_finite`, the general form of the
good-sets argument above. Its body is retained [Lean]. The metric proof
given here covers the circle, whose quotient metric is the distance to
$h\mathbb Z$. The Lean theorem has no metric hypothesis.

**Lemma C (the continuous cap for a closed set).** Let $\alpha$ be normal
with $\mu$ outer regular, let $s\subseteq u$ with $s$ closed, $u$ open and
$\mu(s)<\infty$, let $c\in E$, $p\in(0,\infty)$ and $\varepsilon>0$. There
is a continuous $f\colon\alpha\to E$ with $\|f(x)\|\le\|c\|$ for all $x$,
nonzero set contained in $u$, $f\in\mathcal L^p$, and
$\|f-c\,\mathbf 1_s\|_{L^p}\le\varepsilon$.

**Proof.** Take $\eta$ from Lemma A for $c$ and $\varepsilon$. Outer
regularity gives an open $V\supseteq s$ with $\mu(V)<\infty$ and
$\mu(V\setminus s)<\eta$. Put $v=u\cap V$, which is open, contains $s$ and
has finite measure. The sets $v^c$ and $s$ are closed and disjoint, so
Urysohn's lemma for the normal space $\alpha$ gives a continuous
$g\colon\alpha\to[0,1]$ with $g=0$ on $v^c$ and $g=1$ on $s$. Set
$f(x)=g(x)\,c$. Then $\|f(x)\|=g(x)\|c\|\le\|c\|$, and $\{x:f(x)\ne0\}$
lies in $v\subseteq u$. This is `Function.support`.

The key estimate is pointwise. If $x\in s$, then $f(x)=c=c\mathbf 1_s(x)$,
so the difference vanishes. If $x\in v\setminus s$, then
$\|f(x)-0\|\le\|c\|=\|c\,\mathbf 1_{v\setminus s}(x)\|$. If $x\notin v$,
then $f(x)=0$ and $x\notin s$, so both sides vanish. Hence
$\|f-c\,\mathbf 1_s\|\le\|c\,\mathbf 1_{v\setminus s}\|$ at every point,
and monotonicity of the $\mathcal L^p$ norm with
$\mu(v\setminus s)\le\mu(V\setminus s)<\eta$ gives the bound
$\varepsilon$ by Lemma A. Finally $f$ is the product of the bounded
function $g$ with the constant $c$, and $\|f\|\le\|c\|\mathbf 1_v$ with
$\mu(v)<\infty$, so $f\in\mathcal L^p$. $\square$

This is `exists_continuous_eLpNorm_sub_le_of_closed`
(`Mathlib/MeasureTheory/Function/ContinuousMapDense.lean:79–131`) [Lean, read].
The proof obtains $\eta$ at lines 86–88, the open $V$ at lines 90–91,
the Urysohn function at lines 95–97 with the disjointness of $v^c$ and $s$
supplied by $s\subseteq v$, the three pointwise cases at lines 106–115,
the support at lines 116–118, the $\mathcal L^p$ membership at lines
119–128, and the final monotonicity step at lines 129–131. Urysohn's
lemma itself, `exists_continuous_zero_one_of_isClosed`, is proved by
iterated midpoint interpolation in [§14.4.2.4](#14424-urysohn-cutoffs-with-finite-measure).

**Lemma D (the indicator of a measurable set).** Let $\alpha$ be normal
and $\mu$ weakly regular. For every measurable $t$ with $\mu(t)<\infty$,
every $c\in E$ and $\varepsilon>0$ there is a bounded continuous
$f\colon\alpha\to E$ in $\mathcal L^p$ with
$\|f-c\,\mathbf 1_t\|_{L^p}<\varepsilon$.

**Proof.** Choose $\delta>0$ such that any two functions of
$\mathcal L^p$ norm at most $\delta$ have a sum of norm less than
$\varepsilon$. For $p\ge1$ the triangle inequality allows
$\delta=\varepsilon/3$. Take $\eta$ from Lemma A for $c$ and $\delta$, and
a closed $s\subseteq t$ with $\mu(t\setminus s)<\eta$ from inner
approximation. Then $c\mathbf 1_s-c\mathbf 1_t=-c\mathbf 1_{t\setminus s}$
has norm at most $\delta$. Apply Lemma C with $u=\alpha$ to get a
continuous $f$ with $\|f\|\le\|c\|$ and $\|f-c\mathbf 1_s\|_{L^p}\le\delta$.
Writing $f-c\mathbf 1_t=(f-c\mathbf 1_s)+(c\mathbf 1_s-c\mathbf 1_t)$
gives the claim. $\square$

In Example 2, the sets $t$ are the two intervals, the closed inner sets
are the intervals shrunk by $\delta$, and the Urysohn functions are the
caps. The halving device is `exists_Lp_half`
(`Mathlib/MeasureTheory/Function/LpSeminorm/TriangleInequality.lean:81–85`),
which covers $p<1$ through the constant in the quasi-triangle inequality.
Its proof is read in [§14.4.2.3.1](#144231-finite-measure-simple-functions-in-lp).

**Lemma E (from simple functions to all of $\mathcal L^p$).** Let
$p\in(0,\infty)$ and let $P$ be a class of almost-everywhere strongly
measurable functions $\alpha\to E$ that is closed under addition and
satisfies Lemma D in the form: for every $c\in E$, measurable $t$ with
$\mu(t)<\infty$ and $\varepsilon>0$ there is $g\in P$ with
$\|g-c\mathbf 1_t\|_{L^p}\le\varepsilon$. Then for every
$f\in\mathcal L^p$ and $\varepsilon>0$ there is $g\in P$ with
$\|f-g\|_{L^p}\le\varepsilon$.

**Proof.** First, every $f\in\mathcal L^p$ is within $\eta$ of a simple
function $f'\in\mathcal L^p$. On the circle with $E=\mathbb C$ and
$p=2$ one can see this directly. Let $f_n$ round the real and imaginary
parts of $f$ towards zero to the nearest multiple of $2^{-n}$ and set
the result to $0$ where $|f|>n$. Then $f_n$ takes finitely many values,
$|f_n|\le|f|$, and $f_n\to f$ pointwise. Dominated convergence with the
integrable dominator $4|f|^2$ gives $\|f-f_n\|_2\to0$. Fix such an $f'$
with $\|f-f'\|_{L^p}\le\eta$, where $\eta$ is chosen so that two norms at
most $\eta$ add to less than $\varepsilon$.

Second, argue by induction on the simple function $f'$. A simple function
is a finite sum of terms $c\mathbf 1_s$ with pairwise disjoint supports.
If $c=0$ the term is zero and the hypothesis applied to $0\cdot\mathbf 1_\emptyset$
gives an approximant. If $c\ne0$ and $c\mathbf 1_s\in\mathcal L^p$, then
$\mu(s)<\infty$, so Lemma D applies directly. For a sum $f_1+f_2$ with
disjoint supports and $f_1+f_2\in\mathcal L^p$, both summands lie in
$\mathcal L^p$ because $\|f_1+f_2\|^p=\|f_1\|^p+\|f_2\|^p$ pointwise.
Halve the target, approximate each summand by $g_1,g_2\in P$, and use
$g_1+g_2\in P$ with the triangle estimate. $\square$

This is `MemLp.induction_dense`
(`Mathlib/MeasureTheory/Function/SimpleFuncDenseLp.lean:847–894`) [Lean, read].
The proof dismisses $p=0$ at lines 855–858, reduces to simple functions
at lines 859–868 through `exists_Lp_half` and
`MemLp.exists_simpleFunc_eLpNorm_sub_lt`, and runs
`SimpleFunc.induction` (`Mathlib/MeasureTheory/Function/SimpleFunc.lean:1260`)
at lines 869–894 with the two cases above. The zero case at lines
871–878, the finite-measure deduction `measure_lt_top_of_memLp_indicator`
(`SimpleFuncDenseLp.lean:343`) at line 879, and the disjoint splitting
`memLp_add_of_disjoint` at lines 885–886 are the places where the
hypotheses are consumed. The density of simple functions in $L^p$ behind
`exists_simpleFunc_eLpNorm_sub_lt` and `Lp.simpleFunc.denseRange`
(`SimpleFuncDenseLp.lean:671–673`) is expanded in [§14.4.2.3.1](#144231-finite-measure-simple-functions-in-lp).
The dominated convergence proof above covers the circle case.

**Theorem (continuous functions are dense in $L^p$).** Let $\alpha$ be a
normal space with its Borel $\sigma$-algebra, $\mu$ a weakly regular
measure, $E$ a normed space, and $1\le p<\infty$. Then the classes of
bounded continuous functions are dense in $L^p(\mu;E)$. If $\alpha$ is
compact and $\mu$ is finite, the continuous linear map
$C(\alpha,E)\to L^p(\mu;E)$ has dense range. In particular, for every
$h>0$, $C(X_h,\mathbb C)$ is dense in $L^2(\mu_h)$.

**Proof.** Take $P$ to be the class of bounded continuous functions in
$\mathcal L^p$. It is closed under addition and consists of measurable
functions. Lemma D supplies the indicator step: the function produced
there is bounded by $\|c\|$. Lemma E then gives, for any representative
$f$ of a class in $L^p$ and any $\varepsilon>0$, a bounded continuous
$g$ with $\|f-g\|_{L^p}\le\varepsilon$. The distance in $L^p$ between the
class of $f$ and the class of $g$ is this norm, so the classes with
bounded continuous representatives are dense. For compact $\alpha$ every
continuous function is bounded, so the range of $C(\alpha,E)\to L^p$
contains the range of the bounded continuous map, and a superset of a
dense set is dense. The circle case follows from the alignment table. $\square$

The pinned chain is `MemLp.exists_boundedContinuous_eLpNorm_sub_le`
(`ContinuousMapDense.lean:233–280`), which applies `induction_dense` to the
class of bounded continuous functions and proves the indicator step at
lines 255–280 exactly as in Lemma D; `Lp.boundedContinuousFunction_dense`
(lines 321–330), which passes from the representative to the $L^p$ class
through `Lp.edist_toLp_toLp`; `BoundedContinuousFunction.toLp_denseRange`
(lines 349–352), which identifies the subgroup with the range of `toLp` by
`range_toLp` (`Mathlib/MeasureTheory/Function/LpSpace/ContinuousFunctions.lean:108`);
and `ContinuousMap.toLp_denseRange` (lines 361–365), which uses
`DenseRange.mono` with the inclusion of ranges given by
`f.toContinuousMap`. All four bodies are read [Lean, read]. The identity
`Lp.edist_toLp_toLp` and the general `DenseRange.mono` are named inputs
[Lean].

**Remark (where regularity is really used).** Lemma C uses only outer
regularity, and Lemma D adds the inner approximation by closed sets. On
the circle both come for free from Lemma B, because the measure is finite
and the space is metric. The library hypothesis `WeaklyRegular` is the
abstract form of exactly these two approximations, and nothing stronger
is consumed: the inner-by-compact clause of `Regular` is never invoked in
the compact-space theorem, although the Haar instance provides it. The
version with compactly supported approximants,
`MemLp.exists_hasCompactSupport_eLpNorm_sub_le` (lines 135–185), does use
`Regular` together with local compactness, inserting a compact $k$ with
$s\subseteq\operatorname{int}k$ at lines 169–170. The circle does not
need it.

**Remark (Lusin and Urysohn are not the same lemma).** Urysohn's lemma
is purely topological and produces one function between two disjoint
closed sets. Lusin's theorem states that a measurable function agrees
with a continuous function outside a set of small measure. The pinned
proof uses Urysohn, applied once per indicator, and never Lusin. The
textbook route through Lusin would also prove the theorem, but it is a
different argument, with a different dependency on the measure, and it is
not what the archive's Mathlib pin does.

**Consumer (back to Poisson).** The Lean chain
`span_fourier_closure_eq_top` $\to$ `span_fourierLp_closure_eq_top`
(`AddCircle.lean:261–269`) maps the uniformly dense character span through
`ContinuousMap.toLp` and uses the dense range just proved: the closure of
the image of a dense submodule under a continuous linear map with dense
range is everything. With this supply, the density lemma of §14.4.2.1 is
complete without named gaps on its measure-theoretic side: uniform density
of trigonometric polynomials (§14.4.2.2), the inequality
$\|P-F\|_2\le\|P-F\|_\infty$ on continuous functions, and the present
theorem together give $L^2$ density of the trigonometric polynomials.
The reconstruction theorem of §14.4.2.1 then yields the uniqueness of
Fourier coefficients used at the end of the Poisson proof. The Hilbert
basis machinery `HilbertBasis.mk` and `HilbertBasis.hasSum_repr` remains a
named input for the $L^2$ expansion, and the real-strip trace application
keeps its [Open] status.

**Notes on the reading.** The pinned Mathlib commit is
`0df444a360eaa60ab8c11dca51a86af692955474`, fixed by the archive manifest
(`lean/lake-manifest.json:6–13`) of the bundle with SHA-256
`9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. The
file `ContinuousMapDense.lean` at that pin has SHA-256
`cfc609acec4ddfb845c07c6628ddb6b67d6114899ef6080a560144608dde245a`. The
two hand calculations and the metric good-sets proof of Lemma B are
textbook exposition [Expository]. Reading the source and building this
book do not constitute a kernel check.

| File and lines at the pin | Role | Reading |
|---|---|---|
| [`Mathlib/MeasureTheory/Function/ContinuousMapDense.lean:79–131`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/ContinuousMapDense.lean#L79-L131) | Lemma C: outer open set, Urysohn cap, three pointwise cases, support and membership. | Read here |
| [`ContinuousMapDense.lean:233–280`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/ContinuousMapDense.lean#L233-L280) | Lemma D inside the bounded continuous version of the density theorem: halving, inner closed set, the cap, the triangle step. | Read here |
| [`ContinuousMapDense.lean:321–336,349–352,361–365`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/ContinuousMapDense.lean#L321-L365) | From representatives to $L^p$ classes, to the range of `toLp`, to the compact-space statement. | Read here |
| [`Mathlib/MeasureTheory/Function/SimpleFuncDenseLp.lean:847–894`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/SimpleFuncDenseLp.lean#L847-L894) | Lemma E: reduction to simple functions and the two-case induction. | Read here |
| [`Mathlib/MeasureTheory/Function/LpSpace/Indicator.lean:39–59`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/LpSpace/Indicator.lean#L39-L59) | Lemma A. | Read here |
| [`Mathlib/MeasureTheory/Measure/Regular.lean:308–346,385–390,1036–1041`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Regular.lean#L308-L346) | Regularity classes, regular implies weakly regular, and the two approximation statements of Lemma B. | Classes and the two short bodies read; `exists_isClosed_lt_add` and `weaklyRegular_of_finite` retained |
| [`Mathlib/Topology/Separation/Regular.lean:523–525`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/Separation/Regular.lean#L523-L525) · [`Mathlib/Topology/Instances/AddCircle/Real.lean:33`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/Instances/AddCircle/Real.lean#L33) · [`Mathlib/MeasureTheory/Measure/Haar/Basic.lean:550–557`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Haar/Basic.lean#L550-L557) | The circle instances of the alignment table. | Statements read; bodies retained [Lean] |
| [`Mathlib/Topology/UrysohnsLemma.lean:322`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/UrysohnsLemma.lean#L322) · [`Mathlib/MeasureTheory/Function/LpSeminorm/TriangleInequality.lean:81–85`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/LpSeminorm/TriangleInequality.lean#L81-L85) · [`SimpleFuncDenseLp.lean:343,671–673`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/SimpleFuncDenseLp.lean#L671-L673) | Urysohn's lemma is read in [§14.4.2.4](#14424-urysohn-cutoffs-with-finite-measure). The halving constant, finite-measure deduction and simple-function density are read in [§14.4.2.3.1](#144231-finite-measure-simple-functions-in-lp). | [Lean, read] for the cited bodies |
| [`Mathlib/Analysis/Fourier/AddCircle.lean:261–269`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Fourier/AddCircle.lean#L261-L269) | The consumer `span_fourierLp_closure_eq_top`. | Inherited from §14.4.2.1 |

For the classical background see Terence Tao's 245A notes, where Theorem
15 lists simple functions, step functions and continuous compactly
supported functions as dense in $L^1$ and Theorem 18 is Lusin's theorem
[Tao, 245A Notes 2](https://terrytao.wordpress.com/2010/09/19/245a-notes-2-the-lebesgue-integral/).
The Mathlib file is by Heather Macbeth (2021) and its header describes
the same three-step plan followed here
[Mathlib docs](https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Function/ContinuousMapDense.html).


The next three subsections follow the approximation from a representative
to a compactly supported continuous function. In [§14.4.2.3.1](#144231-finite-measure-simple-functions-in-lp), read
each nonzero fiber as a finite-measure step. In [§14.4.2.4](#14424-urysohn-cutoffs-with-finite-measure), read the
cutoff from its plateau on the closed set through the two ramps to zero
outside the open neighborhood. In [§14.4.2.5](#14425-compactly-supported-continuous-functions-are-dense-in-l2), the compact inner set
and its compact neighborhood control the missing mass and the closed support.

##### 14.4.2.3.1 Finite-measure simple functions in Lp

The [Riesz–Thorin interpolation companion](14-lp-interpolation.md) uses this density theorem to pass two compatible endpoint bounds to an intermediate class on σ-finite measure spaces. [Expository]

The [Marcinkiewicz weak-type interpolation companion](14-marcinkiewicz-interpolation.md) uses distribution functions and complementary amplitude cuts to obtain a strong intermediate bound for sublinear operators. It uses simple-class density to identify the norm extension for nonnegative outputs, including the real-line maximal average. [Expository]

At $p=1$, this density theorem supplies the dense inclusion used to [extend the simple integral](./02-functional-equations-and-primitive-characters.md#banach-dense-extension).

**Motivation.** Lemma E starts with an approximation procedure for indicators
of finite-measure sets. To use that procedure on an arbitrary $L^p$ class,
we first have to produce finitely many such sets and control the error of
the resulting simple function. This step precedes the compact inner
approximation and continuous transition of [§14.4.2.5](#14425-compactly-supported-continuous-functions-are-dense-in-l2).

**Example 1 (a vector staircase on the line).** Use Lebesgue measure and
the Euclidean norm on $\mathbb R^2$. For $n\ge1$, put $I_n=[n,n+1)$,
and let $u_n=(1,0)$ for odd $n$, $u_n=(0,1)$ for even $n$. Define
$f(x)=2^{-n}u_n$ on $I_n$ and $f(x)=0$ elsewhere. The truncations
$s_N=\sum_{n=1}^N 2^{-n}u_n\mathbf 1_{I_n}$ are simple and converge
pointwise to $f$. Their nonzero sets have measure $N$. Each interval
has length one, so $\int_{\mathbb R}\|f\|^p=\sum_{n\ge1}2^{-np}
=1/(2^p-1)$ for $p>0$. The retained intervals contribute zero to
the error, so $\|f-s_N\|_p^p=\sum_{n>N}2^{-np}=2^{-Np}/(2^p-1)$.
Taking the $p$th root gives the class distance for $1\le p<\infty$.
At $p=2$, three intervals give squared error $1/192$. The nonzero
set of $f$ has infinite measure.

**Example 2 (counting measure on an uncountable set).** Equip an uncountable
discrete set $X$ with all subsets measurable and counting measure. Each
finite-measure set is finite, and a countable union of finite sets cannot
cover $X$. Choose distinct points $x_n$, $n\ge1$, and set $f(x_n)=3^{-n}$
and $f=0$ elsewhere. The finite truncations
$t_N=\sum_{n=1}^N 3^{-n}\mathbf 1_{\{x_n\}}$ converge pointwise to $f$.
Integrating on the singletons gives $\int_X |f|^p=1/(3^p-1)$ and
$\|f-t_N\|_p^p=\sum_{n>N}3^{-np}=3^{-Np}/(3^p-1)$.
In particular $\|f\|_1=1/2$, and keeping four points gives $L^1$
error $1/162$. The empty set is the only null set, so the class distance
equals the distance of the displayed representatives.

**Definitions.** Let $(X,\mathcal A,\mu)$ be any measure space and $E$ a
normed additive commutative group, with its Borel structure when discussing
measurability. A simple function has finite range and measurable fibers.
Write $S(s)=\{x:s(x)\ne0\}$. Strong measurability means being a pointwise
limit of simple functions. Almost-everywhere strong measurability means
agreement almost everywhere with such a limit. For $p>0$, write
$\|f\|_p=(\int_X\|h(x)\|^p\,d\mu(x))^{1/p}$ using a strongly measurable
representative $h$ of $f$. The condition $f\in\mathcal L^p$
(Lean's `MemLp`) requires such a representative and finite $\|f\|_p$.
The space $L^p$ consists of the corresponding almost-everywhere classes.
For a strongly measurable $h$, the scalar function $x\mapsto\|h(x)\|$
is measurable as the pointwise limit of the norms of its simple approximants.

**Lemma (fibers and indicator tails).** For a simple function $s$ and
$0<p<\infty$, one has $s\in\mathcal L^p$ precisely when
$\mu(S(s))<\infty$. For $f\in\mathcal L^p$ and its strongly measurable
representative $h$, put $A_m=\{x:\|h(x)\|>1/m\}$ for integers $m\ge1$.
Then $\mu(A_m)\le m^p\|f\|_p^p$ and $\|h-h\mathbf 1_{A_m}\|_p\to0$.

**Proof.** The integral of $\|s\|^p$ is
$\sum_{c\in s(X),\,c\ne0}\|c\|^p\mu(s^{-1}(\{c\}))$.
Each coefficient is strictly positive. Thus finiteness is equivalent
to finite measure of each nonzero fiber, or of their finite union.
For the tail, $\|h\|^p\ge m^{-p}\mathbf 1_{A_m}$. The error power
$\|h\|^p\mathbf 1_{X\setminus A_m}$ tends pointwise to zero, also at
points where $h=0$, and is bounded by the integrable $\|h\|^p$.
Dominated convergence gives the norm limit. Restricting the defining
simple approximants to $A_m$ shows strong measurability of
$h\mathbf 1_{A_m}$. In particular $S(h)=\bigcup_m A_m$ carries a
$\sigma$-finite restricted measure. $\square$

**Theorem (finite-measure simple density and descent).** For any measure
space, any normed additive commutative group $E$, and $1\le p<\infty$,
every $f\in\mathcal L^p(\mu;E)$ has simple approximants $q_N$ with
$\mu(S(q_N))<\infty$ and $\|f-q_N\|_p\to0$. Their almost-everywhere
classes converge to $[f]$ in $L^p(\mu;E)$ and the set of all such
simple classes is dense. [Lean, read]

**Proof.** Choose a strongly measurable $h$ equal almost everywhere to $f$, and
simple $r_j$ tending to $h$ pointwise. The limit is Borel measurable.
Indeed, distances from $r_j$ to any nonempty closed set are measurable
scalars, and their limit has zero set the preimage of that closed set;
the empty set has empty preimage. Let $D=\{0\}\cup\bigcup_j r_j(X)$.
This is countable and $h(X)\cup\{0\}\subseteq\overline D$. The closure
is a separable metric space, and a subspace is separable because it
inherits a countable base from which one can choose a countable dense
subset. Thus $h(X)\cup\{0\}$ has a dense sequence, which we enumerate
starting with $a_0=0$ and repeating terms if needed. This supplies the
almost-everywhere separable range of $f$.

For $N\ge0$, set $q_N(x)=a_k$ where $k$ is the least index minimizing
$\|h(x)-a_k\|$ among $0\le k\le N$. Selecting $k$ requires strictly
smaller distance than at every earlier index and at most the distance
at each later index. These are finitely many measurable comparisons.
Each fiber of $q_N$ is a finite union of the corresponding selecting
sets, including when candidate values repeat. Once a candidate lies
within a given positive distance of $h(x)$, all subsequent minima are
at most that distance. Hence $q_N(x)\to h(x)$. Comparison with $a_0$
and the triangle inequality give $\|h-q_N\|\le\|h\|$ and
$\|q_N\|\le2\|h\|$ pointwise.

The second bound gives $\int_X\|q_N\|^p\le 2^p\|f\|_p^p$, so the fiber
lemma yields finite measure of $S(q_N)$. The first bounds the measurable
error power by the integrable $\|h\|^p$. Dominated convergence and
continuity of the $p$th root give $\|h-q_N\|_p\to0$.
For an approximant restricted to a specified finite-measure region,
use $\|h-q_N\mathbf 1_{A_m}\|_p^p=\int_{A_m}\|h-q_N\|^p+
\int_{X\setminus A_m}\|h\|^p$. Given $\varepsilon>0$, first choose $m$
so that the second integral is less than $\varepsilon^p/2$, then $N$
so that the integral of $\|h-q_N\|^p$ on the whole space is less than
$\varepsilon^p/2$.

Changing either representative on a null set preserves the difference
almost everywhere. Thus $d([f],[g])=\|f-g\|_p$ is well defined.
The difference of two strongly measurable representatives is strongly
measurable, by subtracting their defining simple approximants. Minkowski
gives finiteness and the triangle inequality, and a nonnegative
function has integral zero only when it vanishes almost everywhere.
Consequently $d([f],[q_N])=\|h-q_N\|_p$ proves convergence in the
quotient. For measurable representatives, their nonzero sets have the
same measure whenever the representatives agree almost everywhere.
$\square$

**Notes.** The $\sigma$-finite cover in the lemma concerns the nonzero
set of one representative. The theorem allows arbitrary measures, as
Example 2 illustrates. The group can be incomplete and nonseparable.

Each $q_N$ is the sum of $c\mathbf 1_{\{q_N=c\}}$ over its nonzero
values. At $1\le p<\infty$, spend less than $\varepsilon/2$ on
approximating $f$ by $q_N$, and at most $\varepsilon/(2k)$ on each of
its $k>0$ nonzero fibers using the indicator approximation in Lemma E.
Minkowski gives total error at most $\varepsilon$. If $k=0$, apply
the indicator approximation to the empty set. This is the input for
the compact-support argument of [§14.4.2.5](#14425-compactly-supported-continuous-functions-are-dense-in-l2).

At $p=\infty$, the scalar $f=1$ on the Lebesgue line has distance at
least $1$ from every finite-measure supported simple function because
the complement of the approximant's nonzero set has infinite measure. The zero function
attains the infimum $1$. Even unrestricted simple functions can fail
for a general target. On the positive integers with counting measure
let $f(n)=e_n$ in $\ell^2$, the unit coordinate vectors. The finite
truncations make $f$ strongly measurable, and $\|f\|_\infty=1$.
A simple function takes the same value at some distinct $n,m$.
The errors at those indices have sum at least
$\|e_n-e_m\|=\sqrt{2}$. Since counting measure has no nonempty null
sets, the essential supremum error is at least $1/\sqrt{2}$.

**Source notes.** The pinned representative theorem
`MemLp.exists_simpleFunc_eLpNorm_sub_lt` admits all finite extended
exponents. At $p=0$ its seminorm convention is zero and its conclusion
gives no finite-support condition. For positive finite $p$, the
nearest-point and fiber arguments also work below one. The class result
`Lp.simpleFunc.denseRange` uses $1\le p$ and $p\ne\infty$.
In `MemLp.induction_dense`, the first error is the approximation by a
simple representative and the second is its approximation by the desired
class of functions. Its disjoint-sum case splits integrability between
summands and adds their approximation errors. The lemma `exists_Lp_half`
gives a positive tolerance for two errors using Mathlib's finite
`LpAddConst` and yields a strict bound. In the normed range and for finite $\delta$,
$\delta/3$ serves for a strict bound of $\delta$.
Chapter 3 reads the definition of the same nearest-point sequence in
its box-integral comparison. [Chapter 3](03-landau-window-criterion.md#fubini-and-the-box-comparison-on-a-rectangle)
The threshold localization above is an additional textbook estimate.
Tao's Theorem 15(1) gives the classical scalar Lebesgue $L^1$ case.
[245A Notes 2](https://terrytao.wordpress.com/2010/09/19/245a-notes-2-the-lebesgue-integral/)

| Reading | Source | Role |
|---|---|---|
| Inherited, call sites reread | [ContinuousMapDense.lean:135–166](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/ContinuousMapDense.lean#L135) | Calls induction_dense at 146 and exists_Lp_half at 157. Compact inner approximation and Urysohn transition are inherited from §14.4.2.5. |
| Read | [SimpleFuncDense.lean:56–125,154–183](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/SimpleFuncDense.lean#L56) | Least-index nearest point, dense sequence and initial zero error bound. |
| Read | [SimpleFuncDenseLp.lean:69–198](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/SimpleFuncDenseLp.lean#L69) | Error and size majorants, dominated convergence, membership and almost-everywhere replacement. |
| Read | [SimpleFuncDenseLp.lean:267–310,335–349](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/SimpleFuncDenseLp.lean#L267) | Finite fibers, finite support and indicator deduction. |
| Read | [SimpleFuncDenseLp.lean:368–381,637–676](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/SimpleFuncDenseLp.lean#L368) | Simple subgroup, dense embedding and dense range. |
| Read | [SimpleFuncDenseLp.lean:847–894](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/SimpleFuncDenseLp.lean#L847) | Zero exponent, representative reduction, indicator case and disjoint-sum case. |
| Read | [LpSeminorm/TriangleInequality.lean:81–100](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/LpSeminorm/TriangleInequality.lean#L81) | Positive tolerance for two errors via the finite addition constant. |
| Read | [StronglyMeasurable/Basic.lean:659–679](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/StronglyMeasurable/Basic.lean#L659) | Countable simple ranges and separable range. |
| Read | [StronglyMeasurable/AEStronglyMeasurable.lean:66–69,170–185,641–655](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/StronglyMeasurable/AEStronglyMeasurable.lean#L66) | Almost-everywhere representative and separability. |
| Read | [LpSpace/Basic.lean:104–122,178–186,276–280](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/LpSpace/Basic.lean#L104) | Class constructor, representative and distance identity. |
| Retained [Lean] | [SimpleFuncDenseLp.lean:89–124](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/SimpleFuncDenseLp.lean#L89) | SimpleFunc.measurable_bind, lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top and tendsto_lintegral_of_dominated_convergence. |
| Retained [Lean] | [SimpleFuncDenseLp.lean:169–177,273–285,869–894](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/SimpleFuncDenseLp.lean#L169) | Lp.tendsto_Lp_iff_tendsto_eLpNorm'', FinMeasSupp.of_lintegral_ne_top, SimpleFunc.induction and memLp_add_of_disjoint. |
| Retained [Lean] | [LpSpace/Basic.lean:104–122](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/LpSpace/Basic.lean#L104) | AEEqFun.coeFn_mk and the underlying quotient implementation. |
| Retained [Lean] | [SimpleFuncDense.lean:122–125,154–164](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/SimpleFuncDense.lean#L122) | denseSeq and denseRange_denseSeq. |
| Retained [Lean] | [LpSeminorm/TriangleInequality.lean:81–100](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/LpSeminorm/TriangleInequality.lean#L81) | The underlying primed eLpNorm_add_le estimate and LpAddConst_lt_top. |

#### 14.4.2.4 Urysohn cutoffs with finite measure

**Motivation.** A continuous approximation to an indicator has two jobs. It must take
the correct values on the closed set and away from its open
neighborhood. It must also confine the transition to a region of small
measure. Normality supplies the function, and outer regularity lets us
choose the size of that region. The closed-set cap in Lemma C combines
these two steps.

**Example 1 (a circle arc).** Use the coordinate $t\in[0,1)$ on
$\mathbb R/\mathbb Z$, with probability measure $dt$. Set
$F=[1/4,1/2]$ and choose $0<d<1/4$. Take $U=V=(1/4-d,1/2+d)$.
Set $g=1$ on $F$, set $g=0$ off $V$, and on the two remaining intervals
set $g(t)=(t-(1/4-d))/d$ on the left and $g(t)=((1/2+d)-t)/d$
on the right. These formulas agree at the joins and the function
vanishes near the coordinate seam. For any complex $c$, put $f=cg$.
On each ramp the magnitude of $f-c\mathbf 1_F$ is $|c|s/d$, where
$s\in(0,d)$ is distance from the outer endpoint of the ramp. Each ramp
contributes $|c|^2d^{-2}\int_0^d s^2\,ds=|c|^2d/3$.
Thus $\|f-c\mathbf 1_F\|_2^2=2|c|^2d/3$ and
$\|f\|_2^2=|c|^2(1/4+2d/3)$. The estimate based only on the transition
set gives squared error at most $2|c|^2d$. At $c=1$ and $d=1/24$, the
actual norm of the error is $1/6$. Here $\{g\ne0\}=U$ and its closure
includes both endpoints of $U$.

**Example 2 (localizing on the real line).** With Lebesgue measure take
$F=[0,1]$, $U=\mathbb R$, and $V=(-d,1+d)$ for $d>0$. Use $g=1$ on $F$
and $g=0$ off $V$. On $(-d,0)$ use $(x+d)/d$ and on $(1,1+d)$
use $(1+d-x)/d$. The formulas match at $-d,0,1,1+d$, so $g$ is
continuous. Here $\mu(V)=1+2d$ and $\mu(V\setminus F)=2d$.
For $f=2g$, each ramp contributes
$4\int_0^d(s/d)^2\,ds=4d/3$ to the squared error. Hence
$\|f-2\mathbf 1_F\|_2^2=8d/3$, whereas the bound from the measure
of the two ramps alone is $8d$. The plateau contributes $4$ to the squared
norm of $f$, so $\|f\|_2^2=4+8d/3$. For $d=1/96$ the error again has
norm $1/6$. The nonzero set is $V$ and its closure is $[-d,1+d]$.

**Definition.** For a scalar or vector-valued function $a$, write
$S(a)=\{x:a(x)\ne0\}$ for Mathlib's `Function.support`. Its closure
$\overline{S(a)}$ is the closed support. A space is normal here if
disjoint closed sets have disjoint open neighborhoods. Given a closed
$C$ in an open $O$, normality separates $C$ and $X\setminus O$ by open
sets $W,B$ respectively. Since $W\cap B=\varnothing$,
$C\subseteq W\subseteq\overline W\subseteq X\setminus B\subseteq O$.
This is the shrinking step. [`Mathlib/Topology/Separation/Regular.lean:477–484`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/Separation/Regular.lean#L477-L484).

**Lemma (continuous separation).** In a normal space $X$, for every
closed $C\subseteq O$ with $O$ open, there exists a continuous
$h:X\to[0,1]$ with $h=0$ on $C$ and $h=1$ on $X\setminus O$.

**Proof.** For each pair $P=(C,O)$ choose a shrinking $W$ as above. Define
$P_L=(C,W)$ and $P_R=(\overline W,O)$. Both are again closed-in-open pairs.
Use subscripts for further splits, so that $P_{LR}$ is the right child of
$P_L$. Write $C_Q,O_Q$ for the sets of a pair $Q$.
For every pair simultaneously start with
$a_{0,P}=\mathbf 1_{X\setminus O_P}$ and define
$a_{n+1,P}=(a_{n,P_L}+a_{n,P_R})/2$.

By induction every $a_{n,P}$ lies in $[0,1]$, equals zero on $C_P$ and
one off $O_P$. Indeed both children have those endpoint properties on
the parent's prescribed sets, and the midpoint preserves them. At
depth zero $a_{0,P_R}=a_{0,P}\le a_{0,P_L}$ by nesting of the open sets,
so $a_{0,P}\le a_{1,P}$. If $a_{n,P}\le a_{n+1,P}$ for all pairs,
averaging the two inequalities for the children gives the next one.
This gives the monotonicity used by the source, whose proof also records
the two-sided comparison with the child approximations. The pointwise
supremum $h_P=\sup_{n\ge0}a_{n,P}$ is therefore their limit, has the same
range and endpoint values, and satisfies
$h_P=(h_{P_L}+h_{P_R})/2$ by taking limits in the recursion.

For continuity, for every $P,x,n$ we show that $x$ has a neighborhood
on which $|h_P(y)-h_P(x)|\le r_n=(3/4)^n$. For $n=0$ use the
range bound. Suppose the claim holds at depth $n$ for all pairs.

- If $x\in O_{P_L}$, intersect this open neighborhood with the one
  given by induction for $P_L$. Both $x$ and $y$ belong to $C_{P_R}$,
  so the right child's values vanish. The midpoint has oscillation
  from $x$ at most $r_n/2\le r_{n+1}$.
- If $x\notin O_{P_L}$, it lies in the open complement of
  $C_{P_{LR}}$, since $C_{P_{LR}}\subseteq O_{P_L}$. On this neighborhood
  both $x$ and $y$ are outside $O_{P_{LL}}\subseteq C_{P_{LR}}$.
  The function $h_{P_{LL}}$ is identically one there. Intersect with the
  induction neighborhoods for $P_{LR}$ and $P_R$. Expanding the left
  midpoint gives $h_P=h_{P_{LL}}/4+h_{P_{LR}}/4+h_{P_R}/2$.
  The first term cancels in the difference, giving
  $r_n/4+r_n/2=r_{n+1}$.

Since $r_n\to0$, $h_P$ is continuous at each $x$. The fixed implementation
packages the splitting rule in a structure `Urysohns.CU` with a
predicate on admissible pairs. The normal-space theorem uses the
always-true predicate and starts with the closed zero set and the
complement of the closed one set. [Lean, read].
[`Mathlib/Topology/UrysohnsLemma.lean:105–339`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/UrysohnsLemma.lean#L105-L339).

**Theorem (finite-measure cutoff).** Let $X$ be normal with its Borel
$\sigma$-algebra and an outer regular measure $\mu$. Let $F\subseteq U$,
with $F$ closed, $U$ open and $\mu(F)<\infty$. For every $\eta>0$ there
are an open $V\supseteq F$ with $\mu(V)<\infty$ and
$\mu(V\setminus F)<\eta$, and a continuous $g:X\to[0,1]$ with
$g|_F=1$ and $S(g)\subseteq v=U\cap V$. For every $c$ in a
real normed vector space (including $\mathbb C$ with real scalars),
$f=gc$ belongs to $\mathcal L^2(\mu)$, and
$\|f-c\mathbf 1_F\|_2^2\le\|c\|^2\mu(v\setminus F)$.
In particular for every $\varepsilon>0$ one can obtain error
strictly below $\varepsilon$.

**Proof.** Outer regularity gives open $V\supseteq F$ with
$\mu(V)<\mu(F)+\eta<\infty$. Additivity on the disjoint Borel sets
$F$ and $V\setminus F$ gives the desired excess bound. Then
$F\subseteq v$ and $\mu(v)\le\mu(V)$. The separation lemma with
$C=F$ and $O=v$ gives $g=1-h_{(F,v)}$. In the source the call instead
orders the closed sets as $X\setminus v,F$, giving the zero and one
values directly. Both descriptions give the required constraints.

The value $g=1$ on $F$ makes $f=c$ there. Outside $v$ both $f$ and
$c\mathbf 1_F$ vanish. On $v\setminus F$ their difference is $gc$,
of norm at most $\|c\|$. Thus
$\|f-c\mathbf 1_F\|\le\|c\|\mathbf 1_{v\setminus F}$
and $\|f\|\le\|c\|\mathbf 1_v$ pointwise. The scalar $g$ is Borel
measurable and can be approximated pointwise by scalar simple functions
by rounding down on dyadic meshes. Multiplying these simple functions
by $c$ proves strong measurability even when the full vector space
is nonseparable. Integrating the squares gives the claimed error
and $\|f\|_2^2\le\|c\|^2\mu(v)<\infty$. For $c\ne0$ use
$\eta=(\varepsilon/\|c\|)^2$ and the strict excess inequality. For
$c=0$ the error is zero. Mathlib uses the same three pointwise cases
and indicator domination at finite exponent, with separate lemmas for
the indicator norm and `MemLp`. [Lean, read] for the producer at
$p=2$. [`Mathlib/MeasureTheory/Function/ContinuousMapDense.lean:79–131`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/ContinuousMapDense.lean#L79-L131).

**Remarks.** Compactness and global finiteness play separate roles on
the circle. Compact Hausdorff topology gives normality and makes every
continuous scalar function bounded. Probability Haar measure gives the
global finite-measure premise of `toLp`. The inherited outer
approximation still supplies a *small excess* for the error bound.
For a general Borel set of finite measure the inherited inner
closed approximation and the triangle estimate in Lemma D feed
this cap into the simple-function step of [§14.4.2.3.1](#144231-finite-measure-simple-functions-in-lp).

On $\mathbb R$, dropping finiteness of $F$ allows $F=U=\mathbb R$.
For $c=1$ the cutoff must then equal one everywhere, and its squared
integral is infinite. Even when $F=[0,1]$, applying separation with
$U=\mathbb R$ alone allows $g\equiv1$, with infinite squared error off
$F$. The size bounds in the theorem come from $V$. The same constant
function disproves a full-domain finite-exponent `toLp` for bounded
continuous functions with Lebesgue measure on $\mathbb R$.

From $S(g)\subseteq v$ one obtains $\overline{S(g)}\subseteq\overline v$.
The circle example has boundary points of $U$ in the closed support,
even though $g$ vanishes there. To arrange closed support inside $v$,
one may first shrink to an open $W$ with
$F\subseteq W\subseteq\overline W\subseteq v$ and then separate using $W$.
The production lemma states the nonzero-set containment. Compact
support in a general space requires a separate compactness argument.

Urysohn's original proof in Appendix III, §25, takes the threshold
of a nested family of open sets and bounds its change on a neighborhood.
DiBenedetto gives a dyadic-neighborhood exposition. The proof here
follows the pinned Mathlib pointwise midpoint limit and its local
oscillation estimate. [Urysohn, pp. 290–291](https://doi.org/10.1007/BF01208659).
[DiBenedetto, *Real Analysis*, Ch. I, §2, pp. 19–20](https://doi.org/10.1007/978-1-4612-0117-5).

| Source at the archive pin | Reading and role |
|---|---|
| [`Mathlib/Topology/UrysohnsLemma.lean:105–233,240–272,274–339`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/UrysohnsLemma.lean#L105-L339) | Read here. Pair splitting, midpoint approximations, limit, continuity and normal-space wrapper. |
| [`Mathlib/Topology/Separation/Regular.lean:477–484`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/Separation/Regular.lean#L477-L484) | Read here. Normal shrinking. |
| [`ContinuousMapDense.lean:79–131`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/ContinuousMapDense.lean#L79-L131) | Read here at the cutoff interface. Regular approximation and simple-function density are inherited from §14.4.2.3. |
| [`Mathlib/MeasureTheory/Function/LpSpace/ContinuousFunctions.lean:49–103`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/LpSpace/ContinuousFunctions.lean#L49-L103) | Read for the finite-measure interface. |
| `Metric.nhds_basis_closedBall_pow`, `tendsto_atTop_ciSup`, `dist_midpoint_midpoint_le`, `MemLp.smul` | Library inputs, proof bodies retained [Lean]. |

The archive SHA-256 is
`9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`.
Its manifest fixes Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`.
The proofs above were compared with the specified source bodies.
Reading and building the book are separate from Lean kernel verification.

The same Urysohn separation principle supplies [norm-preserving Tietze extension](14-norm-preserving-tietze-extension.md) for prescribed values on a closed set.

#### 14.4.2.5 Compactly supported continuous functions are dense in $L^2$

**Motivation.** On the circle every continuous function has compact closed support
and is square integrable for Haar probability. On the real line, a
continuous cutoff can have a finite-measure nonzero set that reaches
arbitrarily far out. To produce a compactly supported approximant,
keep a compact part of each finite-measure step, then prescribe a
compact neighborhood in which to build its continuous cutoff.

**Example 1 (Lebesgue measure on the real line).** Let $I_n=(2n,2n+1)$
for $n\ge1$ and put $f=\sum_{n\ge1}2^{-n}\mathbf 1_{I_n}$. The intervals
are disjoint and $\|f\|_2^2=\sum_{n\ge1}4^{-n}=1/3$. Keep the first $N$
steps in $s_N$. Then $\|f-s_N\|_2^2=4^{-N}/3$. For $0<d<1/4$ take
$F_n=[2n+d,2n+1-d]$ inside $I_n$, and use the compact neighborhood
$K_n=[2n,2n+1]$. Inside its interior use
$V_n=(2n+d/2,2n+1-d/2)$. Define $b_n$ to be one on $F_n$, zero off
$V_n$, and affine on each of the two intervals between those regions.
The joins match, so $g=\sum_{n=1}^N2^{-n}b_n$ is continuous. Its closed
support is $\bigcup_{n=1}^N\overline{V_n}\subseteq\bigcup_{n=1}^N K_n$.

Write $S_N=\sum_{n=1}^N4^{-n}=(1-4^{-N})/3$ and
$t_N=\sum_{n=1}^N2^{-n}\mathbf 1_{F_n}$. The squared inner truncation
error is $\|s_N-t_N\|_2^2=2dS_N$. Each ramp of $b_n$ has length $d/2$
and squared integral $\int_0^{d/2}(2u/d)^2\,du=d/6$.
Thus $\|g-t_N\|_2^2=dS_N/3$, with the coarser upper bound $dS_N$ obtained using only the
measure of the transition regions. Given $\varepsilon>0$,
choose $N$ with $4^{-N}/3<\varepsilon^2/9$ and
$0<d<\min(1/4,\varepsilon^2/6)$. Since $S_N<1/3$, the tail, inner
truncation and ramps each cost less than $\varepsilon/3$ in norm,
even with the measure bound on the ramps. The exact total squared
error is $4^{-N}/3+(4d/3)S_N$. At each end of a retained step there
is a zero strip of length $d/2$ and a ramp whose deficit from one
has squared integral $d/6$.

**Example 2 (a noncompact discrete probability space).** Give
$\mathbb N_{\ge1}$ the discrete topology and mass $2^{-n}$ at $n$.
An open cover by singletons shows that compact sets are finite.
All sets are open and closed, and finite subsets exhaust the mass
of each set. The measure is regular. Let $f(n)=1+2^{-n}$,
which is bounded and in $L^2$. Take a simple function $s_M$
equal to $f$ through $M$ and to one on $T=\{n>M\}$. The squared
simple-function error is $\sum_{n>M}8^{-n}=8^{-M}/7$.
For $N\ge M$ keep the first $M$ singleton steps unchanged and
take $F=\{M<n\le N\}$ for the tail. Here
$\mu(T\setminus F)=2^{-N}$. Use $K=U=V=F$ for the tail and
the singleton itself for each singleton step. The cutoffs are
indicators of finite clopen sets, with zero transition error.
Their sum with the step coefficients gives $g$ equal to $f$
through $M$, one for $M<n\le N$, and zero thereafter. Its closed
support is $\{1,\ldots,N\}$.
Choose $M$ with $8^{-M}/7<\varepsilon^2/4$ and then $N\ge M$
with $2^{-N}<\varepsilon^2/4$. The simple-function and inner
truncation errors each cost less than $\varepsilon/2$ in norm.
The exact squared error is
$\sum_{M<n\le N}8^{-n}+\sum_{n>N}2^{-n}(1+2^{-n})^2
=8^{-M}/7+2^{-N}+2\cdot4^{-N}/3$.
Here a simple function in $L^2$ can be nonzero on infinitely
many points, and a compactly supported replacement vanishes
except at finitely many points.

**Definitions.** Write $S(g)=\{x:g(x)\ne0\}$ for `Function.support`
and $\operatorname{tsupp}(g)=\overline{S(g)}$ for `tsupport`.
The space $C_c(X,E)$ consists of continuous maps with compact
closed support. In the Hausdorff case it suffices that $g$
vanish off a compact $K$, because $K$ is closed. Regularity
of $\mu$ means finiteness on compact sets, outer regularity
on Borel sets and inner regularity by compact sets on open
sets. Local compactness is used through the existence of a
compact neighborhood at every point. Normality is the
separation property of [§14.4.2.4](#14424-urysohn-cutoffs-with-finite-measure).

**Lemma (one compactly supported step).** Let $X$ be normal and
locally compact Hausdorff, with its Borel $\sigma$-algebra and a
regular measure $\mu$. Let $T$ be Borel with $\mu(T)<\infty$
and let $c$ belong to a real normed vector space $E$. For
$1\le p<\infty$ and $\delta>0$ there is $b\in C_c(X,E)$ with
$\|b-c\mathbf 1_T\|_p<\delta$. The function $b$ is strongly
measurable and has finite $p$-norm.

**Proof.** For $c=0$ take $b=0$. Otherwise put
$\eta=(\delta/(2\|c\|))^p$. Choose a compact closed $F\subseteq T$
with $\mu(T\setminus F)<\eta$ as follows. Take open $A\supseteq T$
of finite measure with $\mu(A\setminus T)<\eta/2$. By outer
regularity again, cover $A\setminus T$ by open $B$ with
$\mu(B)<\eta/2$. By inner regularity on $A$, find compact
$D\subseteq A$ with $\mu(A\setminus D)<\eta/2$.
Then $F=D\setminus B$ is compact and closed, belongs to $T$,
and $T\setminus F\subseteq(A\setminus D)\cup B$.
The pinned measure lemma uses the $R_1$ and Borel hypotheses
to take the closure of a compact subset within a Borel set.

Cover $F$ by the interiors of compact neighborhoods of its
points and take a finite subcover. The union $K$ of the
corresponding compact neighborhoods is compact and
$F\subseteq\operatorname{int}K$. Invoke [§14.4.2.4](#14424-urysohn-cutoffs-with-finite-measure) with
$U=\operatorname{int}K$, the finite-measure closed set $F$ and
excess budget $\eta$. Its construction chooses open $V\supseteq F$
with $\mu(V\setminus F)<\eta$ and yields $b=\phi c$ with
$0\le\phi\le1$, $\phi=1$ on $F$ and $S(b)\subseteq v=U\cap V$.

Integrating the pointwise bounds to the $p$th power gives
$\|b-c\mathbf 1_F\|_p^p\le\|c\|^p\mu(v\setminus F)$ and
$\|c\mathbf 1_F-c\mathbf 1_T\|_p^p=\|c\|^p\mu(T\setminus F)$.
Each norm is less than $\delta/2$. Scalar simple approximations
to $\phi$ multiplied by $c$ give strong measurability even if
$E$ is nonseparable, and $\|b\|_p^p\le\|c\|^p\mu(v)<\infty$.
Finally $S(b)\subseteq\operatorname{int}K\subseteq K$ implies
$\operatorname{tsupp}(b)\subseteq K$ by closedness of $K$.
This closed subset of $K$ is compact. Minkowski's inequality
combines the two errors. [Lean, read] for the compact step.
[Pinned compact step](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/ContinuousMapDense.lean#L154-L185).

**Theorem (compact-support density).** Under the hypotheses on
$(X,\mu,E,p)$ of the lemma, let $f:X\to E$ be almost everywhere
strongly measurable with $\int_X\|f(x)\|^p\,d\mu(x)<\infty$.
For every $\varepsilon>0$ there is a strongly measurable
$g\in C_c(X,E)$ of finite $p$-norm with $\|f-g\|_p<\varepsilon$.
In particular the classes of $C_c(X,E)$ are dense in $L^p(\mu;E)$,
including $p=2$.

Every $h\in C_c(X,E)$ defines such a class. The image of its
compact closed support, together with zero, is compact in
the metric space $E$, hence bounded and separable. The map
$h$ is Borel. Choosing at each point a nearest value from
the first $n$ terms of a countable dense sequence in that
compact set, breaking ties by index, gives measurable
finite-valued approximations converging pointwise to $h$.
Thus $h$ is strongly measurable, and its norm is bounded
and supported in a set of finite measure.

**Proof.** Simple-function approximation from [§14.4.2.3.1](#144231-finite-measure-simple-functions-in-lp) gives
a measurable finite-valued $s\in\mathcal L^p$ with
$\|f-s\|_p<\varepsilon/2$. The pinned proof first takes a
strongly measurable representative equal to $f$ almost
everywhere and applies simple approximation on its separable
range together with zero. Write $s=\sum_{j=1}^m c_j\mathbf 1_{T_j}$
using the disjoint Borel fibers of its nonzero values. Then
$\|c_j\|^p\mu(T_j)\le\|s\|_p^p$ gives $\mu(T_j)<\infty$.
If $m=0$ take $g=0$. Otherwise approximate each indicator step
by $b_j$ with budget $\varepsilon/(2m)$ and put $g=\sum_j b_j$.
The nonzero set of the sum lies in the union of the $S(b_j)$.
Its closure lies in the finite union of their compact closed
supports. Continuity, strong measurability and finite
$p$-norm pass to the sum, and
$\|f-g\|_p\le\|f-s\|_p+\sum_j\|c_j\mathbf 1_{T_j}-b_j\|_p<\varepsilon$.
In the quotient by almost-everywhere equality the distance
between classes is the norm of the same difference.

The pinned proof uses `MemLp.induction_dense` with the predicate
“continuous, `MemLp` and `HasCompactSupport`.” Addition preserves
the predicate, and `MemLp` supplies the induction's almost
everywhere strong measurability premise. The proof first
approximates by a simple function, then handles an indicator
or a disjoint sum by induction. It uses `exists_Lp_half` whenever
two errors are combined, including the inner truncation and
the cutoff. [Lean, read] for the producer and induction.
[Pinned producer](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/ContinuousMapDense.lean#L135-L185)
· [Simple-function induction](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/SimpleFuncDenseLp.lean#L847-L894).

**Notes.**

- **Exact source interface.** `MeasureTheory.MemLp.exists_hasCompactSupport_eLpNorm_sub_le`
  has ambient `TopologicalSpace`, `NormalSpace`,
  `MeasurableSpace`, `BorelSpace`, `NormedAddCommGroup E` and
  `NormedSpace ℝ E`, with `R1Space`, `WeaklyLocallyCompactSpace`
  and `μ.Regular` at the declaration. It takes `p ≠ ∞`,
  `MemLp f p μ` and an extended nonnegative tolerance `ε ≠ 0`.
  It returns `HasCompactSupport g`, extended seminorm error at
  most `ε`, `Continuous g` and `MemLp g p μ`. The norm proof
  above uses $1\le p<\infty$ on a normal locally compact Hausdorff
  space, a special case of the topological hypotheses at the pin.
  The examples specialize to $p=2$. The source uses `HasCompactSupport.intro` in its $R_1$
  form. Vanishing outside $K$ places the closed support inside
  $\overline K$, which is compact in an $R_1$ space. The
  producer needs no finite total measure, completeness of $E$
  or second-countability. Complex values use real scalars.
  [Ambient hypotheses](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/ContinuousMapDense.lean#L66-L72)
  · [Support interface](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/Algebra/Support.lean#L210-L249).
- **Without local compactness.** Take $\mathbb Q$ with the
  usual metric and Dirac measure at zero. It is regular: a
  set missing zero lies in the open complement of zero, and
  $\{0\}$ supplies the entire mass of any open set containing
  zero. Every nonempty open subset of $\mathbb Q$ contains
  rational points in an interval converging in $\mathbb R$
  to an irrational point. If a compact subset of $\mathbb Q$
  contained that open set, its image in $\mathbb R$ would
  be closed and would contain the irrational limit. Compact
  sets thus have empty interior. A continuous function
  nonzero at a point has an open nonzero neighborhood there,
  so $C_c(\mathbb Q,\mathbb R)=\{0\}$. The constant one has
  $L^2$ norm one and distance one from this class of approximants.
- **At the infinite exponent.** Use $f=\mathbf 1_{(0,1)}$ on
  the real line with Lebesgue measure. If continuous real
  $g$ has essential supremum error $r<1/2$, continuity and
  positive measure of open intervals give $|g(x)|\le r$
  throughout $x<0$ and $|1-g(x)|\le r$ throughout $0<x<1$.
  The two limits at zero give $1\le2r$. The infimum is $1/2$
  even with compact support, attained by the cutoff equal
  to $1/2$ on $[0,1]$, zero off $[-1,2]$, and affine on
  the two ramps. These examples and hand calculations are
  [Expository].
- **Relation to the circle.** The Fourier consumer in §14.4.2.3
  takes `ContinuousMap.toLp_denseRange` on the compact circle.
  The representative-level compact-support producer gives
  approximation on noncompact spaces, where a continuous function
  may have infinite $L^2$ norm. For classical background, Tao's
  245A Notes 2, Theorem 15(3), treats compactly supported continuous
  approximation in scalar Lebesgue $L^1(\mathbb R^d)$.
  [Tao, 245A Notes 2](https://terrytao.wordpress.com/2010/09/19/245a-notes-2-the-lebesgue-integral/).

<a id="mellinplancherel-on-the-positive-multiplicative-group"></a>

#### 14.4.2.6 Mellin–Plancherel on the positive multiplicative group

The [Whittaker–Shannon sampling and aliasing](WHITTAKER_SHANNON_SAMPLING_TEXTBOOK_EN.md) companion uses the real-line Fourier isometry proved here to transfer norm convergence of spectral projections to the real-axis signals.

Poisson summation samples a transform on a lattice. The [Schwartz and Gaussian cases in §1.2.2.7](01-statement-and-fidelity.md#1227-from-poisson-summation-to-theta-inversion) supply that background. An $L^2$ argument on the
positive multiplicative group instead uses a continuum of frequencies. The
logarithm explains both operations. A multiplicative character becomes an
ordinary exponential in the logarithmic coordinate, and multiplication of
the argument becomes translation. In Tate's setting the following real
calculation concerns the positive norm coordinate. It also explains why the
half-density in §14.2.1 puts the ordinary Mellin transform on the line
$\Re s=1/2$.

For orientation, the Haar volume of $[1,e]$ and that of $[r,re]$ are both $1$.
For $f=\mathbf 1_{[1,e]}$, the Haar Mellin integral on the imaginary axis is
$(e^{it}-1)/(it)$, with value $1$ at $t=0$. The same frequency profile occurs
on the critical line for $x^{-1/2}\mathbf 1_{[1,e]}$ in $L^2(dx)$.

**Definitions and normalization lemma.** Write $G=\mathbb R_{>0}$ and
$d^\times x=dx/x$. With $x=e^u$ we have $dx=e^u\,du$ and
$d^\times x=du$. For each $r>0$, the substitution $x=ry$ in the integral
of a nonnegative measurable function gives $dx/x=dy/y$. This verifies
Haar invariance, with the normalization just specified. The maps
$$
 (Uf)(u)=f(e^u),\qquad (Jg)(x)=x^{1/2}g(x),\qquad
 (Vg)(u)=e^{u/2}g(e^u)
$$
are unitaries $U:L^2(G,d^\times x)\to L^2(\mathbb R,du)$,
$J:L^2(G,dx)\to L^2(G,d^\times x)$ and
$V:L^2(G,dx)\to L^2(\mathbb R,du)$. Indeed
$\int_G |Jg|^2\,d^\times x=\int_G |g|^2\,dx$ and
$\int_{\mathbb R}|Uf|^2\,du=\int_G|f|^2\,d^\times x$. The inverse maps are
$h\mapsto h\circ\log$ for $U$ and $f\mapsto x^{-1/2}f$ for $J$, and
$V=UJ$. These substitutions also preserve the corresponding null sets.

Use the positive-power convention
$\mathcal M f(s)=\int_G f(x)x^s\,d^\times x$ wherever it converges
absolutely, with $x^s=e^{s\log x}$. The ordinary Mellin integral of $g$
is $\int_0^\infty g(x)x^{s-1}\,dx=\mathcal M g(s)$ on the same domain
of convergence. With $\widehat h(\xi)=\int_{\mathbb R}h(u)e^{-2\pi iu\xi}\,du$,
$$
 \mathcal M f(it)=\widehat{Uf}(-t/(2\pi)),\qquad
 \mathcal M g(1/2+it)=\mathcal M(Jg)(it)=\widehat{Vg}(-t/(2\pi)).
$$
Thus the frequency measure in $t$ is $dt/(2\pi)$. Reflecting the frequency
coordinate reverses the limits of integration and its Jacobian enters with
absolute value. More generally, the line $\Re s=b$ corresponds to
$L^2(G,x^{2b}d^\times x)$ via multiplication by $x^b$. In particular
$x^{2b}d^\times x=dx$ at $b=1/2$. Masullo uses this positive-power
convention in (D.3.2.2). In §4.4.1 he splits a modulated group using a
section of the norm and applies the compact-factor character transform,
with character inversion when switching from the conjugated Fourier kernel
to the positive quasi-character. The calculation here treats the norm factor.
[Paper] [Masullo, pp. 189–190](https://math216.wordpress.com/wp-content/uploads/2026/11/the-music-of-the-primes.pdf#page=189)
· [pp. 802–803](https://math216.wordpress.com/wp-content/uploads/2026/11/the-music-of-the-primes.pdf#page=802)

**Mellin–Plancherel theorem.** Given Schwartz inversion for the additive
Fourier transform above, the two line transforms just defined extend uniquely
to complex-linear unitaries onto $L^2(\mathbb R,dt/(2\pi))$. They agree
almost everywhere with the integral transforms when $Uf$ or $Vg$ lies in
$L^1\cap L^2$. If $F$ and $H$ are the respective transforms, the inverses are
$$
 f(x)=\lim_{R\to\infty}\int_{-R}^{R} F(t)x^{-it}\,\frac{dt}{2\pi},
 \qquad
 g(x)=\lim_{R\to\infty}\int_{-R}^{R} H(t)x^{-1/2-it}\,\frac{dt}{2\pi}.
$$
The limits are in the original $L^2$ norms. If the transform is also in $L^1$
for the indicated frequency measure, the unrestricted inverse integral
gives a continuous representative on $G$.

**Proof.** The inversion input can be seen directly from the [Gaussian transform in §1.2.2.7](01-statement-and-fidelity.md#1227-from-poisson-summation-to-theta-inversion). For $h\in\mathcal S(\mathbb R)$ insert
$e^{-\pi\varepsilon\xi^2}$ into the inverse integral with input $\widehat h$.
For fixed $\varepsilon>0$, Fubini applies since both $h$ and the damping
factor are integrable. The Gaussian transform gives the convolution at $u$
with $\varepsilon^{-1/2}e^{-\pi v^2/\varepsilon}$. Its integral is one,
and after substituting $v=\sqrt{\varepsilon}\,w$, boundedness and
continuity of $h$ give convergence to $h(u)$ by dominated convergence.
On the frequency side use $|\widehat h|$ as the majorant. This proves
$\mathcal F^{-1}\mathcal Fh=h$. Reflection commutes with the Fourier
transform by the substitution $u\mapsto-u$, so the other composition is
the identity as well.

On $\mathcal S(\mathbb R)$, use the inner product conjugate-linear
in its first argument. For Schwartz functions $h,k$, the double integrand
for $\int\overline{\widehat h}k$ has absolute value $|h(u)||k(\xi)|$.
Fubini therefore gives
$\int\overline{\widehat h}k=\int\overline h\,\mathcal F^{-1}k$.
Put $k=\widehat l$ and use Schwartz inversion to obtain
$\langle\widehat h,\widehat l\rangle=\langle h,l\rangle$. The
Schwartz Fourier map and its inverse send Schwartz functions to Schwartz
functions. For the inverse, the plus sign also follows by reflecting the
argument of the forward transform.

Pull back the Schwartz domain by $U$ or $V$. Each is dense because
$C_c^\infty(\mathbb R)$ is dense in $L^2(du)$. Their members have absolutely
convergent Mellin integrals on the corresponding lines. Schwartz functions
on the line have rapidly decreasing Fourier transforms: differentiation
under the integral and integration by parts show boundedness of every
power of the frequency times every Fourier derivative. The forward image
is the entire Schwartz space in the $t$ coordinate, by additive inversion
and the invertible linear change of frequency. On either domain an
approximating sequence in the source norm has Cauchy transforms by the
isometry. Completeness gives a limit, and the norm of the difference of
two such sequences proves independence of approximation. This defines the
unique continuous extension. The inverse extends by the same argument.
Both compositions equal the identity on dense subspaces, hence everywhere.

For the integral identification, take the single smooth compactly supported
sequence constructed in §15.4.3.22 for the logarithmic input. One cutoff
and one mollification scale at each step give convergence in both $L^1$
and $L^2$. The integral transforms converge uniformly by the $L^1$ bound.
The $L^2$ transforms converge in norm, hence along a subsequence almost
everywhere. The two limits agree. [Construction and proof](15-haar-approximate-identities.md#same-sequence-mellin)

The same argument applies to the inverse for
$L^1\cap L^2$ data. In particular each truncated transform is in that
intersection by Cauchy–Schwarz on a finite interval. The inverse integral
therefore represents the inverse at each truncation, and the tails tend
to zero in $L^2$. For full $L^1$ frequency data the inverse integrals in the
Haar normalization converge uniformly by the $L^1$ tail bound. The inverse
in the $dx$ normalization is this continuous representative times
$x^{-1/2}$. This proves the assertions about inversion.

For the pairing, let $F_j=\mathcal M f_j(i\,\cdot)$ and
$H_j=\mathcal M g_j(1/2+i\,\cdot)$ denote the extended transforms. By the
Schwartz pairing and continuity,
$$
 \int_G\overline{f_1}f_2\,d^\times x
 =\int_{\mathbb R}\overline{F_1(t)}F_2(t)\,\frac{dt}{2\pi},
 \qquad
 \int_G\overline{g_1}g_2\,dx
 =\int_{\mathbb R}\overline{H_1(t)}H_2(t)\,\frac{dt}{2\pi}.
$$
All these products are integrable by Cauchy–Schwarz. A general $L^2$
transform is an equivalence class on a line. Values at a frequency and
holomorphic dependence require further hypotheses.

The real-line Plancherel and integral-compatibility results here also supply the compact-band theorem in Chapter 3. Its final remarks compare the real-line theorem with Masullo’s strip Hardy–Sobolev version. [The real-line L² Paley–Wiener theorem](REAL_LINE_L2_PALEY_WIENER_TEXTBOOK_EN.md)

**Reflection and conjugation.** Inversion $If(x)=f(1/x)$ is unitary for
$d^\times x$, since logarithmic inversion is $u\mapsto-u$. In the $dx$
picture the corresponding involution is
$Kg(x)=x^{-1}g(1/x)$, since $K=J^{-1}IJ$. Changing variables $y=1/x$
on the absolute convergence domains yields
$$
 \mathcal M(If)(s)=\mathcal M f(-s),\qquad
 \mathcal M(Kg)(s)=\mathcal M g(1-s),\qquad
 \mathcal M(\overline g)(s)=\overline{\mathcal M g(\overline s)}.
$$
In the second identity the factor $x^{-1}$ becomes $y$, so that the new
power against $d^\times y$ is $1-s$. In the third identity $x$ is positive
and $\overline{x^{\overline s}}=x^s$. Thus $K$ reflects $t$, complex
conjugation sends $H(t)$ to $\overline{H(-t)}$, and their composition sends
$H(t)$ to $\overline{H(t)}$ on the critical line. The corresponding Haar
identities use $s\mapsto-s$ and the same conjugation rule. All these equalities
extend as identities of $L^2$ classes by density and isometry. Applying the
pairing to a conjugated first input gives the bilinear identity
$\int_G g_1g_2\,dx=\int_{\mathbb R}H_1(-t)H_2(t)\,dt/(2\pi)$,
with the same statement for $f_j,F_j,d^\times x$. The argument
$1-s$ on the critical line is precisely $1/2-it$. This is a relation
between transforms of reflected inputs.

**Formal source correspondence.** In pinned Mathlib, the real Fourier
kernel is $e^{-2\pi iu\xi}$. The $L^2$ construction
`MeasureTheory.Lp.fourierTransformₗᵢ` extends the Schwartz Fourier
equivalence using the dense embeddings `SchwartzMap.toLpCLM` on both
sides and the norm equality `SchwartzMap.norm_fourier_toL2_eq`.
`LinearEquiv.extendOfIsometry` extends both directions and checks the
inverse identities and norm on dense ranges. The pairing comes from
the Schwartz sesquilinear Fubini identity and Fourier inversion. The
pinned proof of inversion uses a Gaussian approximate identity. These
read additive declarations supply the classical input [Lean, read].
The same isometry is consumed by the archive's scattering estimate
`UpperTheory.V.Z.IntegralApplyAeEq.planch`: its function is
$u\mapsto e^u\kappa(u)v$, and the integral at $\xi$ equals the symbol
evaluated at $1-2\pi i\xi$ on $v$. The proof passes from the $L^2$
transform to the integral almost everywhere via
`UpperTheory.V.Z.IntegralApplyAeEq.fourAe`. This is an additive
Fourier use with an exponential weight [Lean, read].
The logarithmic transport above also applies componentwise to finite-dimensional
complex Hilbert spaces. For the positive-width strip application see the
[discussion of Masullo’s spectral step](#ch14-strip-gap) [Open].
[Mathlib, `Mathlib/Analysis/Fourier/LpSpace.lean:47–115`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Fourier/LpSpace.lean#L47-L115)
· [`Mathlib/Analysis/Distribution/SchwartzSpace/Fourier.lean:273–329`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Distribution/SchwartzSpace/Fourier.lean#L273-L329)
· [`Mathlib/Analysis/Normed/Operator/Extend.lean:249–332`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Normed/Operator/Extend.lean#L249-L332)

<a id="fourier-convolution-and-the-reflected-mellin-multiplier"></a>

#### 14.4.2.7 Fourier convolution and the reflected Mellin multiplier

The [Hilbert transform companion](14-hilbert-transform.md) uses this additive Fourier normalization for the odd kernel $1/(\pi t)$. It identifies the symmetric truncation in $L^2$ and uses mean-zero cancellation to obtain weak $(1,1)$ and strong $L^p$ bounds. [Expository] The [maximal truncation companion](14-maximal-hilbert-transform.md) proves almost-everywhere principal values for all finite input exponents on the line.

The [Hardy boundary companion](14-hardy-boundary-and-riesz-projections.md) uses these Hilbert bounds for the Riesz projections and the Cauchy representation on the upper half-plane. [Expository]

The [Hardy kernel companion](14-hardy-reproducing-kernel.md) uses that boundary representation to derive the sharp interior evaluation norm and solve the finite minimum-norm interpolation problem. [Expository]

The [finite Nevanlinna–Pick companion](14-finite-nevanlinna-pick-interpolation.md) uses Hardy kernel vectors to test contractive holomorphic interpolation and reconstructs solutions by Möbius reduction. [Expository]

The [disk Herglotz companion](14-disk-herglotz-representation.md) obtains a unique positive circle measure from radial real parts and uses its Fourier moments to give the sharp Carathéodory coefficient bound and its equality cases. [Expository]

The [Beurling theorem companion](14-beurling-shift-invariant-subspaces.md) classifies closed invariant subspaces of the scalar disk Hardy shift by the wandering line and its unimodular boundary values. [Expository]

The [finite Blaschke model space companion](14-finite-blaschke-model-spaces.md) builds the disk model space from closed multiplier ranges and follows zero multiplicities through the compressed shift. [Expository]

The shift $x\mapsto xe^u$ on the positive multiplicative group becomes
translation by $+u$ in logarithmic coordinates. Averaging such translations
gives an operator diagonalized by Fourier transformation. The direction of
translation determines the sign of the symbol. We use the normalization of
[Mellin–Plancherel](#mellinplancherel-on-the-positive-multiplicative-group):
the forward additive phase is $e^{-2\pi i x\xi}$ and the positive-power
Mellin parameter is $it$ with $t=-2\pi\xi$.

**Example 1 (a shifted complex box).** Set $\kappa(u)=i\mathbf 1_{[1,2]}(u)$
and $h(x)=\mathbf 1_{[0,1]}(x)$. Write
$T_\kappa h(x)=\int\kappa(u)h(x+u)\,du$. This is $i$ times the length
of $[1,2]\cap[-x,1-x]$. The length is $2+x$ on $[-2,-1]$, $-x$ on
$[-1,0]$, and zero outside $[-2,0]$. Put $q(v)=(1-|v|)_+$, so the
output is $iq(x+1)$.

Put $a=2\pi\xi$. Integration at the endpoints gives
$\widehat h(\xi)=(1-e^{-ia})/(ia)$ and
$\int_1^2 i e^{iau}\,du=i e^{ia}(e^{ia}-1)/(ia)$ for $a\ne0$.
To transform the output directly, set $v=x+1$. Evenness reduces the
transform of $q$ to $2\int_0^1(1-v)\cos(av)\,dv$. Integration by parts
gives $(2/a)\int_0^1\sin(av)\,dv=2(1-\cos a)/a^2$. Thus
$$
 \widehat{T_\kappa h}(\xi)=i e^{ia}\frac{2(1-\cos a)}{a^2}
 =\left(i e^{ia}\frac{e^{ia}-1}{ia}\right)\frac{1-e^{-ia}}{ia}.
$$
At zero the input, symbol and output have values $1,i,i$ by the box
and tent areas. At $\xi=1/4$ the output transform is $-8/\pi^2$.
Using the negative exponential for the kernel would give
$-8i/\pi^2$ there. Conjugating the reflected kernel would also reverse
the coefficient $i$.

**Example 2 (a two-piece matrix kernel).** In the standard basis of
$\mathbb C^2$ take $Ae_1=e_2$, $De_1=i e_1$ and $Ae_2=De_2=0$.
Put $\kappa(u)=A\mathbf 1_{[0,1)}(u)+D\mathbf 1_{[1,2]}(u)$ and
$h(x)=e_1\mathbf 1_{[0,1]}(x)$. The first piece contributes the length
of $[0,1]\cap[-x,1-x]$ times $e_2$. This length is $1+x$ on $[-1,0]$,
$1-x$ on $[0,1]$ and zero elsewhere. The second piece uses the
shifted intersection of Example 1. So the output is $e_2q(x)+i e_1q(x+1)$.
Integrating its two tents as above gives
$$
 \widehat{T_\kappa h}(\xi)=\frac{2(1-\cos a)}{a^2}(e_2+i e^{ia}e_1).
$$
Computing the symbol and input by their endpoint differences gives
$$
 M(\xi)=\frac{e^{ia}-1}{ia}(A+e^{ia}D),\qquad
 \widehat h(\xi)=\frac{1-e^{-ia}}{ia}e_1 .
$$
Since $(e^{ia}-1)(1-e^{-ia})=2\cos a-2$, multiplying gives the displayed
transform of the output. At zero the matrix, input and output values
are $A+D,e_1,e_2+i e_1$. Both $A$ and $D$ have norm one, so
$\int\|\kappa(u)\|\,du=2$. In fact $A+e^{ia}D$ takes $(z_1,z_2)$ to
$(i e^{ia}z_1,z_1)$, and
$\|M(\xi)\|=\sqrt2\lvert(e^{ia}-1)/(ia)\rvert\le\sqrt2$.
The last bound follows by integrating a unit-modulus exponential on
$[0,1]$, including its value $1$ at zero.

**Definitions.** Let $B:F_1\times F_2\to F_3$ be a bounded complex
bilinear map between complex Banach spaces. For Bochner integrable
$f,g$ set $(f\star_B g)(x)=\int B(f(u),g(x-u))\,du$ where defined.
Write $\chi_\xi(x)=e^{-2\pi i x\xi}$ and
$\widehat f(\xi)=\int\chi_\xi(x)f(x)\,dx$. For finite-dimensional
complex Hilbert spaces $V,W$, give $\mathcal L(V,W)$ its operator norm.
Evaluation $B(K,v)=Kv$ is complex bilinear and
$\|Kv\|\le\|K\|\|v\|$. Scalar multiplication is the case
$V=W=\mathbb C$.

**Absolute integrability lemma.** For $f,g$ as above,
$(x,y)\mapsto\chi_\xi(x)B(f(x-y),g(y))$ is Bochner integrable on the
product for every $\xi$. The convolution exists almost everywhere and
$\|f\star_B g\|_1\le\|B\|\|f\|_1\|g\|_1$.

**Proof.** The pullbacks of null sets under $(x,y)\mapsto x-y$ and
$(x,y)\mapsto y$ are product-null by Tonelli, using translation
invariance in the first case. Thus strongly measurable versions of
$f,g$ and continuity of $B$ and the phase give joint strong
measurability up to null sets. By unit modulus, the norm is bounded by
$\|B\|\|f(x-y)\|\|g(y)\|$. Tonelli and translation give
$$
 \|B\|\int\|g(y)\|\left(\int\|f(x-y)\|\,dx\right)dy
 =\|B\|\|f\|_1\|g\|_1 .
$$
The substitution $y=x-u$ preserves Lebesgue measure and changes the
defining convolution section to $\int B(f(x-y),g(y))\,dy$. At
$\xi=0$ the product estimate gives the integrable sections, and
the integral norm inequality gives the $L^1$ bound.

**Fourier convolution theorem.** For every $\xi\in\mathbb R$,
$\widehat{f\star_B g}(\xi)=B(\widehat f(\xi),\widehat g(\xi))$.

**Proof.** Use the rewritten convolution and move $\chi_\xi(x)$
into the inner integral by linearity. Product integrability permits
Bochner Fubini. After swapping the integrals set $u=x-y$ for fixed $y$:
$$
 \widehat{f\star_B g}(\xi)
 =\int dy\int du\,\chi_\xi(u+y)B(f(u),g(y)).
$$
The phase factors as $\chi_\xi(u)\chi_\xi(y)$. Complex bilinearity puts
one factor on each input, giving $B(\chi_\xi(u)f(u),\chi_\xi(y)g(y))$.
Apply the bounded linear map $v\mapsto B(v,\chi_\xi(y)g(y))$ to the
$u$ integral and then $w\mapsto B(\widehat f(\xi),w)$ to the $y$
integral. Each map commutes with Bochner integration by the simple
function formula and $L^1$ continuity. Phase-twisted inputs have the
original $L^1$ norms. This yields the asserted product.

**Reflection and the $L^2$ multiplier.** Let
$\kappa\in L^1(\mathbb R;\mathcal L(V,W))$ and
$C=\int\|\kappa(u)\|\,du$. Define
$T_\kappa h(x)=\int\kappa(u)h(x+u)\,du$ wherever the integral exists.
The substitution $s=-u$ makes this convolution with the reflected
kernel $s\mapsto\kappa(-s)$. Its symbol is
$$
 M(\xi)=\int\kappa(-s)e^{-2\pi i s\xi}\,ds
       =\int\kappa(u)e^{2\pi i u\xi}\,du .
$$
Thus $M(\xi)=\operatorname{symb}\kappa(2\pi i\xi)$, where the
bilateral Laplace symbol is $\operatorname{symb}\kappa(z)=\int
e^{zu}\kappa(u)\,du$ on its absolute convergence domain. For
compact support it is defined for all $z$. The general $L^1$ hypothesis
supplies the imaginary axis. Dominated convergence shows continuity
in $\xi$, and integration of the norm gives $\|M(\xi)\|\le C$.

For $h\in L^2(\mathbb R;V)$ put $b(u)=\|\kappa(u)\|$. Tonelli gives
$\int dx\int du\,b(u)\|h(x+u)\|^2=C\|h\|_2^2$. Weighted
Cauchy–Schwarz gives, for almost every $x$,
$$
 \left(\int b(u)\|h(x+u)\|\,du\right)^2
 \le C\int b(u)\|h(x+u)\|^2\,du .
$$
Consequently the Bochner integral exists almost everywhere and is
measurable by the measurable section integral theorem, applied on
bounded $x$ intervals where the norm is jointly integrable by the
same bound and Cauchy–Schwarz. Translation invariance and Tonelli
give independence of representatives. Integration of the displayed
bound proves $\|T_\kappa h\|_2\le C\|h\|_2$; the zero-kernel case
gives the zero operator. A measurable symbol with essentially
bounded operator norm gives bounded $L^2$ multiplication by applying
the norm bound pointwise and integrating. Here its norm is at most $C$.

On Schwartz inputs both the input and the convolved output are in
$L^1\cap L^2$. By the inherited agreement of integral and Plancherel
transforms on this intersection, the integral theorem gives the
multiplier identity in $L^2$ on the Schwartz core. Both sides are
continuous in $h$, so the inherited Schwartz density yields
$\mathcal F_2(T_\kappa h)=M\mathcal F_2 h$ in $L^2$, equivalently
almost everywhere in frequency. This is the unique bounded extension.
In logarithmic Haar coordinates $T_\kappa$ averages $f(xe^u)$
against $\kappa(u)\,du$. The positive-power Mellin frequency
$t=-2\pi\xi$ therefore sees $M(-t/(2\pi))=\operatorname{symb}\kappa(-it)$.

**Pairing convention.** For $B$ conjugate-linear in its first argument
and linear in its second, the correct factorization is
$B(\chi_{-\xi}(u)f(u),\chi_\xi(y)g(y))=\chi_\xi(u+y)B(f(u),g(y))$.
The norm estimate is identical, and bounded conjugate-linear maps
are real-linear and commute with the real Bochner integral. The
formula becomes $B(\widehat f(-\xi),\widehat g(\xi))$. For conjugate
linearity in the second argument the reversal is on the second
frequency. For example, $B(z,w)=\overline z w$ uses
$\widehat{\overline f}(\xi)=\overline{\widehat f(-\xi)}$ in its first
factor. Evaluation in the multiplier theorem is complex bilinear.
Its sign comes from spatial reflection, independently of the inner
product convention.

**Boundary of the Fubini step.** Keep $\kappa=\mathbf 1_{[0,1]}$ and
take $h(x)=(1+x)^{-3/4}$ for $x\ge0$, zero otherwise. The squared
integral is $\int_0^\infty(1+x)^{-3/2}\,dx=2$, while the $L^1$ integral
up to $R$ is $4((1+R)^{1/4}-1)$. For every $\xi$ the joint Fourier
integrand has absolute integral $\int_0^1du\int|h(x+u)|\,dx=\infty$.
The convolution exists at every $x$, yet its integral transform at
zero diverges because $T_\kappa h(x)\ge(x+2)^{-3/4}$ for $x\ge0$.
This example establishes failure of the absolute integrability hypothesis. The $L^2$ multiplier identity still applies. For scalar multiplication
with a nonzero $L^1$ kernel, Tonelli shows that joint absolute
integrability is equivalent to $L^1$ membership of the other input.
For general $B$ the condition for the Bochner Fubini step is joint
strong measurability up to null sets and integrability of the joint
norm $\|B(f(x-y),g(y))\|$. The Fourier phase leaves that norm unchanged.

**The production proof and its consumer.** [Lean, read]
The pinned Mathlib proof of `fourier_bilin_convolution_eq_integral`
first flips the convolution and the bilinear map together. After
moving the circle action into the inner integral, it calls
`Integrable.convolution_integrand` with the flipped bilinear map.
This supplies product integrability before modulation. The proof
uses `Integrable.mono` and measurability of the phase to preserve
integrability with the same norm, then `integral_integral_swap` and
`integral_sub_right_eq_self`. In the direct supply for that swap,
the product integral equals the iterated integral first for a constant
vector on a finite-measure set, by the section formula for product
measure. Additivity and the integrated norm bound extend equality
by $L^1$ continuity. Swapping the coordinates gives the other
order. The sibling `integrable_prod_sub` packages
the scalar majorant. The final theorem splits the additive character,
checks integrability of the phase-twisted operator-valued map, and
uses `integral_apply` and two `integral_comp_comm` rewrites. The source
works over a finite-dimensional real inner product space in the
input variable, with complete complex normed targets for the final
identity. The DLMF gives the classical scalar $L^1$ formula with forward phase
$e^{ixt}$ and a factor $(2\pi)^{-1/2}$ in both the Fourier transform and
the convolution.
[Pinned Fourier proof, lines 39–122](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Fourier/Convolution.lean#L39-L122)
· [Product integrability, lines 266–293](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Convolution.lean#L266-L293)
· [Bochner Fubini, lines 439–484](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Integral/Prod.lean#L439-L484)
· [DLMF §1.14(i), convolution](https://dlmf.nist.gov/1.14#Px2)

In the archive's `UpperTheory.V.Z.IntegralApplyAeEq.fourConv`, the
hypothesis `Ker κ` supplies continuity and compact support. Lines
17–27 identify and bound the symbol at $+2\pi i\xi$. The first
clause of `convSpec` gives the convolution representative and
reflection at lines 48–51. `Integrable.integrable_convolution` gives
an $L^1$ output at line 52, `fourAe` passes to integral representatives
at line 54, and line 55 applies `Real.fourier_bilin_convolution_eq`
with evaluation and the reflected kernel. The inherited density
assembly at lines 41–45 and 57–58 yields the almost-everywhere
$L^2$ assertion. Masullo's positive-width strip trace comparison
remains [Open].
[Archive provenance and declaration path](../sources/SOURCES.md#chapter-14-fourier-convolution-and-the-reflected-mellin-multiplier)

The [Dini companion](14-dini-monotone-limits.md#return-to-chapter-14) explains
how a scalar uniform error can enter the multiplier operator bound in this
section. [Expository]

<a id="bochner-production-of-convolution-and-its-representatives"></a>

#### 14.4.2.8 Bochner production of convolution and its representatives

The [Young companion](14-young-convolution.md) develops general real-line convolution bounds on equivalence classes. The construction below gives the class-valued Bochner integral and its representative for the compactly supported kernel. [Expository]

The [reflected multiplier](#fourier-convolution-and-the-reflected-mellin-multiplier)
uses a bounded operator on $L^2$. To construct that operator, average
the translated **classes** in the Hilbert space. To compute its values,
one needs a separate theorem relating that average to integrals of
representatives. A value at a specified point is unavailable as a
bounded linear functional on $L^2$: the zero class itself has a
representative that takes any prescribed value there.

**Example 1 (a complex trapezoid).** Let $\kappa(t)=(1+i)\mathbf 1_{[2,4]}(t)$
and $f=\mathbf 1_{[0,1]}$. At $x$, the contributing $t$ form
$[2,4]\cap[-x,1-x]$. Call its length $r(x)$. The left endpoint is $-x$
and the right is $4$ on $[-4,-3]$. Both endpoints come from the moving
interval on $[-3,-2]$. On $[-2,-1]$ the left endpoint is $2$ and the
right is $1-x$. So the representative is $(1+i)r(x)$, with
$$
 r(x)=
 \begin{cases}
 x+4 & -4\le x\le -3,\\
 1 & -3\le x\le -2,\\
 -x-1 & -2\le x\le -1,\\
 0 & \text{otherwise}.
 \end{cases}
$$
The support is $[-4,-1]=[0,1]-[2,4]$. Each ramp contributes
$\int_0^1 v^2\,dv=1/3$ to $\int r^2$, and the plateau contributes $1$.
The $L^2$ norm is $\sqrt{10/3}$, below
$\|\kappa\|_1\|f\|_2=2\sqrt 2$. The substitution $s=-t$ puts
$(1+i)\mathbf 1_{[-4,-2]}(s)$ on the left of $f(x-s)$, with its
coefficient intact. Thus in the inherited forward Fourier convention
the kernel phase in $t$ is $e^{+2\pi i t\xi}$. Replacing $f(0)$ by $7$
changes the section only at $t=-x$, which has measure zero for each
$x$. The same trapezoid results even at its breakpoints.

**Example 2 (two noncommuting matrix values).** Give $\mathbb C^2$ its
Euclidean norm, and set $A=E_{12}$, $D=E_{21}$, where $E_{jk}$ takes
$e_k$ to $e_j$ and annihilates the other basis vector. Then $AD=E_{11}$
and $DA=E_{22}$. Take
$\kappa(t)=A\mathbf 1_{[1,2]}(t)+D\mathbf 1_{[4,5]}(t)$ and
$f(x)=(1,i)^{\mathsf T}\mathbf 1_{[0,1]}(x)$. For a window $[a,a+1]$,
the overlap with $[-x,1-x]$ has length $x+a+1$ on $[-a-1,-a]$
and $1-x-a$ on $[-a,1-a]$, and vanishes elsewhere. With
$q(y)=\max(1-|y|,0)$ this is $q(x+a)$. Since $A(1,i)^{\mathsf T}=i e_1$
and $D(1,i)^{\mathsf T}=e_2$, the output is
$$
 i q(x+1)e_1+q(x+4)e_2.
$$
Its support is $[-5,-3]\cup[-2,0]$. Each tent has squared norm
$2\int_0^1 v^2\,dv=2/3$, giving output norm $2/\sqrt3$. Both matrix
operator norms are $1$, so the bound is $2\sqrt2$. Reflection puts
$A$ on $[-2,-1]$ and $D$ on $[-5,-4]$, acting on the left of $f(x-s)$.
It preserves the matrices and gives the same positive Fourier phase
in $t$. Changing the kernel at $t=1$ to $D$ and changing the input
at $x=1/2$ to $e_2$ changes a section only at $t=1$ and $t=1/2-x$.
It also preserves the entire $L^2$-valued average.

**Definitions and hypotheses.** Write $L_V=L^2(\mathbb R;V)$, with
Lebesgue measure $\lambda$, for finite-dimensional complex Hilbert
spaces $V,W$. Use a Borel representative $f$ of $u\in L_V$ and put
$S_tu=[x\mapsto f(x+t)]$. For $K\in\mathcal L(V,W)$ put
$K_2u=[x\mapsto Kf(x)]$. Both are well defined on classes, by
translation invariance and preservation of a.e. equality under
composition with $K$. The primary hypothesis is that $\kappa$ is
operator-norm continuous with compact support. The two examples
use a piecewise constant variant discussed below.

**Construction lemma.** For every $u\in L_V$ the function
$G_u(t)=\kappa(t)_2 S_tu$ is Bochner integrable in $L_W$. The map
$T_\kappa u=\int G_u(t)\,dt$ is complex linear and satisfies
$\|T_\kappa\|\le\int\|\kappa(t)\|\,dt$. For every representative $f$
the output class has representative
$x\mapsto \int\kappa(t)f(x+t)\,dt$.

**Proof of construction and bound.** The shift is an isometry. On
continuous compactly supported vectors, continuity at $0$ follows
from uniform continuity and a common compact support for shifts
with $|t|\le1$. For a general $u$, choose a continuous compactly supported approximation $v$ using
[§14.4.2.5](#14425-compactly-supported-continuous-functions-are-dense-in-l2). Then
$\|S_tu-u\|_2\le2\|u-v\|_2+\|S_tv-v\|_2$. The group law and isometry
give strong continuity at every $t$. Also
$\|K_2u\|_2\le\|K\|\|u\|_2$ by the pointwise operator bound.
The assignment $K\mapsto K_2$ is linear with norm at most one.
Joint continuity of evaluation now gives continuity of $G_u$.
It vanishes wherever $\kappa$ is zero, so it is strongly measurable
with compact support. Integrating
$\|G_u(t)\|_2\le\|\kappa(t)\|\|u\|_2$ proves integrability and the
bound by the Bochner norm inequality. The integral preserves
addition and complex scalar multiplication because every vector
orbit being integrated is integrable.

**Representative exchange lemma.** Let $\mu$ be a sigma-finite
measure on $\mathbb R$, and let $G:\mathbb R\to L_W$ be Bochner
integrable for $\mu$. Suppose $g(t,x)$ is a.e. strongly measurable
for $\mu\otimes\lambda$. Suppose that for $\mu$-almost every $t$,
$g(t,\cdot)$ represents $G(t)$ up to a $\lambda$-null set which
may depend on $t$. Then for $\lambda$-almost every $x$ the section
$g(\cdot,x)$ is Bochner integrable for $\mu$, and any representative
of $\int G\,d\mu$ equals $\int g(t,x)\,d\mu(t)$ for $\lambda$-almost
every $x$.

**Proof of exchange.** For measurable $E$ of finite Lebesgue
measure, Cauchy–Schwarz on $E$ gives
$$
 \int_E\|g(t,x)\|\,dx\le\lambda(E)^{1/2}\|G(t)\|_2
 \quad\text{for $\mu$-almost every $t$}.
$$
The restriction $\mu\otimes(\lambda|_E)$ is absolutely continuous
with respect to the original product measure, so joint a.e. strong
measurability survives the restriction. Tonelli and the majorant
give integrability on that restricted product. Fubini yields
integrable sections for a.e. $x$ in $E$ and shows that their
integrals are integrable on $E$. Taking $E=[-n,n]$ and a countable
union yields the asserted a.e. section existence on the line.
An exceptional value of the section integral may be set to zero.

Define $I_Ev=\int_E v(x)\,dx$ on $L_W$. This is a bounded linear map
by the same Cauchy–Schwarz estimate. For
$v=\int G(t)\,d\mu(t)$ and $j(x)=\int g(t,x)\,d\mu(t)$, the defining
property of Bochner integration under bounded linear maps and the
restricted Fubini equality give
$$
 I_Ev=\int I_EG(t)\,d\mu(t)
     =\int d\mu(t)\int_E g(t,x)\,dx=\int_E j(x)\,dx.
$$
Equivalently, test with $\mathbf 1_E w$ in $L_W$ for each $w\in W$.
Pairing with it integrates $\langle w,v(x)\rangle$ over $E$.
These tests identify the a.e. class. Indeed, on each $[-n,n]$,
integrate the real or imaginary component of $v-j$ in an
orthonormal basis over its measurable sets of strict positivity
and strict negativity. Zero integrals on those sets imply zero
components a.e. There are finitely many components and countably
many intervals. This proves equality with any output representative.

**Application to convolution.** For $g(t,x)=\kappa(t)f(x+t)$ with
Borel $f$, joint measurability follows from addition and continuous
evaluation. For each fixed $t$ the section in $x$ represents
$G_u(t)$ by the definitions of $S_t$ and $K_2$. Apply exchange
with $\mu=\lambda$. If a different Lebesgue-measurable version of
$f$ is chosen, its exceptional set of input arguments is contained
in a Borel null set $N$. The set where $x+t\in N$ has null
$t$-sections for every $x$ and is product-null by Tonelli.
In particular both section integrals agree at every $x$ where
they exist. Here the compact kernel actually makes every section
integrable since, for every $x$,
$$
 \int\|\kappa(t)f(x+t)\|\,dt
 \le \left(\int\|\kappa(t)\|^2\,dt\right)^{1/2}\|u\|_2 .
$$
This is an existence statement about the explicit formula.
Equality of that formula with an arbitrary representative of
the Bochner integral still holds a.e. If $\kappa$ is changed on
a Lebesgue null set of $t$ values, all section integrals stay the
same, and the Bochner integrands agree a.e. in $t$.

**Remarks on scope and necessity.** The argument applies to any
strongly measurable kernel with integrable operator norm.
Evaluation of the strongly measurable operator family on the
strongly continuous orbit gives a strongly measurable $G_u$,
by approximation with simple functions and continuity of
evaluation. The same majorant and exchange lemma apply. The
bounded compactly supported step kernels above also have square
integrable norm, which gives the all-$x$ section estimate. For
arbitrary $L^1$ kernels the general guarantee is a.e. section
existence. For example take $f(t)=t^{-1/3}\mathbf 1_{(0,1)}(t)$
and $\kappa(t)=t^{-3/4}\mathbf 1_{(0,1)}(t)$. Then $f\in L^2$,
$\kappa\in L^1$, and the section at $x=0$ has divergent integral
$\int_0^1 t^{-13/12}\,dt$.

Dropping integrability of the kernel norm entirely can destroy
both integrals even with a continuous kernel. Take $\kappa(t)=1$
and $f(y)=(1+y)^{-3/4}$ for $y\ge0$, zero elsewhere.
The class norm is $\sqrt2$ from $\int_0^\infty(1+y)^{-3/2}\,dy=2$.
The orbit norm is $\sqrt2$ for every $t$, so its integral over
$t$ is infinite. At each $x$, taking $y=x+t$ reduces the section
integral to $\int_0^\infty(1+y)^{-3/4}\,dy=\infty$. The integral
up to $R$ is $4((1+R)^{1/4}-1)$, which proves divergence.

| Object | Hypotheses | Quantifier and output |
|---|---|---|
| $G_u(t)$ | $\kappa$ norm-continuous and compactly supported | For every $u\in L_V$, an integrable $L_W$-valued function of $t$ |
| Representative sections in the bridge | $\mu$ sigma-finite, $G$ integrable, $g$ jointly a.e. strongly measurable and representing $G$ for $\mu$-a.e. $t$ | For $\lambda$-a.e. $x$, $\int\lVert g(t,x)\rVert\,d\mu(t)<\infty$ and the vector-valued section integral agrees a.e. with every representative of the integrated class |
| Concrete convolution section | Bounded compactly supported measurable $\kappa$ and $f$ representing $u$ | For every $x$, the $W$-valued section is integrable. This is absolute scalar integrability when $W=\mathbb C$ |
| Continuous convolution operator | Primary kernel hypothesis | For every $u$, $T_\kappa u$ is the Bochner average. Its norm is at most $\lVert\kappa\rVert_1\lVert u\rVert_2$, and the unique $L_W$ class satisfies the a.e. identity |
| Fourier consumer | Primary kernel hypothesis and the inherited Plancherel and multiplier results | For every $u$, the multiplier identity in $L_W$ gives equality for a.e. $\xi$ |

**The archive proof.** [Lean, read] The shift in
`Carries.lean:50–66` comes from measure-preserving composition.
For strong continuity the proof invokes the Mathlib theorem for
varying measure-preserving continuous maps. Its simple-function
step controls the measure of symmetric differences of preimages,
and each composition has the same isometry bound for the density
step. The book proof above uses compactly supported approximants
on the line.
[Pinned composition proof](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/LpSpace/ContinuousCompMeasurePreserving.lean#L42-L65)

In `ConvolutionSpectra/ConvSpec.lean:12–22` the operator lift is
built with norm bound one, then applied to the continuous shift
orbit. Lines 23–33 construct and bound the linear average.
Lines 34–40 supply joint measurability and the equality for each
fixed $t$ and a.e. $x$. The proof of `AeIntegral.lean:10–29`
bounds the extended norm integral on every finite-measure
restriction. Lines 30–41 use the swap on that restriction and
pair with indicator vectors. Mathlib's sigma-finite uniqueness
theorem then recovers the a.e. class by exhaustion. The explicit
all-$x$ integrability estimate above is an additional paper
consequence for this kernel.
[Pinned indicator-vector test](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/L2Space.lean#L202-L218)
· [Pinned uniqueness proof](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/AEEqOfIntegral.lean#L257-L282)

The definition in `Carries.lean:85–86` chooses a continuous linear
operator by classical epsilon. The bounded average witnesses the
predicate in `ConvSpec.lean:41–42`. Comparing representatives and
using `Lp.ext` at lines 43–45 identifies the chosen operator with
that average on each input. In `FourConv.lean:41–45` the density
argument uses the continuity of this chosen operator. On the
Schwartz core, lines 48–51 consume the first clause of `convSpec`,
then reflect $t$ to recover $f(x-s)$. The $L^1$ supply and the
Fourier representative comparison at lines 52–58 use the results
of the preceding subsection. This gives
$\mathcal F_2(T_\kappa u)(\xi)=\operatorname{symb}\kappa(2\pi i\xi)
(\mathcal F_2u(\xi))$ for a.e. $\xi$.
[Archive path and pin](../sources/SOURCES.md#chapter-14-bochner-production-of-convolution)

The estimates, hand calculations and their extension to step
kernels are [Expository]. The [next subsection](#14429-kernel-vectors-and-truncated-convolution) gives the separate `kvSpec` construction. Positive-width strip trace class and Masullo's strip-parameter independence remain [Open].

#### 14.4.2.9 Kernel vectors and truncated convolution

The [Weighted Schur test for integral kernels](WEIGHTED_SCHUR_KERNEL_BOUNDEDNESS_TEXTBOOK_EN.md) constructs the bounded operator associated with a scalar measurable kernel under two weighted integral bounds. Read it alongside the cut construction below to compare the scalar norm estimate with the operator-valued Bochner representative. [Expository]

**Motivation.** This subsection supplies the separate `kvSpec` construction identified at the end of §14.4.2.8. The convolution convention here is
$T_\kappa u(x)=\int_{\mathbb R}\kappa(t)u(x+t)\,dt$ at the level of
representatives. To see what input at position $y$ contributes to
output at position $x$, put $t=y-x$. A single coefficient $e$ at
$y$ then contributes the vector profile $x\mapsto\kappa(y-x)e$.
The profile at the origin is $x\mapsto\kappa(-x)e$. The purpose
of the kernel-vector construction is to average translates of
this profile in $L^2$ after restricting the input to a bounded
interval.

**Example 1 (a scalar hat).** Set $s_+=\max(s,0)$ and
$h(s)=s_+-2(s-1)_++(s-2)_+$. This is zero outside $[0,2]$,
equals $s$ on $[0,1]$, and equals $2-s$ on $[1,2]$. For $\kappa=h$
and $e\in\mathbb C$, the kernel vector is represented by $e h(-x)$
on $[-2,0]$. The two triangles give $\int h=1$, and integrating the
squares of the two ramps gives $\int h^2=2/3$. Thus the integral
of the reflected profile is $e$, and its squared $L^2$ norm is
$2|e|^2/3$.

Take $u=\mathbf 1_{(-1,2]}$ and keep $I=(0,1]$. A primitive
vanishing to the left of the support is
$$
 P(s)=\tfrac12\bigl(s_+^2-2(s-1)_+^2+(s-2)_+^2\bigr).
$$
Direct convolution of the cut input integrates $h(t)$ for
$-x<t\le1-x$, giving $Q(x)=P(1-x)-P(-x)$. Averaging the translated
profile gives $\int_0^1 h(-(x-y))\,dy$, the same primitive
difference. In order from left to right, the formulas for $Q$
on $[-2,-1]$, $[-1,0]$, and $[0,1]$ are
$(x+2)^2/2$, $1/2-x-x^2$, and $(1-x)^2/2$. Indeed, $P(s)$ is
$0$, $s^2/2$, $1-(2-s)^2/2$, or $1$ according as $s$ is before,
on the rising half of, on the falling half of, or after the
hat. Inserting $1-x$ and $-x$ yields the three polynomials, which
agree at the shared endpoints. The output is zero off $[-2,1]$.
At $x=0$ the correct result is $1/2$. Using the positive shift
would instead integrate $h(-y)$ and give zero at $x=0$. The two
continuous formulas therefore differ on an open interval.
[Expository]

**Example 2 (two off-diagonal channels).** Let $V=W=\mathbb C^2$
with their Euclidean norms and let
$$
 \kappa(t)=
 \begin{pmatrix}0&h(t)\\2h(t-4)&0\end{pmatrix}.
$$
Writing $e=(p,q)$, the profile at the origin is
$(q h(-x),2p h(-x-4))$, supported in $[-2,0]\cup[-6,-4]$.
Its integral is $(q,2p)$ and its squared norm is
$(2/3)(|q|^2+4|p|^2)$ by translation and reflection of the two
ramp-square integrals. In particular the zero-frequency matrix
is the off-diagonal matrix with entries $1$ above and $2$ below
the diagonal. The sum of the squared kernel-vector norms on
the standard orthonormal basis is $10/3$.

For $u=(1,2)\mathbf 1_{(-1,2]}$ and $I=(0,1]$, the direct
convolution integrates $(2h(t),2h(t-4))$ for $-x<t\le1-x$.
It gives $(2Q(x),2Q(x+4))$, with the complete piecewise formula
for $Q$ above. The translated profiles are
$(2h(y-x),2h(y-x-4))$ on $I$. Their integrals give the same
two primitive differences. The two output supports are
$[-2,1]$ and $[-6,-3]$, and the output values at $x=0$ and $x=-4$
are $(1,0)$ and $(0,1)$ respectively. This tests the order of
operator evaluation and the signs in both channels.
[Expository]

**Definitions.** Let $V,W$ be finite-dimensional complex Hilbert
spaces, $L_V=L^2(\mathbb R;V)$ and $L_W=L^2(\mathbb R;W)$ with
Lebesgue measure $\lambda$ on the Borel sets. Write $S_t$ for
the class translation $S_t[f]=[x\mapsto f(x+t)]$ and $C_E$ for
multiplication by $\mathbf 1_E$ on classes, for Borel $E$.
Write $I_{a,b}=(a,b]=\{y:a<y\le b\}$ and $\lambda|_I$ for
restriction. All displayed integrals of vectors or operators
are Bochner integrals. Put
$$
 \operatorname{symb}_\kappa(z)=\int_{\mathbb R}\exp(zt)\kappa(t)\,dt.
$$
The archive's bounded-support predicate for $p\in L_W$ is
$\exists R\in\mathbb R, C_{[-R,R]}p=p$. Equivalently $p$ vanishes
a.e. outside the displayed interval. The cut producer uses
indicator multiplication on measurable representatives, proves
linearity on classes and bounds it by one before specifying
the chosen operator. The fixed-point test follows by comparing
the indicator representative with $p$ on and off the set.
[Lean, read] `Carries.lean:50–54,68,76,85–88`,
`CutSpec.lean:7–33`, `CutLaws.lean:46–57`.

**Lemma (kernel-vector production).** Suppose
$\kappa:\mathbb R\to \mathcal L(V,W)$ is operator-norm continuous
and compactly supported. There is a unique continuous complex
linear map $K_\kappa:V\to L_W$ such that for every $e\in V$
$$
 K_\kappa e=[x\mapsto\kappa(-x)e].
$$
There is a single $R\ge0$ such that $C_{[-R,R]}K_\kappa e=K_\kappa e$
for every $e$. Every measurable representative of $K_\kappa e$
is integrable and has integral $\operatorname{symb}_\kappa(0)e$.
For all real $a,b$, all $u\in L_V$, and every strongly
measurable representative $f$ of $u$, the map
$y\mapsto S_{-y}K_\kappa f(y)$ is integrable for
$\lambda|_{I_{a,b}}$, and
$$
 T_\kappa C_{I_{a,b}}u
   =\int_{I_{a,b}} S_{-y}K_\kappa f(y)\,dy
   \qquad\text{in }L_W.
$$
[Lean, read] `KvSpec.lean:28–81`. Uniqueness and the uniform
choice of radius are made explicit here.

**Proof of the kernel-vector clauses.** The reflected operator
family remains continuous because reflection is a homeomorphism.
Evaluation at fixed $e$ is continuous and maps the zero operator
to zero. Thus $f_e(x)=\kappa(-x)e$ is continuous and compactly
supported. In particular it represents an $L^2$ class. Addition
and multiplication by complex scalars hold pointwise in $f_e$,
so $A:e\mapsto[f_e]$ is complex linear. For an orthonormal basis
$(e_i)_{i=1}^n$, write $e=\sum_i c_i e_i$. Then
$$
 \lVert Ae\rVert_2\le\sum_i |c_i|\lVert Ae_i\rVert_2
      \le\lVert e\rVert\left(\sum_i\lVert Ae_i\rVert_2^2\right)^{1/2}.
$$
For dimension zero the map is zero. This explains continuity
in the same finite-dimensional domain where Lean promotes $A$
using `LinearMap.toContinuousLinearMap`. The estimate needs a
finite basis of $V$. There is also a direct kernel-specific bound
$\lVert Ae\rVert_2\le(\int\lVert\kappa(t)\rVert^2\,dt)^{1/2}\lVert e\rVert$.

The archive defines `kv` by classical choice on continuous
linear maps with the requirement for every $e$ and almost every $x$,
$C(e)(x)=f_e(x)$. The construction supplies its witness. Any two
witnesses agree for each $e$ by equality of $L^2$ classes, hence
agree as operators. This identifies $K_\kappa$ with `kv κ`.

The topological support of $\kappa$ is bounded, so there is
$R\ge0$ with $\kappa(t)=0$ for $|t|>R$. This is `ker_bd`.
Since $|-x|=|x|$, the same radius works for all profiles.
The cut fixed-point test then gives the asserted identity on
classes. For the zero-frequency formula, the representative
$f_e$ is integrable by continuity and compact support, and a.e.
equality transfers integrability and the integral. Reflection
preserves Lebesgue measure. Evaluation at $e$ is a bounded
linear map on the operator space and commutes with the operator
integral. Consequently
$$
 \int_{\mathbb R} f_e(x)\,dx
   =\int_{\mathbb R}\kappa(t)e\,dt
   =\left(\int_{\mathbb R}\kappa(t)\,dt\right)e
   =\operatorname{symb}_\kappa(0)e.
$$
The final equality uses $\exp(0t)=1$. [Lean, read]
`KvSpec.lean:10–14,33–52`.

**Proof of the truncated formula.** Fix $a,b,u$ and write $I=I_{a,b}$.
Use strong continuity of translations and the representative
formulas for convolution and Bochner integration from the
[preceding subsection](#bochner-production-of-convolution-and-its-representatives). For $y_0\in\mathbb R$ and $e_0\in V$,
$$
 \lVert S_{-y}K_\kappa e-S_{-y_0}K_\kappa e_0\rVert_2
 \le \lVert K_\kappa\rVert\,\lVert e-e_0\rVert
     +\lVert (S_{-y}-S_{-y_0})K_\kappa e_0\rVert_2.
$$
This proves joint continuity from the translation isometry.
Lean's `joint` applies the inherited joint composition theorem
directly, with the continuous map $x\mapsto x-y$ as the
measure-preserving argument. The Chapter 9 preimage-continuity
result enters through that theorem. Lean's `meas` composes the
joint map with the a.e. strongly measurable pair $(y,f(y))$.
Since $I$ has finite measure, Cauchy–Schwarz gives
$\int_I\lVert f(y)\rVert\,dy\le\lambda(I)^{1/2}\lVert u\rVert_2$.
Thus $G(y)=S_{-y}K_\kappa f(y)$ is Bochner integrable for
$\lambda|_I$ by the pointwise bound
$\lVert G(y)\rVert_2\le\lVert K_\kappa\rVert\lVert f(y)\rVert$. [Lean, read]
`KvSpec.lean:16–26,53–58`.

Choose a Borel strongly measurable representative $f$, as for the
Lean $L^2$ coercion. The explicit function
$$
 g(y,x)=\kappa(-(x-y))f(y)
$$
is jointly strongly measurable. The operator component is continuous,
the input component is strongly measurable by composition with the
first projection and evaluation is continuous. In particular $g$
is a.e. strongly measurable on $(\lambda|_I)\otimes\lambda$.
For each fixed $y$, the shift representative theorem says
$G(y)(x)=(K_\kappa f(y))(x-y)$ for a.e. $x$. The specification of
$K_\kappa$ holds for the vector $f(y)$ in the variable $x-y$.
Pull that equality back by the measure-preserving translation
$x\mapsto x-y$. Combining the two equalities gives
$\forall y, \lambda\text{-a.e. }x, G(y)(x)=g(y,x)$.
Each section may have its own exceptional set. For example the
Borel diagonal $x=y$ has null sections for each $y$ and meets
every output coordinate for some $y\in\mathbb R$. Joint
measurability was obtained from $g$ directly.

The preceding representative exchange lemma (`ae_integral`)
applies with $\mu=\lambda|_I$, a finite measure. Its input is the
Bochner integrability of $G$, the product measurability of $g$,
and the sectionwise representative assertion for $\mu$-a.e. $y$.
It gives, for $\lambda$-a.e. $x$, the representative
$\int_I g(y,x)\,dy$ of $\int_I G(y)\,dy$. For a completed-Lebesgue
representative one may first replace it by its Borel version
off an input null set. Both Bochner integrals and the explicit
section integrals are invariant under that replacement.
[Lean, read] `KvSpec.lean:59–70`.

Apply the inherited `convSpec` to $C_Iu$. Its representative is
$\int \kappa(t)(C_Iu)(x+t)\,dt$ for a.e. $x$. For each fixed $x$,
translation of the a.e. cut formula permits the replacement
$(C_Iu)(x+t)=\mathbf 1_I(x+t)f(x+t)$ for a.e. $t$. The indicator
can be moved across the operator by linearity, including at
arguments outside $I$ where both expressions are zero. Substitute
$y=x+t$ using translation invariance. The result is
$\int_I\kappa(y-x)f(y)\,dy=\int_I g(y,x)\,dy$. The two output
representatives agree a.e., which is equality in $L_W$.
[Lean, read] `KvSpec.lean:71–81`.

**Boundary of the formula.** If $a\ge b$, then $I$ is empty and its
restricted measure is zero. The cut and both integrals vanish.
The set integral uses no orientation convention for reversed
endpoints. An input endpoint value can be changed arbitrarily,
for example in either hat calculation, with no effect on any
explicit output section, since its preimage under $t\mapsto x+t$
is a singleton for each $x$. One can also change a representative
of the output at $x=0$, which leaves the class equality valid but
can break pointwise agreement there. The continuous formulas in
the two examples specify particular representatives.

The bounded interval guarantees the $L^1$ input estimate. For an
unbounded replacement $I=(0,\infty)$ take the scalar hat above
and $f(y)=\mathbf 1_I(y)/(1+y)$. The square integral equals $1$,
but the integral of the norm of $G(y)$ is
$\sqrt{2/3}\int_0^\infty(1+y)^{-1}dy=\infty$ by the shift isometry.
The left side still exists in $L^2$ by `convSpec`. A statement
asserting existence of the right-hand Bochner integral for
every $L^2$ input on this cut would therefore fail. [Expository]

**Consumers.** In the archive, $J:L_V\to H$ and $J':L_W\to H$
are onto isometries, and the flow $U_y$ is intertwined with
$S_y$ by $J$ and with $S_{-y}$ by $J'$. The correlation
$\operatorname{cor}(\phi,e,p)(s)$ pairs the scalar profile
$J[x\mapsto\phi(x)e]$ in the first slot with $U_sJ'p$ in the
second slot. The cut $P(I)=JC_IJ^{-1}$ acts on the input side.
These conventions explain why the same scalar profile can enter
a correlation with different reflected arguments in different
consumers. [Lean, read] `Carries.lean:96–104,123–137`.

For the two `BandHS` rows below, take $a\le b$. The source assumes
$\mathrm{Carries}$ for $X$, a continuous compactly supported operator
kernel $\kappa$, and a continuous compactly supported scalar input $\phi$.
Both calls to `kp` use the endpoint hypothesis to identify the oriented
interval integral with the set integral on $I_{a,b}$. The kernel-vector lemma
above applies to all real endpoints. For arbitrary endpoints the two
Hilbert–Schmidt squares have the factor $\max(b-a,0)$, and the mixed
trace uses a set integral on $I_{a,b}$. Indeed, when $a>b$ the cut is
zero, so both cut operators, both norms, and the mixed trace vanish.
[Lean, read] `BandHS.lean:13–19,41–42` and `ContAdj.lean:133–140,146–148`.

| Consumer | Kernel-vector clause and its use |
|---|---|
| `ScalSpec.lean:14–26` | For $\kappa(t)=\phi(t)\mathrm{Id}$, compare the reflected a.e. representative with the scalar-vector specification at each $e$ and apply $L^2$ extensionality. This identifies the whole map with `sv V` applied to $x\mapsto\phi(-x)$. The separate average/convolution identity uses `convSpec`. |
| `BandHS.lean:23–42` | For the carried operator $X$, use the integrability and equality clauses together. Carrying identifies $XJ$ with $J'T_\kappa$, the cut becomes $C_I$, and bounded $J'$ passes through the Bochner integral. Intertwining gives the operator family $U_yJ'K_\kappa$. Apply the same clauses to the scalar kernel, use `scalSpec`, and pass $J$ through the integral to obtain $U_{-y}J\,\mathrm{sv}(\phi(-\cdot))$. These are the two families submitted to `kp`. |
| `BandHS.lean:43–60` | The flow isometries give the first Hilbert–Schmidt square as $(b-a)\sum_i\lVert K_\kappa e_i\rVert_2^2$. The scalar-vector norm formula and reflection give the second square as $(b-a)\dim(V)\int\lVert \phi\rVert^2$. For the trace of the adjoint of the cut scalar average composed with the cut carried operator, move $U_{-y}$ in the first slot to its adjoint $U_y$ in the second slot. With the $U_y$ already there, the correlation is evaluated at $2y$. The trace here pairs two Hilbert–Schmidt factors. |
| `TraceSm.lean:42–70,72–77` | The forward and swapped correlations use $K_\kappa$ and the kernel vector of the reflected adjoint kernel, respectively. The direct `kvSpec` call at line 66 consumes bounded support and the integral for the forward vector. With the normalized bump $\int\psi=1$, `corLim` identifies the expanding-interval limit with $\langle e_i,N\operatorname{symb}_\kappa(0)e_i\rangle$. The $2y$ substitution contributes $1/2$ and the finite sum becomes the trace on $V$. The theorem separately assumes trace class for its central cut. |
| `Planch.lean:34–46` | The representative clause identifies the reflected, exponentially weighted norm square with that of the kernel vector weighted by $\exp(-2x)$. This supplies the rewrite before the spectral estimate. |

**Scope.** This is a local reading of the archive proof and its
consuming steps. The [next subsection](#144210-hilbertschmidt-norms-and-mixed-traces-of-truncated-integral-operators)
proves the Hilbert–Schmidt and mixed-trace formulas for the two
families submitted to `kp`. The correlation limit and spectral estimate
are used at their interfaces. Masullo’s positive-width
strip trace-class step and strip-parameter independence remain [Open]. The archive attribution, pinned
revision and library source links are recorded in the source ledger.
[Sources](../sources/SOURCES.md#chapter-14-kernel-vectors-and-truncated-convolution)

#### 14.4.2.10 Hilbert–Schmidt norms and mixed traces of truncated integral operators

The [Weighted Schur test for integral kernels](WEIGHTED_SCHUR_KERNEL_BOUNDEDNESS_TEXTBOOK_EN.md) gives a separate boundedness criterion and examples that distinguish boundedness, compactness and the two trace ideals. The cut formulas here start with bounded operators and their Bochner representations. [Expository]

**Motivation.** The [preceding subsection](#14429-kernel-vectors-and-truncated-convolution) gives the two integral representations used in `BandHS`. Once those representations are available, two quantities can be read directly from their kernels. The Hilbert–Schmidt square is an integral of column energies. The trace of the product with a second cut operator's adjoint is an integral of column pairings. Both assertions use the adjoint of the cut operator to turn its evaluation against a fixed output vector into a function of the input coordinate.

**Example 1 (scalar input and rank-one output).** Take $I=(0,1]$, $H=L^2(\mathbb R;\mathbb C)$, $J=1$, and $q=\mathbf1_I$, a unit vector in $H$. Let $k(y)z=q(1+iy)z$ and $k'(y)z=q(2-y+i)z$. These kernels are continuous as maps into the operator space. For the output direction $q$, the two adjoints give the vectors $v=\mathbf1_I(1-iy)$ and $v'=\mathbf1_I(2-y-i)$. Their squared norms are $1+1/3=4/3$ and $5-2+1/3=10/3$. The mixed product maps $u$ to $v'\langle v,u\rangle$. In an orthonormal basis starting with $v/\lVert v\rVert$, its only potentially nonzero diagonal entry is $\langle v,v'\rangle$. Expanding gives
$$
 (1+iy)(2-y-i)=2+i(-1+2y-y^2).
$$
Thus its trace is $2-i/3$. On the kernel side the two column energies are $1+y^2$ and $(2-y)^2+1$, and the mixed column entry is exactly the polynomial above. Integrating gives the same three values. Reversing the two kernels gives $2+i/3$. [Expository]

**Example 2 (complex matrix-valued columns).** Take $V=\mathbb C^2$, $H=L^2(\mathbb R;V)$, $J=1$ and the same cut. Let $Qz=\mathbf1_I z$, an isometry, and set $k(y)=QA(y)$, $k'(y)=QB(y)$ with
$$
 A(y)=\begin{pmatrix}0&1+iy\\2i&y\end{pmatrix},
 \qquad B(y)=\begin{pmatrix}1&2-i\\y&i\end{pmatrix}.
$$
On the input side use the two real orthonormal polynomials $p_0=1$, $p_1=\sqrt{12}(y-1/2)$ on $I$, extended by zero. The integrals of $p_0,p_1,yp_0,yp_1$ are $1,0,1/2,1/\sqrt{12}$. In the output basis $Qe_1,Qe_2$, the images of $p_j e_i$ form two matrix blocks for each operator:
$$
 A_0=\begin{pmatrix}0&1+i/2\\2i&1/2\end{pmatrix},
 \quad A_1=\frac1{\sqrt{12}}\begin{pmatrix}0&i\\0&1\end{pmatrix},
 \qquad
 B_0=\begin{pmatrix}1&2-i\\1/2&i\end{pmatrix},
 \quad B_1=\frac1{\sqrt{12}}\begin{pmatrix}0&0\\1&0\end{pmatrix}.
$$
Every entry of each input functional lies in the span of the two polynomials. Hence both operators kill the orthogonal complement of the four input vectors. Their Hilbert–Schmidt squares are $(4+5/4+1/4)+2/12=17/3$ and $(1+1/4+5+1)+1/12=22/3$. The trace diagonal of the mixed product, in input order $(p_0e_1,p_0e_2,p_1e_1,p_1e_2)$, is $i, (2+i)(1+i/2)-i/2, 0, 0$. It sums to $3/2+5i/2$.

For the kernel calculation, the squared norms of the two columns of $A$ are $4,1+2y^2$. For $B$ they are $1+y^2,6$. Their integrals give $17/3$ and $22/3$. The mixed entries are $2iy$ and $(2+i)(1+iy)-iy=2+i+iy-y$. Their integral gives $3/2+5i/2$. In particular the mixed sum comes from column pairings with the $B$ column conjugated. [Expository]

**Definitions.** Let $V$ be a finite-dimensional complex Hilbert space, $H$ a complex Hilbert space, and $J:L^2(\mathbb R;V)\to H$ an onto complex linear isometry. Use Borel Lebesgue measure and an inner product conjugate-linear in the first slot. For real endpoints $a,b$ let $I=(a,b]$. For each operator-norm continuous $k:\mathbb R\to\mathcal L(V,H)$ define $Y_k$ by
$$
 Y_k Ju=\int_I k(y)u(y)\,dy.
$$
Write $D_k(y)=\sum_i\lVert k(y)e_i\rVert^2$ for the total column energy in an orthonormal basis $(e_i)$ of $V$. An operator is Hilbert–Schmidt if the sum of squared images of an orthonormal basis is finite. That sum is its Hilbert–Schmidt norm squared.

**Lemma (adjoint, Hilbert–Schmidt square and mixed trace on a set).** Take arbitrary $a,b\in\mathbb R$ and put $I=(a,b]$. Use the set-integral definition above for $Y_k$ and $Y_{k'}$. For continuous kernels $k,k'$ and every orthonormal basis $(e_i)$ of $V$, both operators are Hilbert–Schmidt, and
$$
 Y_k^\dagger c=J[\,\mathbf1_I(y)k(y)^\dagger c\,]\quad(c\in H),\qquad
 \lVert Y_k\rVert_{\mathrm{HS}}^2=\int_I\sum_i\lVert k(y)e_i\rVert^2\,dy.
$$
The product $Y_{k'}^\dagger Y_k$ is trace class and
$$
 \operatorname{tr}(Y_{k'}^\dagger Y_k)
   =\int_I\sum_i\langle k'(y)e_i,k(y)e_i\rangle\,dy.
$$
The integral is linear in $k$ and conjugate-linear in $k'$. The archive's `kp` takes bounded operators already satisfying the displayed integral representations. Surjectivity of $J$ makes those operators unique. Its oriented statement assumes $a\le b$ and reads
$$
 \lVert Y_k\rVert_{\mathrm{HS}}^2=\int_a^b\sum_i\lVert k(y)e_i\rVert^2\,dy,\qquad
 \operatorname{tr}(Y_{k'}^\dagger Y_k)
 =\int_a^b\sum_i\langle k'(y)e_i,k(y)e_i\rangle\,dy.
$$
Under that hypothesis the oriented integrals equal the set integrals on $(a,b]$. [Lean, read] `ContAdj.lean:34–50,133–148`. The construction of the bounded operator from the representation is spelled out below.

**Proof of the adjoint and representative identities.** When $a\ge b$, the cut is empty and the set-integral assertions are all identities for zero operators. For the proof on a nonempty cut let $a<b$. Continuity bounds $\lVert k(y)\rVert$ by a constant $M$ on $[a,b]$. With any strongly measurable representative $u(y)$, continuous evaluation gives a strongly measurable integrand, bounded in norm by $M\lVert u(y)\rVert$ on $I$. The latter has integral at most $M\sqrt{b-a}\lVert u\rVert_2$. The Bochner integral is invariant under changes on an input null set and therefore defines a bounded complex linear operator through $J$. For fixed $c$, the function $y\mapsto k(y)^\dagger c$ is continuous because adjoint is norm continuous, and its cut is in $L^2$ by boundedness on the closed interval. Pairing with arbitrary $Ju$ in the second slot gives
$$
 \langle Y_k^\dagger c,Ju\rangle
 =\langle c,Y_k Ju\rangle
 =\int_I\langle c,k(y)u(y)\rangle\,dy
 =\int_I\langle k(y)^\dagger c,u(y)\rangle\,dy.
$$
The last integral equals the $L^2$ inner product of the cut class and $u$. This gives the adjoint by surjectivity and nondegeneracy. Pairing two such adjoint vectors and using $\mathbf1_I^2=\mathbf1_I$ gives
$$
 \langle Y_k^\dagger c,Y_{k'}^\dagger c\rangle
 =\int_I\langle k(y)^\dagger c,k'(y)^\dagger c\rangle\,dy.
$$
For $k'=k$ this is the real square identity. Lean obtains it by taking the complex self-inner products as real squares and commuting real-to-complex coercion with the integral. [Lean, read] `ContAdj.lean:22–69`.

**Countable bases.** In $L^2(\mathbb R;V)$ take step functions with finitely many bounded rational interval endpoints and values with Gaussian-rational coordinates in a fixed orthonormal basis of $V$. There are countably many. They are dense by the usual density of simple functions with finite-measure support in $L^2$. In detail each finite-measure set $E$ in such a simple function can be approximated by a finite union of bounded rational intervals in symmetric-difference measure. Choose a compact $K\subset E$ and open $O\supset E$ with $\lambda(O\setminus K)$ arbitrarily small by Lebesgue regularity, then cover $K$ by finitely many rational open intervals contained in $O$. Indicator errors have $L^2$ norm equal to the square root of the symmetric-difference measure. Approximate each coefficient on the resulting finite-measure support by Gaussian-rational coordinates. The triangle inequality bounds the combined error. This constructs a countable dense set even in dimension zero, where the one zero function suffices. Its image under $J$ is dense in $H$.

A Hilbert basis can be constructed by Gram–Schmidt from a countable dense sequence, dropping zero residuals. Any orthonormal family is countable, since the radius-$1/2$ balls around its vectors are disjoint (distinct vectors are at distance $\sqrt2$), and each contains an element of the countable dense set. This is the argument in `cnt`. Lean obtains the separability instance through $p=2<\infty$, the proper finite-dimensional coefficient space, and the continuous surjection $J$. [Lean, read] `ContAdj.lean:12–20,109–113`. The rational-step construction explains the real-line instance.

**Parseval and square control.** For bounded $A,B:V\to H$ and any Hilbert basis $(c_m)$ of $H$, finite-dimensional Parseval gives
$$
 \langle A^\dagger c_m,B^\dagger c_m\rangle
 =\sum_i \langle B e_i,c_m\rangle\langle c_m,A e_i\rangle.
$$
Indeed its $i$th term before adjoint transfer is $\langle A^\dagger c_m,e_i\rangle\langle e_i,B^\dagger c_m\rangle$. For each $i$ the sum over $m$ is absolutely convergent by Cauchy–Schwarz on the two Parseval coefficient sequences. Summing over $m$ gives $\sum_i\langle B e_i,A e_i\rangle$. In particular the real diagonal gives
$$
 \sum_m\lVert k(y)^\dagger c_m\rVert^2=\sum_i\lVert k(y)e_i\rVert^2=D_k(y).
$$
This is a continuous, bounded function on $[a,b]$, with $D_k(y)\le\dim(V)M^2$ there. By the square identity each finite sum of squared images under $Y_k^\dagger$ is bounded by $\int_I D_k$. Monotone convergence gives equality for the full sum. For completeness, for any bounded $T:H\to H$ and any two Hilbert bases $(c_m)$ and $(d_n)$, Parseval and summation of nonnegative terms give
$$
 \sum_n\lVert T d_n\rVert^2
 =\sum_{n,m}|\langle c_m,Td_n\rangle|^2
 =\sum_m\lVert T^\dagger c_m\rVert^2.
$$
The equality holds also for infinite values. Applied to $Y_k$ it proves both the Hilbert–Schmidt assertion and the square formula in every basis. The finite basis of $V$ can be chosen freely, because for $A,B$ the pointwise pairing equals the basis-independent sum in the output frame just computed. [Lean, read] `ContAdj.lean:71–102,141–148`. The archive obtains the final square by specializing the mixed trace and comparing the two diagonal sums.

**Mixed trace and the exchange of sum and integral.** The trace ideal inputs are the product theorem for two Hilbert–Schmidt operators, the trace diagonal formula in any Hilbert basis for a trace-class operator, and cyclicity of the trace for the two Hilbert–Schmidt factors. These are applied to $Y_k$ and $Y_{k'}^\dagger$, both bounded and Hilbert–Schmidt by the preceding argument. Both products are trace class. [§14.4.2.10.2](#hilbert-schmidt-products-and-cyclic-traces) proves the product estimate, the basis-independent diagonal formula, and absolute cyclicity. [Trace-ideal references](../sources/SOURCES.md#chapter-14-truncated-integral-operators) Cyclicity gives the output-basis diagonal
$$
 \operatorname{tr}(Y_{k'}^\dagger Y_k)
 =\operatorname{tr}(Y_kY_{k'}^\dagger)
 =\sum_m\langle Y_k^\dagger c_m,Y_{k'}^\dagger c_m\rangle.
$$
For $F_m(y)=\langle k(y)^\dagger c_m,k'(y)^\dagger c_m\rangle$, continuity and compact-interval bounds give integrability on $I$ term by term. Cauchy–Schwarz bounds $|F_m(y)|$ by half the sum of the two adjoint squares. Monotone convergence gives the bound
$$
 \sum_m\int_I |F_m(y)|\,dy\le \tfrac12\int_I(D_k(y)+D_{k'}(y))\,dy<\infty.
$$ The pointwise series converges absolutely by the same bound and its partial sums are dominated by that integrable half-sum. Dominated convergence permits the exchange. The pointwise Parseval formula with $A=k(y)$ and $B=k'(y)$ gives the asserted integrand, in particular the order $k',k$. Lean uses the bound by the full sum of squares and the library integral-of-sum theorem. Its proof finishes by uniqueness of the sum. [Lean, read] `ContAdj.lean:104–130`.

The Banach-valued exchange, including the integrability of the pointwise sum and the finite-sum tail bound, is proved in [§14.4.2.10.1](#countable-bochner-exchange).

**Remarks on endpoints and square control.** A change at finitely many interval endpoints does not alter the operators, the cut classes or either scalar integral. If $a=b$, the interval is empty, the operators and products are zero, and all identities give zero. For $a>b$, the set $I$ is empty and the set-integral identities give zero. An oriented integral with reversed endpoints instead uses a minus sign. The oriented-integral interface `kp` requires $a\le b$.

Continuity and finite cut length supply square integrability here. More generally let $k$ be strongly measurable in operator norm on $I$ with $\int_I D_k<\infty$. Evaluation and the adjoint are continuous, so the evaluated integrand and adjoint cut are strongly measurable. The bound $\lVert k(y)\rVert\le\sqrt{D_k(y)}$ gives
$$
 \int_I\lVert k(y)u(y)\rVert\,dy
 \le\left(\int_I D_k(y)\,dy\right)^{1/2}\lVert u\rVert_2,
 \qquad
 \int_I\lVert k(y)^\dagger c\rVert^2\,dy
 \le\lVert c\rVert^2\int_I D_k(y)\,dy.
$$
These bounds give the Bochner integral and the adjoint cut class used in the same square proof. Two such kernels give the mixed formula by the same absolute sum estimate. The following bounded operators illustrate what can fail without this control.

Let $V=\mathbb C$, $H=L^2(\mathbb R)$ and $J=1$. Choose $q_n=\mathbf1_{(n,n+1]}$ for integers $n\ge1$. The vectors $q_n$ are orthonormal, and the disjoint translates below give orthonormal input vectors. Choose a real continuous bump $r$ supported inside $(0,1)$ with $\int r^2=1$, and put $r_n(y)=r(y-n)$. The continuous kernel $k(y)z=z\sum_{n\ge1}r_n(y)q_n$ is locally a finite sum. On the unbounded cut $(0,\infty)$ its integral on compactly supported inputs extends to the bounded operator $Tu=\sum_n q_n\langle r_n,u\rangle$ by Bessel's inequality. Since $Tr_n=q_n$, its Hilbert–Schmidt square is infinite. The full Bochner representation can also fail there. For $u=\sum_n r_n/n$ the squared input norm is $\sum_n 1/n^2$ but the integral of $\lVert k(y)u(y)\rVert$ is $\sum_n1/n$.

For a finite cut, let $E_n=(2^{-n},2^{1-n})$ and choose a real continuous $L^2$-normalized bump $s_n$ compactly supported inside $E_n$. Use $k(y)z=z\sum_n s_n(y)q_n$ on $(0,1]$. This kernel is measurable, locally continuous away from $0$, and $\int_0^1\lVert k(y)\rVert^2\,dy=\sum_n1=\infty$. The finite-support integral on the span of the $s_n$ and the bounded operator $\sum_n q_n\langle s_n,u\rangle$ again give an infinite orthonormal sequence of unit images. The extension can equivalently be obtained as a strong limit of Bochner integrals on finite unions of the $E_n$, by Bessel for every input. This example drops the compact-interval continuity bound as well as square integrability. On a finite closed interval a norm-continuous kernel cannot violate that square bound. [Expository]

**The two uses in `BandHS`.** Use [§14.4.2.9](#14429-kernel-vectors-and-truncated-convolution) and its inherited carrying and Bochner formulas for the two representations `y1`, `y2` in `BandHS.lean:23–40`. For $a\le b$, the first `kp` call at line 41 takes $Y=XP(I)$ and $Y'=\mathrm{av}(\phi)P(I)$, with $k(y)=U_yA$, $k'(y)=U_{-y}A'$ where $A=J'K_\kappa$ and $A'=J\,\mathrm{sv}(\phi(-\cdot))$. Moving $U_{-y}$ from the first slot to its adjoint $U_y$ in the second uses the unitary flow law. The mixed integrand becomes $\sum_i\langle A'e_i,U_{2y}Ae_i\rangle$, the correlation of the preceding subsection. Strong continuity of the flow gives continuity on each of the finitely many vectors $Ae_i$ or $A^\prime e_i$. Cauchy–Schwarz on the coordinates bounds each difference in operator norm by the square root of the sum of those squared column differences. Unitarity makes the first square $(b-a)\sum_i\lVert K_\kappa e_i\rVert_2^2$.

The second call at line 42 uses $Y'$ and $k'$ in both slots. It retains the Hilbert–Schmidt assertion and square. The inherited scalar-vector norm and reflection formulas evaluate that square as $(b-a)\dim(V)\int_{\mathbb R}|\phi(x)|^2\,dx$. These are the simplifications at lines 43–60. For arbitrary endpoints the corresponding set formulas use $\max(b-a,0)$ for the length and a set integral for the correlation, as in §14.4.2.9. The mixed product of the two cut factors is the trace-class operator furnished here. [Lean, read] `BandHS.lean:13–60`. [Sources](../sources/SOURCES.md#chapter-14-truncated-integral-operators)

**Boundary proposition (uncut carried convolution).** Let $X$ carry a
continuous compactly supported kernel $\kappa:\mathbb R\to\mathcal L(V,W)$
under the finite-dimensional and carrying hypotheses of §14.4.2.9.
Every finite cut $XP(I_{a,b})$ is Hilbert–Schmidt, with square
$\max(b-a,0)D_\kappa$, where
$D_\kappa=\sum_i\lVert K_\kappa e_i\rVert_2^2$. The cut is zero
when $b\le a$. On the full line, $\kappa=0$ gives $X=0$, which is
Hilbert–Schmidt and trace class. If $\kappa\ne0$, then $X$ belongs
to neither ideal. [Expository]

**Proof.** The cut square is the first square above. If $\kappa\ne0$,
there are $t_0$ and a basis vector $e_i$ with $\kappa(t_0)e_i\ne0$.
Continuity makes the reflected column nonzero on an interval around
$-t_0$, so $D_\kappa>0$. If $X$ were Hilbert–Schmidt, right
composition with the cut projection, which has operator norm at most
one, would give
$$
 L D_\kappa=\lVert XP(I_{0,L})\rVert_{\mathrm{HS}}^2
 \le\lVert X\rVert_{\mathrm{HS}}^2
 \qquad(L>0).
$$
As $L$ grows this is impossible. Trace class is contained in the
Hilbert–Schmidt ideal, so trace class is excluded as well. When
$\kappa=0$, the convolution integral is zero and the carrying identity
on the range of the onto isometry $J$ gives $X=0$. $\square$

**Scope and sources.** The boundary proposition is the audited
consequence of `BandHS.lean:13–19,41–45` and the kernel-vector
representative in `KvSpec.lean:28–81`. For the right-composition
bound and trace-class inclusion, see Melrose, Proposition 3.21,
(3.227), and Proposition 3.23. The individual finite cuts have the
Hilbert–Schmidt conclusion. The mixed trace-class conclusion applies
to the product of the two cut factors. Trace class for Masullo's
positive-width strip and strip-parameter independence remain [Open]
in this route. [Sources](../sources/SOURCES.md#chapter-14-truncated-integral-operators)

<a id="countable-bochner-exchange"></a>

##### 14.4.2.10.1 Integrating a countable sum of Bochner integrable functions

**Motivation.** In the mixed trace formula, each Hilbert-basis diagonal is an integral over the same cut. The sum of those diagonals is a trace, while the sum inside the integral is a kernel pairing. To connect them we need convergence of the complex sums as well as an estimate for their norms. The same argument also permits termwise evaluation of a vector-valued operator given by an expansion of its kernel.

**Example 1 (a separable exponential kernel).** Let $I=(0,\log 2]$, $V=\mathbb C$, $H=L^2(\mathbb R;\mathbb C)$, and $J=1$. Fix a unit vector $q\in H$. On $I$ put
$$
 k(y)z=qz\sum_{n=0}^\infty 2^{-n}e^{-ny},
 \qquad u(y)=\mathbf1_I(y)e^{-y}.
$$
The kernel extends continuously to all of $\mathbb R$ by using $\max(y,0)$ in the series, whose terms are uniformly bounded in operator norm by $2^{-n}$. On the cut the evaluated summands are $f_n(y)=2^{-n}e^{-(n+1)y}q$. Integrating the scalar exponential gives
$$
 \int_I\|f_n(y)\|\,dy
 =\frac{2^{-n}(1-2^{-n-1})}{n+1},
 \qquad
 \int_I f_n(y)\,dy
 =\frac{2^{-n}(1-2^{-n-1})}{n+1}\,q.
$$
For the tail starting at $N\ge 0$ the sum of the norm integrals is at most $2^{1-N}/(N+1)$. The pointwise sum on $I$ is $q e^{-y}/(1-e^{-y}/2)$. With $t=e^{-y}$ the direct kernel calculation gives
$$
 Y_k u=q\int_{1/2}^{1}\frac{dt}{1-t/2}=2\log(3/2)\,q.
$$
For the termwise calculation, $\sum_{n\ge0}x^{n+1}/(n+1)=-\log(1-x)$ for $0\le x<1$, by integrating the geometric series on $[0,x]$, where it is uniformly convergent. The integrated coefficients are $2(1/2)^{n+1}/(n+1)-2(1/4)^{n+1}/(n+1)$. Their sum is $2\big(\log 2-\log(4/3)\big)=2\log(3/2)$, with the same norm bound for the integrated tail. [Expository]

**Example 2 (complex orthogonal columns).** Use the same $V,H,J$ on the cut $I=(0,1]$. Take the orthonormal output vectors $c_n=\mathbf1_{(n+2,n+3]}$ for $n\ge0$ and write $z_y=e^{2\pi i y}$. Define the two kernels by their columns
$$
 k(y)1=\sum_{n\ge0}2^{-n}z_y^n c_n,\qquad
 k'(y)1=\sum_{n\ge0}i3^{-n}(z_y^n+z_y^{n+1})c_n.
$$
The two series are uniformly convergent in norm on $\mathbb R$, by the geometric bounds $2^{-n}$ and $2\cdot 3^{-n}$ on the terms. Their sums are continuous. Extend the $c_n$ to a Hilbert basis of $H$. The additional basis directions contribute zero to both adjoint columns. With the first inner-product slot conjugate-linear, the terms in the mixed diagonal are
$$
 F_n(y)=\langle k(y)^\dagger c_n,k'(y)^\dagger c_n\rangle
       =-i\,6^{-n}(1+\overline{z_y}).
$$
The adjoints applied to $c_n$ give the conjugates of the two displayed coefficients, and taking their inner product conjugates the first of those again. Now $|1+\overline{z_y}|=2|\cos(\pi y)|$, and the integrals of $|\cos(\pi y)|$ on the two half intervals are each $1/\pi$. Also $\int_0^1\overline{z_y}\,dy=0$. Thus
$$
 \int_I |F_n|=\frac4\pi\,6^{-n},\qquad
 \int_I F_n=-i\,6^{-n},\qquad
 \sum_{n\ge N}\int_I |F_n|=\frac{24}{5\pi}\,6^{-N}.
$$
Summing the integrals gives $-6i/5$. Summing first gives $-(6i/5)(1+\overline{z_y})$, with integral $-6i/5$ and pointwise tail bounded by $(12/5)6^{-N}$.

The same value can be read from the input diagonal of $Y_{k'}^\dagger Y_k$. Write $p_n(y)=\mathbf1_I(y)\overline{z_y}^{\,n}$ for $n\ge0$. These vectors are orthonormal by integration of the integer exponentials. The two series of kernels converge uniformly, so integrating their finite sums against $u\in L^2$ on $I$ incurs an error bounded by the uniform kernel error times $\|u\|_{L^1(I)}$. Consequently $Y_k p_n=2^{-n}c_n$, and $Y_{k'}p_n$ has the coefficient $i3^{-n}$ on $c_n$, with only the additional coefficient $i3^{-(n-1)}$ on $c_{n-1}$ if $n\ge1$. The orthogonal complement of the closed span of the $p_n$ is killed by $Y_k$, since all its coefficients $\int_I z_y^n u(y)\,dy$ vanish there. Thus the trace-class product from §14.4.2.10 has input diagonal entries $\langle Y_{k'}p_n,Y_k p_n\rangle=-i6^{-n}$ and zero entries in the complementary basis. Reversing the factors to $Y_k^\dagger Y_{k'}$ conjugates the value to $6i/5$. [Expository]

**Definitions.** Let $(X,\mathcal A,\mu)$ be a measure space and $E$ a Banach space over $\mathbb R$ or $\mathbb C$. A strongly measurable function is a pointwise limit of measurable finite-valued simple functions. Almost-everywhere strong measurability means agreement off a measurable null set with such a function. Bochner integrability means almost-everywhere strong measurability together with $\int_X\|f\|\,d\mu<\infty$. We use the Bochner integral as the $L^1$ extension of simple-function integration. Its linearity and norm inequality $\|\int f\|\le\int\|f\|$ follow first for integrable simple functions by taking a common measurable partition and applying the triangle inequality, and then extend by $L^1$ approximation. The construction uses the real norm and applies to a complex Banach space viewed as a real Banach space. [Bochner extension in Chapter 2](02-functional-equations-and-primitive-characters.md#banach-dense-extension)

For a set of indices $D$, `HasSum` with value $v$ means that the net of sums over finite $A\subset D$, directed by inclusion, converges to $v$. `Summable` means that such a value exists. For a nonnegative real family, the sum is equivalently the supremum of its finite sums, with finiteness giving real summability. We use `tsum` for Lean's totalized sum and ordinary infinite-sum notation for the value once convergence is known.

**Lemma (absolute Bochner exchange).** Let $D$ be countable, including the finite and empty cases. Suppose every $f_d:X\to E$ is Bochner integrable and
$$
 C=\sum_{d\in D}\int_X\|f_d(x)\|\,d\mu(x)<\infty.
$$
Then the pointwise series converges absolutely and has an unordered sum $S(x)$ for almost every $x$. The sum is Bochner integrable, with arbitrary values allowed on the exceptional null set. For every finite $A\subset D$,
$$
 \int_X\left\|S(x)-\sum_{d\in A} f_d(x)\right\|\,d\mu(x)
 \le \sum_{d\notin A}\int_X\|f_d(x)\|\,d\mu(x).
$$
The family $(\int_X f_d\,d\mu)_{d\in D}$ has `HasSum` with value $\int_X S\,d\mu$. In particular
$$
 \sum_{d\in D}\int_X f_d(x)\,d\mu(x)
 =\int_X \left(\sum_{d\in D} f_d(x)\right)d\mu(x).
$$

**Proof.** Choose a strongly measurable representative $g_d$ of each $f_d$. The exceptions can be covered by a single measurable null set $Z$, the countable union of the individual null sets. Countability also gives an increasing exhaustion $(A_N)$ of $D$ by finite sets. For an infinite $D$ choose any bijection with $\mathbb N$ and use its first $N$ elements. For finite $D$ use an ordering that stops once exhausted, and for empty $D$ take all $A_N=\varnothing$. Every finite subset is contained in some $A_N$, so the supremum over these initial sets recovers the supremum over all finite sets of a nonnegative sum.

The measurable functions $\sum_{d\in A_N}\|g_d(x)\|$ increase to the extended nonnegative function $B(x)=\sum_{d\in D}\|g_d(x)\|$. Scalar monotone convergence gives $\int_X B\,d\mu=C$. Hence the measurable set $\{B=\infty\}$ is null. On the common conull set $X\setminus (Z\cup\{B=\infty\})$ the triangle inequality gives, for $M\ge N$,
$$
 \left\|\sum_{d\in A_M}g_d(x)-\sum_{d\in A_N}g_d(x)\right\|
 \le\sum_{d\in A_M\setminus A_N}\|g_d(x)\|.
$$
The right side tends to zero uniformly in $M\ge N$ for each such $x$, so completeness gives a limit $S(x)$. For any finite $A$, let $M$ grow with $A\subset A_M$. The same triangle inequality gives
$$
 \left\|S(x)-\sum_{d\in A}g_d(x)\right\|
 \le \sum_{d\notin A}\|g_d(x)\|.
$$
This proves convergence of the full finite-subset net, since for $A\supset A_N$ the right side is bounded by the tail outside $A_N$. In particular every enumeration and every exhaustion yield the same limit.

To check measurability, set the partial sums and their limit to zero on the common measurable exceptional set. The modified partial sums are strongly measurable. The closed linear span of the union of the values of all simple approximants, with zero included, is separable and contains the partial sums and their limit. A pointwise limit of measurable maps to this metric space is measurable, as can be checked by taking the limits of distances to closed sets. In that separable space, selecting a closest member among the first $m$ points of a fixed dense sequence, with ties resolved by first occurrence, gives finite-valued measurable approximations converging pointwise to the limit. Hence $S$ is almost everywhere strongly measurable. The bound $\|S\|\le B$ off the exceptional set gives its Bochner integrability.

Apply scalar monotone convergence to the nonnegative norm series on $D\setminus A$ and integrate the last pointwise inequality. This gives the claimed $L^1$ tail bound for the original $f_d$. Finite linearity and the Bochner norm inequality now give
$$
 \left\|\int_X S\,d\mu-\sum_{d\in A}\int_X f_d\,d\mu\right\|
 \le\int_X\left\|S-\sum_{d\in A}f_d\right\|\,d\mu
 \le\sum_{d\notin A}\int_X\|f_d\|\,d\mu.
$$
The upper bound tends to zero along the finite-subset net. Also $\sum_d\|\int_X f_d\,d\mu\|\le C$. The two limit identifications permit the two uses of infinite-sum notation in the equality. Scalar monotone convergence was used only for the nonnegative norms, and the vector limit comes from completeness, the tail estimate, and continuity of the integral in $L^1$. $\square$

**The pinned production.** Mathlib's `hasSum_integral_of_summable_integral_norm` has a countable index, values in a real normed space, integrable terms and real summability of the integrated norms. Each `Integrable` hypothesis supplies almost-everywhere strong measurability and a finite lower integral of the norm. Its conclusion is `HasSum` of the integrals with target the integral of the pointwise `tsum`. The statement has no completeness instance. The proof splits on completeness because the definition of the integral in an incomplete value space gives zero. Thus the incomplete branch is a `HasSum` of zeros. In the complete branch, the proof casts each scalar norm integral to the extended nonnegative integral of the norm and converts summability to finiteness of the extended sum. This meets the hypotheses of `integral_tsum`. The bound $\|\int f_d\|\le\int\|f_d\|$ then supplies absolute summability of the integrals, yielding `HasSum` at the rewritten target. Passing from the proved `HasSum` to a `tsum` equality is the corollary at lines 111–114. At almost every $x$ the inner `tsum` represents the pointwise sum by the absolute norm test. Its values on the exceptional null set are immaterial to the integral. [Lean, read] [DominatedConvergence.lean:88–114](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Integral/DominatedConvergence.lean#L88-L114) · [Bochner/Basic.lean:154–159](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L154-L159)

The producer `setToFun_tsum` first uses `lintegral_tsum` to put the integrated norms under one lower integral. A finite lower integral makes the norm series finite almost everywhere, so the absolute norm test gives the pointwise `HasSum`. It then shows the real-valued norm sum is integrable by comparing it almost everywhere with the extended sum. In `hasSum_setToFun_of_dominated_convergence`, the countable intersection supplies simultaneous domination of every term. Finite sums have the same integrable majorant, and finite linearity changes the net of sums of integrals to a net of integrals of finite sums. Countable-filter dominated convergence reduces to the sequence theorem, which proves convergence of the $L^1$ norm of the difference before applying the continuous integral map. The proof above obtains that $L^1$ convergence directly from the available absolutely integrable tail. [Lean, read] [SetToL1.lean:1252–1375](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Integral/SetToL1.lean#L1252-L1375) · [Lebesgue/Add.lean:341–372](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Integral/Lebesgue/Add.lean#L341-L372)

**Return to the A2 cut trace.** In `ContAdj.lean:104–130` the index is the index type of the standard Hilbert basis $(c_m)$ of $H$. The onto isometry $J:L^2(\mathbb R;V)\to H$ transports separability from $L^2(\mathbb R;V)$, with finite-dimensional $V$, and `cnt` makes the orthonormal family countable. Hence the choice of an enumeration for the proof has no effect on the sum or the trace. Use $\mu=\mathrm{vol}|_{(a,b]}$ and
$$
 F_m(y)=\langle k(y)^\dagger c_m,k'(y)^\dagger c_m\rangle.
$$
These functions are continuous and integrable on the bounded cut. In the actual call, Cauchy–Schwarz bounds $|F_m|$ by the sum of the two adjoint squares, and `normEq` and `summ` bound the sum of their integrals. Those are the two premises at lines 117–126. The kernel functions are canonical continuous representatives. If one instead starts with representatives of the $L^2$ adjoint classes in `innEq`, choose representatives of both families on one common conull set by taking the countable union of their exceptions. The two inner products then agree there for every $m$, so the pointwise series and the trace calculation use the same integrands.

In scalar input with column coefficients $a_m(y)=\langle c_m,k(y)1\rangle$ and $b_m(y)=\langle c_m,k'(y)1\rangle$, the complex term is $a_m(y)\overline{b_m(y)}$. Conjugation preserves the norm and is continuous and real-linear, so it commutes with finite sums, their limits, and the complex Bochner integral by simple approximation. The interchange keeps the pairing in the order fixed by `ptSum`, namely $\sum_i\langle k'(y)e_i,k(y)e_i\rangle$. Lean uses that pointwise `HasSum` via its `tsum_eq` and `innEq` at line 127. After trace cyclicity at line 128, the trace-basis `HasSum` and the integral `HasSum` have the same terms, so uniqueness identifies their limits at lines 129–130. The existing `kp` consumes this equality in the mixed case and again in the diagonal case. The two calls to `kp` in `BandHS.lean:41–42` use the cut operators $XP(I)$ and $\mathrm{av}(\phi)P(I)$ with the orbit columns from §14.4.2.9. The first uses the two distinct columns. The second repeats the averaging column and keeps the square. [Lean, read] [Cut formulas and their uses](#144210-hilbertschmidt-norms-and-mixed-traces-of-truncated-integral-operators) · [Source map](../notes/proof-map.md#chapter-14-countable-bochner-exchange)

**What fails without summable norm integrals.** On $\mathbb R$ with Lebesgue measure let $g_n=\mathbf1_{[n,n+1)}$ for $n\ge0$ and $f_n=g_n-g_{n+1}$. Each $f_n$ is integrable, $\int f_n=0$, and $\int |f_n|=2$ by disjointness of the two intervals. At each $x$ at most two $f_n(x)$ are nonzero. The sum is $g_0$, by telescoping or by inspecting each interval, and it is integrable. Yet $\sum_n\int f_n=0$ while $\int\sum_n f_n=1$. The initial sum is $g_0-g_N$, whose difference from $g_0$ has $L^1$ norm one. The translated negative term escapes to infinity. Both unordered sums exist in this example, so the discrepancy persists without any convention for divergent sums. [Expository]

**Why completeness enters the pointwise assertion.** On a one-point space of mass one use $E=c_{00}$ with the $\ell^1$ norm and take the constant simple functions with values $2^{-n}e_n$, where $e_n$ is the sequence unit at index $n$. The integrated norms sum to $2$. The partial sums are Cauchy, but continuity of each coordinate forces their limit to have every coordinate $2^{-n}$, which lies outside $c_{00}$. The incomplete Lean branch owes its conclusion to the totalized integral convention described above. [Expository]

<a id="hilbert-schmidt-products-and-cyclic-traces"></a>

#### 14.4.2.10.2 Hilbert–Schmidt products and cyclic traces

**Motivation.** The [mixed trace on a finite cut](#144210-hilbertschmidt-norms-and-mixed-traces-of-truncated-integral-operators) needs a trace on each of two products. The abstract cyclic identity also applies when the two products act on different spaces. The squared column lengths of the factors supply two finite sums. Polar decomposition turns the trace norm of the product into a diagonal whose terms are controlled by those lengths. A second application of the same square control makes the matrix-coefficient sum absolutely convergent.

**Example 1 (a rectangular pair).** Let $A:\mathbb C\to\mathbb C^2$ have column $(1,i)^t$ and let $B:\mathbb C^2\to\mathbb C$ have row $(2,1)$. Then
$$
 AB=\begin{pmatrix}2&1\\2i&i\end{pmatrix},
 \qquad BA=(2+i),
 \qquad (AB)^\dagger AB=\begin{pmatrix}8&4\\4&2\end{pmatrix}.
$$
The last matrix kills $(1,-2)^t$ and acts by $10$ on $(2,1)^t$. In the resulting orthonormal eigenbasis its positive square root has diagonal $(\sqrt{10},0)$. Thus $\|AB\|_1=\sqrt{10}$ and $\|BA\|_1=\sqrt5$. The squared column sums of $A$ and $B$ are $2$ and $5$, so the product estimate for $AB$ is attained. The unscaled twice-norm estimate reads $2\sqrt{10}\le7$, as $40\le49$. Balancing the squares uses $t=(5/2)^{1/4}$ and gives $2\sqrt{10}$ on the right. The two traces are $2+i$. Their agreement concerns the operators' diagonals, while the two trace norms come from their positive moduli. [Expository]

**Example 2 (an infinite diagonal pair).** On $\ell^2(\mathbb N_{\ge1})$ take $Ae_n=2^{-n}e_n$ and $Be_n=i(-1)^{n-1}2^{-n}e_n$. Both are bounded with norm $1/2$ by the coordinate norm formula and evaluation at $e_1$. Both Hilbert–Schmidt squares are $\sum_{n\ge1}4^{-n}=1/3$. The two products agree and have diagonal $i(-1)^{n-1}4^{-n}$. Their modulus is diagonal with entries $4^{-n}$, since that positive diagonal squares to the adjoint times the product. Hence the trace norm is $1/3=\|A\|_2\|B\|_2$. The finite sums through $N$ are $(1-4^{-N})/3$ for the absolute diagonal and $i(1-(-1/4)^N)/5$ for the complex diagonal. The tails tend to zero, giving absolute convergence and trace $i/5$. More generally for $a,b\in\ell^2$ the product diagonal $a_nb_n$ is absolutely summable by Cauchy–Schwarz, and its trace and trace norm are the sums of $a_nb_n$ and $|a_nb_n|$. [Expository]

**Definitions and theorem.** All spaces below are complex Hilbert spaces, including the zero space, and the inner product is conjugate-linear in the first slot. For a bounded map $S:E\to F$ let $s_2(S)=\sum_i\|Se_i\|^2$, with $(e_i)$ a Hilbert basis of $E$. A sum of nonnegative terms on any index set means the supremum of finite partial sums. The Hilbert–Schmidt condition is $s_2(S)<\infty$, and then $\|S\|_2=\sqrt{s_2(S)}$. For bounded $T:E\to G$, let
$$
 |T|=(T^\dagger T)^{1/2},\qquad
 s_1(T)=\sum_i\langle e_i,|T|e_i\rangle .
$$
The square roots here are the positive roots supplied by the [continuous functional calculus](#positive-square-root-production). The summands are real and nonnegative. Trace class means $s_1(T)<\infty$, and then $\|T\|_1=s_1(T)$. Since $\langle e_i,|T|e_i\rangle=\||T|^{1/2}e_i\|^2$, we have $s_1(T)=s_2(|T|^{1/2})$. Basis independence follows from the Hilbert–Schmidt Parseval identity below. For a trace-class endomorphism the trace is the sum of its diagonal in any Hilbert basis, with absolute convergence as proved below.

For every triple $E,F,G$ and bounded Hilbert–Schmidt maps $B:E\to F$ and $A:F\to G$, the map $AB:E\to G$ is trace class and $\|AB\|_1\le\|A\|_2\|B\|_2$. If $G=E$, both compositions are trace class and
$$
 \operatorname{tr}_E(AB)=\operatorname{tr}_F(BA).
$$
For a general rectangular product $E\to G$, the modulus acts on $E$ and supplies the trace norm. A scalar trace is defined here for a trace-class endomorphism. The A2 declarations for the trace norm and product estimates are for endomorphisms. The rectangular statement below is a direct-sum consequence. The double-sum lemma used for cyclicity already allows two different spaces. [Lean, read] for the production proof of the endomorphism statements. [Expository] for the direct-sum extension. [Sources](../sources/SOURCES.md#chapter-14-products-of-hilbertschmidt-operators)

**Lemma 1 (square sums and contractions).** For a bounded $S:E\to F$ and Hilbert bases $(e_i),(f_j)$, Parseval gives
$$
 \sum_i\|Se_i\|^2=\sum_{i,j}|\langle f_j,Se_i\rangle|^2
 =\sum_j\|S^\dagger f_j\|^2.
$$
For the nonnegative array, each finite set of pairs is contained in a finite rectangle, so both iterated sums equal the supremum over the finite rectangles. With the output basis held fixed this proves input-basis independence, and it also proves $s_2(S^\dagger)=s_2(S)$. For a bounded composable $C$, $s_2(CS)\le\|C\|^2 s_2(S)$ by the pointwise operator norm bound. Taking adjoints and using $\|C^\dagger\|=\|C\|$ gives $s_2(SC)\le\|C\|^2s_2(S)$. Scalar multiplication gives $s_2(cS)=|c|^2s_2(S)$. A zero square sum forces $S$ to kill each basis vector and hence its dense linear span, so $S=0$. These are the square-sum supplies in A2. Its zero test instead uses the bound $\|Sx\|^2\le s_2(S)\|x\|^2$, obtained by applying Parseval to $Sx$ and Cauchy–Schwarz to each $\langle S^\dagger f_j,x\rangle$. [Lean, read] for the supplied identities and bound. [Sources](../sources/SOURCES.md#chapter-14-products-of-hilbertschmidt-operators)

**Lemma 2 (polar contraction).** For $T:E\to E$ put $R=|T|$. The identity $R^2=T^\dagger T$ gives $\|Rx\|=\|Tx\|$. Thus $Rx\mapsto Tx$ is linear, well-defined and isometric on $\operatorname{ran}R$. It extends uniquely by limits to an isometry $W$ on $M=\overline{\operatorname{ran}R}$: any sequence in the range approaching a vector in $M$ maps to a Cauchy sequence, and the norm identity gives independence of the sequence. Set $V=WP_M$ with $P_M$ the orthogonal projection. This map has norm at most $1$, and $VR=T$ because $Rx\in M$. Also, for every $x,y$,
$$
 \langle y,V^\dagger Tx\rangle
 =\langle WP_M y,W Rx\rangle
 =\langle P_M y,Rx\rangle=\langle y,Rx\rangle .
$$
So $V^\dagger T=R$. This is the construction of the contraction in A2, using the complete closed subspace and extension from its dense range. [Lean, read] [Sources](../sources/SOURCES.md#chapter-14-products-of-hilbertschmidt-operators)

**Proof of the product estimate.** First take $A,B:E\to E$ and use Lemma 2 for $T=AB$. In a Hilbert basis $(e_i)$,
$$
 \langle e_i,|AB|e_i\rangle=\langle A^\dagger V e_i,B e_i\rangle .
$$
This scalar is real and nonnegative. Twice its magnitude is bounded by $\|A^\dagger V e_i\|^2+\|Be_i\|^2$, by the inner-product inequality and $(u-v)^2\ge0$ for the two norms. Summing and using Lemma 1 gives
$$
 2s_1(AB)\le s_2(A^\dagger V)+s_2(B)\le s_2(A)+s_2(B).
$$
The inequality holds in the extended nonnegative reals for all bounded endomorphisms. For Hilbert–Schmidt factors the right side is finite, so $AB$ is trace class. This finiteness precedes the real-valued norm estimate.

Write $a=\|A\|_2$, $b=\|B\|_2$. A vanishing norm makes its factor zero. For $a,b>0$ and $t>0$, apply the previous bound to $tA,t^{-1}B$. The product is unchanged and
$$
 2\|AB\|_1\le t^2a^2+t^{-2}b^2 .
$$
Choose $t=\sqrt{b/a}$. Each term is now $ab$, and division by $2$ gives the claim. A2 performs the scalar substitution in extended nonnegative reals and passes to real numbers with the finiteness of the scaled right side. [Lean, read] [Sources](../sources/SOURCES.md#chapter-14-products-of-hilbertschmidt-operators)

For the rectangular version put $D=E\oplus F\oplus G$. Define $\widehat B(x,y,z)=(0,Bx,0)$ and $\widehat A(x,y,z)=(0,0,Ay)$, with separate summands even when some spaces coincide. The union of the three embedded bases is a Hilbert basis of $D$. The squared column sums of $\widehat A,\widehat B$ equal those of $A,B$. With respect to these blocks, $(\widehat A\widehat B)^\dagger(\widehat A\widehat B)$ is $B^\dagger A^\dagger AB$ on $E$ and zero elsewhere. Its positive square root is $|AB|\oplus0\oplus0$ by positivity and uniqueness of the root. Thus $s_1(\widehat A\widehat B)=s_1(AB)$, and the preceding proof transfers. [Expository]

**Lemma 3 (absolute cyclicity and the basis of the trace).** Let $A:F\to E$ and $B:E\to F$ be Hilbert–Schmidt, and let $(e_i),(f_j)$ be any Hilbert bases of $E,F$. Expand the diagonal using
$$
 m_{ij}=\langle B^\dagger f_j,e_i\rangle\langle e_i,A f_j\rangle .
$$
By Cauchy–Schwarz on each finite set of pairs and Parseval,
$$
 \sum_{i,j}|m_{ij}|\le
 \left(\sum_{i,j}|\langle B^\dagger f_j,e_i\rangle|^2\right)^{1/2}
 \left(\sum_{i,j}|\langle e_i,A f_j\rangle|^2\right)^{1/2}
 =\|B\|_2\|A\|_2 .
$$
The archive uses the weaker pointwise bound by the sum of the two squares to establish the same finiteness. A finite absolute sum has at most countable support: the sets where $|m_{ij}|\ge1/n$ are finite for all $n\ge1$ and cover the nonzero terms. For every $\epsilon>0$ a finite set of pairs captures the absolute sum up to $\epsilon$. Grouping by either coordinate gives a convergent sum, with the contributions outside this finite set bounded by $\epsilon$. Hence both iterated sums agree and both grouped diagonal families are absolutely summable. In the row sum use $\langle B^\dagger f_j,e_i\rangle=\langle f_j,Be_i\rangle$ and $\langle e_i,A f_j\rangle=\langle A^\dagger e_i,f_j\rangle$. Mixed Parseval gives $\sum_j m_{ij}=\langle A^\dagger e_i,Be_i\rangle=\langle e_i,ABe_i\rangle$. In the column sum it gives $\sum_i m_{ij}=\langle B^\dagger f_j,A f_j\rangle=\langle f_j,BA f_j\rangle$. This proves the cyclic diagonal identity for arbitrary bases. [Lean, read] [Sources](../sources/SOURCES.md#chapter-14-products-of-hilbertschmidt-operators)

For every trace-class endomorphism $T$, let $S=|T|^{1/2}$ and use the polar contraction $V$. Then $S$ is Hilbert–Schmidt by the trace-norm identity, $VS$ is Hilbert–Schmidt by Lemma 1, and $T=(VS)S$. For any basis, the diagonal sum of $(VS)S$ equals the sum of $S(VS)$ in a fixed reference basis, by the preceding lemma. It is therefore basis independent and absolute. One also has $\sum_i|\langle e_i,Te_i\rangle|\le\|T\|_1$: write the entry as $\langle SV^\dagger e_i,Se_i\rangle$, use Cauchy–Schwarz on finite partial sums, and use $s_2(SV^\dagger)\le s_2(S)=\|T\|_1$. The archive proves the diagonal bound using the same square control with two arbitrary contractions in the slots. The traces of the two products in the theorem now agree by the diagonal identity. [Lean, read] [Sources](../sources/SOURCES.md#chapter-14-products-of-hilbertschmidt-operators)

**Finite-rank approximation and the direction of use.** For a Hilbert basis $(e_i)$, let $P_U$ be projection onto the span of $(e_i)_{i\in U}$ for finite $U$. It is given by $P_Ux=\sum_{i\in U}\langle e_i,x\rangle e_i$. The operator $TP_U$ has range in the span of finitely many $Te_i$, and
$$
 s_2(T-TP_U)=\sum_{i\notin U}\|Te_i\|^2.
$$
If $T$ is Hilbert–Schmidt, choose $U_0$ so that the sum over $U_0$ is within $\epsilon^2$ of the total. For each $U\supset U_0$ the remainder is at most $\epsilon^2$. The net of truncations converges in Hilbert–Schmidt norm, hence in operator norm by Lemma 1. This is the finite-rank approximation mechanism in the archive's compactness proof. For a trace-class endomorphism $T=AB$ factored as above, the product bound also gives $\|T-TP_U\|_1\le\|A\|_2\|B-BP_U\|_2\to0$.

The archive's strong-limit consumer also allows maps $P_\alpha$ with $P_\alpha x\to x$ along a filter and $\|(1-P_\alpha)x\|\le\|x\|$ for all $x,\alpha$. Put $Q_\alpha=1-P_\alpha$. For $T=AB$, trace linearity and cyclicity with a bounded factor give $\operatorname{tr}T-\operatorname{tr}(TP_\alpha)=\operatorname{tr}((Q_\alpha A)B)$. The bounded-factor identity follows by cycling the Hilbert–Schmidt pairs $(QA,B)$ and $(BQ,A)$, for any bounded $Q$, using Lemma 1 for $QA,BQ$. Trace linearity here follows by adding absolutely convergent diagonals, since each of $T,TP_\alpha,TQ_\alpha$ is a product of two Hilbert–Schmidt maps. Each $\|Q_\alpha A e_i\|^2$ tends to zero and is bounded by $\|A e_i\|^2$. A finite set controls the tail uniformly, and convergence on that finite set then gives $\|Q_\alpha A\|_2\to0$. The trace difference has magnitude at most $\|Q_\alpha A\|_2\|B\|_2$. Thus the product bound supplies convergence in this downstream argument. The product proof itself uses polar decomposition and square sums. [Lean, read] for the compactness and strong-limit arguments. [Expository] for the displayed trace-norm truncation bound. [Sources](../sources/SOURCES.md#chapter-14-products-of-hilbertschmidt-operators)

**Scope and a failed hypothesis.** All endomorphism declarations used here assume a complete complex inner-product space, with arbitrary Hilbert-basis indices. The rectangular Hilbert–Schmidt declarations and the cyclic diagonal lemma use complete spaces over an RCLike field. The trace-norm result stated here is complex, as in A2. Finite-subset sums and their nets handle nonseparable spaces directly. For example, on $\ell^2(I)$ with $I$ uncountable, a projection onto a single basis vector is a Hilbert–Schmidt endomorphism of norm $1$, with square and trace both equal to itself and $1$, respectively. By contrast, two bounded identity maps on $\ell^2(\mathbb N)$ have product the identity, whose positive modulus is itself and whose diagonal sum is $\sum_n1=\infty$. Even one Hilbert–Schmidt factor alone gives no general guarantee: multiply the diagonal $(1/n)$ by the identity. The squares are summable, while the modulus diagonal is harmonic. [Expository]

**Contract with the integral calculation.** In [§14.4.2.10](#144210-hilbertschmidt-norms-and-mixed-traces-of-truncated-integral-operators) take $A=Y_k$ and $B=Y_{k'}^\dagger$ on the space $H$ transported by $J$. The inherited square estimate gives each Hilbert–Schmidt hypothesis, including that of $B$ through adjoint invariance. The trace-class and arbitrary-basis trace declarations can therefore be applied to $Y_kY_{k'}^\dagger$ after cyclicity moves the starting product $Y_{k'}^\dagger Y_k$ into that order. The diagonal is $\langle Y_k^\dagger c_m,Y_{k'}^\dagger c_m\rangle$. The absolute summability proved here concerns that scalar diagonal and the matrix-coefficient array in the cyclicity proof. The sum-integral exchange uses the countable basis and integrated absolute kernel pairing bound in [§14.4.2.10.1](#countable-bochner-exchange). For the finite cut and the same hypotheses as there, the additional norm conclusion is
$$
 \|Y_{k'}^\dagger Y_k\|_1
 \le \left(\int_I D_{k'}\right)^{1/2}\left(\int_I D_k\right)^{1/2}.
$$
The displayed bound combines the independently supplied squared norms with the product estimate. At `ContAdj.lean:114`, `trEq` applies `isTraceClass_comp` and `hasSum_trace` in the output basis. Line 128 applies Hilbert–Schmidt cyclicity to the starting trace. Line 141 applies the trace-class and basis interfaces to the square in `kp`. The displayed norm bound is a textbook corollary. The direct use of `traceNorm_comp_le` is in `TraceStrongLimit.lean:127`. [Sources](../sources/SOURCES.md#chapter-14-products-of-hilbertschmidt-operators)

The five main results of the source manuscript passed same-source preliminary review under the stated hypotheses and named inputs. The independent review of the [cut trace](#144210-hilbertschmidt-norms-and-mixed-traces-of-truncated-integral-operators) and the independent review of the positive square root concern those respective results. An independent review of this section, Lean kernel replay, and reachability from `Main` are pending. The carrying, averaging, and strip inputs retain their stated scope, and Masullo’s positive-width strip trace class and strip independence remain [Open]. [Sources](../sources/SOURCES.md#chapter-14-products-of-hilbertschmidt-operators)

#### Absolute Cauchy products in a Banach algebra

**Motivation.** Multiplying two finite power sums produces a rectangle of terms. The coefficient of degree $n$ uses the pairs on the antidiagonal $i+j=n$. For infinite series, the passage from rectangles to antidiagonals needs a tail bound. In an operator algebra it also matters which operator acts first. The Banach exponential uses the product theorem to separate a central scalar shift. A second argument, using continuous multiplication on each side of one absolutely convergent series, supplies the difference factor in the proof of forward exponential spectral inclusion. [Pinned exponential addition](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Normed/Algebra/Exponential.lean#L335-L352) · [Pinned spectral-inclusion consumer](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Normed/Algebra/Spectrum.lean#L369-L400)

**First calculation (square-zero matrices).** In $M_2(\mathbb C)$ with the Euclidean operator norm put
$$
 X=\begin{pmatrix}0&1\\0&0\end{pmatrix},\qquad
 Y=\begin{pmatrix}0&0\\1&0\end{pmatrix}.
$$
Both have norm one, by their action on the two coordinate vectors. Direct multiplication gives $X^2=Y^2=0$, $XY=\operatorname{diag}(1,0)$ and $YX=\operatorname{diag}(0,1)$. Their exponential series terminate. In the displayed order the product has coefficients $I$, $X+Y$, $XY$ in degrees $0$, $1$, $2$, and zero thereafter. In the reverse order the degree-two coefficient is $YX$. Thus
$$
 \exp(X)\exp(Y)=\begin{pmatrix}2&1\\1&1\end{pmatrix},\qquad
 \exp(Y)\exp(X)=\begin{pmatrix}1&1\\1&2\end{pmatrix}.
$$
For $J=X+Y$ we have $J^2=I$, so its even and odd powers give $\exp(J)=\cosh(1)I+\sinh(1)J$. Its diagonal entries agree. This disproves the exponential addition formula with commutation deleted, even for two absolutely convergent exponential series with only two nonzero terms each. The ordered Cauchy product accounts for both displayed products exactly.

The same $X$ illustrates the shifted difference. For any $\zeta\in\mathbb C$ and $b=\zeta I+X$, the commuting binomial identity gives $b^n=\zeta^n I+n\zeta^{n-1}X$ for $n\ge1$, with $\zeta^0=1$. Summing gives $\exp(b)=e^\zeta(I+X)$. The shifted series at $d=X$ is $Q(X)=I+X/2$. The two products $X(I+X/2)$ and $(I+X/2)X$ are both $X$. Thus the difference is $e^\zeta X$ in both orders of the two factors described below. [Expository]

**Second calculation (infinite operator series).** On $H=\ell^2(\mathbb N_0)$ let $S e_k=e_{k+1}$ be the unilateral shift on the standard orthonormal basis, and let $P h=h_0 e_0$. Use composition as multiplication, with the right-hand factor acting first. For $i,j\ge0$ define $u_i=2^{-i}S^i$ and $v_j=3^{-j}S^jP$. Each $S^i$ is an isometry, and each $S^jP$ has norm one, with equality on $e_0$. Hence the two norm totals are $2$ and $3/2$, and their tails starting at $m$ and $n$ are $2^{1-m}$ and $(3/2)3^{-n}$. The norm limits are
$$
 U=(I-S/2)^{-1},\qquad V=(I-S/3)^{-1}P.
$$
Indeed, multiplying each geometric partial sum by the corresponding $I-S/r$ on either side gives $I-(S/r)^m$ before multiplication by $P$, and the remainder has norm $r^{-m}$.

In the order $UV$ the degree-$k$ coefficient is $\gamma_k S^kP$, with
$$
 \gamma_k=\sum_{i=0}^k 2^{-i}3^{-(k-i)}
 =3\,2^{-k}-2\,3^{-k}.
$$
The last equality follows from multiplying the finite geometric sum by $1/2-1/3$ and cancelling adjacent terms. The coefficients are positive and their norm total is $3$. Directly from the geometric series, $Vh=h_0\sum_{j\ge0}3^{-j}e_j$. For each output coordinate $k$ of $UVh$, the terms with $i>k$ give zero, and the terms with $i\le k$ give $h_0\gamma_k$. Coordinate evaluation is continuous, so $UVh=h_0\sum_{k\ge0}\gamma_k e_k$. In the reverse product $VU$, the products $v_j u_i$ vanish for $i\ge1$ because $PS^i=0$, and the degree-$k$ coefficient is $3^{-k}S^kP$. Equivalently, the zero coordinate of $Uh$ is $h_0$, so $VU=V$. The coefficient of $e_1$ on input $e_0$ is $5/6$ in $UV$ and $1/3$ in $VU$.

The rectangle majorant from the proof below becomes $3(2^{-m}+3^{-n}-2^{-m}3^{-n})$ here, by substituting the two geometric tails. The exact sum of the norms omitted by truncating the first product before degree $L$ is $6\,2^{-L}-3\,3^{-L}$, by summing the two scalar geometric tails. Its operator-norm error has an exact square because the output on $e_0$ is an orthogonal tail and every input acts through $h_0$:
$$
 \left\|UV-\sum_{k<L}\gamma_k S^kP\right\|^2
 =\sum_{k\ge L}\gamma_k^2
 =12\,4^{-L}-\frac{72}{5}\,6^{-L}+\frac92\,9^{-L}.
$$
At $L=1$ the sum of omitted coefficient norms is $2$ and the squared operator-norm error is $11/10$. This computation is in the operator norm of $\mathcal B(H)$, the Banach algebra of all bounded operators on $H$. [Expository]

**Definitions.** A series in a normed space is absolutely convergent in norm when its nonnegative real norm series is summable and its vector partial sums converge. In a Banach space, norm summability alone implies the second property, by the triangle inequality on tails and completeness. We use $\sum_{i\ge0}$ for a sum starting at zero, and $\sum_{i<m}$ for its partial sum with $m$ terms. A sum of a family indexed by pairs, without a prescribed order, means the limit over all finite subsets directed by inclusion.

**Lemma (ordered Cauchy product and its tails).** Let $E,F,G$ be Banach spaces over $\mathbb R$ or $\mathbb C$, and let $B:E\times F\to G$ be a continuous bilinear map with $\|B(x,y)\|\le M\|x\|\|y\|$. Suppose $x_i\in E$ and $y_j\in F$ have summable norms. Set
$$
 A=\sum_{i\ge0}\|x_i\|,\quad D=\sum_{j\ge0}\|y_j\|,\quad
 a_m=\sum_{i\ge m}\|x_i\|,\quad d_n=\sum_{j\ge n}\|y_j\|.
$$
Write $R_{m,n}=\{(i,j):i<m,\ j<n\}$, $T_N=\{(i,j):i+j<N\}$, and $c_k=\sum_{i+j=k}B(x_i,y_j)$. Then the pair family and the sequence $(c_k)$ have summable norms. Both sums equal $B(\sum_i x_i,\sum_j y_j)$. In a possibly noncommutative Banach algebra take $B(x,y)=xy$ and $M=1$ for a submultiplicative norm. The term in each slot is $x_i y_j$. [Expository for the bilinear formulation and bounds] [Lean, read] for the pinned normed-ring identity.

**Proof.** Every finite set of pairs lies in a finite rectangle. Bilinearity gives the exact rectangle sum $B(\sum_{i<m}x_i,\sum_{j<n}y_j)$. Summing the norm bound over that rectangle gives at most $MAD$, so the total mass of norms over all finite sets is bounded by $MAD$. Outside $R_{m,n}$, divide the omitted pairs into the two disjoint parts $i\ge m$ and $i<m,\ j\ge n$. Summing the scalar majorants, first in finite boxes and then taking their supremum, gives the bound
$$
 \Lambda_{m,n}=M\bigl(a_m D+(A-a_m)d_n\bigr)
 \le M(a_mD+Ad_n).
$$
Thus if two finite partial sums both contain $R_{m,n}$, the norm of their difference is at most $\Lambda_{m,n}$, by taking the norm sum over their symmetric difference. The tails $a_m$ and $d_n$ tend to zero. The net is Cauchy and completeness of $G$ gives a limit. Both input series converge by the same one-dimensional Cauchy estimate and completeness of $E,F$. Rectangles exhaust all finite subsets in the sense that each finite subset is contained in every sufficiently large rectangle. By continuity the rectangle sums tend to $B(\sum_i x_i,\sum_j y_j)$, so this is the full pair sum.

At $m,n\ge1$ and $N\ge m+n-1$ we have $R_{m,n}\subset T_N$. Therefore
$$
 \left\|\sum_{k<N}c_k-
 B\!\left(\sum_{i<m}x_i,\sum_{j<n}y_j\right)\right\|
 \le\Lambda_{m,n}.
$$
The full pair sum differs from the triangle sum by at most the same bound, by applying the estimate to finite supersets of $T_N$ and passing to the limit. For $N\ge1$ one may put $m=n=\lfloor(N+1)/2\rfloor$. Finally $\sum_{k<N}\|c_k\|\le MAD$ for every $N$ by the triangle inequality and disjointness of the antidiagonals. The omitted norm sum $\sum_{k\ge N}\|c_k\|$ is also at most $\Lambda_{m,n}$ under the same containment condition. This proves absolute convergence and gives the antidiagonal sum the rectangle limit. $\square$

**How the fixed proof groups the terms.** The exponential proof calls `tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm`. In the normed-ring producer, `Summable.mul_of_nonneg` first handles the real majorants by taking the sum in each row and then the sum of the row totals. `Summable.mul_norm` compares the actual product norms with those majorants. `Summable.of_norm` turns norm summability into ring-valued summability in the complete ring. The topological product proof sees the row sums as $x_i\sum_j y_j$ and their sum as $(\sum_i x_i)(\sum_j y_j)$ by right multiplication. Its final step uses the equivalence $(i,j)\leftrightarrow(i+j,(i,j))$ between pairs and the disjoint union of their finite antidiagonals, then sums over those fibers. This proves the same equality as the rectangle argument. Mathlib's topological theorem takes unconditional summability of the pair family as a separate premise. The earlier Dirichlet-series argument uses a different final fiber map, multiplication of indices. [Normed-ring proof](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Normed/Ring/InfiniteSum.lean#L34-L48) · [Absolute antidiagonal call](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Normed/Ring/InfiniteSum.lean#L95-L121) · [Topological product and regrouping](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/Algebra/InfiniteSum/Ring.lean#L168-L239)

**Lemma (absolute summability inside a multilinear radius).** Let $E$ and $F$ be normed spaces over the same nontrivially normed field. Let $p_n:E^n\to F$ be continuous multilinear maps, with $p_0$ interpreted as a constant, and define the radius to be the supremum of the finite radii $t\ge0$ at which $\|p_n\|t^n$ is bounded uniformly in $n$. If $r=\|x\|$ is strictly inside that radius, then $\sum_n\|p_n(x,\ldots,x)\|$ is finite. The sum of real norms requires no completeness of the input or output space. Completeness of the output is used when passing to the series of values. [Lean, read]

**Proof.** By strictness there is a finite admissible $t>r$ and a constant $C>0$ with $\|p_n\|t^n\le C$ for every $n$. Then
$$
 \|p_n(x,\ldots,x)\|\le\|p_n\|r^n\le C(r/t)^n.
$$
The first inequality is the multilinear operator-norm bound, with empty product one in degree zero. The second is valid also at $r=0$, with a zero-th power equal to one. Sum the geometric bound. For the boundary, take $E=F=\mathbb C$ and $p_n(z_1,\ldots,z_n)=z_1\cdots z_n$, including $p_0=1$. Every operator norm equals one, the radius is one, and evaluation at $x=1$ gives the constant sequence of norms one. Thus the strict inequality is essential. $\square$

The pinned `FormalMultilinearSeries.summable_norm_apply` turns open extended-metric ball membership into $r<\operatorname{radius}(p)$, calls `summable_norm_mul_pow` and compares via `le_opNorm`. Its geometric estimate first extracts a larger admissible radius in `isLittleO_of_lt_radius` and then obtains a bound by $Cq^n$ with $0<q<1$. This works over a nontrivially normed field as stated in the source. The exponential norm supply specializes it to the constant tuple and rewrites the terms as factorial-weighted powers. A later call to `Summable.of_norm` uses completeness of the algebra. [Pinned radius and evaluation](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Analytic/ConvergenceRadius.lean#L229-L262) · [Geometric bound](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Analytic/ConvergenceRadius.lean#L162-L194) · [Exponential specialization](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Normed/Algebra/Exponential.lean#L272-L299)

**From absolute sums to the two exponential factors.** Let $A$ now be a unital complex Banach algebra. For $w\in A$, define $\exp(w)=\sum_{n\ge0}w^n/n!$. For $n\ge1$ the term norm is bounded by $\|w\|^n/n!$. The zeroth term is the unit and is handled separately, so no normalization $\|1\|=1$ is needed. For $\|w\|>0$ the ratio of consecutive scalar majorants is $\|w\|/(n+1)$ and is at most $1/2$ for large $n$. At $w=0$ the positive-degree terms vanish. This proves norm summability, and completeness gives the Banach-algebra value.

For any $x,y\in A$ the degree-$n$ contribution to $\exp(x)\exp(y)$ is
$$
 \sum_{i+j=n}\frac{x^i y^j}{i!\,j!}.
$$
If $xy=yx$, the finite binomial identity, obtained by induction using commutation, identifies this with $(x+y)^n/n!$. This is the only step that needs $xy=yx$. In the spectral application $d=b-\zeta1$ and $\zeta1$ commute by centrality. The scalar series maps termwise to the algebra series at $\zeta1$ because $z\mapsto z1$ is continuous and multiplicative. Thus, with $Z=e^\zeta1$, we get $\exp(b)=\exp(d)Z$ and $Z$ is central. [Pinned exponential sum](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Normed/Algebra/Exponential.lean#L158-L166) · [Commuting exponential product](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Normed/Algebra/Exponential.lean#L335-L352)

Define the divided difference at the scalar center by the series
$$
 Q(d)=\sum_{n\ge0}\frac{d^n}{(n+1)!}.
$$
It has a value even at $d=0$, where $Q(0)=1$. Its zeroth term is again the unit. For $n\ge1$, the norm is at most $\|d\|^n/(n+1)!\le\|d\|^n/n!$. Thus the series is genuinely absolutely convergent. If $Q_m$ sums the terms with $n<m$, then
$$
 dQ_m=\sum_{n<m}\frac{d^{n+1}}{(n+1)!}=Q_m d.
$$
Here the two products use the respective identities $dd^n=d^{n+1}$ and $d^nd=d^{n+1}$. Left multiplication by $d$ and right multiplication by $d$ are bounded linear maps of norm at most $\|d\|$. Taking limits in each identity and removing exactly the degree-zero term of the exponential gives $dQ(d)=\exp(d)-1=Q(d)d$. In particular, for $F_\zeta(b)=Q(d)Z$ we have
$$
 \exp(b)-e^\zeta1
 =dF_\zeta(b)=F_\zeta(b)d .
$$
The right-hand factorization uses $Zd=dZ$. No inverse of $d$ is needed to define or evaluate $Q(d)$. In the pinned proof, `h₀` and `h₁` use `tsum_mul_left` and `tsum_mul_right` respectively. `h₃` peels off the constant term, and the resulting commutation feeds the commuting-unit criterion. The [real-spectrum section](#why-self-adjoint-elements-have-real-spectrum) uses this factorization for forward spectral inclusion. The scalar-line argument in [exponential differentiation](#differentiating-the-banach-exponential) uses the commuting addition formula to translate from zero. [Pinned shifted factorial proof](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Normed/Algebra/Spectrum.lean#L374-L400) · [One-sided multiplication of sums](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/Algebra/InfiniteSum/Ring.lean#L32-L61) · [Ambient reality consumer](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/CStarAlgebra/Spectrum.lean#L172-L194)

**What ordinary convergence buys.** The classical scalar example in Rudin takes $u_n=v_n=(-1)^n/\sqrt{n+1}$. Both ordered series converge by the alternating-series criterion, and neither is absolutely summable since $1/\sqrt{n+1}\ge1/(n+1)$. The rectangle sums converge to the square of the ordered sum by ordinary continuity of multiplication. Yet
$$
 c_k=(-1)^k\sum_{i=0}^k\frac{1}{\sqrt{(i+1)(k-i+1)}},\qquad
 |c_k|\ge\frac{2(k+1)}{k+2}\ge1.
$$
The arithmetic mean bounds each square root by $(k+2)/2$. Thus $c_k$ fails even to tend to zero. This example also works in $\mathcal B(H)$ after multiplying each term by $I$. The unordered pair family has no sum either. Given any finite set of pairs, adjoin finitely many pairs $(0,2j)$ outside it with sum greater than one. This is possible because the positive series $\sum_j 1/\sqrt{2j+1}$ diverges. These two finite partial sums violate the Cauchy criterion. [Walter Rudin, *Principles of Mathematical Analysis*, third edition, Example 3.49, pp. 73–74](https://www.lehman.edu/faculty/rbettiol/lehman_teaching/2020mat320/baby_Rudin.pdf)

For ordinary antidiagonal partial sums, one absolute input suffices if the other series converges in its given order. To see the distinction, write $Y_\ell=\sum_{j<\ell}y_j$ and $Y=\lim_\ell Y_\ell$, and suppose $\sum_i\|x_i\|<\infty$. The triangle sum minus $B(\sum_i x_i,Y)$ equals $\sum_{i<N}B(x_i,Y_{N-i}-Y)-B(\sum_{i\ge N}x_i,Y)$. On any fixed initial segment the first sum tends to zero, and off that segment its norm is bounded by $M\sup_\ell\|Y_\ell-Y\|$ times the tail of $\sum_i\|x_i\|$. The last term tends to zero. When the second input is the absolute one, sum the triangle first over $j$ and use the partial sums of $x_i$ in the first slot. This is the ordered bilinear form of the classical Mertens argument. The conclusion about *absolute* antidiagonal convergence can already fail with one absolute input. Take the first series to be $1,0,0,\ldots$ and the other to be an alternating harmonic series. The diagonal coefficients reproduce the latter term by term, in either choice of the absolute slot. [Rudin, Theorem 3.50, pp. 74–75](https://www.lehman.edu/faculty/rbettiol/lehman_teaching/2020mat320/baby_Rudin.pdf)

**Scope and sources.** Costin's Banach-algebra notes give the commuting exponential identity as Lemma 1.1.1(2) and use it in the self-adjoint spectral-reality argument in Proposition 2.3.10. The chapter's rectangle bounds, bilateral difference calculation and operator example explain the pinned proof for these applications. The [factorial-ratio section](#factorial-ratios-and-the-infinite-radius-of-the-banach-exponential) reads the separate theorem `ofScalars_radius_eq_top_of_tendsto` that supplies the infinite radius used by the global Mathlib specialization. The elementary factorial comparison above supplies the ordinary norm series used here. The reverse exponential spectral inclusion, general holomorphic calculus and Masullo's strip-trace parameter independence remain outside this local reading. See the source ledger for file hashes and the exact reading scope. [Costin, §§1.1, 2.3, pp. 5–6, 35](https://math.osu.edu/~costin.9/7212-2020/FA1.pdf) · [Source ledger](../sources/SOURCES.md#chapter-14-absolute-cauchy-products)

#### Factorial ratios and the infinite radius of the Banach exponential

**Motivation.** Power series in a Banach algebra come in two distinct regimes. A geometric series $\sum_{n\ge 0} x^n = (1-x)^{-1}$ has constant scalar coefficients $c_n = 1$, so consecutive terms change in size roughly by $\|x\|$, confining convergence to the open unit ball $\|x\| < 1$. By contrast, the exponential series $\exp(x) = \sum_{n\ge 0} x^n / n!$ divides the $n$-th step by $n$: even if $\|x\| = 10^6$, the first million terms grow enormously, yet once $n + 1 > 2\|x\|$ each new factor $\|x\|/(n+1)$ shrinks the scalar majorant by more than half. Historically, Jean le Rond d'Alembert already isolated this phenomenon in 1768 when analyzing factorial series at large arguments: initial growth is harmless provided the eventual consecutive ratio stays strictly below one. In Mathlib's formalization of Banach-algebra exponentials, the bridge from scalar coefficient ratios to an unbounded multilinear convergence radius is carried by `FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto` and consumed by `NormedSpace.expSeries_radius_eq_top`, which had remained a named statement-level input behind the inside-ball Cauchy-product and spectral-inclusion arguments. Reading that production chain in full reveals three structural subtleties that a one-line "$\text{radius} = \infty$" citation hides: why the coefficient ratio must go in the forward decay direction $\|c_{n+1}\|/\|c_n\| \to 0$ rather than its reciprocal, why eventual nonvanishing $c_n \ne 0$ is mandatory under totalized division $y/0 = 0$, and why separating degree $n = 0$ from $n \ge 1$ avoids assuming $\|1_A\| = 1$ or completeness when computing the radius—a generality directly exploited in the archive's Frobenius-norm matrix estimates. [Pinned scalar-series ratio test](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Analytic/OfScalars.lean#L243-L260) · [Pinned exponential top radius](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Normed/Algebra/Exponential.lean#L446-L460) · [d'Alembert 1768, Mémoire XXXV, §I, pp. 171–183](https://archive.org/details/opusculesmathma00conggoog)

**First calculation (infinite-dimensional scaled shift on $\ell^2(\mathbb N_0)$ and exact operator-norm tails).** Let $H = \ell^2(\mathbb N_0)$ be the complex Hilbert space of square-summable sequences $h = (h_0, h_1, \dots)$ with $\|h\|_2^2 = \sum_{k\ge 0} |h_k|^2$, and let $\mathcal B(H)$ be the unital Banach algebra of bounded linear operators on $H$ with the operator norm $\|T\|_{\mathrm{op}} = \sup_{\|h\|_2 = 1} \|Th\|_2$. Let $S e_k = e_{k+1}$ be the unilateral shift on the standard orthonormal basis, and consider $T = 2S$. Unlike a shift matrix on $\mathbb C^m$, which satisfies $S^m = 0$ and has a terminating exponential, every power $S^n$ ($n \ge 0$) on $\ell^2(\mathbb N_0)$ shifts coordinates without loss of norm: $\|S^n h\|_2 = \|h\|_2$, so $\|S^n\|_{\mathrm{op}} = 1$ for all $n \ge 0$. Consequently $\|T\|_{\mathrm{op}} = 2 > 1$ lies strictly outside the Neumann unit ball, and every degree-$n$ exponential term has exact operator norm
$$
 \left\|\frac{T^n}{n!}\right\|_{\mathrm{op}} = \frac{2^n}{n!}\,\|S^n\|_{\mathrm{op}} = \frac{2^n}{n!}.
$$
Writing $E_N(T) = \sum_{n=0}^{N-1} T^n / n!$ for the $N$-term partial sum, coordinate evaluation $u \mapsto u_k$ is continuous of norm one and $(S^n h)_k = h_{k-n}$ for $n \le k$ (and $0$ for $n > k$), so $\exp(2S)$ acts by causal factorial convolution:
$$
 \bigl(\exp(2S)h\bigr)_k = \sum_{n=0}^k \frac{2^n}{n!}\,h_{k-n}\qquad (k \ge 0).
$$
Let $\Delta_N = \exp(2S) - E_N(2S) = \sum_{n\ge N} (2^n/n!)S^n$ be the truncation remainder for $N \ge 1$. On the single basis vector $e_0$, the images $S^n e_0 = e_n$ are pairwise orthogonal, giving the $\ell^2$ tail
$$
 \|\Delta_N e_0\|_2 = \left(\sum_{n=N}^\infty \frac{4^n}{(n!)^2}\right)^{1/2},
$$
which is strictly smaller than the scalar tail $\sum_{n\ge N} 2^n/n!$. However, testing $\Delta_N$ on $e_0$ alone underestimates the operator norm! To capture phase alignment across shifted coordinates, test $\Delta_N$ on the unit-norm flat block vectors $v^{(L)} = L^{-1/2}\sum_{j=0}^{L-1} e_j \in \ell^2(\mathbb N_0)$. Fix integers $M \ge N$ and $L > M$. For each interior index $k \in \{M, \dots, L-1\}$ (there are $L - M$ such indices), every shift $n \in \{N, \dots, M\}$ satisfies $0 \le k - n \le L - 1$, so $(S^n v^{(L)})_k = L^{-1/2}$, while terms with $n > M$ are nonnegative. Hence $(\Delta_N v^{(L)})_k \ge L^{-1/2}\sum_{n=N}^M 2^n/n!$ on those $L - M$ coordinates, and summing squares gives
$$
 \|\Delta_N\|_{\mathrm{op}}^2 \ge \|\Delta_N v^{(L)}\|_2^2 \ge \frac{L - M}{L}\left(\sum_{n=N}^M \frac{2^n}{n!}\right)^2.
$$
Letting $L \to \infty$ and then $M \to \infty$, while combining with the triangle inequality $\|\Delta_N\|_{\mathrm{op}} \le \sum_{n\ge N} (2^n/n!)\|S^n\|_{\mathrm{op}}$, proves that the operator-norm remainder equals the exact scalar factorial tail:
$$
 \|\exp(2S) - E_N(2S)\|_{\mathrm{op}} = \sum_{n=N}^\infty \left\|\frac{(2S)^n}{n!}\right\|_{\mathrm{op}} = \sum_{n=N}^\infty \frac{2^n}{n!} = e^2 - \sum_{n=0}^{N-1} \frac{2^n}{n!}.
$$
Using the ratio majorant proved in Lemma 2 below, for every $N \ge 2$ we have $(N+k)! \ge N!(N+1)^k$ and hence
$$
 \frac{2^N}{N!} < \|\exp(2S) - E_N(2S)\|_{\mathrm{op}} \le \frac{2^N}{N!}\cdot\frac{N+1}{N-1}.
$$
To guarantee operator-norm accuracy $\varepsilon = 10^{-4}$, evaluate at $N = 10$ and $N = 11$: at $N = 10$ the upper bound is $\frac{2^{10}}{10!}\frac{11}{9} = \frac{44}{127575} \approx 3.45 \times 10^{-4} > 10^{-4}$, whereas at $N = 11$ the first omitted term and ratio bound bracket the exact infinite-dimensional operator error tightly inside $10^{-4}$:
$$
 \frac{8}{155925} < \|\exp(2S) - E_{11}(2S)\|_{\mathrm{op}} \le \frac{16}{259875} < 10^{-4}
$$
(numerically $5.13 \times 10^{-5} < 6.07 \times 10^{-5} \le 6.16 \times 10^{-5}$; meanwhile $\|\Delta_{11} e_0\|_2 \approx 5.20 \times 10^{-5}$, whereas at $M = 15, L = 300$ the block vector already gives $\|\Delta_{11} v^{(300)}\|_2 \ge \sqrt{7297550476 / 2038493457703828125} \approx 5.98 \times 10^{-5} > \|\Delta_{11} e_0\|_2$). For $\varepsilon = 10^{-6}$, the minimal ratio-certified cutoff is $N = 14$. [Expository]

**Second calculation (noncommutative, non-normal $2\times 2$ matrix in operator and Frobenius norms).** In $M_2(\mathbb C)$ with the Euclidean operator norm $\|M\|_{\mathrm{op}} = \sup_{\|u\|_2=1}\|Mu\|_2$, put
$$
 B = \begin{pmatrix}1 & 2 \\ 0 & -1\end{pmatrix} = D + V,\qquad
 D = \begin{pmatrix}1 & 0 \\ 0 & -1\end{pmatrix},\qquad
 V = \begin{pmatrix}0 & 2 \\ 0 & 0\end{pmatrix}.
$$
Here $DV = V$ whereas $VD = -V$, so $DV - VD = 2V \ne 0$ and the summands do not commute; moreover $B^* B = \begin{pmatrix}1 & 2 \\ 2 & 5\end{pmatrix} \ne \begin{pmatrix}5 & -2 \\ -2 & 1\end{pmatrix} = B B^*$, so $B$ is non-normal. Because $\operatorname{tr}(B^* B) = 6$ and $\det(B^* B) = 1$, the eigenvalues of $B^* B$ are $3 \pm 2\sqrt{2} = (\sqrt{2} \pm 1)^2$, giving the exact operator norm $R = \|B\|_{\mathrm{op}} = \sqrt{2} + 1 \approx 2.4142$. Yet direct multiplication yields $B^2 = I_2$, so $B^{2k} = I_2$ ($\|B^{2k}\|_{\mathrm{op}} = 1$) and $B^{2k+1} = B$ ($\|B^{2k+1}\|_{\mathrm{op}} = \sqrt{2} + 1$) for all $k \ge 0$, strictly below $(\sqrt{2}+1)^n$ at every degree $n \ge 2$. Grouping even and odd degrees in the absolutely convergent series gives
$$
 \exp(B) = \sum_{k=0}^\infty \frac{I_2}{(2k)!} + \sum_{k=0}^\infty \frac{B}{(2k+1)!}
 = \cosh(1)I_2 + \sinh(1)B
 = \begin{pmatrix}e & e - e^{-1} \\ 0 & e^{-1}\end{pmatrix}.
$$
Notice without expanding any antidiagonal product that $\exp(D)\exp(V) = \begin{pmatrix}e & 2e \\ 0 & e^{-1}\end{pmatrix}$ and $\exp(V)\exp(D) = \begin{pmatrix}e & 2e^{-1} \\ 0 & e^{-1}\end{pmatrix}$ both miss the off-diagonal entry $e - e^{-1}$ because $DV \ne VD$. For any cutoff $N \ge 1$, set $\alpha_N = \sum_{n\ge N,\,n\text{ even}} 1/n!$ and $\beta_N = \sum_{n\ge N,\,n\text{ odd}} 1/n!$. The exact matrix remainder is
$$
 \Delta_N(B) = \exp(B) - E_N(B) = \alpha_N I_2 + \beta_N B
 = \begin{pmatrix}\alpha_N + \beta_N & 2\beta_N \\ 0 & \alpha_N - \beta_N\end{pmatrix}.
$$
Because $B + B^* = \begin{pmatrix}2 & 2 \\ 2 & -2\end{pmatrix}$ has spectral norm $2\sqrt{2} < 2(\sqrt{2}+1)$, evaluating the characteristic polynomial of $\Delta_N(B)^*\Delta_N(B)$ at $\bigl(\alpha_N + (\sqrt{2}+1)\beta_N\bigr)^2$ shows a strict three-tier hierarchy at every $N \ge 2$:
$$
 \|\Delta_N(B)\|_{\mathrm{op}} < \alpha_N + (\sqrt{2}+1)\beta_N = \sum_{n=N}^\infty \left\|\frac{B^n}{n!}\right\|_{\mathrm{op}} < \sum_{n=N}^\infty \frac{(\sqrt{2}+1)^n}{n!} \le \frac{\bar R^N}{N!}\cdot\frac{N+1}{N + 1 - \bar R}
$$
for any rational upper bound $\bar R > \sqrt{2}+1$ with $N + 1 > \bar R$. Since $99^2 = 9801 > 2\cdot 70^2 = 9800$, we may take $\bar R = 1 + 99/70 = 169/70$. For $\varepsilon = 10^{-4}$, this coarse universal bound drops below $10^{-4}$ at $N = 13$, where $\frac{(169/70)^{13}}{13!}\frac{14}{14 - 169/70} < 1.84 \times 10^{-5}$ (the tighter Pell rational $\bar R = 33461/13860$ already certifies $N = 12$), while the actual term-norm tail $\alpha_{13} + (\sqrt{2}+1)\beta_{13}$ is below $4.02 \times 10^{-10}$ because $B^2 = I_2$ prevents norm growth. Finally, equip the same algebra $M_2(\mathbb C)$ with the submultiplicative Frobenius norm $\|M\|_F = (\sum_{i,j}|M_{ij}|^2)^{1/2}$. Then $\|I_2\|_F = \sqrt{2} > 1$ violates unit-norm normalization (`NormOneClass`), and at $n = 0$ the bound $\|B^0\|_F \le \|B\|_F^0$ fails ($\sqrt{2} > 1$); yet for all $n \ge 1$ we still have $\|B^n\|_F \le \|B\|_F^n = 6^{n/2}$, so separating $n = 0$ keeps the entire exponential convergence proof intact and yields $\|\exp(X)\|_F \le \|I_2\|_F + (e^{\|X\|_F} - 1) \le \sqrt{2}\,e^{\|X\|_F}$. [Expository]

**Definitions (scalar-coefficient formal multilinear series and convergence radius).** Let $\mathbb K$ be a nontrivially normed field, and let $A$ be a normed ring and normed $\mathbb K$-algebra (`‖ab‖ ≤ ‖a‖‖b‖` and `‖λa‖ = ‖λ‖‖a‖` for $\lambda \in \mathbb K$, $a,b \in A$, without assuming completeness of $A$, commutativity of $A$, nontriviality of $A$, or $\|1_A\| = 1$). Let $\Pi_n : A^n \to A$ denote ordered $n$-fold multiplication $\Pi_n(m_0,\dots,m_{n-1}) = m_0 m_1 \cdots m_{n-1}$, with empty product $\Pi_0() = 1_A$ (`ContinuousMultilinearMap.mkPiAlgebraFin`). Given a scalar sequence $c = (c_n)_{n\ge 0}$ in $\mathbb K$, the scalar formal multilinear series $p = \operatorname{ofScalars}(A, c)$ has degree-$n$ continuous multilinear map $p_n = c_n \Pi_n$, satisfying $p_n(x,\dots,x) = c_n x^n$. Its multilinear operator norm is $\|p_n\| = \inf\{M \ge 0 : \forall m \in A^n,\ \|p_n(m)\| \le M\prod_{i=0}^{n-1}\|m_i\|\}$, and its convergence radius in $[0, \infty]$ is
$$
 \operatorname{radius}(p) = \sup\bigl\{\,r \in \mathbb R_{\ge 0} : \exists C \in \mathbb R,\ \forall n \in \mathbb N,\ \|p_n\| r^n \le C\,\bigr\}.
$$
For $\mathbb K$ of characteristic zero, the exponential formal multilinear series is $\operatorname{expSeries}(\mathbb K, A) = \operatorname{ofScalars}(A, ((n!)^{-1})_{n\ge 0})$. Over any $\mathbb Q$-algebra $A$, Mathlib sets $\exp(x) = \sum'_{n\ge 0} ((n!)^{-1} : \mathbb Q) \cdot x^n$ (`NormedSpace.exp`), which coincides with $\sum'_{n\ge 0} ((n!)^{-1} : \mathbb K) \cdot x^n$ by unique rational scalar restriction. [Lean, read]

**Lemma 1 (positive-degree norm bound and ratio test for scalar formal multilinear series).** Let $\mathbb K$ be a nontrivially normed field, $A$ a normed ring and normed $\mathbb K$-algebra, and $c : \mathbb N \to \mathbb K$ a scalar sequence with $p = \operatorname{ofScalars}(A, c)$.
1. At degree $0$, $\|p_0\| = \|c_0\|\,\|1_A\|$. For every integer $n \ge 1$, $\|\Pi_n\| \le 1$ and $\|p_n\| \le \|c_n\|$, with equality for all $n \ge 0$ when $\|1_A\| = 1$.
2. Suppose there exists $N_0 \in \mathbb N$ such that $c_n \ne 0$ for all $n \ge N_0$, and suppose the forward consecutive scalar norm ratios satisfy
$$
 \lim_{n\to\infty} \frac{\|c_{n+1}\|_{\mathbb K}}{\|c_n\|_{\mathbb K}} = 0.
$$
Then $\sum_{n=0}^\infty \|p_n\| r^n < \infty$ for every $r \in \mathbb R_{\ge 0}$, and $\operatorname{radius}(p) = \infty$. Neither completeness of $A$ nor $\|1_A\| = 1$ is needed. [Lean, read]

**Proof.** For (1), $\Pi_0() = 1_A$ while the empty product of input norms equals $1$, so $\|\Pi_0\| = \|1_A\|$ and $\|p_0\| = \|c_0\|\,\|1_A\|$ (`norm_mkPiAlgebraFin_zero`, `ofScalars_norm_eq_mul`). When $n \ge 1$, the tuple $(m_0,\dots,m_{n-1})$ is nonempty; induction on $n \ge 1$ using $\|ab\| \le \|a\|\|b\|$ (`List.norm_prod_le'`) yields $\|m_0 \cdots m_{n-1}\| \le \prod_{i=0}^{n-1}\|m_i\|$ without invoking $1_A$. Thus $\|\Pi_n\| \le 1$ (`norm_mkPiAlgebraFin_le_of_pos`) and $\|p_n\| = \|c_n\|\,\|\Pi_n\| \le \|c_n\|$ (`ofScalars_norm_le`). If $\|1_A\| = 1$, testing $m = (1_A,\dots,1_A)$ gives $\|\Pi_n\| \ge 1$, hence $\|p_n\| = \|c_n\|$ for all $n \ge 0$.

For (2), fix $r \in \mathbb R_{\ge 0}$. If $r = 0$, then $\|p_n\| r^n = 0$ for all $n \ge 1$, so $\sum_{n\ge 0} \|p_n\| r^n = \|p_0\| < \infty$ (`OfScalars.lean:250–251`). Assume now $r > 0$, and define the scalar majorants $g_n(r) = \|c_n\|_{\mathbb K} r^n \ge 0$. Note the direction of the ratio: for every $n \ge N_0$, the hypothesis $c_n \ne 0$ and $r > 0$ force $g_n(r) > 0$, so we may divide legitimately by $g_n(r)$ and cancel $r^n$ (`tendsto_succ_norm_div_norm`, `:191–197`):
$$
 \frac{g_{n+1}(r)}{g_n(r)} = \frac{\|c_{n+1}\|_{\mathbb K}\,r^{n+1}}{\|c_n\|_{\mathbb K}\,r^n} = r\cdot\frac{\|c_{n+1}\|_{\mathbb K}}{\|c_n\|_{\mathbb K}} \xrightarrow[n\to\infty]{} r\cdot 0 = 0.
$$
(Equivalently, the reciprocal radius-oriented ratio $\|c_n\|/\|c_{n+1}\|$ tends to $+\infty$; requiring $\|c_n\|/\|c_{n+1}\| \to 0$ instead would force $g_{n+1}(r)/g_n(r) \to +\infty$ and, with the additional hypothesis $\|1_A\|=1$, force the radius to be $0$, as in `ofScalars_radius_eq_zero_of_tendsto`. In the zero algebra every coefficient map vanishes and the radius is infinite.) Since $0 < 1/2 < 1$, there exists $N_1 \ge \max(1, N_0)$ such that $g_{n+1}(r)/g_n(r) \le 1/2$ for all $n \ge N_1$. Because $g_n(r) > 0$ for $n \ge N_1$, multiplying through by $g_n(r)$ yields $g_{n+1}(r) \le \frac{1}{2} g_n(r)$ (`summable_of_ratio_test_tendsto_lt_one`, `Normed.lean:649–655`), and induction on $k \ge 0$ (`le_geom`, `SpecificLimits/Basic.lean:248–251`) gives $g_{N_1+k}(r) \le g_{N_1}(r)\,2^{-k}$. Summing the geometric series $\sum_{k\ge 0} 2^{-k} = 2$ and restoring the finite prefix $0 \le n < N_1$ proves $\sum_{n\ge 0} g_n(r) < \infty$ (`summable_of_ratio_norm_eventually_le`). By part (1), $0 \le \|p_n\| r^n \le g_n(r)$ for every $n \ge 1$, i.e. off the finite set $\{0\}$ (`Summable.of_norm_bounded_eventually`, `OfScalars.lean:252–260`), so
$$
 \sum_{n=0}^\infty \|p_n\| r^n \le \|c_0\|_{\mathbb K}\,\|1_A\| + \sum_{n=1}^\infty g_n(r) < \infty.
$$
In particular, putting $C_r = \sum_{n=0}^\infty \|p_n\| r^n$, every term satisfies $\|p_n\| r^n \le C_r$, so $r \le \operatorname{radius}(p)$ (`le_radius_of_summable_norm`, `ConvergenceRadius.lean:233–235`). Since $r \in \mathbb R_{\ge 0}$ is arbitrary, $\operatorname{radius}(p) = \infty$ (`radius_eq_top_of_summable_norm`, `:264–266`). $\square$

**Lemma 2 (factorial ratio specialization, all-radius norm summability, and explicit uniform tail thresholds).**
1. (*General-field pinned theorem `expSeries_radius_eq_top`.*) Let $\mathbb K$ be a nontrivially normed field of characteristic zero with continuous $\mathbb Q$-scalar multiplication (`[CharZero 𝕂] [ContinuousSMul ℚ 𝕂]`), and let $A$ be a normed ring and normed $\mathbb K$-algebra. Then $\operatorname{expSeries}(\mathbb K, A)$ has convergence radius $\infty$, and $\sum_{n=0}^\infty \|((n!)^{-1} : \mathbb K)\cdot x^n\| < \infty$ for every $x \in A$. [Lean, read]
2. (*Quantitative uniform bounds and explicit non-circular thresholds.*) Suppose $\mathbb K \in \{\mathbb Q, \mathbb R, \mathbb C\}$ carries its standard Archimedean absolute value, and fix any radius $R \ge 0$. For every integer $N \ge \max(1, \lfloor R \rfloor)$ and every $x \in A$ with $\|x\| \le R$,
$$
 \sum_{n=N}^\infty \left\|\frac{x^n}{n!}\right\| \le \sum_{n=N}^\infty \frac{R^n}{n!} \le \frac{R^N}{N!}\cdot\frac{N+1}{N + 1 - R}.
$$
Moreover, put $K = \lfloor 2R \rfloor$ and $C_R = (2R)^K / K!$ (with $0^0 = 1$). Then $R^n / n! \le C_R\,2^{-n}$ for all $n \ge K$, and $\sum_{n=N}^\infty R^n / n! \le C_R\,2^{1-N}$ for all $N \ge \max(1, K)$. Consequently, for every $R \ge 0$ and $\varepsilon > 0$, the purely algebraic, logarithm-free integer threshold
$$
 N_{\mathrm{arch}}(R, \varepsilon) := \max\!\left(\lfloor 2R \rfloor,\ \left\lfloor \frac{C_R}{\varepsilon} \right\rfloor + 2\right) \ge 2
$$
(as well as the sharper dyadic threshold $N_{\mathrm{dyad}}(R,\varepsilon) = \max\bigl(1, \lfloor 2R \rfloor, 2 + \max(0, \lfloor \log_2(C_R/\varepsilon)\rfloor)\bigr)$ once $\log_2$ is available, and the minimal ratio cutoff $N_{\mathrm{ratio}}(R,\varepsilon) = \min\{N \ge \max(1,\lfloor R\rfloor) : \frac{R^N}{N!}\frac{N+1}{N+1-R} < \varepsilon\}$) satisfies, uniformly over all $x \in A$ with $\|x\| \le R$, all $N \ge N_{\mathrm{arch}}(R,\varepsilon)$, and all finite subsets $F \subset \{n \in \mathbb N : n \ge N\}$,
$$
 \left\|\sum_{n\in F} \frac{x^n}{n!}\right\| \le \sum_{n=N}^\infty \left\|\frac{x^n}{n!}\right\| \le \sum_{n=N}^\infty \frac{R^n}{n!} < \varepsilon.
$$
[Expository for the explicit thresholds] [Lean, read] for `expSeries_radius_eq_top` and `norm_expSeries_summable'`.

**Proof.** For (1), `expSeries_eq_ofScalars` (`Exponential.lean:111–112`) identifies $c_n = (n!)^{-1} \in \mathbb K$. Since $n! \ge 1$ in $\mathbb N$ and $\mathbb K$ has characteristic zero, $(n! : \mathbb K) \ne 0$ and hence $c_n \ne 0$ for every $n \ge 0$ (`:452, 460`). Using $(n+1)! = (n+1)n!$, the forward ratio simplifies to $\|c_{n+1}\|_{\mathbb K}/\|c_n\|_{\mathbb K} = \|((n+1) : \mathbb K)^{-1}\|_{\mathbb K}$ (`:455–456`). In $\mathbb Q_{\ge 0}$ with the order topology, Archimedean unboundedness of $\mathbb N$ gives $(n+1)^{-1} \to 0$ (`NNRat.tendsto_inv_atTop_nhds_zero_nat`), and `[ContinuousSMul ℚ 𝕂]` makes the canonical map $\mathbb Q_{\ge 0} \to \mathbb K$ continuous, so $((n+1) : \mathbb K)^{-1} \to 0$ and its norm tends to $0$ (`tendsto_inv_atTop_nhds_zero_nat`, `SpecificLimits/Basic.lean:35–48`; `Exponential.lean:457–459`). Lemma 1(2) gives $\operatorname{radius}(\operatorname{expSeries}(\mathbb K, A)) = \infty$. Thus every $x \in A$ satisfies $\operatorname{edist}(x,0) < \infty = \operatorname{radius}$, and the inside-ball evaluation lemma (`summable_norm_apply`, `Exponential.lean:275–285, 468–472`) gives $\sum_{n\ge 0}\|c_n x^n\| < \infty$.

For (2), whenever $n \ge 1$ and $\|x\| \le R$, nonempty submultiplicativity gives $\|x^n\| \le \|x\|^n \le R^n$, so $\|x^n/n!\| \le R^n/n!$. If $N \ge \max(1, \lfloor R \rfloor)$, then $N + 1 \ge \lfloor R \rfloor + 1 > R$, so $q = R/(N+1) \in [0, 1)$. For every $k \ge 0$, $(N+k)! = N!\prod_{j=1}^k(N+j) \ge N!(N+1)^k$, whence
$$
 \frac{R^{N+k}}{(N+k)!} \le \frac{R^N}{N!}\,q^k,\qquad
 \sum_{n=N}^\infty \frac{R^n}{n!} \le \frac{R^N}{N!}\sum_{k=0}^\infty q^k = \frac{R^N}{N!}\cdot\frac{N+1}{N + 1 - R}.
$$
Separating $n = 0$ (where $\|x^0/0!\| = \|1_A\|$) and setting $N_0 = \max(1, \lfloor 2R \rfloor)$ (where $q < 1/2$) already bounds the full norm sum by $\|1_A\| + \sum_{n=1}^{N_0-1} R^n/n! + 2 R^{N_0}/N_0! < \infty$. Next, for every $n \ge K = \lfloor 2R \rfloor$, each factor in $\prod_{j=K+1}^n (2R/j)$ satisfies $0 \le 2R/j \le 2R/(K+1) < 1$, so $(2R)^n/n! = C_R\prod_{j=K+1}^n(2R/j) \le C_R$. Multiplying by $2^{-n}$ gives $R^n/n! = 2^{-n}(2R)^n/n! \le C_R\,2^{-n}$, and summing over $n \ge N \ge \max(1, K)$ gives $\sum_{n=N}^\infty R^n/n! \le C_R\sum_{n=N}^\infty 2^{-n} = C_R\,2^{1-N}$. Finally, by induction (or the binomial expansion of $(1+1)^m$), $2^m \ge m + 1 > m$ for every $m \in \mathbb N$. If $N \ge N_{\mathrm{arch}}(R,\varepsilon)$, then $N \ge \max(1, K)$ and $m = N - 1 \ge \lfloor C_R/\varepsilon \rfloor + 1 > C_R/\varepsilon$, so $2^{N-1} > m > C_R/\varepsilon$, i.e. $C_R\,2^{1-N} < \varepsilon$. Notice that $N_{\mathrm{arch}}(R,\varepsilon)$ uses neither $\exp$ nor $\log$, avoiding any circularity when constructing $\exp$ itself; the dyadic and direct ratio cutoffs satisfy the same inequality by definition. $\square$

**Proposition 3 (how the uniform tail threshold supplies the Banach-algebra exponential consumers).** Let $A$ be a Banach algebra (`[NormedRing A] [NormedAlgebra ℚ A] [CompleteSpace A]`, or over $\mathbb K \in \{\mathbb R, \mathbb C\}$ via rational scalar restriction).
1. (*Global value convergence, ball-uniform truncation error, and continuity.*) For every $x \in A$, the partial sums $E_N(x) = \sum_{n=0}^{N-1} x^n/n!$ converge in $A$ to $\exp(x)$, with uniform ball error $\|\exp(x) - E_N(x)\| \le \frac{R^N}{N!}\frac{N+1}{N+1-R} < \varepsilon$ for all $\|x\| \le R$ and $N \ge N_{\mathrm{arch}}(R,\varepsilon)$ (or $N_{\mathrm{ratio}}(R,\varepsilon)$). Consequently $\exp : A \to A$ is continuous everywhere (`expSeries_summable'`, `exp_continuous`).
2. (*Continuous ring homomorphisms and central scalars.*) If $B$ is a Banach $\mathbb Q$-algebra and $\varphi : A \to B$ is a continuous $\mathbb Q$-linear ring homomorphism, then $\varphi(\exp x) = \exp(\varphi x)$ for all $x \in A$ (`map_exp`). In particular, $\operatorname{algebraMap}_{\mathbb K,A}(\exp\zeta) = \exp(\zeta 1_A)$ for all $\zeta \in \mathbb K$ (`algebraMap_exp_comm`), and in a Banach $*$-algebra with continuous involution, $(\exp x)^* = \exp(x^*)$ (`star_exp`).
3. (*Global commuting addition, two-sided inverses, unitaries, and spectral/archive consumers.*) If $x, y \in A$ commute ($xy = yx$), then $\exp(x+y) = \exp(x)\exp(y)$ (`exp_add_of_commute`) regardless of how large $\|x\|$ and $\|y\|$ are. Hence $\exp(x)$ is invertible with two-sided inverse $\exp(-x)$ for every $x \in A$ (`invertibleExp`), and if $x^* = -x$ in a unital Banach $*$-algebra, then $\exp(x)$ is unitary (`exp_mem_unitary_of_mem_skewAdjoint`). [Lean, read]

**Proof.** (1) Fix $R \ge 0$ and $\|x\| \le R$. Given $\varepsilon > 0$, Lemma 2(2) implies that for every finite subset $F \subset \{n \in \mathbb N : n \ge N_{\mathrm{arch}}(R,\varepsilon)\}$, $\|\sum_{n\in F} x^n/n!\| < \varepsilon$. This is the finite-subset Cauchy criterion (`summable_iff_vanishing_norm`), so completeness of $A$ (`Summable.of_norm`) produces the unconditional sum $\exp(x) = \lim_{N\to\infty} E_N(x)$. Applying $\|\sum_{n=N}^{M-1} x^n/n!\| \le \sum_{n=N}^\infty R^n/n!$ and letting $M \to \infty$ gives the uniform ball remainder bound. Since each polynomial $E_N$ is continuous on $A$ and $E_N \to \exp$ uniformly on every ball $\overline{B}(0, R)$, $\exp$ is continuous on every open ball $B(0, R)$ and hence on all of $A$.

(2) Because $\varphi$ is a $\mathbb Q$-linear ring homomorphism, $\varphi(E_N(x)) = E_N(\varphi(x))$ for every $N \ge 1$. Put $R = \max(\|x\|_A, \|\varphi(x)\|_B)$. Given $\eta > 0$, continuity of $\varphi$ at $\exp(x)$ yields $\delta > 0$ such that $\|u - \exp(x)\|_A < \delta \implies \|\varphi(u) - \varphi(\exp(x))\|_B < \eta/2$. Taking $N = N_{\mathrm{arch}}(R, \min(\delta, \eta/2))$ gives both $\|E_N(x) - \exp(x)\|_A < \delta$ and $\|E_N(\varphi(x)) - \exp(\varphi(x))\|_B < \eta/2$, whence $\|\varphi(\exp x) - \exp(\varphi x)\|_B < \eta$. Letting $\eta \downarrow 0$ gives $\varphi(\exp x) = \exp(\varphi x)$. Apply this to the scalar map. For the adjoint identity, the involution reverses products and therefore sends each power $x^n$ to $(x^*)^n$. It fixes the rational coefficients, so $E_N(x)^*=E_N(x^*)$. Continuity gives $(\exp x)^*=\exp(x^*)$. [Pinned adjoint proof](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Normed/Algebra/Exponential.lean#L205-L210)

(3) Let $xy = yx$ in $A$, and put $R = \|x\| + \|y\|$ (so $\|x\|, \|y\|, \|x+y\| \le R$) and $D_R = \|1_A\| + \sum_{n=1}^\infty R^n/n! < \infty$. Because $xy = yx$, the commuting binomial theorem identifies the degree-$n$ antidiagonal $\sum_{i+j=n} (x^i/i!)(y^j/j!)$ with $(x+y)^n/n!$. For any $M \ge 1$, the $M \times M$ product $E_M(x)E_M(y)$ sums $(x^i/i!)(y^j/j!)$ over $0 \le i,j < M$, which is contained in the triangle $i + j < 2M - 1$ whose antidiagonal sum is $E_{2M-1}(x+y)$. Bounding the omitted pairs $(i \ge M) \sqcup (i < M,\, j \ge M)$ by submultiplicativity gives
$$
 \bigl\|E_{2M-1}(x+y) - E_M(x)E_M(y)\bigr\| \le \left(\sum_{i=M}^\infty \frac{R^i}{i!}\right)D_R + D_R\left(\sum_{j=M}^\infty \frac{R^j}{j!}\right) = 2 D_R \sum_{n=M}^\infty \frac{R^n}{n!}.
$$
Given $\varepsilon > 0$, choose $M = N_{\mathrm{arch}}\!\bigl(R, \frac{\varepsilon}{3\max(1, D_R)}\bigr)$. Then $\|E_{2M-1}(x+y) - E_M(x)E_M(y)\| < 2\varepsilon/3$ while $\|E_{2M-1}(x+y) - \exp(x+y)\| \le \sum_{n\ge 2M-1} R^n/n! < \varepsilon/3$, so $\|\exp(x+y) - E_M(x)E_M(y)\| < \varepsilon$. Since multiplication in $A$ is continuous, $E_M(x)E_M(y) \to \exp(x)\exp(y)$ as $M \to \infty$, proving $\exp(x+y) = \exp(x)\exp(y)$. Setting $y = -x$ gives $\exp(x)\exp(-x) = \exp(-x)\exp(x) = \exp(0) = 1_A$, and if $x^* = -x$ then $(\exp x)^* = \exp(x^*) = \exp(-x) = (\exp x)^{-1}$.

The [strict-radius estimate and ordered product](#absolute-cauchy-products-in-a-banach-algebra) give the norm-summability and multiplication steps once the radius is known. In the downstream spectral chain (retained here by citation), `spectrum.exp_mem_exp` (`Analysis/Normed/Algebra/Spectrum.lean:374–400`) invokes Proposition 3(2)–(3) and (1) at arbitrary norm: `algebraMap_exp_comm z` and `exp_add_of_commute` factor $\exp(a) = \exp(a - z 1_A)e^z 1_A$ (`:378`), while `expSeries_summable'` peels off the unit term $\exp(a - z 1_A) = 1_A + (a - z 1_A)Q(a - z 1_A)$ (`:394`). That forward spectral inclusion, paired with `exp_mem_unitary_of_mem_skewAdjoint`, feeds `IsSelfAdjoint.mem_spectrum_eq_re` (`Analysis/CStarAlgebra/Spectrum.lean:173–185`) and the archive's spectral-reality call on $c = S^* S$ at `LConv.lean:154`. Separately, the archive calls `expSeries_radius_eq_top` directly in `NFRadRedR.lean:114–123` to place every $x \in A$ in the analyticity ball for $C^\infty$ smoothness of `NormedSpace.exp`, calls `norm_expSeries_summable'` on `Matrix.frobeniusNormedRing` in `SphericalL1StatementOfProjectors.lean:376` to prove $\|\exp X\|_F \le \sqrt{n}\,e^{\|X\|_F}$ without `NormOneClass`, and calls `expSeries_summable'` in `JacConstBHLie.lean:32` to commute matrix-vector evaluation with the infinite sum. $\square$ [Pinned global exponential wrappers](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Normed/Algebra/Exponential.lean#L468-L583) · [Pinned spectral-inclusion consumer](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Normed/Algebra/Spectrum.lean#L374-L400) · [Pinned self-adjoint reality consumer](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/CStarAlgebra/Spectrum.lean#L173-L195)

**Remarks and hypothesis-deletion boundary controls (why nonvanishing and vanishing ratios play distinct roles).**
1. *Deleting eventual nonvanishing $c_n \ne 0$: totalized division by zero versus finite or zero actual radius.* In Lean's real division, $y / 0 = 0$ by convention (`div_zero`), as noted explicitly in the docstring of `ofScalars_radius_eq_top_of_tendsto` (`OfScalars.lean:244–245`). Take the lacunary sequence $c_{2k} = 1$, $c_{2k+1} = 0$ on $M_2(\mathbb C)$ or $\mathcal B(\ell^2(\mathbb N_0))$. At even $n = 2k$, $|c_{2k+1}|/|c_{2k}| = 0/1 = 0$; at odd $n = 2k+1$, the totalized quotient is $|c_{2k+2}|/|c_{2k+1}| = 1/0 = 0$. Hence the formal sequence $n \mapsto \|c_{n+1}\|/\|c_n\|$ is identically $0$ and converges to $0$! Yet $\sum_{n\ge 0} c_n x^n = \sum_{k\ge 0} x^{2k}$ has $\|p_{2k}\| = 1$, so $\|p_n\| r^n$ is bounded if and only if $r \le 1$: the actual radius is $1 < \infty$ (diverging at $x = I$). Worse still, for $c_{2k} = k!$ and $c_{2k+1} = 0$, every totalized consecutive ratio is again $0$, whereas $k! r^{2k} \to +\infty$ for every $r > 0$ (for instance at $r = 1/10$, $275!\,(1/10)^{550} > 1$), giving actual radius $0$. Thus eventual nonvanishing is genuinely required to rule out zero denominators. (In `ofScalars_radius_eq_inv_of_tendsto_ENNReal` at `:290–309`, working in $\mathbb R_{\ge 0\infty}$ sets $x/0 = \infty$ for $x > 0$, which forces any sequence whose $\mathbb R_{\ge 0\infty}$-ratios tend to $0$ while taking infinitely many zeros to vanish identically from some index onward.)
2. *Deleting $\|c_{n+1}\|/\|c_n\| \to 0$ when the sufficient criterion fails, yet the actual radius is still $\infty$.* The ratio condition in Lemma 1(2) is **sufficient, not necessary**, for $\operatorname{radius}(p) = \infty$. Define strictly positive coefficients ($c_n > 0$ for every $n \ge 0$) by pairing adjacent even factorials:
$$
 c_{2k} = \frac{1}{(2k)!},\qquad c_{2k+1} = \frac{1}{(2k)!}\qquad (k \ge 0).
$$
Then $c_{2k+1}/c_{2k} = 1$ at every even index $n = 2k$, while $c_{2k+2}/c_{2k+1} = \frac{1}{(2k+1)(2k+2)} \to 0$ at odd indices $n = 2k+1$. Thus $\limsup_{n\to\infty} c_{n+1}/c_n = 1 \ne 0$: the limit does not exist, Lemma 1(2) fails to apply, and for every $r \ge 1$ the rescaled ratio $r\,c_{2k+1}/c_{2k} = r \ge 1$ never drops below $1$. Nevertheless, for **every** $r \ge 0$, grouping pairs gives
$$
 \sum_{n=0}^\infty c_n r^n = \sum_{k=0}^\infty \frac{r^{2k} + r^{2k+1}}{(2k)!} = (1 + r)\cosh(r) < \infty,
$$
so $\|p_n\| r^n \le c_n r^n$ ($n \ge 1$) is summable for all $r \ge 0$ and the actual radius is still $\operatorname{radius}(p) = \infty$! As Rudin emphasizes via Theorem 3.37 and Examples 3.35, oscillating consecutive ratios defeat the ratio test while the Cauchy–Hadamard root test $(c_n)^{1/n} \to 0$ still detects the infinite radius.
3. *Deleting $\|c_{n+1}\|/\|c_n\| \to 0$ when the actual radius becomes finite (Archimedean geometric series and $p$-adic exponentials).* Conversely, when consecutive ratios stay bounded away from zero along all indices—or when the Archimedean scalar continuity hypothesis `[ContinuousSMul ℚ 𝕂]` in Lemma 2(1) is dropped—the actual convergence radius becomes genuinely finite:
   - Over $\mathbb C$ on any normed algebra $A$ with $\|1_A\| = 1$, take $c_n = \rho^n$ with $\rho > 0$ (say $\rho = 2$). All $c_n > 0$, $|c_{n+1}|/|c_n| = 2 \ne 0$, $\|p_n\| = 2^n$, and $\|p_n\| r^n = (2r)^n$ is bounded if and only if $r \le 1/2$, so $\operatorname{radius}(p) = 1/2 < \infty$ (summing to $(1 - 2x)^{-1}$ at $\|x\| = 1/3$, while diverging at $x = \frac{1}{2}1_A$ where the general term has norm $1$).
   - Over the $p$-adic field $\mathbb K = \mathbb Q_p$ ($p$ prime), `[NontriviallyNormedField ℚ_p]` and `[CharZero ℚ_p]` both hold, so $c_n = (n!)^{-1} \ne 0$ for every $n \ge 0$; what fails in Lemma 2(1) is `[ContinuousSMul ℚ ℚ_p]`, because $(n+1)^{-1} \to 0$ in Archimedean $\mathbb Q$ does not imply $|(n+1)^{-1}|_p \to 0$. Indeed, along $n = p^k - 1$, $|c_{p^k}/c_{p^k-1}|_p = |p^{-k}|_p = p^k \to +\infty$, and Legendre's valuation formula $v_p(n!) = (n - s_p(n))/(p-1)$ (where $s_p(n)$ is the base-$p$ digit sum) gives $|(n!)^{-1}|_p^{1/n} = p^{(n - s_p(n))/((p-1)n)} \to p^{1/(p-1)} > 1$, so the $p$-adic exponential series has **finite** convergence radius $p^{-1/(p-1)} < 1$. [Expository]

**Scope and sources.** D'Alembert's 1768 *Mémoire XXXV* (§I, pp. 171–183, especially Art. 31, pp. 181–182) introduced geometric-ratio tail comparison and noted the eventual decay of factorial terms at arbitrary real arguments. Walter Rudin's *Principles of Mathematical Analysis* (3rd ed., 1976, Theorems 3.33–3.34, Examples 3.35, Theorem 3.37, Theorem 3.39, Example 3.40(b), pp. 65–70, and Chapter 8, eq. (25), p. 178) gives the modern ratio and root tests, oscillating failure examples, and the entire scalar exponential series; Ovidiu Costin's *Functional Analysis 7212* notes (2020, §1.0–§1.1, pp. 2–6) present the Banach-algebra exponential and commuting addition formula. In pinned Mathlib (`0df444a360eaa60ab8c11dca51a86af692955474`), `OfScalars.lean` is due to Edward Watine, `Exponential.lean` to Anatole Dedecker, Eric Wieser, and Yuyang Zhao, and the upstream multilinear-norm, convergence-radius, and ratio-test files to Sébastien Gouëzel, Yury Kudryashov, Sophie Morel, Patrick Massot, Johannes Hölzl, Dylan MacKenzie, and Heather Macbeth. Our non-circular threshold $N_{\mathrm{arch}}(R,\varepsilon)$, the coherent-block proof of the exact $\ell^2(\mathbb N_0)$ shift tail, the non-normal matrix comparison across operator and Frobenius norms, and the boundary classification are textbook exposition, with no claim of research priority on the classical theorems. Reverse exponential spectral inclusion, general holomorphic functional calculus, and the `[Open]` positive-width strip $I = [-\alpha,\alpha]$ nuclearity and $\alpha$-independence questions in Masullo's Chapters 10–12 remain completely untouched by this local reading. [Rudin 1976, pp. 65–70, 178](https://www.lehman.edu/faculty/rbettiol/lehman_teaching/2020mat320/baby_Rudin.pdf) · [Costin 2020, §§1.0–1.1, pp. 2–6](https://math.osu.edu/~costin.9/7212-2020/FA1.pdf) · [Source ledger](../sources/SOURCES.md#chapter-14-factorial-ratios-and-the-banach-exponential)

#### Differentiating the Banach exponential

The [entire series](#factorial-ratios-and-the-infinite-radius-of-the-banach-exponential) gives $\exp A$ at every point of a Banach algebra. The [absolute Cauchy product](#absolute-cauchy-products-in-a-banach-algebra) gives commuting addition, used below on the scalar line, and supplies ordered regrouping for the integral formula. Differentiation requires a linear approximation that controls increments in all directions. In $(A+H)^3$ the terms linear in $H$ are $HA^2$, $AHA$ and $A^2H$. Each records a different position of the perturbation. Along $t\mapsto\exp(tA)$ the base point and increment are scalar multiples of $A$, so these placements give the same product.

**First calculation.** In $M_2(\mathbb C)$ with the Euclidean operator norm, let $N=E_{12}$, $H=E_{21}$ and $I=E_{11}+E_{22}$. Then $N^2=H^2=0$, $NH=E_{11}$, $HN=E_{22}$ and $NHN=N$. In particular $NN^\ast=E_{11}\ne E_{22}=N^\ast N$, so $N$ is non-normal. Put $M(t)=N+tH$. Because $M(t)^2=tI$, grouping even and odd degrees gives
$$
\exp M(t)=
\left(\sum_{k\ge0}\frac{t^k}{(2k)!}\right)I+
\left(\sum_{k\ge0}\frac{t^k}{(2k+1)!}\right)(N+tH).
$$
For $|t|\le1$, each scalar tail from $k=2$ has modulus at most $|t|^2$ times its factorial sum at $1$. The constant and linear coefficients give $\exp N=I+N$ and
$$
D\exp_N(H)=H+\frac I2+\frac N6,\qquad
(\exp N)H=H+E_{11},\qquad
D\exp_N(H)-(\exp N)H=\frac{E_{22}-E_{11}}2+\frac N6.
$$
The $(1,1)$ entry of the difference is $-1/2$. The surviving insertion sums are $H$, $NH+HN$ and $NHN$ in degrees $1,2,3$. In every higher degree, each insertion has at least two adjacent factors $N$ on one side of $H$ and vanishes.

**Second calculation.** In $\mathcal B(\ell^2(\mathbb N_0))$ with the operator norm, take the unilateral shift $Se_j=e_{j+1}$ and the projection $Pe_0=e_0$, $Pe_j=0$ for $j\ge1$. Both have norm one. The right factor acts first, so $PS=0$, while $SPe_0=e_1$. Thus $S^jPS^k=0$ for $k\ge1$, and $S^jP$ sends $e_0$ to $e_j$ and vanishes on its orthogonal complement. The insertion series below gives, for every $v=(v_j)_{j\ge0}$,
$$
D\exp_S(P)v=v_0\sum_{j\ge0}\frac{e_j}{(j+1)!},\qquad
(\exp S)Pv=v_0\sum_{j\ge0}\frac{e_j}{j!}.
$$
The error has first nonzero coordinate $-v_0/2$ at $e_1$. Its exact operator norm is $\bigl(\sum_{j\ge1}(j/(j+1)!)^2\bigr)^{1/2}\ge1/2$. The error maps $v$ to $v_0$ times a fixed vector, and its norm is attained at $e_0$. Every insertion degree contributes. [Expository]

**Definition.** Let $\mathcal A$ be an associative unital Banach algebra over $\mathbb K=\mathbb R$ or $\mathbb C$ with submultiplicative norm and the usual scalar norm. A Fréchet derivative of $f$ at $A$ is a continuous $\mathbb K$-linear map $L$ with $\|f(A+H)-f(A)-L(H)\|=o(\|H\|)$ as $H\to0$. The strict derivative asks for $f(B)-f(C)-L(B-C)=o(\|B-C\|)$ as $(B,C)\to(A,A)$. Write $X^n/n!$ for multiplication by the scalar reciprocal of $n!$. The norm of the unit may differ from one.

**Lemma (from a power series on a ball to a derivative).** Let $E,F$ be normed spaces over a nontrivially normed field and $p_n:E^n\to F$ continuous multilinear maps. Suppose $0<r\le\operatorname{radius}(p)$ and diagonal evaluations of $p$ sum to $f(x+h)$ for all $\|h\|<r$. This is `HasFPowerSeriesOnBall f p x r`. At the centre the strict derivative is the linear map $p_1$. If $F$ is complete and $\|a\|<r$, the derivative at $x+a$ is the first coefficient of the series recentered by $a$. [Lean, read]

*Proof.* Choose finite $0<b<s<r$. The strict-radius estimate supplies $\sum_n\|p_n\|s^n<\infty$. For $u,v$ of norm at most $b$, replace one slot at a time in $p_n(u,\ldots,u)-p_n(v,\ldots,v)$. Multilinearity gives $n$ terms with one slot $u-v$ and the others of norm at most $m=\max(\|u\|,\|v\|)$. Degrees zero and one in the difference of the value series give $0$ and $p_1(u-v)$. The rest has norm at most
$$
m\|u-v\|\sum_{n\ge2}n\|p_n\|b^{n-2}.
$$
The constant is finite since $n(b/s)^{n-2}$ is bounded. This proves strict differentiability at $x$ and ordinary differentiability by setting $v=0$. Both value sums are given in the premise, so completeness is unnecessary at the centre. The pinned proof uses a degree-weighted geometric series and passes from a two-point big-$O$ bound to little-$o$ at $(x,x)$. [Analytic/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Analytic/Basic.lean#L775-L886) · [FDeriv/Analytic.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Calculus/FDeriv/Analytic.lean#L83-L111)

To change centre, reserve $k$ slots for the increment and fill the remaining $l=n-k$ slots with $a$, keeping their original order. Sum over the subsets of fixed slots, then over $l\ge0$. For $d>0$ with $\|a\|+d<r$, a partially applied $k$-linear map has norm at most $\|p_{k+l}\|\|a\|^l$. Weighting by $d^k$ and counting subsets gives
$$
\sum_{n\ge0}\|p_n\|\sum_{l=0}^n {n\choose l}\|a\|^l d^{n-l}
=\sum_{n\ge0}\|p_n\|(\|a\|+d)^n<\infty.
$$
For fixed $k$, divide by $d^k>0$ to obtain summable norms for its coefficient. Completeness of $F$ gives completeness of the map space and hence the coefficient sum. This majorant bounds the weighted coefficient norms at every such $d$, giving radius at least $r-\|a\|$. For $\|h\|<r-\|a\|$, choose such a $d>\|h\|$. Absolute summability allows grouping evaluations by $k$ or by original degree $n$ and subset of fixed slots. Grouped by $n$ the inner sum is $p_n(a+h,\ldots,a+h)$ by multilinearity. Grouped by $k$ it gives the new series. Apply the centre result at $x+a$. Lean uses `changeOriginIndexEquiv`, `changeOriginSeries_summable_aux₁`, `changeOrigin_eval` and `HasFPowerSeriesOnBall.changeOrigin`. The derivative theorem curries the single remaining slot into a continuous linear map. [ChangeOrigin.lean, lines 118–226](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Analytic/ChangeOrigin.lean#L118-L226) · [ChangeOrigin.lean, lines 248–341](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Analytic/ChangeOrigin.lean#L248-L341) · [FDeriv/Analytic.lean, lines 193–208](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Calculus/FDeriv/Analytic.lean#L193-L208)

**Proposition (ordered derivative and effective bounds).** For every $A,H\in\mathcal A$,
$$
D\exp_A(H)=\sum_{n\ge1}\frac1{n!}\sum_{j=0}^{n-1}A^jHA^{n-1-j}.
$$
Let $L_A^{(N)}$ be the sum through degree $N\ge1$ and $T_N(R)=\sum_{m\ge N}R^m/m!$. For all $R,\delta\ge0$, $\|A\|\le R$ and $\|H\|\le\delta$,
$$
\begin{aligned}
\|D\exp_A\|_{\mathrm{op}}&\le e^R,\\
\|D\exp_A-L_A^{(N)}\|_{\mathrm{op}}&\le T_N(R),\\
\|\exp(A+H)-\exp A-D\exp_A(H)\|&\le\tfrac12 e^{R+\delta}\|H\|^2,\\
\|\exp(A+H)-\exp A-L_A^{(N)}(H)\|&\le
\tfrac12 e^{R+\delta}\|H\|^2+T_N(R)\|H\|.
\end{aligned}
$$
For $N+1>R$, the preceding factorial estimate gives $T_N(R)\le(R^N/N!)(N+1)/(N+1-R)$. The dyadic bound there gives a cutoff for any positive tolerance. To bound $e^{R+\delta}$ above by a rational, choose rational $b\ge R+\delta$ and integer $J\ge1$ with $J+1>b$. Use the finite sum through degree $J-1$ at $b$ plus its rational tail bound. [Al-Mohy and Higham, 2009, Theorems 3.1–3.2, pp. 1642–1643](https://eprints.maths.manchester.ac.uk/1218/1/covered/MIMS_ep2008_26.pdf) · [Factorial tail](#factorial-ratios-and-the-infinite-radius-of-the-banach-exponential)

*Proof.* `NormedSpace.expSeries` uses the ordered product map with coefficient $1/n!$. `NormedSpace.exp_hasFPowerSeriesOnBall` packages the sum on the full extended ball about zero using the infinite radius. Set $k=1$ in the change of centre. The complement of the fixed slots is a singleton, say slot $j$, giving the word $A^jHA^{n-1-j}$. The ball derivative theorem identifies its summed first coefficient with $D\exp_A(H)$. [Ordered coefficient](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Normed/Algebra/Exponential.lean#L101-L112) · [Global ball](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Normed/Algebra/Exponential.lean#L478-L499) · [Ball derivative](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Calculus/FDeriv/Analytic.lean#L193-L208)

Each insertion is a product of $n$ actual factors with norm at most $\|A\|^{n-1}\|H\|$. An exponent zero contributes no factors, so it incurs no factor $\|1\|$. Including degree one, the degree-$n$ linear operator has norm at most $\|A\|^{n-1}/(n-1)!$. Use $0^0=1$ in scalar majorants. Completeness gives absolute convergence in operator norm. Summing and truncating this bound give the first two estimates.

In $(A+H)^n$ the word with no $H$ cancels against $A^n$, and words with one $H$ give the insertion sum. A word with $k\ge2$ copies of $H$ has norm at most $\|H\|^k\|A\|^{n-k}$, and there are $\binom{n}{k}$ of them. Writing $l=n-k$ in the nonnegative majorant gives
$$
\sum_{n\ge2}\sum_{k=2}^n\frac{\binom{n}{k}}{n!}\|A\|^{n-k}\|H\|^k
=e^{\|A\|}\sum_{k\ge2}\frac{\|H\|^k}{k!}
\le\tfrac12\|H\|^2 e^{\|A\|+\|H\|}.
$$
Here $k!\ge2(k-2)!$. Subtract finite prefixes and take norm limits to obtain the remainder, including at $H=0$. Dividing by $\|H\|$ for $H\ne0$ also proves the Fréchet limit directly. Adding the derivative tail gives the last inequality. [Expository]

**Commuting directions and exponential paths.** If $AH=HA$, all $n$ insertions in degree $n$ are $A^{n-1}H$. Since $n/n!=1/(n-1)!$, continuity of multiplication gives
$$
D\exp_A(H)=(\exp A)H=H(\exp A).
$$
The two calculations show that deleting commutation invalidates the general simplification. Equality at a single pair can occur even when $AH\ne HA$. Choose $y\in(2\pi,5\pi/2)$ with $y\cot y=1+\log(y/\sin y)$. The difference of the two sides tends to $+\infty$ on the left and is negative on the right, so such a $y$ exists. Put $z=\log(y/\sin y)+iy$, which gives $e^z=1+z$. At $A=\operatorname{diag}(0,z)$ and $H=E_{12}$, only $j=0$ contributes to each degree. Thus $D\exp_A(H)=((e^z-1)/z)H=H=(\exp A)H$, although $AH=0$ and $HA=zH\ne0$.

The derivative of $t\mapsto tA$ in scalar direction $u$ is $uA$. Since $(tA)A=A(tA)$, the scalar derivative of $t\mapsto\exp(tA)$ is $(\exp(tA))A=A\exp(tA)$ for every $t\in\mathbb K$. The real statement applies to a complex algebra by restriction of scalars. The pinned `hasFDerivAt_exp_smul_const_of_mem_ball` composes the identity derivative at zero with the scalar line, then translates using $\exp((t+h)A)=\exp(tA)\exp(hA)$ for small $h$. Its strict version identifies that derivative by uniqueness with the strict derivative of the analytic composite. `hasDerivAt_exp_smul_const` and its primed version use the infinite radius and place the generator on the right and left, respectively. The separate theorem `hasFDerivAt_exp` assumes a commutative algebra. [Zero and commutative proofs](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Exponential.lean#L65-L118) · [Path proof](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Exponential.lean#L248-L335) · [Global path declarations](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Exponential.lean#L370-L389)

**Integral form.** Higham gives the matrix formula with the exponential factors on opposite sides of the direction. In a Banach algebra the continuous integrand on the compact real interval has a norm-valued integral. The ordered product series for $\exp((1-s)A)H\exp(sA)$ converges uniformly there, since each $(j,k)$ term has norm at most $\|A\|^{j+k}\|H\|/(j!k!)$, including when either power is zero. Integration by parts yields $\int_0^1(1-s)^js^k\,ds=j!k!/(j+k+1)!$. At $j=0$ the integral is $1/(k+1)$, and for $j>0$ it is $j/(k+1)$ times the integral with indices $(j-1,k+1)$. Integrate term by term and group by $j+k+1$ to get
$$
D\exp_A(H)=\int_0^1\exp((1-s)A)H\exp(sA)\,ds.
$$
The integral is a textbook corollary. The pinned production chain uses the recentered coefficient. Its exponential-specific file discusses an integral approach in a comment. [Higham, *What Is a Fréchet Derivative?*, 23 June 2020](https://nhigham.com/2020/06/23/what-is-a-frechet-derivative/) · [Pinned comment](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Exponential.lean#L219-L235)

**Hypotheses and the chapter's interfaces.** To test the strict ball inequality, take $1/(1-x)$ for $|x|<1$ and assign value zero elsewhere. Its geometric series represents it on the open unit ball, and the function is discontinuous at $1$. To test completeness, equip $\mathbb R[X]$ with the sup norm on $[0,1]$. The exponential series at $X$ has summable norms and its uniform limit is $e^x$. No polynomial equals that function, by repeated differentiation on $(0,1)$. Characteristic zero keeps scalar factorials nonzero. Beyond $\mathbb R,\mathbb C$, the pinned entire-radius supplier also assumes continuous rational scalar multiplication. The inherited ratio test requires eventual nonvanishing because field division is totalized. For coefficients $1,0,1,0,\ldots$, every consecutive quotient is zero under that convention, while the scalar radius is one. [Scalar ratio premise](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Analytic/OfScalars.lean#L243-L260) · [Exponential radius hypotheses](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Normed/Algebra/Exponential.lean#L443-L499)

For self-adjoint $a$ in a unital complex $C^\ast$-algebra, the path computation gives $U'(t)=U(t)\,ia$ for $U(t)=\exp(ita)$ and real $t$. The real-spectrum argument uses unitarity, forward spectral inclusion and the unit-circle norm constraint. For each spectral $\lambda$ these give $|e^{it\lambda}|=1$, so $t=1$ suffices to deduce $\operatorname{Im}\lambda=0$. A2's `LConv.lean:154` invokes spectral reality on $S^\ast S$. There are direct differentiation consumers elsewhere. `OneParam.lean:118–142` uses the path derivative to make $F(t)\exp(-tA)$ constant. `JacBaseA.lean:20–43,245–265` uses existence of the ambient Fréchet derivative and its value at zero in a matrix coordinate argument. The expanded ordered formula and the quantitative estimates serve as textbook background, with zero direct A2 calls identified for those expressions. Masullo's positive-width strip trace questions remain [Open]. [Pinned forward inclusion](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Normed/Algebra/Spectrum.lean#L374-L400) · [Pinned spectral reality](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/CStarAlgebra/Spectrum.lean#L173-L195) · [Source ledger](../sources/SOURCES.md#chapter-14-differentiating-the-banach-exponential)

#### The logarithm of a near-identity unitary matrix

Given a matrix $g$ that preserves a Hermitian form, can we write $g=\exp X$ with $X$ in the Lie algebra of that form? When $g$ is close to the identity, the series for $\log(1+y)$ with $y=g-I$ gives such an $X$. The proof needs only the closed algebra generated by this one increment. A second matrix generally generates a different algebra. The [exponential derivative above](#differentiating-the-banach-exponential) gives the product derivative inside this commutative algebra. The real-spectrum result discussed there is background.

**First calculation.** Use the Frobenius norm on $M_2(\mathbb C)$. Take $D=\begin{pmatrix}1&0\\0&-1\end{pmatrix}$, $\theta=2\arctan(1/20)$, and put
$$
c=\cos\theta=\frac{399}{401},\qquad s=\sin\theta=\frac{40}{401},\qquad
U=cI+isD.
$$
Then $D^2=I$ and $U^\ast U=(c^2+s^2)I=I$. For $z=c+is$ the squared distance to $1$ is $|z-1|^2=2(1-c)=4/401$. Consequently $\|U-I\|_F^2=8/401<1/16$. The degree-$n$ term of the logarithm is $(-1)^{n-1}\operatorname{diag}((z-1)^n,(\bar z-1)^n)/n$. To sum it, put $\ell(z)=\sum_{n\ge1}(-1)^{n-1}(z-1)^n/n$ on $|z-1|<1$. Termwise differentiation there gives $\ell'(z)=1/z$ by the geometric series. The arc $e^{it}$ for $-\theta\le t\le\theta$ lies in this disk, since $|e^{it}-1|=2|\sin(t/2)|\le 2/20$. Along it, $(d/dt)\ell(e^{it})=i$ and $\ell(1)=0$. Thus the two diagonal entries sum to $i\theta$ and $-i\theta$. In particular $X=i\theta D$ satisfies $X^\ast=-X$, $\exp X=U$ by the even and odd exponential series, and $\|X\|_F=\sqrt{2}\theta<\sqrt 2/10$. With $r=\sqrt{8/401}$ the bound after degree $N$ is $r^{N+1}/((N+1)(1-r))$, as proved below.

**Second calculation.** Keep $U$ and put $S=\begin{pmatrix}0&1\\1&0\end{pmatrix}$, $K=DS=\begin{pmatrix}0&1\\-1&0\end{pmatrix}$, and $V=cI+isS$. Now $S^2=I$, $SD=-K$, and $K^2=-I$. The projections $(I+S)/2$ and $(I-S)/2$ give $V=(c+is)(I+S)/2+(c-is)(I-S)/2$. Their product is zero, so every power of $V-I$ splits into the two scalar powers. Therefore $\log V=i\theta S$, and $\|V-I\|_F^2=8/401$. Multiplying in both orders gives
$$
UV=c^2 I+ics(D+S)-s^2K,\qquad
VU=c^2 I+ics(D+S)+s^2K .
$$
The product $UV$ is unitary and has trace $2c^2$. Expanding $\operatorname{tr}((UV-I)^\ast(UV-I))$ gives $\|UV-I\|_F^2=4(1-c^2)=4s^2<1/16$. Thus all three series are in the archive's ball.

For the product series put $W=ics(D+S)-s^2K$. The identities $(D+S)^2=2I$ and $(D+S)K+K(D+S)=0$ give $W^2=-(2c^2s^2+s^4)I=-(1-c^4)I$. Also $W^\ast=-W$. Take $\alpha=\arccos(c^2)\in(0,\pi/2)$ and $B=W/\sin\alpha$. Then $B^2=-I$, and $(I\mp iB)/2$ are complementary projections with $B$ acting by $\pm i$. On them $UV=c^2 I+\sin\alpha\,B$ acts by $e^{\pm i\alpha}$. For $|t|\le\alpha$ we have $|e^{it}-1|\le \sqrt{2(1-c^2)}=\sqrt{2}\,s<1$, so the same scalar arc sum applies to both projections. The degree-$n$ matrix terms split as in the first calculation and sum to
$$
\log(UV)=\alpha B=\frac{\alpha}{\sin\alpha}\bigl(ics(D+S)-s^2K\bigr).
$$
In $\log U+\log V=i\theta(D+S)$ the off-diagonal entries are equal. In $\log(UV)$ their difference is $-2\alpha s^2/\sin\alpha\ne 0$. Each logarithm is computed inside the algebra of its own generator. The two generators fail to commute, with $UV-VU=-2s^2K$. [Expository]

**Definition.** Let $A$ be a unital complex Banach algebra with submultiplicative norm. The unit can have norm different from one. For $y\in A$, set $r=\|y\|$. On $r<1$ define
$$
L(y)=\operatorname{logS}y=\sum_{k\ge0}\frac{(-1)^k}{k+1}\,y^{k+1},\qquad
L_N(y)=\sum_{n=1}^N\frac{(-1)^{n-1}}{n}\,y^n .
$$
Here $N$ is any nonnegative integer and $L_0=0$. We write $\log g=L(g-1)$ on $\|g-1\|<1$. For the archive take $A=M_m(\mathbb C)$ with $\|a\|_F=(\sum_{i,j}|a_{ij}|^2)^{1/2}$, the norm called $\operatorname{hsn}$, and $J=J_m(\varepsilon)$, the diagonal matrix of signs specified by $\varepsilon:\operatorname{Fin}(m)\to\{\mathrm{true},\mathrm{false}\}$. Matrix star is conjugate transpose. A $J$-unitary $g$ satisfies $g^\ast Jg=J$ and a $J$-skew-adjoint $X$ satisfies $X^\ast J+JX=0$. The Frobenius norm is submultiplicative by Cauchy–Schwarz in each entry of a product followed by summation over the row and column indices. This matrix algebra is complete by finite dimensionality. In particular $\|I\|_F=\sqrt m$.

**Lemma (absolute convergence and finite truncation).** For all $r<1$ the series for $L(y)$ converges absolutely. Its norm and the tail after degree $N$ satisfy
$$
\|L(y)\|\le \frac r{1-r},\qquad
\|L(y)-L_N(y)\|\le \frac{r^{N+1}}{(N+1)(1-r)}.
$$
For $r\le1/4$, the two bounds are at most $4r/3$ and $4r^{N+1}/(3(N+1))$. In particular the uniform tail on that ball is at most $1/(3(N+1)4^N)$.

*Proof.* The degree-$n$ term has norm at most $r^n/n$ by submultiplicativity for $n\ge1$. Compare the full sum with $\sum_{n\ge1}r^n$ and the tail with $(N+1)^{-1}\sum_{n\ge N+1}r^n$. Completeness provides the limits. The constant term is absent, so the comparison uses no norm bound on the unit. The archive uses the first of these estimates in `norm_logS_le` and `norm_logS_le'`. The tail estimate is a textbook consequence of the same comparison.

**Lemma (local inverse in the generated algebra).** For $\|y\|\le1/4$ one has $\exp L(y)=1+y$. If also $\|(1+y)^{-1}-1\|\le1/4$, then $\log((1+y)^{-1})=-L(y)$. For $\|X\|\le1/3$ and $\|\exp X-1\|\le1/4$, one has $L(\exp X-1)=X$.

*Proof.* Write $A_y=\overline{\mathbb C[y]}$, the norm closure of all polynomials in $y$ including constants. Polynomials commute. The continuity of multiplication makes the closure a commutative algebra with the inherited norm, and closedness makes it complete. The unital inclusion is an isometric algebra homomorphism. Finite sums of powers map to the same sums in $A$. Continuity therefore transports both the local logarithm and the entire exponential. This is the role of `Algebra.elemental`, `map_logS` and `map_exp_of_mem_ball` in the archive.

Work inside $A_y$. On the complex disk $|t|<2$, define
$$
F(t)=\sum_{k\ge0} g_k(t),\qquad g_k(t)=\frac{(-1)^kt^{k+1}}{k+1}\,y^{k+1}.
$$
Then $g_k'(t)=(-t)^k y^{k+1}$ and $\|g_k'(t)\|\le r(2r)^k\le (1/4)2^{-k}$. All terms vanish at zero. The summable derivative majorant gives uniform convergence of the derivatives. To see the passage to the limit, integrate the finite derivative sums along the line from $0$ to $t$ to obtain the uniform Cauchy estimate for the values. Integrate again along the segment from $t$ to $t+h$ and pass to the limit in the finite sums. After division by $h$ the difference quotient is the mean of the limiting derivatives on that segment, which tends to their value at $t$ by continuity. This proves $F'(t)=\sum_k g_k'(t)$. The same argument on each smaller closed disk justifies the scalar differentiation in the first calculation.

Set $q=-ty$. Its norm is less than $1$ since $|t|<2$ and $r\le1/4$. For the geometric sum, both $(\sum_{k=0}^M q^k)(1-q)$ and $(1-q)(\sum_{k=0}^M q^k)$ are $1-q^{M+1}$. The terms with positive degree have summable norms and the degree-zero term is the unit. Take limits to get a two-sided inverse in $A_y$. Since $g_k'(t)=q^k y$, continuity of multiplication gives $F'(t)=(\sum_{k\ge0}q^k)y$. The factor $y$ commutes with $1+ty$, giving $F'(t)(1+ty)=y$. Define $G(t)=\exp(-F(t))(1+ty)$. The commutative exponential derivative and the product rule yield
$$
G'(t)=\exp(-F(t))\bigl[-F'(t)(1+ty)+y\bigr]=0 .
$$
Integrating on the segment from $0$ to $1$ gives $G(1)=G(0)=1$. Since $F(1)=L(y)$, multiplication by $\exp L(y)$ gives the claimed identity. The radius $2$ gives a single geometric majorant on an open disk containing both evaluation points. The archive’s $1/4$ gives both the derivative majorant here and the $1/3$ bound on each logarithm in the inverse calculation.

For the inverse and the reverse composition, first suppose $\|b\|\le2/3$ and $\exp b=1$. The exponential remainder estimate follows by discarding degrees zero and one. With $a=\|b\|$ we have
$$
a=\|\exp b-1-b\|\le e^a-1-a\le\sum_{n\ge2}\frac{a^n}{2^{n-1}}
=\frac{a^2}{2-a}\le a^2 .
$$
The factorial inequality $n!\ge 2^{n-1}$ holds for $n\ge2$. Since $a<1$, the bound forces $a=0$. This works even in a noncommutative algebra. The archive uses its exponential remainder lemma and a real exponential estimate to obtain the same vanishing. Thus if $P,Q$ commute, $\exp P=\exp Q$, and $\|P-Q\|\le2/3$, the commuting addition rule gives $\exp(P-Q)=1$, hence $P=Q$.

Put $w=(1+y)^{-1}=\sum_{k\ge0}(-y)^k\in A_y$. With both small-ball bounds, the exponentials of $L(y)$ and $L(w-1)$ multiply to $1$. These logarithms commute and their norms are at most $1/3$ each. Their sum has norm at most $2/3$ and therefore vanishes. For the reverse composition work in $A_X=\overline{\mathbb C[X]}$. Both $y=\exp X-1$ and $L(y)$ belong to it, and $\exp L(y)=\exp X$. The commuting uniqueness test applies since $\|L(y)-X\|\le2/3$. Both assertions pass to the original algebra by inclusion. [Lean, read for `exp_logS_comm`, `eq_zero_of_exp_eq_one` and `logS_inv`; the reverse composition is a textbook corollary]

The reverse composition applies on an actual neighborhood of zero. For $\|X\|\le1/5$, the positive-degree exponential terms give $\|\exp X-1\|\le e^{\|X\|}-1\le \|X\|/(1-\|X\|)\le1/4$. More precisely, $y\mapsto L(y)$ on $\|y\|\le1/4$ is bijective onto $\{X:\|X\|\le1/3,\ \|\exp X-1\|\le1/4\}$ with inverse $X\mapsto\exp X-1$. The maps are continuous there by uniform convergence of their series on the stated norm balls.

**Proposition (the archive's `LogNear`).** For every $m$, $\varepsilon$, and real $\delta\le1/4$, if $g^\ast Jg=J$ and $\|g-I\|_F\le\delta$, then $X=L(g-I)$ satisfies
$$
X^\ast J+JX=0,\qquad \|X\|_F\le\frac43\|g-I\|_F\le2\delta,\qquad \exp X=g .
$$
For $J=I$ this is the usual skew-adjoint logarithm of a unitary matrix.

*Proof.* Define $T(a)=Ja^\ast J$. The diagonal entries of $J$ are real signs, so $J^\ast=J$ and $J^2=I$. In the Frobenius norm, $T$ is an isometry because its entries are the conjugated and transposed entries of $a$ times signs. The operation is additive and conjugate-linear. For a word $a_1\cdots a_n$ its image is
$$
J a_n^\ast\cdots a_1^\ast J=(Ja_n^\ast J)\cdots(Ja_1^\ast J).
$$
The right-hand side contracts the adjacent pairs of $J$'s. For a repeated letter it gives $T(y^n)=T(y)^n$, and $T(I)=I$. Each logarithm coefficient is real, so $T(L_N(y))=L_N(T(y))$. Convergence on both sides and continuity of $T$ give $T(L(y))=L(T(y))$. The same word calculation transports the exponential series wherever it is used.

From $g^\ast Jg=J$ we get $T(g)g=I$. The geometric series already gives a two-sided inverse for $g=I+y$ in $A_y$, so $T(g)=g^{-1}$ by multiplication on the right by that inverse. In particular $T(y)=g^{-1}-I$ lies in this same generated algebra and has norm exactly $r$. Both arguments of the inverse formula lie in the required $1/4$ ball. Thus $T(X)=L(T(y))=-X$. Multiplying on the left by $J$ gives $X^\ast J=-JX$. The convergence bound and $0\le r\le\delta$ give the displayed norm estimate. The first inverse identity gives the exponential value in the ambient matrix algebra. [Lean, read]

**A mixed-sign witness.** With $J=\operatorname{diag}(1,-1)$ and the same $S$ as above, set $\beta=\log(21/19)$ and $g=(401I+40S)/399$. Since $JS=-SJ$ and $401^2-40^2=399^2$, $g^\ast Jg=J$. Its squared Frobenius distance is $3208/159201<1/16$. The projections $(I\pm S)/2$ split $g$ into the positive scalars $21/19$ and $19/21$. The line segments from $1$ to these scalars lie in the disk of the scalar series. Integrating $\ell'(z)=1/z$ on them evaluates the logarithms to $\beta,-\beta$. Therefore $L(g-I)=\beta S$ and $J(\beta S)^\ast J=-\beta S$. This example is Hermitian in the ordinary sense and verifies the mixed-sign assertion with a nonzero logarithm.

**Boundary tests.** If one drops the small-ball requirement entirely, $g=-I$ is unitary but the degree-$n$ term of $L(g-I)$ equals $-2^nI/n$, which fails the term test. There is a skew-adjoint logarithm $i\pi I$ of this matrix. The divergence concerns the series recipe. Also $\exp(2\pi i I)=I$ while $L(0)=0$, so an unrestricted reverse composition would fail on a series input at the identity. If one drops preservation of the form, $g=\operatorname{diag}(9/8,1)$ has distance $1/8$ and a logarithm $\operatorname{diag}(\log(9/8),0)$, obtained by integrating the scalar derivative from $1$ to $9/8$. Its first entry is positive. For $J=I$ this is a nonzero self-adjoint logarithm. The exponential–logarithm identities already hold for this input independently of the form condition.

**Actual use in A2.** The proof bodies are in `UnitaryNearIdentityEqExpLogBound.lean:12–294`. At lines 151 and 273 the commutative exponential–logarithm lemma is used for the inverse formula and the constructed elemental algebra, respectively. The statement wrapper at `UnitaryNearIdentityEqExpLogBoundStatement.lean:9–10` exports `GlobalTheory.T.unitary_near_identity_eq_exp_log_bound`. `BranchVol.lean:93–107` passes it as the `LogNear` argument of `formalDegree_le_of_neighbourhoodVolume`. In `FormalDegreeLeOfNeighbourhoodVolume.lean:100–139`, the local log is used at $\delta=1/(4c)$ with $c=(8mB)^2\ge1$. Its Lie algebra membership and bound let the lowest-$K$-type derivative estimate give $\|dR(\pi)(X)v_0\|\le c(2\delta)=1/2$. The orbit estimate then bounds the displacement, which bounds the matrix coefficient below in modulus by $1/2$ on the neighborhood. This is a formal-degree application. Masullo's positive-width strip nuclearity and trace independence have status [Open]. [Source ledger](../sources/SOURCES.md#chapter-14-the-logarithm-of-a-near-identity-unitary-matrix)

**Attribution.** The von Neumann series supplies the classical inverse construction. Costin records it and the Banach-algebra series identity $\exp(\log g)=g$ for $\|g-1\|<1$. Lawson gives local exponential–logarithm coordinates for matrix groups. Higham, D. S. Mackey, N. Mackey and Tisseur give the adjoint and inverse conventions for automorphism groups of sesquilinear forms. Higham and Lin give the matrix principal logarithm under the spectral condition of avoiding the closed negative real axis. Loring gives skew-Hermitian logarithms of ordinary unitary matrices for arbitrary unitary spectrum via an angular branch. The chapter follows the archive's local proof with its own Frobenius constants, gives an explicit series tail, and checks the examples directly. [Costin, Proposition 1.0.3 and Lemma 1.1.1](https://math.osu.edu/~costin.9/7212-2020/FA1.pdf) · [Higham and Lin, §3.1.6](https://eprints.maths.manchester.ac.uk/2067/) · [Loring, §1](https://arxiv.org/abs/1203.6151) · [Lawson, §§2.5 and 3.2](https://www.math.lsu.edu/~lawson/liecontrol.pdf) · [Higham–Mackey–Mackey–Tisseur, §2](https://eprints.maths.manchester.ac.uk/47/2/paper.pdf)

#### Why self-adjoint elements have real spectrum

**Motivation.** For a self-adjoint matrix, pairing an eigenvector with its image makes the eigenvalue real. In an ambient $C^{\ast}$-algebra, a spectral point means that a scalar shift fails to have a two-sided inverse. Even a bounded operator can have a whole interval of spectral points and no eigenvectors. The exponential detects such a point by turning its imaginary part into the modulus of a spectral point of a unitary.

**First calculation (continuous spectrum).** In $H=L^2([0,1],ds)$ let $T=M_{s^2}$ be multiplication by $s^2$. The constant $1$ is a unit vector, and disjoint intervals give infinitely many orthogonal nonzero vectors. The integral inner product gives $T^\dagger=T$, and $\|T\|\le1$. For $\lambda\notin[0,1]$ the multiplier $(\lambda-s^2)^{-1}$ is bounded and gives the two-sided inverse of $\lambda I-T$. For $\lambda\in[0,1]$ let $x=\sqrt{\lambda}$, $E_n=[0,1]\cap(x-1/n,x+1/n)$ and $v_n=\mathbf 1_{E_n}/\sqrt{|E_n|}$, where $|E_n|$ is interval length. These are unit vectors, including at the endpoints. Since $|s^2-\lambda|\le2/n$ on $E_n$, the residual satisfies $\|(\lambda I-T)v_n\|\le2/n$. A bounded inverse would give a fixed positive lower bound on unit vectors. The kernel is zero because the level set is null, and the range is dense since its orthogonal complement is the kernel of the adjoint. The range is proper by the bounded inverse theorem. Thus all of $[0,1]$ is continuous spectrum. At $\lambda=0$, $v_n=\sqrt n\,\mathbf 1_{(0,1/n)}$ gives the exact squared residual $n\int_0^{1/n}s^4\,ds=1/(5n^4)$.

For real $t$, uniform convergence of the exponential series on $\{its^2:0\le s\le1\}$ and $\|M_f\|\le\|f\|_\infty$ give $U_t=\exp(itT)=M_{g_t}$ with $g_t(s)=e^{its^2}$. Both products with the adjoint are multiplication by $1$. Off the compact image $g_t([0,1])$, the bounded multiplier $(w-g_t)^{-1}$ inverts $wI-U_t$. At $w=g_t(x)$, integration of the scalar derivative along the real segment gives $|w-g_t(s)|\le |t||x^2-s^2|$, so the same $v_n$ yields residual at most $2|t|/n$. Thus $\sigma(U_t)=\{e^{itr}:0\le r\le1\}$, the arc from $1$ to $i$ at $t=\pi/2$ and the whole circle for $|t|\ge2\pi$. For $t\ne0$ every level set of $g_t$ is finite. Applying the kernel and range argument to $w-g_t$ and its conjugate shows that these spectral points are again continuous spectrum. At $t=0$, $U_t=I$. [Expository]

**Second calculation (a matrix).** In $M_2(\mathbb C)$ with the Euclidean operator norm, let
$$
 B=\begin{pmatrix}0&-i\\ i&0\end{pmatrix},\qquad P_\pm=(I\pm B)/2.
$$
Conjugate transpose fixes $B$, and $B^2=I$. Multiplication gives $P_\pm^2=P_\pm$, $P_+P_-=P_-P_+=0$, and $P_++P_-=I$. The two nonzero vectors $(1,\pm i)^{\mathsf T}$ are eigenvectors with respective eigenvalues $\pm1$. For $z\ne\pm1$, $(zI+B)/(z^2-1)$ inverts $zI-B$, so $\sigma(B)=\{-1,1\}$. The even and odd powers give
$$
 \exp(itB)=\cos(t)I+i\sin(t)B=e^{it}P_++e^{-it}P_-.
$$
The projection identities give both unitary products, and the two vectors now have eigenvalues $e^{it}$ and $e^{-it}$. Off these values the inverse shift is $(w-e^{it})^{-1}P_++(w-e^{-it})^{-1}P_-$. The two points are $i$ and $-i$ at $t=\pi/2$ and coalesce at $-1$ at $t=\pi$. Both calculations used powers and inverses in the original operator algebras. [Expository]

**Definitions.** In a unital complex Banach algebra $A$ write $z1$ for the scalar image of $z$. The spectrum $\sigma_A(a)$ consists of the $z$ for which $z1-a$ has no two-sided inverse in $A$. In a complex $C^{\ast}$-algebra the adjoint is a conjugate-linear involution reversing multiplication and satisfying $\|a^\dagger a\|=\|a\|^2$. Self-adjoint means $a^\dagger=a$, skew-adjoint means $a^\dagger=-a$, and unitary means $u^\dagger u=uu^\dagger=1$.

**Lemma 1 (exponential and adjoint).** In a unital complex Banach algebra the series $\exp(x)=\sum_{n\ge0}x^n/n!$ converges. For $xy=yx$ it satisfies $\exp(x+y)=\exp(x)\exp(y)$. In a unital complex $C^{\ast}$-algebra $\exp(x)^\dagger=\exp(x^\dagger)$, and for self-adjoint $a$ and real $t$, $\exp(ita)$ is unitary. [Lean, read]

**Proof.** For $n\ge1$ the terms are bounded by $\|x\|^n/n!$, whose successive ratios tend to zero when $x\ne0$. The degree-zero term is $1$. The product of the two series is the sum of the double array of products, because the sum of their norms is bounded by the product of the two absolutely summable norm series. Regrouping by total degree $n$ is therefore valid. For commuting $x,y$ the degree-$n$ sum is $\sum_{k=0}^n x^k y^{n-k}/(k!(n-k)!)=(x+y)^n/n!$. Scalar exponentiation agrees with algebra exponentiation after sending $z$ to $z1$, by continuity of this map and termwise transport. The adjoint is isometric: $\|x\|^2=\|x^\dagger x\|\le\|x^\dagger\|\,\|x\|$ gives one inequality for $x\ne0$, and applying it to $x^\dagger$ gives the other. It therefore passes through the sum, fixes the real coefficients, and sends $(x^n)^\dagger$ to $(x^\dagger)^n$. For $x=ita$, we have $x^\dagger=-x$ and $x(-x)=(-x)x$. The product formula in both orders gives $\exp(-x)\exp(x)=\exp(x)\exp(-x)=\exp(0)=1$. $\square$

The pinned series is defined using rational coefficients in a multilinear power series. Restriction of scalars supplies the rational normed algebra. The addition proof uses the [absolute Cauchy product](#absolute-cauchy-products-in-a-banach-algebra) and the commuting binomial identity. [Mathlib exponential definition](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Normed/Algebra/Exponential.lean#L105-L166) · [Product and unitarity](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Normed/Algebra/Exponential.lean#L518-L543)

**Lemma 2 (the needed spectral inclusion).** In a unital complex Banach algebra, for every $b\in A$ and $\zeta\in\sigma_A(b)$, one has $e^\zeta\in\sigma_A(\exp b)$. [Lean, read]

**Proof.** Set $d=b-\zeta1$ and $Q=\sum_{n\ge0}d^n/(n+1)!$. For $n\ge1$ the norms are bounded by $\|d\|^n/n!$. Left and right multiplication by $d$ pass through the sum and give the same shifted series, so $\exp(d)-1=dQ=Qd$. Centrality of $\zeta1$ and the commuting product formula give
$$
 \exp(b)-e^\zeta1=(\exp(d)-1)e^\zeta1=dQ(e^\zeta1).
$$
If $r$ and $s$ commute and $rs$ is a unit, then $r$ commutes with $rs$ and its inverse, by multiplying the commuting equality by the inverse on both sides. Therefore $s(rs)^{-1}$ is both a left and a right inverse of $r$. Exchanging $r$ and $s$ also gives an inverse for $s$. In our factorization $e^\zeta1$ is a central unit with inverse $e^{-\zeta}1$. Invertibility of the exponential shift would give invertibility of $dQ$ and then of $d$, by commutation. Its negative $\zeta1-b$ would be invertible, contrary to $\zeta\in\sigma_A(b)$. $\square$

The pinned `spectrum.exp_mem_exp` states this inclusion over an `RCLike` scalar field. It uses the [two-sided difference factorization](#absolute-cauchy-products-in-a-banach-algebra), which bounds the shifted series for $n\ne0$ and moves each of left and right multiplication through the sum. The pinned proof then applies the commuting-unit equivalence twice. The desired direction takes a spectral point of $b$ to a spectral point of $\exp b$. [Mathlib exponential inclusion](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Normed/Algebra/Spectrum.lean#L369-L400) · [Commuting units](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Group/Commute/Units.lean#L57-L77)

**Lemma 3 (unitary spectral modulus).** For every unitary $u$ in a unital complex $C^{\ast}$-algebra and every $w\in\sigma_A(u)$, $|w|=1$. [Lean, read]

**Proof.** In the zero algebra the sole element is its own inverse since $1=0$, so the spectrum is empty. Otherwise the $C^{\ast}$-identity gives $\|1\|=\|1\|^2$, hence $\|1\|=1$. It follows that $\|u\|^2=\|u^\dagger u\|=1$. Also $u^{-1}=u^\dagger$ is unitary and has norm one. For any $y$ and $|\eta|>\|y\|$, the Neumann sum $\eta^{-1}\sum_{n\ge0}(y/\eta)^n$ inverts $\eta1-y$ by convergence and telescoping on both sides. It follows that $|w|\le1$. Since $u$ is invertible, $w\ne0$. The factorization
$$
 w^{-1}1-u^{-1}=-w^{-1}u^{-1}(w1-u)
$$
has a unit prefactor. Thus $w^{-1}\in\sigma_A(u^{-1})$, and the same upper bound gives $|w|^{-1}\le1$. Together the bounds give equality. $\square$

The pinned proof uses inversion of units to transport the spectral point and applies the norm bound to both the unitary and its inverse. [Mathlib unitary spectrum](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/CStarAlgebra/Spectrum.lean#L72-L95) · [Unitary norm](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/CStarAlgebra/Basic.lean#L228-L242) · [Spectral inversion](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Algebra/Spectrum/Basic.lean#L207-L225)

**Theorem (ambient self-adjoint spectral reality).** Let $A$ be any unital complex $C^{\ast}$-algebra and $a=a^\dagger$. For every $\lambda\in\sigma_A(a)$, $\operatorname{Im}\lambda=0$. More precisely, for every real $t$, $\exp(ita)$ is unitary and $e^{it\lambda}\in\sigma_A(\exp(ita))$ for every $\lambda\in\sigma_A(a)$. [Lean, read] [Expository]

**Proof.** For $t\ne0$, $(it\lambda)1-ita=(it)(\lambda1-a)$, and the scalar $it$ is a unit. Thus $it\lambda\in\sigma_A(ita)$, so Lemma 2 puts $e^{it\lambda}$ in $\sigma_A(\exp(ita))$. For $t=0$ we have $\exp(0)=1$, and $1\in\sigma_A(1)$ in a nonzero algebra since the shift is zero. In the zero algebra there is no $\lambda$ to transport. Lemmas 1 and 3 now give
$$
 1=|e^{it\lambda}|=e^{-t\,\operatorname{Im}\lambda}.
$$
Indeed $it\lambda=-t\,\operatorname{Im}\lambda+it\,\operatorname{Re}\lambda$, and for real $v$, the scalar $e^{iv}=\cos v+i\sin v$ has modulus one. The real exponential is strictly increasing and equals one at zero. Any single $t\ne0$ therefore gives $\operatorname{Im}\lambda=0$. The equation with $t=0$ alone allows every imaginary part. $\square$

The pinned `IsSelfAdjoint.mem_spectrum_eq_re` uses $t=1$. It packages $i$ as a scalar unit and concludes $z=(\operatorname{Re}z:\mathbb C)$, using equality of real and imaginary parts. The self-adjoint subtype wrapper applies that theorem to its stored witness. `IsSelfAdjoint.im_eq_zero_of_mem_spectrum` takes imaginary parts. [Mathlib spectral reality](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/CStarAlgebra/Spectrum.lean#L172-L194) · [Scalar modulus](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Complex/Trigonometric.lean#L983-L985)

**From real spectrum to the calculus.** `IsSelfAdjoint.isConnected_spectrum_compl` uses the imaginary-part conclusion to put the two open half-planes in the ambient resolvent. In each closed half-plane the corresponding part of the resolvent lies between the open half-plane and its closure, so it is connected. The two parts meet at a real point beyond the norm bound and their union is the resolvent. The [spectral permanence section](#spectral-permanence-by-propagation-of-the-resolvent) uses this conclusion for self-adjoint elements of a closed unital star subalgebra and then for both star squares of an arbitrary ambient unit. The resulting permanence theorem gives $\sigma_D(x)=\sigma_A(x)$ for all $x\in D$, where the right spectrum uses the inclusion into $A$. [Mathlib connectedness and permanence](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/CStarAlgebra/Spectrum.lean#L208-L255)

For a normal $a$, let $D$ be the closed unital star subalgebra generated by $a$, and $a_D$ the element $a$ in $D$. The complex continuous functional calculus consumes permanence three times.

1. At line 87, `characterSpaceToSpectrum` moves the value of a character on $a_D$ from $\sigma_D(a_D)$ to $\sigma_A(a)$.
2. At line 104, `bijective_characterSpaceToSpectrum` moves $z\in\sigma_A(a)$ into $\sigma_D(a_D)$. The character-space spectrum theorem in the commutative algebra $D$ then finds a character with value $z$.
3. At line 164, the complex normal calculus instance moves the ambient spectrum of a function's image into $D$. The calculus equivalence transports that spectrum to the function algebra, where it is the function's range.

The first two calls help identify the character space with the ambient spectrum. The third supplies the spectral mapping field of the complex normal calculus. The real self-adjoint instance at lines 183–186 uses the complex normal calculus and the real restriction of the quasispectrum. Its predicate equivalence has its own proof via the complex non-unital calculus. The exponential proof is upstream of all three permanence calls and requires only norm-convergent series, algebraic inverses and the $C^{\ast}$-identity. In particular the unitary norm computation uses $\|u\|^2=1$ as a numerical equality and requires no positive square root in the algebra. [Mathlib continuous calculus](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Basic.lean#L83-L186) · [Real restriction](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Instances.lean#L185-L220)

**Scope.** In $\mathcal B(H)$ the proof takes limits in the operator norm. Thus it applies on any complete complex Hilbert space regardless of separability. For a nonseparable instance take $H=\ell^2(J;L^2([0,1]))$ with $J$ uncountable. The copies of the constant unit vector in distinct coordinates form an uncountable orthonormal family. Applying $T$ on every coordinate gives a bounded self-adjoint operator. The inverse formulas off $[0,1]$ still have a uniform norm bound, and concentrating $v_n$ in one coordinate gives the same obstruction on the interval. Kernels of the shifts and their adjoints are still zero coordinate by coordinate, giving continuous spectrum. For $H=\{0\}$ the ambient algebra is the zero algebra.

Dropping self-adjointness while retaining normality already permits $a=i$ in $\mathbb C$, with spectrum $\{i\}$ and $\exp(ita)=e^{-t}$. For a nonnormal example let $C=iI+N$ with $N=\begin{pmatrix}0&1\\0&0\end{pmatrix}$. Then $C^\dagger C-CC^\dagger=N^\dagger N-NN^\dagger=\operatorname{diag}(-1,1)$, and $N^2=0$. Off $\lambda=i$ the inverse shift is $(\lambda-i)^{-1}I+(\lambda-i)^{-2}N$. At $i$ the shift has a kernel, so $\sigma(C)=\{i\}$. The series gives $\exp(itC)=e^{-t}(I+itN)$ with spectrum $\{e^{-t}\}$ by the same scalar-plus-nilpotent computation. The exponential inclusion still holds. Unitarity fails for $t\ne0$. The unshifted $N$ has real spectrum $\{0\}$, so reality alone permits nonnormal elements.

The $C^{\ast}$-identity has a separate role. With the maximum norm and involution $(z,w)^\dagger=(\bar w,\bar z)$, $\mathbb C^2$ is a unital Banach star algebra with isometric involution. Its self-adjoint element $(i,-i)$ has spectrum $\{i,-i\}$ by coordinatewise inversion. Its exponential $\exp(it(i,-i))=(e^{-t},e^t)$ is unitary for that involution, but the $C^{\ast}$-identity fails on $(1,0)$ and the unit-circle bound fails for $t\ne0$. [Expository]

Ovidiu Costin's course notes use analytic spectral mapping in the classical exponential argument. The proof here follows the one-sided series factorization in the pinned Mathlib. General holomorphic functional calculus and the reverse exponential inclusion lie beyond the scope of this reading. Teschl gives a separate Hilbert-space route through a nonreal resolvent estimate which also covers the bounded case. [Costin, *Class notes, Functional Analysis 7212*, 2020 course copy, Cor. 1.4.15 and Props. 2.3.9–2.3.10, pp. 15, 34–35](https://people.math.osu.edu/costin.9/7212-2020/FA1.pdf) · [Teschl, online edition of 12 February 2009, §2.4, Thm. 2.18, p. 77](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf) · [Source ledger](../sources/SOURCES.md#chapter-14-self-adjoint-spectral-reality)

#### Spectral permanence by propagation of the resolvent

**Motivation.** The continuous functional calculus for a normal element starts in the closed star algebra generated by that element. To index its functions by the ambient spectrum, we must know that inverses computed in the ambient algebra belong to the smaller algebra. For self-adjoint elements the geometry of the resolvent gives this directly. For a general element we apply the self-adjoint argument twice, to two products with its adjoint. [Expository]

**First calculation.** Let $m(t)=t$ on $[-1,1]$, let $H=L^2([-1,1],dt)$, and let $M_f$ denote multiplication by $f$. Take $A=\mathcal B(H)$ and $S=\{M_f:f\in C([-1,1],\mathbb C)\}$. The adjoint of $M_f$ is $M_{\bar f}$ by the integral inner product. The upper bound $\|M_f\|\le\|f\|_\infty$ follows by integrating $|fu|^2$. For every $\varepsilon>0$, a relative neighborhood of a maximizer of $|f|$ has positive measure and $|f|>\|f\|_\infty-\varepsilon$ there. Testing on its normalized indicator gives the reverse bound as $\varepsilon\downarrow 0$. Thus $S$ is closed by completeness of the uniform norm, and it shares the identity $M_1$ with $A$.

For $z\notin[-1,1]$ the inverse of $z1-M_m$ is $M_{(z-t)^{-1}}$ by pointwise multiplication. Its norm is $1/\operatorname{dist}(z,[-1,1])$. For any $s\in[-1,1]$, the sets $E_n=[-1,1]\cap(s-1/n,s+1/n)$ have positive measure. Their normalized indicators $u_n$ have $\|(s1-M_m)u_n\|\le 1/n$. A bounded inverse would imply a fixed positive lower bound. The kernel at $s$ is zero because a singleton has measure zero. The range is dense since its orthogonal complement is the kernel of the same self-adjoint operator, and it is proper since bounded bijections of Banach spaces have bounded inverses. Thus the entire interval is continuous spectrum in $A$, and the two spectra both equal $[-1,1]$.

The far-point expansion at $z=2$ is $r_2(t)=\sum_{j\ge0} t^j/2^{j+1}=(2-t)^{-1}$ with uniform convergence. Here $\|r_2\|_\infty=1$. At $z=3/2$ the local series has ratio bounded by $1/2$, and gives
$$
 r_{3/2}(t)=\sum_{j\ge0}2^{-j}(2-t)^{-j-1}=\frac{1}{3/2-t}.
$$
After terms $0$ through $N$ the exact remainder is $(2^{-1}r_2)^{N+1}r_{3/2}$. Its norm is $2^{-N}$, attained at $t=1$. [Expository]

**Second calculation.** In $A=M_3(\mathbb C)$ take the proper closed unital star subalgebra $S=M_2(\mathbb C)\oplus\mathbb C$ acting block diagonally. Use $b=T\oplus3$ with $T=\begin{pmatrix}1&1\\0&2\end{pmatrix}$. Write the adjoint as $b^\dagger$. The upper blocks of the two star squares and of their inverses are
$$
 P=T^\dagger T=\begin{pmatrix}1&1\\1&5\end{pmatrix},\qquad
 Q=TT^\dagger=\begin{pmatrix}2&2\\2&4\end{pmatrix},\qquad
 P^{-1}=\tfrac14\begin{pmatrix}5&-1\\-1&1\end{pmatrix},\qquad
 Q^{-1}=\tfrac14\begin{pmatrix}4&-2\\-2&2\end{pmatrix}.
$$
Both determinants are $4$, and the lower blocks are $9$ and $1/9$, respectively for each square and its inverse. In particular $P\ne Q$. Multiplying in the indicated order gives
$$
 P^{-1}T^\dagger
 =\tfrac14\begin{pmatrix}4&-2\\0&2\end{pmatrix}
 =T^\dagger Q^{-1}.
$$
Each formula gives lower block $1/3$ for the inverse of $b$. More generally, for $z\notin\{1,2,3\}$ the inverse of $z1-b$ in $S$ has upper block
$$
 \begin{pmatrix}
 (z-1)^{-1}&[(z-1)(z-2)]^{-1}\\
 0&(z-2)^{-1}
 \end{pmatrix}
$$
and lower block $(z-3)^{-1}$. Multiplying on either side gives the identity. At $z=1,2,3$ the determinant of the full matrix is zero. Hence both spectra equal $\{1,2,3\}$. [Expository]

**Definitions.** Let $A$ be a unital complex Banach algebra, and let $S\subseteq A$ be a norm-closed complex subalgebra containing $1_A$. Give $S$ the inherited norm and the same unit. For $D=S$ or $A$ and $a\in S$, write $\rho_D(a)=\{z\in\mathbb C:z1-a\text{ is invertible in }D\}$ and $\sigma_D(a)=\mathbb C\setminus\rho_D(a)$. Write $R_A(z)=(z1-a)^{-1}$ for $z\in\rho_A(a)$. An inverse in $S$ is an inverse in $A$, and an ambient inverse in $S$ is an inverse in $S$ because both multiplication identities hold in the inherited operations. In particular $\rho_S(a)\subseteq\rho_A(a)$. [Expository]

**Lemma (propagation on a connected set).** For every $a\in S$ and every nonempty connected subset $U\subseteq\rho_A(a)$, if $R_A(z_0)\in S$ for some $z_0\in U$, then $R_A(z)\in S$ for every $z\in U$. There is always such a starting point in any unbounded connected component of $\rho_A(a)$. In particular, if $\rho_A(a)$ is connected, then $\sigma_S(a)=\sigma_A(a)$. [Expository] [Lean, read]

**Proof.** If $A$ is the zero algebra, its zero is its unit, and the two resolvent sets are the whole plane. In the other cases, the geometric series $\sum_{j\ge0}h^j$ converges in $A$ whenever $\|h\|<1$. Multiplying the partial sum on either side by $1-h$ gives $1-h^{N+1}$, which tends to $1$. For $z_0\in\rho_A(a)$ put $r=R_A(z_0)$. Factor $z1-a=(z_0 1-a)(1+(z-z_0)r)$. If $q=|z-z_0|\,\|r\|<1$, the series gives
$$
 R_A(z)=\sum_{j\ge0}[-(z-z_0)]^j r^{j+1},
 \qquad
 \|R_A(z)-r\|\le\|r\|\frac{q}{1-q}.
$$
This proves both openness of $\rho_A(a)$ and continuity of the ambient inverse on it. If $r\in S$, every partial sum belongs to $S$. The sum also belongs to $S$ by norm-closedness, proving that $G=\{z\in U:R_A(z)\in S\}$ is relatively open. It is relatively closed by continuity and norm-closedness. If both $G$ and $U\setminus G$ were nonempty, they would give a separation of $U$. Thus a single point of $G$ gives $G=U$.

For any $|z|>\|a\|$, use $R_A(z)=z^{-1}\sum_{j\ge0}(a/z)^j$. Its partial sums lie in $S$, so this is a point of $\rho_S(a)$ by closedness. The exterior disk is nonempty and connected and every unbounded component meets it. A connected ambient resolvent therefore has a starting point and agrees with $\rho_S(a)$. In the plane the exterior disk also shows that there is exactly one unbounded component. The propagation argument gives the more precise statement that $\sigma_S(a)$ is $\sigma_A(a)$ together with some whole bounded components of $\rho_A(a)$. A bounded component also admits propagation whenever it has its own starting point. $\square$

**Theorem (closed unital star subalgebras).** Let $A$ be a unital complex $C^{\ast}$-algebra and let $S$ be a norm-closed complex subalgebra containing $1_A$ and stable under the adjoint. For every $a\in S$, $\sigma_S(a)=\sigma_A(a)$. In fact, for every $b\in S$ which is invertible in $A$, its ambient inverse lies in $S$. [Expository] [Lean, read]

**Proof.** First let $x=x^\dagger\in S$. The [ambient real-spectrum theorem](#why-self-adjoint-elements-have-real-spectrum) for self-adjoint elements in $A$ gives $\sigma_A(x)\subseteq\mathbb R$. For the source of this input, the unitary exponential of $ix$ puts $\exp(iz)$ on the unit circle for $z\in\sigma_A(x)$, so $\exp(-\operatorname{Im}z)=1$. The far-point estimate bounds the spectrum by $\|x\|$. Pick a real $r>\|x\|$. Every nonreal point can travel horizontally at its own height to real part $r$, then vertically to $r$. Every real point of the resolvent can first travel vertically into the upper half-plane. These paths prove connectedness and the propagation lemma gives spectral equality for $x$.

Now take $b\in S$ invertible in $A$. Its adjoint is invertible in $A$ with inverse $(b^{-1})^\dagger$. Therefore both $p=b^\dagger b$ and $q=bb^\dagger$ are invertible in $A$. They belong to $S$ by adjoint stability and multiplication, and each equals its own adjoint. Since $0\notin\sigma_A(p)\cup\sigma_A(q)$, the self-adjoint case yields $0\notin\sigma_S(p)\cup\sigma_S(q)$. Here exclusion of zero is equivalent to invertibility, since $0\cdot1-x=-x$. Thus $p^{-1},q^{-1}\in S$. The elements
$$
 L=p^{-1}b^\dagger,\qquad R=b^\dagger q^{-1}
$$
lie in $S$ and satisfy $Lb=1$ and $bR=1$. Associativity gives $L=L(bR)=(Lb)R=R$, hence $b^{-1}=L=R$. Applying this result to $b=z1-a$ for each $z\in\mathbb C$ gives equality of resolvent sets and therefore of spectra. $\square$

**Deleting closedness.** In $C([0,1],\mathbb C)$ with the uniform norm let $S=\mathbb C[t]$ restricted to $[0,1]$. It is a unital star subalgebra under complex conjugation. For every $z\in\mathbb C$, a polynomial $p$ satisfying $(z-t)p(t)=1$ on $[0,1]$ would satisfy the identity as polynomials by the infinite number of zeros of their difference. Evaluating at $t=z$ gives $0=1$. Thus $\sigma_S(t)=\mathbb C$, whereas $\sigma_A(t)=[0,1]$ by pointwise inversion and evaluation. The partial sums at $z=2$ converge uniformly to $(2-t)^{-1}$, proving the failure of closedness and exhibiting the failed starting point for subalgebra inversion.

**Deleting adjoint stability.** In $C(\mathbb T)$ let $u(w)=w$ and let $S$ be the uniform closure of the complex polynomials in $u$. This is a closed unital subalgebra. The bounded functional
$$
 F(f)=\frac1{2\pi}\int_0^{2\pi} f(e^{i\theta})e^{i\theta}\,d\theta
$$
vanishes on $S$ because it vanishes on every nonnegative power of $u$. But $F(\bar u)=1$, so $u^{-1}=\bar u\notin S$. In fact for $|z|<1$ the ambient inverse is $-(\sum_{k\ge0}z^k u^{-k-1})$, uniformly convergent, and $F$ of that inverse is $-1$. For $|z|>1$ the exterior Neumann series belongs to $S$. At $|z|=1$ point evaluation excludes invertibility in $A$. Consequently $\sigma_A(u)=\mathbb T$ and $\sigma_S(u)=\{z:|z|\le1\}$. The interior is exactly the bounded component on which no starting inverse exists. [Expository]

**Source notes.** The pinned Banach-algebra proof uses the same limit mechanism in a different order. The helper `Subalgebra.isUnit_of_isUnit_val_of_eventually` takes a nontrivial filter converging to a candidate unit, transports the inverse limit into the ambient ring, and uses eventual membership and closedness. Applied to the closure of the smaller resolvent, it puts the boundary of the smaller spectrum inside the ambient spectrum. Combining this with spectral inclusion gives boundary inclusion. The difference $\sigma_S(a)\setminus\sigma_A(a)$ is then open because its points are interior to the smaller spectrum, and closed relative to $\rho_A(a)$ because the smaller spectrum is closed. The source establishes relative closedness by bounding the frontier of the difference by the ambient spectral frontier. Its clopen component lemma shows that each component meeting the difference lies entirely inside it. Such a component is bounded by the smaller spectrum. If the complement is preconnected, any difference point would make the entire complement bounded, contradicting unboundedness of the scalar field together with boundedness of the ambient spectrum. [Lean, read] [Mathlib Banach-algebra spectrum, lines 483–603](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Normed/Algebra/Spectrum.lean#L483-L603)

The $C^{\ast}$ proof obtains real spectrum first, then joins the upper and lower portions of the complement using a real point outside the bounded spectrum. Lines 238–240 apply the connected-complement result to each self-adjoint subtype element after mapping it into $A$. Lines 236–247 transfer exclusion of zero for both star squares and construct the two inverses in the order displayed above. Lines 249–255 apply the resulting unit equivalence to every scalar shift. [Lean, read] [Mathlib C-star spectrum, lines 172–255](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/CStarAlgebra/Spectrum.lean#L172-L255)

The normal functional-calculus consumer invokes permanence in both directions to identify character values on the closed generated algebra with the ambient spectrum. It invokes it again to transport the spectrum of a calculus output along the inclusion, giving the range of the function as its spectrum. The adjacent [continuous functional calculus and positive root section](#continuous-functional-calculus-and-the-positive-square-root) gives the subsequent construction and the separate operator trace-norm application. [Lean, read] [Mathlib continuous functional calculus, lines 78–117 and 149–166](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Basic.lean#L78-L166)

Teschl's operator treatment gives the local resolvent expansion and the expansion outside the norm disk in §2.4, pp. 75–76, equations (2.81)–(2.87) and Theorem 2.15. For bounded everywhere-defined operators his assumption of a closed operator holds, and his convention $(A-z)^{-1}$ differs by a sign from $(z1-A)^{-1}$. The Banach subalgebra and adjoint steps above follow the pinned Mathlib route. [Teschl, Mathematical Methods in Quantum Mechanics, online version of 2009-02-12](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf)

#### Continuous functional calculus and the positive square root

**Motivation.** The diagonal in the trace norm is the diagonal of $|T|=(T^\dagger T)^{1/2}$. Its definition starts with an arbitrary bounded operator $T$ on a complex Hilbert space. The square root must therefore exist before any trace-class or compactness condition is imposed. To understand what replaces the sum over eigenspaces, first compute two calculi directly.

**Example (a noncompact multiplication operator).** Take $H=L^2([1,2],dt)$ and $(Au)(t)=t^2u(t)$. Its form is $\int_1^2 t^2|u(t)|^2\,dt\ge0$. For $z\notin[1,4]$, multiplication by $(z-t^2)^{-1}$ inverts $zI-A$, with norm at most $1/\operatorname{dist}(z,[1,4])$. For $s\in[1,4]$ the sets $E_n=\{t\in[1,2]:|t^2-s|<1/n\}$ have positive measure, even at the endpoints. The vectors $u_n=1_{E_n}/\sqrt{|E_n|}$ have norm one and $\|(A-sI)u_n\|\le1/n$. A bounded inverse would give a positive uniform lower bound. Hence $\sigma(A)=[1,4]$. Each level set of $t^2$ has measure zero, so $A$ has no eigenvectors. The normalized indicators of the disjoint intervals $(1+2^{-j-1},1+2^{-j})$, $j\ge0$, have orthogonal images of norm at least one. This excludes compactness.

For every $f\in C([1,4],\mathbb R)$ the calculus is
$$
 (f(A)u)(t)=f(t^2)u(t).
$$
Addition, multiplication, the unit and evaluation of the coordinate function follow pointwise. The upper norm bound is $\max_{s\in[1,4]}|f(s)|$. At a maximizer $s$, the same $u_n$ yield the lower bound by uniform continuity, since $|f(t^2)|$ differs from $|f(s)|$ by at most the modulus of continuity at $1/n$. This is a continuous homomorphism sending the coordinate to $A$, so the uniqueness proved below identifies it. In particular $A^{1/2}u=tu$. Its form is $\int_1^2 t|u(t)|^2\,dt$, its square multiplies by $t^2$, and its norm is $2$. On the unit vector $u(t)=1$, the form of $A$ and the squared norm of $A^{1/2}u$ both equal $\int_1^2 t^2\,dt=7/3$. For $f(s)=1/(1+s)$ the calculus multiplies by $1/(1+t^2)$ and has norm $1/2$.

**Example (a matrix in its original coordinates).** In $\mathbb C^2$ set $v=(3,4)^\mathsf{T}/5$, $w=(-4,3)^\mathsf{T}/5$, $P=vv^\dagger$, $Q=ww^\dagger$. The vectors have norm one and inner product zero. Thus $P^2=P$, $Q^2=Q$, $PQ=QP=0$ and $P+Q=I$. Set
$$
 A=4P+16Q=\frac1{25}\begin{pmatrix}292&-144\\-144&208\end{pmatrix}.
$$
Its form is $4|v^\dagger x|^2+16|w^\dagger x|^2$. At $4$ and $16$ the shift is singular on $v$ and $w$ respectively, and otherwise its inverse is $(z-4)^{-1}P+(z-16)^{-1}Q$. Thus the spectrum is $\{4,16\}$. For **every** real function on this set the interpolation polynomial is $p(s)=((16-s)f(4)+(s-4)f(16))/12$. Hence
$$
 f(A)=f(4)P+f(16)Q
 =\frac1{25}\begin{pmatrix}
 9f(4)+16f(16)&12(f(4)-f(16))\\
 12(f(4)-f(16))&16f(4)+9f(16)
 \end{pmatrix}.
$$
Its norm is $\max(|f(4)|,|f(16)|)$ by the orthogonal splitting. For $f=\sqrt{\cdot}$ this gives $B=2P+4Q=\frac1{25}\begin{pmatrix}82&-24\\-24&68\end{pmatrix}$. Its form is $2|v^\dagger x|^2+4|w^\dagger x|^2$, its square is $4P+16Q$ and its norm is $4$. For $f(s)=1/(1+s)$, the answer is $P/5+Q/17$, the inverse of $5P+17Q$.

**Definitions.** Write $\mathcal B(H)$ for the bounded complex-linear endomorphisms of a complete complex inner-product space with operator norm and adjoint. The inner product is conjugate-linear in the first slot. The complex spectrum consists of the $z$ for which $zI-A$ lacks a bounded two-sided inverse. A bounded operator is positive when its form is real and nonnegative on every vector. Reality of the form implies self-adjointness by polarization. On $H=\{0\}$ the identity is zero, the spectrum is empty and the continuous-function algebra on it is the zero algebra, with norm zero.

**Lemma (the spectral input).** For $H\ne\{0\}$ and $A=A^\dagger$, the spectrum $K=\sigma(A)$ is a nonempty compact subset of $\mathbb R$. If $A\ge0$, it lies in $[0,\|A\|]$. Every real polynomial $p$ satisfies
$$
 \|p(A)\|=\max_{s\in K}|p(s)|.
$$

**Proof.** Compactness and nonemptiness are the usual complex unital Banach-algebra spectrum theorem, applied to the nonzero algebra $\mathcal B(H)$. For any operator $S$ with $\|Sx\|\ge c\|x\|$ for some $c>0$, completeness gives closed range: convergence of $Sx_j$ forces $(x_j)$ to be Cauchy. If $S^\dagger$ has zero kernel, $\operatorname{ran}(S)^\perp=\ker S^\dagger$ gives density. In that case $S$ is bijective and the same lower bound makes its inverse bounded. For $S=A-zI$ with $\operatorname{Im}z\ne0$, the imaginary part of the diagonal form gives the bound with $c=|\operatorname{Im}z|$, by Cauchy–Schwarz. The bound also holds for $S^\dagger=A-\bar zI$. For positive $A$ and real $z<0$, the form of $S$ is at least $(-z)\|x\|^2$, and $S=S^\dagger$, giving the same conclusion. The spectrum bound by $\|A\|$ follows from the Neumann series.

For polynomial spectral mapping, factor $p(s)-z$ over $\mathbb C$. A nonconstant polynomial gives a nonzero scalar times a product of commuting factors $A-s_jI$. Their product is invertible exactly when every factor is invertible. Indeed each factor commutes with the product and its inverse, and multiplying the other factors by that inverse gives its own two-sided inverse. A constant polynomial acts by the constant times $I$, so its spectrum is the singleton with that value. Thus $\sigma(p(A))=p(K)$. For $D=D^\dagger$, the C*-identity gives $\|D^2\|=\|D\|^2$ and iteration gives $\|D^{2^j}\|=\|D\|^{2^j}$. The Banach-algebra spectral radius formula along these powers gives $r(D)=\|D\|$. Apply it to the self-adjoint $D=p(A)$ to obtain the asserted norm. The C*-identity on $\mathcal B(H)$ follows from $\|D^\dagger D\|\le\|D\|^2$ and $\|Dx\|^2=\langle x,D^\dagger Dx\rangle\le\|D^\dagger D\|$ on unit vectors. [Expository]

<a id="positive-square-root-production"></a>

**Theorem (bounded self-adjoint calculus).** For every complex Hilbert space $H$ and every bounded self-adjoint $A$, there is a unique continuous unital real-algebra homomorphism
$$
 \Phi_A:C(\sigma(A),\mathbb R)\longrightarrow\mathcal B(H),
 \qquad \Phi_A(s\mapsto s)=A .
$$
It is isometric, has self-adjoint values, and sends nonnegative functions to positive operators. If $A\ge0$, $B=\Phi_A(s\mapsto\sqrt{s})$ is the unique bounded positive operator with $B^2=A$. There is no compactness or separability assumption.

**Proof.** The zero space has just the zero map between zero algebras. Otherwise the lemma makes polynomial evaluation well defined on restrictions to $K$, because equality on $K$ implies zero operator norm for the difference. The real Stone–Weierstrass theorem applies on $K$: the real polynomial restrictions contain the constants and the coordinate separates distinct points. For $f\in C(K,\mathbb R)$ choose real polynomials $p_n$ with $\|p_n-f\|_\infty\to0$. The lemma gives $\|p_n(A)-p_m(A)\|=\|p_n-p_m\|_\infty$. The sequence converges in $\mathcal B(H)$, which is complete by pointwise completeness of $H$ and the uniform operator norm estimate on differences. The same equality applied to two approximations makes the limit independent of the sequence. Addition, real scalars and products pass to the limit by uniform convergence on $K$ and continuity of the operator algebra operations. The unit and coordinate are preserved by constant approximating sequences of polynomials. Norm equality passes to the limit, as does self-adjointness by continuity of adjoint. Any other continuous unital real-algebra homomorphism agreeing on the coordinate agrees on polynomials and then on all $f$.

If $f\ge0$ on $K$, the function $h=\sqrt f$ is continuous. Multiplicativity and self-adjointness give $\Phi_A(f)=\Phi_A(h)^\dagger\Phi_A(h)$, which is positive by its form. For $A\ge0$ the spectral exclusion in the lemma is what permits the scalar function $\sqrt s$ with pointwise square $s$ on all of $K$. Evaluating it gives a positive $B$ and $B^2=\Phi_A(s\mapsto s)=A$. For uniqueness, if $S\ge0$ and $S^2=A$, apply the calculus just constructed for $S$. Polynomial spectral mapping gives $\sigma(A)=\{s^2:s\in\sigma(S)\}$. The map $f\mapsto\Phi_S(s\mapsto f(s^2))$ is a continuous unital real-algebra homomorphism sending the coordinate to $A$. Uniqueness of the calculus identifies it with $\Phi_A$. Its value on the square root is $\Phi_S(s\mapsto s)=S$, since $\sigma(S)\subset[0,\infty)$. Thus $S=B$. [Expository]

**Ambient representatives.** For the calculus just constructed, [norm-preserving Tietze extension](14-norm-preserving-tietze-extension.md) supplies bounded continuous representatives on the real line of every continuous real function on the spectrum. Restriction gives the same operator for any two representatives that agree on the spectrum. [Expository]

**The pinned production.** At the A2 pin, Mathlib gives $\mathcal B(H)$ its complex C*-algebra instance in `CStarAlgebra/ContinuousLinearMap.lean:20–21`. The [spectral permanence theorem](#spectral-permanence-by-propagation-of-the-resolvent) enters the pinned unital complex producer, which is `continuousFunctionalCalculus` in `ContinuousFunctionalCalculus/Basic.lean:129–137`. For a normal $a$ in a unital complex C*-algebra, let $D$ be the closed unital star subalgebra generated by $a$. Normality makes $D$ commutative. Spectral permanence identifies the spectrum in $D$ with the ambient spectrum. Evaluating a character at $a$ gives a continuous bijection from the character space of $D$ onto that spectrum. Agreement at $a$ implies agreement on the generated star algebra, then on its closure. Surjectivity uses a maximal ideal containing the nonunit shift and the character obtained from its quotient. Compactness of the character space and the Hausdorff property of the spectrum turn the bijection into a homeomorphism.

The Gelfand transform on $D$ sends $d$ to the function $\chi\mapsto\chi(d)$. Its norm equality uses spectral preservation on $d^\dagger d$, the spectral-radius formula on self-adjoint elements and the C*-identity. Completeness of $D$ makes its isometric image closed. Its image is a unital star subalgebra separating characters, so complex Stone–Weierstrass makes it the entire continuous-function algebra. Precompose functions on the spectrum by evaluation at $a$ on the character space and apply the inverse Gelfand transform. This is the actual producer. The coordinate maps to $a$, and taking the spectrum of a function in the continuous-function algebra gives its range. The polynomial proof above gives the same real calculus by uniqueness. In the formal producer, Stone–Weierstrass provides surjectivity of the Gelfand transform and also supplies density in the uniqueness and non-unital arguments. [Sources](../sources/SOURCES.md#chapter-14-continuous-functional-calculus)

**From the complex map to the root.** The real unital and non-unital instances restrict scalars along the real-part identification of the self-adjoint (quasi)spectrum. In `Instances.lean:190–238` the predicate equivalence uses the complex non-unital map: the coordinate equals its pointwise conjugate on the quasispectrum precisely when $a=a^\dagger$, by injectivity, preservation of star, and preservation of the coordinate. The restricted homomorphism pulls a real function back along the spectral homeomorphism and includes its values in $\mathbb C$ before evaluation. The complex non-unital supplier in Basic.lean evaluates in the unitization, with functions vanishing at zero. Its image lands in the closed kernel of the scalar projection by density of the non-unital star algebra generated by the coordinate, since the coordinate maps into that kernel. For an already unital algebra, the library also gives a comparison with the unital calculus by restricting vanishing-at-zero functions from the quasispectrum to the spectrum.

For operators, the Loewner form supplies real spectral nonnegativity independently by the negative-shift estimate. In `StarOrder.lean:34–80` the real calculus then supplies a self-adjoint square root of a self-adjoint element with nonnegative quasispectrum. For the difference of a Loewner-ordered pair this writes the difference as a star square. Conversely star squares have nonnegative form, and so do their finite sums. This establishes the operator `StarOrderedRing` instance. The nonnegative-real calculus now restricts the real calculus to $\mathbb R_{\ge0}$, using the equivalence between nonnegativity and being self-adjoint with nonnegative quasispectrum. The reverse implication in that equivalence uses the already constructed real square. In a unital algebra the quasispectrum adds zero to the spectrum. The non-unital scalar square root is continuous there and vanishes at zero. Its image is nonnegative by the predicate of the calculus, and its square gives the coordinate because the quasispectrum is nonnegative. Therefore the non-unital `CFC.sqrt` is a bounded positive square root of the same input. The inherited `CFC.sqrt_unique` identifies any candidate from the theorem with this root using precisely $B^2=A$ and $0\le B$. [Sources](../sources/SOURCES.md#chapter-14-continuous-functional-calculus)

**Hypothesis boundaries.** A bounded self-adjoint $S$ satisfies $\langle x,S^2x\rangle=\|Sx\|^2$. Thus a bounded operator admits a self-adjoint square root exactly when it is positive, and the positive square root is unique. On $\mathbb C$, $-I$ is self-adjoint and has real continuous calculus, but its negative spectrum precludes every self-adjoint square root. It has the complex root $iI$. Even for $I$, the square identity alone allows both $I$ and $-I$ as self-adjoint roots. Dropping self-adjointness of the input also destroys the asserted self-adjoint-valued calculus, since its coordinate must map to that input. The normal matrix $\operatorname{diag}(1,i)$ has complex calculus and nonreal spectrum. For the nonnormal matrix $N=\begin{pmatrix}0&1\\0&0\end{pmatrix}$ the complex spectrum is $\{0\}$, as $N^2=0$ and $zI-N$ has inverse $I/z+N/z^2$ for $z\ne0$. The coordinate on this singleton is zero, so even a complex linear calculus on functions of the spectrum sending the coordinate to $N$ is impossible. In fact $N$ has no matrix square root: if $X^2=N$ then $X$ commutes with $N$, so $X=\begin{pmatrix}a&b\\0&a\end{pmatrix}$, and $a^2=0$ forces $2ab=0$, contradicting the upper-right entry of $N$. [Expository]

<a id="positive-root-consumer-traceclass"></a>

**Trace-class use.** The [bounded positive root construction](#positive-square-root-production) applies before the extended sums are formed. For arbitrary bounded $T$, $T^\dagger T\ge0$, so the construction first gives $|T|$ and then $R=|T|^{1/2}$. The input to the diagonal identity is a bounded $A\ge0$ and a vector $x$. Its output is $\langle x,Ax\rangle=\|A^{1/2}x\|^2$, from self-adjointness and the square identity. Taking $A=|T|$ permits the extended-sum identity $\|T\|_1=\|R\|_2^2$ and its arbitrary-Hilbert-basis version before assuming either side finite. Finiteness is an additional hypothesis for the Hilbert–Schmidt factors extracted by `IsTraceClass.exists_comp`. Here the root construction supplies the factor and the square identity. The result on Masullo's strip remains [Open]. [Sources](../sources/SOURCES.md#chapter-14-continuous-functional-calculus)

#### The spectral decomposition of a positive compact operator

**Motivation.** The [trace-norm identity](#positive-root-consumer-traceclass) adds the diagonal of the modulus in a Hilbert basis. For a positive compact operator a basis of eigenvectors lets us compute that diagonal, including its multiplicities, even when the ambient Hilbert space is nonseparable. The same decomposition constructs the positive square root by finite-rank approximation. [Expository]

**Infinite-rank example.** Take $H=\ell^2(I)$ for an uncountable set $I$ with distinct marked points $i_1,i_2,\ldots$. Here the squared norm is the supremum of finite coordinate sums. The unit coordinate vectors have mutual distance $\sqrt{2}$, so $H$ is nonseparable. Set $Ae_{i_n}=4^{-n}e_{i_n}$ for $n\ge1$ and set $Ae_i=0$ on the remaining coordinates. The quadratic form is $\sum_{n\ge1}4^{-n}|x_{i_n}|^2$, and $\|Ax\|\le\|x\|/4$ with equality at $e_{i_1}$. If $A_N$ keeps the first $N$ entries, the same coordinate bound, with equality at $e_{i_{N+1}}$, gives $\|A-A_N\|=4^{-(N+1)}$. Thus $A$ is positive and compact. Its kernel consists of vectors with all marked coordinates zero. Each positive eigenspace is $\mathbb C e_{i_n}$ and the spectrum is $\{0\}\cup\{4^{-n}:n\ge1\}$. Indeed each listed point is an eigenvalue and, for $z$ outside the closed set, the reciprocal entries of $zI-A$ are bounded by the inverse distance to the set. The root $B$ has entries $2^{-n}$ and zero elsewhere, so $B^2=A$, $\|B\|=1/2$ and the root truncation error is $2^{-(N+1)}$. The trace contract below gives
$$
 \operatorname{tr}A=\|A\|_1=\sum_{n\ge1}4^{-n}=\frac13,\qquad
 \operatorname{tr}B=\sum_{n\ge1}2^{-n}=1,\qquad \|B\|_2^2=\frac13 .
$$
The finite sums through $N$ are $(1-4^{-N})/3$ and $1-2^{-N}$. [Expository]

**Finite-rank example.** On the same space choose three coordinate vectors $e_1,e_2,e_3$, and put $u=(e_1+e_2)/\sqrt{2}$, $v=(e_1-e_2)/\sqrt{2}$, $w=e_3$. With $P_hx=h\langle h,x\rangle$ for a unit $h$ and the inner product linear in the second slot, set $A=9P_u+P_v+P_w$. The projections are mutually orthogonal, so $A$ is positive, compact of rank three, and has norm $9$. The eigenspaces for $9$ and $1$ are $\mathbb C u$ and $\mathbb C v\oplus\mathbb C w$. Its kernel is the complement of the three marked coordinates. Its spectrum is $\{0,1,9\}$, since off this set the three orthogonal blocks have bounded reciprocal multipliers $1/z,1/(z-1),1/(z-9)$. The operator $B=3P_u+P_v+P_w$ is positive and squares to $A$. In the original coordinates their matrices on the marked subspace are
$$
 A=\begin{pmatrix}5&4&0\\4&5&0\\0&0&1\end{pmatrix},
 \qquad B=\begin{pmatrix}2&1&0\\1&2&0\\0&0&1\end{pmatrix}.
$$
Both vanish on its complement. The two bases give $\operatorname{tr}A=5+5+1=9+1+1=11$ and $\operatorname{tr}B=2+2+1=3+1+1=5$. The coordinate columns of $B$ give $\|B\|_2^2=5+5+1=11$. [Expository]

**Definitions.** Let $H$ be any complex Hilbert space, allowing dimension zero. A bounded operator $A$ is positive if $\langle x,Ax\rangle$ is real and nonnegative for all $x$. Polarization gives $A=A^\dagger$. A compact operator sends the closed unit ball to a set with compact closure. Write $E_z=\ker(A-zI)$ and let $\sigma(A)$ consist of the complex $z$ for which $zI-A$ lacks a bounded two-sided inverse. On the zero space this spectrum is empty.

**Lemma (positive extremum).** On a nonzero complex Hilbert space a bounded positive $A$ satisfies $m:=\sup_{\|x\|=1}\langle x,Ax\rangle=\|A\|$. If $A$ is compact and $m>0$, there is a unit vector $u$ with $Au=mu$.

**Proof.** For $b(x,y)=\langle x,Ay\rangle$, positivity gives $|b(x,y)|^2\le b(x,x)b(y,y)$. If $b(y,y)>0$, evaluate the quadratic form at $x-b(y,x)y/b(y,y)$. If $b(y,y)=0$, positivity at $x+ty$ for every complex $t$ forces the linear term to vanish. Thus $|\langle y,Ax\rangle|\le m$ for unit $x,y$, giving $\|A\|\le m$ by taking both suprema. The converse follows by Hilbert space Cauchy–Schwarz. Choose unit $x_j$ with $\langle x_j,Ax_j\rangle\to m$. Since $\|Ax_j\|\le m$,
$$
 \|(A-mI)x_j\|^2\le 2m(m-\langle x_j,Ax_j\rangle)\longrightarrow0 .
$$
Compactness gives a subsequence with $Ax_j$ convergent in norm. The vanishing residual and $m>0$ then give convergence of $x_j$ on the same subsequence. Its limit has norm one and eigenvalue $m$. [Expository]

**Lemma (orthogonal complements and finite thresholds).** For a bounded self-adjoint operator, the orthogonal complement of every closed invariant subspace $M$ is invariant. For a positive compact $A$, for each $\epsilon>0$ the sum of the dimensions of the eigenspaces with eigenvalues at least $\epsilon$ is finite.

**Proof.** For $y\in M$ and $x\perp M$, $\langle y,Ax\rangle=\langle Ay,x\rangle=0$. Each eigenspace is closed. For an eigenvector $x\ne0$, the equation $\langle x,Ax\rangle=z\|x\|^2$ forces $z$ real and nonnegative. If $x\in E_\lambda$ and $y\in E_\mu$, self-adjointness gives $(\lambda-\mu)\langle x,y\rangle=0$. If the threshold family has infinitely many distinct eigenvalues, choose a unit vector from each of countably many different eigenspaces. If it has finitely many values and infinite total dimension, choose an infinite orthonormal sequence in one eigenspace by successive orthogonalization. In both cases the resulting sequence $(u_j)$ has $Au_j=\lambda_j u_j$ with $\lambda_j\ge\epsilon$, so for $j\ne k$ the squared distance of the images is $\lambda_j^2+\lambda_k^2\ge 2\epsilon^2$. This contradicts compactness. In particular every nonzero eigenspace has finite dimension. [Expository]

**Theorem (positive compact spectral decomposition).** For every complex Hilbert space $H$ and bounded positive compact $A:H\to H$, set $\Lambda=\{\lambda>0:E_\lambda\ne\{0\}\}$. Then $\sigma(A)\setminus\{0\}=\Lambda$, which is at most countable. For every $\epsilon>0$ only finitely many eigenvalues are at least $\epsilon$, counting multiplicities. Every infinite sequence of distinct eigenvalues in $\Lambda$ converges to zero, as does an infinite enumeration with each value repeated its multiplicity. There is an orthogonal decomposition
$$
 H=\ker A\oplus\widehat{\bigoplus}_{\lambda\in\Lambda} E_\lambda .
$$
The hat denotes completion of the algebraic orthogonal sum. Writing $P_\lambda$ for orthogonal projection onto $E_\lambda$, one has
$$
 A=\sum_{\lambda\in\Lambda}\lambda P_\lambda,\qquad
 A^{1/2}=\sum_{\lambda\in\Lambda}\sqrt{\lambda}\, P_\lambda .
$$
Both sums converge in operator norm over finite subsets. The second sum gives the unique bounded positive square root, which is compact. Both operators vanish on $\ker A$. Empty sums give zero.

**Proof.** Let $M$ be the closed span of $\ker A$ and all positive eigenspaces. Boundedness and invariance of the generating subspaces give invariance of $M$. The restriction to $M^\perp$ is positive and compact, since the orthogonal complement is invariant and closed and limits of its images stay inside it. A nonzero restriction produces a positive-eigenvalue unit vector by the extremum lemma. This vector would belong to $M$ and $M^\perp$. Hence the restriction vanishes and $M^\perp\subseteq\ker A\subseteq M$. Therefore $M=H$ by the projection theorem, and the orthogonality lemma gives the decomposition.

The union of the finite threshold sets for $\epsilon=1/n$, $n\ge1$, is $\Lambda$. The finite total dimensions at each threshold give the asserted convergence both for distinct values and with multiplicities. In the decomposition the squared norm of $x=x_0+\sum_\lambda x_\lambda$ is $\|x_0\|^2+\sum_\lambda\|x_\lambda\|^2$. Any bounded diagonal coefficient family on the positive blocks defines a bounded operator, zero on the kernel, with norm equal to the supremum of the absolute coefficients. This follows from the norm identity and testing on unit vectors in individual blocks. In particular, the truncation errors on a finite subset $F$ for the two series are $\sup_{\lambda\notin F}\lambda$ and $\sup_{\lambda\notin F}\sqrt{\lambda}$, with zero for an empty tail. Threshold finiteness gives norm convergence, and $A$ agrees with its series by continuity from finite sums. Each truncation has finite rank. Norm limits of finite-rank operators are compact: their unit ball images admit finite covers by arbitrarily small balls using a sufficiently close truncation, and the ambient space is complete.

Fix a complex $z\ne0$ outside $\Lambda$. For $\lambda<|z|/2$, $|z-\lambda|\ge|z|/2$. Only finitely many $\lambda$ remain, each at positive distance from $z$. Hence the coefficients $(z-\lambda)^{-1}$ on $E_\lambda$ and $z^{-1}$ on $\ker A$ give a bounded two-sided inverse. A nonzero eigenvalue itself precludes injectivity. Moreover, $0\in\sigma(A)$ exactly when $\ker A\ne\{0\}$ or $\Lambda$ is infinite. An infinite $\Lambda$ gives unit eigenvectors with images tending to zero, which precludes a bounded inverse. With zero kernel and finitely many positive blocks, the reciprocal coefficients give an inverse, including the vacuous inverse on the zero space.

In a nonseparable $H$, the positive blocks span a separable subspace, so the kernel accounts for nonseparability.

Let $B$ be the second sum. Its quadratic form is $\sum_\lambda\sqrt{\lambda}\|x_\lambda\|^2$, and the orthogonal projection identities give $B^2=A$. If a bounded positive $S$ satisfies $S^2=A$, it commutes with $A$, hence preserves each block. On the kernel $\|Sx\|^2=\langle x,S^2x\rangle=0$. On $E_\lambda$ the product $(S+\sqrt{\lambda}I)(S-\sqrt{\lambda}I)$ is zero. The first factor is injective there, since $\langle x,(S+\sqrt{\lambda}I)x\rangle\ge\sqrt{\lambda}\|x\|^2$. Thus $S=\sqrt{\lambda}I$ on that block and $S=B$ on the whole space. [Expository]

<a id="positive-root-consumer-compact-spectrum"></a>

**Agreement with the formal square root and trace.** On bounded operators over a complete complex inner-product space, the pinned operator order identifies $0\le A$ with positivity. For every positive compact $A$, the constructed operator $B$ satisfies $0\le B$ and $BB=A$. The library lemma `CFC.sqrt_unique` takes those two hypotheses and yields $\mathrm{CFC.sqrt}(A)=B$. Equivalently, the library supplies a positive operator squaring to $A$, so the uniqueness argument above identifies it. The [bounded positive root construction](#positive-square-root-production) gives the general root, and the two hypotheses identify it with this compact spectral sum. Since $A^\dagger A=A^2$, the same contract with candidate $A$ gives $\mathrm{CFC.abs}(A)=A$. Join orthonormal bases of the finite-dimensional positive eigenspaces to a Hilbert basis of the kernel. By the [arbitrary-basis trace norm formula](#positive-root-consumer-traceclass) the resulting extended sum is
$$
 \|A\|_1=\sum_{\lambda\in\Lambda}\lambda\dim E_\lambda.
$$
Its finiteness is exactly trace class. Under that hypothesis the existing trace interface gives $\operatorname{tr}A=\|A\|_1$. For $B$ the trace norm uses $\sqrt{\lambda}$ in place of $\lambda$, and the Hilbert–Schmidt square of $B$ is the extended sum of $\lambda\dim E_\lambda$. These trace identities consume the decomposition. [Sources](../sources/SOURCES.md#chapter-14-positive-compact-spectral-decomposition)

**What compactness supplies.** The identity on any infinite-dimensional Hilbert space is positive with eigenvalue $1$ of infinite multiplicity, violating the finite-threshold conclusion. The images of an orthonormal sequence prove noncompactness. For failure of spanning and of countability of the nonzero spectrum, take multiplication by $t$ on $L^2([0,1])$ with Lebesgue measure. It is bounded and positive, and every level set has measure zero, so all eigenspaces including the kernel are zero. For each $s\in[0,1]$, normalized indicators of $[0,1]\cap(s-1/n,s+1/n)$ have unit norm and residual norm at most $1/n$ under $A-sI$, excluding a bounded inverse. Outside $[0,1]$ multiplication by $(z-t)^{-1}$ gives a bounded inverse. Thus the spectrum is $[0,1]$. Normalized indicators of disjoint subintervals of $(1/2,1)$ have mutually orthogonal images of norm at least $1/2$, proving noncompactness. [Expository]

**Where the formal proof does the work.** The pinned umbrella import brings in Thomas Browning's compact self-adjoint spectral theorem and finite-dimensional eigenspace theorem. Heather Macbeth is the original author of the spectrum file. The restriction to the orthogonal complement of all eigenspaces is compact and symmetric and has no eigenvalues. The norm equals the spectral radius by Browning’s Rayleigh quotient and resolvent estimate. The compact Fredholm alternative then forces the restriction to vanish, and its zero eigenspace forces that complement to be trivial. For finite multiplicity, the formal proof restricts to a nonzero-eigenvalue block and divides by the eigenvalue to obtain a compact identity. The positive proof above uses a maximizing sequence for the extremum, separates images at each finite threshold and constructs the resolvent by diagonal reciprocals. The A2 trace definitions use CFC directly. The spectral proof supplies an evaluation of those definitions on positive compact inputs. Masullo's strip trace independence remains [Open]. [Sources](../sources/SOURCES.md#chapter-14-positive-compact-spectral-decomposition)

**From compactness to solvability.** For a general compact operator on a real or complex Banach space, the [Fredholm alternative](COMPACT_BANACH_FREDHOLM_ALTERNATIVE_TEXTBOOK_EN.md) gives a closed range, describes the right-hand sides by dual compatibility conditions, and counts these conditions by the dimension of the kernel. The Volterra and Jordan examples show the invertible and resonant cases.

<a id="ch14-strip-gap"></a>

### 14.4.3 Surgical anatomy of the Chapter 10 gap, Pei's $I = \{0\}$ window note, and why $I = [-\alpha, \alpha]$ remains `[Open]`

We can now state with complete mathematical precision **what goes wrong in Chapter 10**, **what Yan Ru
Pei's Zenodo note (`doi:10.5281/zenodo.24409811`) proposes for $I = \{0\}$**, and **why the strip case
$I = [-\alpha, \alpha]$ ($\alpha > 0$) needed for GRH remains open**!

**Proposition 14.2 (Anatomy of the spectral nuclearity step in Chapter 10: line $I = \{0\}$ versus strip $I = [-\alpha, \alpha]$).**

1. **Where Masullo's proof breaks (`p. 444`, `p. 451`, `p. 463`).** *In `Theorem 10.3.1.1` ([Paper;
   Masullo pp. 448–452], $0$-line case $I = \{0\}$) and `§10.4.2` ([Paper; Masullo pp. 462–464], strip
   case $I = [-\alpha, \alpha]$), Masullo expands the transpose action $A(\varphi)^t$ on
   $(W_I^{s,2}\mathcal H_F)'$ term by term in the individual zero-mode Markushevich pairs
   $(\eta_{c, m}, \psi_{c, m})$:*
   $$A(\varphi)^t \;=\; \sum_{c \in \Omega(C_F)_I} \sum_{m = 0}^{N_s(c) - 1} \psi_{c, m} \otimes A(\varphi)^t(\eta_{c, m}).$$
   *To prove nuclearity (projective tensor-product convergence $\sum \lVert \psi_{c, m} \rVert \cdot \lVert A(\varphi)^t \eta_{c, m} \rVert < \infty$)
   on **p. 451 after `(10.3.1.18)`** (and **p. 463 at `(10.4.2.24)`**, followed by footnote 8 on
   **p. 464**: "Return here and complete proof"), he invokes `Terminology 10.2.1.2(2)` (**p. 444**) to
   claim $\lVert \psi_{c, m} \rVert \le C$ uniformly across all zeros $c$. By Section 14.2.3
   ($\lVert \eta_{t_2} \rVert_{-s,2} \cdot \lVert \psi_{t_2} \rVert_{s,2} \ge \frac{\sqrt{s - 3}}{t_2 - t_1}$ for $s > 3$, and $\ge (1 - e^{-2\Delta t})^{-1/2}$ at $s = 2$),
   that uniform bound is **provably false** whenever zeros have arbitrarily small vertical gaps!*
   [Paper; Masullo pp. 444, 451, 463–464] `[Community]` [Expository]
2. **How Pei's unreviewed window argument bypasses individual biorthogonals on the critical line $I = \{0\}$ (`doi:10.5281/zenodo.24409811`, `[Community]`).**
   *Restrict strictly to the **single line $I = \{0\}$** ($\sigma(c) = \frac{1}{2}$). Under Mellin/Fourier
   duality between $u = \log\lvert g \rvert_F \in \mathbb R$ and real frequency $t \in \mathbb R$, the
   $0$-line Sobolev space $W_{\{0\}}^{s,2}(\mathbb R_{>0})$ is isometrically the **classical Sobolev
   space $H^s(\mathbb R_t)$** ($L^2$ of $s$ derivatives in $t$)! On a unit frequency interval
   $J_n = [n, n + 1] \subset \mathbb R_t$ ($n \in \mathbb Z$), suppose a cluster of $M_n$ critical-line
   zeros $t_{n, 1}, \dots, t_{n, M_n} \in J_n$ ($M_n = O(\log(\lvert n \rvert + 2))$) occurs, however
   closely spaced (or even coalescing!). Although the Lagrange basis functionals $\delta_{t_{n, j}}$
   blow up like $(t_{n, 2} - t_{n, 1})^{-1}$, their $M_n$-dimensional span inside $H^{-s}(J_n)$ has an
   **orthonormal basis** (obtained by Gram–Schmidt on divided differences / Hermite interpolation on
   $J_n$!), and multiplying by a smooth partition of unity $\{\chi_n(t)\}_{n \in \mathbb Z}$ on
   $\mathbb R_t$ allows one to sum trace-class norms **block by block over unit windows $J_n$**, using
   rapid decay $\lvert \widehat{\varphi}(it) \rvert \ll_N (1 + \lvert t \rvert)^{-N}$ and polynomial
   zero-count growth $M_n = O(\log(\lvert n \rvert + 2))$ without ever bounding $\lVert \psi_{t_{n,j}} \rVert$
   individually!* `[Community]` *(Note: Pei's 19-page Zenodo note is AI-assisted and has **not** been
   peer-reviewed by human specialists; it is tagged `[Community]` / `[Open]`.)*
3. **Why the positive-width strip $I = [-\alpha, \alpha]$ ($\alpha > 0$) required by Theorem 12.5.1.1 is NOT repaired (`[Open]`).**
   *First, knowing nuclearity for $I = \{0\}$ alone tells us **nothing** about whether off-line zeros
   exist — just as Connes's critical-line trace formula `[Connes1999]` is unconditional on $I = \{0\}$
   without proving RH! Second, to deduce GRH via Section 14.2.2, Theorem 12.5.1.1 **must** hold on
   positive-width strips $I = [-\alpha, \alpha]$ ($\alpha > 0$). Why does the $I = \{0\}$ Fourier
   partition-of-unity trick fail on $I = [-\alpha, \alpha]$?* [Expository] `[Open]`
   - *On $I = \{0\}$, $z = it$ is purely imaginary, and the Fourier transform converts spatial weight
     $(1 + u^2)^{s/2}$ into a **local differential norm on $\mathbb R_t$** where smooth cutoffs
     $\chi_n(t)$ act boundedly!*
   - *On $I = [-\alpha, \alpha]$ ($\alpha > 0$), functions in $W_{[-\alpha, \alpha]}^{s,2}$ have Mellin
     transforms **holomorphic across the open strip $-\alpha < \Re z < \alpha$** (`Theorem 9.2.1.2`,
     p. 404). You **cannot** multiply a holomorphic function on a strip $-\alpha < \Re z < \alpha$ by a
     compactly supported smooth bump $\chi_n(\Im z)$ without **destroying holomorphy** ($\bar\partial \neq 0$)!*
   - *Equivalently, in spatial coordinates $u = \log\lvert g \rvert_F$, modes $\eta_{\sigma + it}(u) = e^{(\sigma + it)u}$
     at different real parts $\sigma \in [-\alpha, \alpha]$ grow exponentially at opposite ends $u \to \pm\infty$,
     and because the Hardy–Sobolev quotient $W_I^{s,2}\mathcal H_F$ divides out the **non-orthogonal
     global subspace $\overline{\lvert \cdot \rvert_F^{1/2}\Phi_F(\mathcal S_0(\mathbb A_F))}$**, the
     projection onto a vertical block $[n, n+1] \times [-\alpha, \alpha]$ in the quotient norm couples
     all heights $n$ together through the global divisor relation $L(z + \frac{1}{2}, \chi)$! Whether
     $A(\varphi)$ is nuclear on $W_{[-\alpha, \alpha]}^{s,2}\mathcal H_F$ — and, even more crucially,
     whether its trace equals an $\alpha$-independent geometric side without picking up Cauchy residues
     from hypothetical zeros outside $\frac{1}{2} + I$ — remains completely `[Open]`.*

Look how transparently Proposition 14.2 exposes the heart of the problem! Even if one proved abstractly
(say by lidskii/Fredholm determinant theory on Bergman/Hardy spaces of strips; cf. `leecrossley`'s
partial comment on `mccorvie/riemann-masullo` issue `#1169` `[Community]` `[Open]`) that $A(\varphi)$
were trace-class on $W_{[-\alpha, \alpha]}^{s,2}\mathcal H_F$ with trace $\sum_{\lvert\Re\rho - 1/2\rvert \le \alpha} \widehat{\varphi}(\rho - \frac{1}{2})$,
**any** valid calculation of the geometric side in $W_{[-\alpha, \alpha]}^{s,2}$ must confront the
question raised by `AVBlom` (`#587`) and Tim Gehrunger on Lean Zulip (`chapters/02-the-story-so-far.md`
`[Community]`): *for classical Weil explicit formulas (`Theorem B.4.4.7`, p. 623), the geometric side
equals the sum over **all** nontrivial zeros in $0 < \Re \rho < 1$; how could the exact same geometric
expression equal the sum restricted to $\lvert \Re \rho - \frac{1}{2}\rvert \le \alpha$ unless one had
already ruled out zeros in $\alpha < \lvert \Re \rho - \frac{1}{2}\rvert < \frac{1}{2}$?*

In Masullo's architecture, that exclusion is supposed to happen inside **Chapters 5–7 and 11–12** —
specifically, in claiming that the periodic prime-shell expansions (`Chs. 7, 11`) span the **entire**
$I$-completed quotient $W_I^{s,2}\mathcal H_F$ (`Structure Theorems I–V` and `§12.3`) so that no
off-strip residue slips between the spectral quotient and the geometric shells. And as we see next, it
is right inside Chapter 5 (`Theorem 5.2.1.1`) and Chapter 12 (`§12.3`) that the manuscript's geometric
scaffolding is currently incomplete or disputed `[Community]` `[Open]`.

---

## 14.5 Remarks, formalization status, and chapter map

### 14.5.1 Chapter 14 of Masullo's draft: zero multiplicities and why $\mathbb F_q(X)$ fails (`pp. 523–536`)

Before leaving Masullo's manuscript, two sections of **Chapter 14 ("Complements", pp. 523–536)** deserve
special attention from readers of this textbook:

1. **Zero-multiplicity predictions (`§14.1`, [Paper; Masullo pp. 524–533], and `Expectation 1.7.1`, p. 38):**
   Because the Sobolev degree $s \ge 2[F : \mathbb Q]$ truncates spectral Jordan blocks at
   $N_{\mathrm{spec}}(c) = \min\{N(c), [F : \mathbb Q]\}$ in `Theorem 13.3.1.1` (`p. 522`), Masullo
   notes that if his trace formula held for every test function, matching residue orders would force
   **every non-central zero $\rho \neq \frac{1}{2}$ of $L(s, \chi)$ to have multiplicity
   $N(\rho) \le [F : \mathbb Q]$** (in particular, **all zeros of $\zeta(s)$ and Dirichlet $L(s, \chi)$
   away from $s = \frac{1}{2}$ would have to be simple**, $N(\rho) \le [\mathbb Q : \mathbb Q] = 1$!)
   [Paper; Masullo pp. 38, 528–533]! Intriguingly, on **pp. 531–532** (`Proposition 14.1.2.5` and
   `Remark 14.1.2.6`, followed by `Remark 14.1.2.7` on Elkies's rank $\ge 17$ curve), Masullo
   checks this against CM Mordell elliptic curves $E_d : y^2 = x^3 + d$ over $\mathbb Q$ (whose
   $L$-function equals the Hecke $L$-function of a Grossencharacter over $F = \mathbb Q(\sqrt{-3})$,
   $[F : \mathbb Q] = 2$): since Quer constructed Mordell curves of algebraic rank $12$ (and Elkies of
   rank $\ge 17$, so analytic order $\ge 12 > 2 = [F : \mathbb Q]$ under BSD at the **central point**!),
   Masullo points out that central zeros at $s = \frac{1}{2}$ genuinely violate $N(\rho) \le [F : \mathbb Q]$
   and require separate treatment at $c = \chi\lvert \cdot \rvert_F^{1/2}$ [Paper; Masullo pp. 531–532]!
2. **Why global function fields $\mathbb F_q(X)$ break Masullo's trace method (`§14.2`, [Paper; Masullo pp. 534–536]):**
   Over a smooth projective curve $X / \mathbb F_q$ of genus $g$, **every** closed point $x \in \lvert X \rvert$
   has residue cardinality $q^{\deg x}$, a power of the **same** integer $q$! Consequently, all local
   Euler factors $(1 - \chi_x(\pi_x) q^{-s \deg x})^{-1}$ share infinitely many common poles along the
   single vertical lattice $\frac{2\pi i}{\log q}\mathbb Z$, **destroying the Polar Multiplicities
   Theorem (`Theorem 7.1.3.2`, p. 324)** (which relied on $\mathbb Q$-linear independence of $\log p$
   across distinct rational primes!) and invalidating the orbital trace bound `Theorem 11.2.2.1` [Paper;
   Masullo pp. 35, 534–535]! Moreover, maximal curves over $\mathbb F_{q^2}$ attain Frobenius
   eigenvalue multiplicity $2g$, exceeding gonality $g + 1 = [F : \mathbb F_{q^2}(t)]$ [Paper; Masullo
   pp. 39, 535]. We will return to this striking contrast with Stepanov's method in Chapter 15!

### 14.5.2 Status of the `mccorvie/riemann-masullo` Lean 4 formalization (`2026-11-22`)

Under Ryan McCorvie's coordination (`mccorvie/riemann-masullo`, pinned to Lean `v4.36.0` / Mathlib
`v4.36.0`), an open community of ~30 contributors and coding agents is formalizing Masullo's draft
from the ground up in three waves (`sources/SOURCES.md`, Part I `§3` and entry `V13`, re-checked `2026-11-22 04:35 UTC`)
`[Community]`:

- **Scale achieved so far:** Roughly **4,700 theorems and 820 definitions** stated in Lean, with
  **~3,950 theorems proved** across **~1,360 merged pull requests**, alongside a page-indexed
  `ERRATA.md` of **~200 entries** (~45 statements false as printed, ~135 imprecise or wrongly
  justified, ~16 placeholders/missing pieces, and 9 reader reports on later chapters) `[Community]`.
- **Wave 1 (Appendices A, C, D; Chapters 2–4 and 9):** Fully stated in Lean and mostly proved (standard
  adelic/idelic background, locally convex spaces, Schwartz–Bruhat functions, periodic Schauder bases
  on $\mathbb R_{>0}$-modulated groups, and Hardy–Sobolev spaces $W_I^s(G)$) `[Community]`.
- **Wave 2 (Chapters 5–7 and Appendix B):** Currently being stated and tested; notably, the project's
  README reports (`2026-11-21/22`) that **the printed proof of Structure Theorem I (`Theorem 5.2.1.1`,
  p. 230, governing the locally convex topology of adelic $\theta$-spaces) does not work as written**
  and whether the theorem itself holds is currently under test in Lean, while the local terms and
  measure normalizations of the idelic explicit formulas in `§B.4` (`pp. 606–625`, cf. issue `#587`
  noting a missing $\mu_1(C_F^1)$ factor on $\mathbb Q(i)$ and $\mathbb Q(\sqrt{-3})$) require
  recomputation `[Community]` `[Open]`.
- **Wave 3 (Chapters 10–12, the trace formula) and Chapter 13:** Seeded as section issues in
  `mccorvie/riemann-masullo`, with Lean statements in progress in dependency order and proofs not yet
  started `[Community]` `[Open]`.

### 14.5.3 Consolidated map of Masullo's *The Music of the Primes*

| Chapter / Appendix | Pages | Core mathematical content | Current status (`2026-11-22`) |
|---|---|---|---|
| Ch. 1 Introduction | pp. 11–56 | Informal overview (`pp. 9–10` Index of Symbols): Hardy–Sobolev spaces (`§1.1.3` p. 11), Fundamental Divisor Exact Sequence (`§1.2.1` p. 13), $\mathbb R_{>0}/\gamma^{\mathbb Z}$ toy model (`§1.2.8` p. 16), intended test-family GRH deduction (`§1.4.2–1.4.5` pp. 28–30), avoidance of Weil positivity (`§1.4.6` p. 30), letter to Sarnak (`§1.7` pp. 33–45). | `[Paper; Masullo pp. 11–56]` |
| Ch. 2 Adelic $\theta$-functions | pp. 57–116 | Orbit-averaging operator $\Psi_F(f)(g, x)$ and $\Phi_F(f)(g) = \sum_{\xi \in F^\times} f(g\xi)$ (`Lemma 2.2.2.1` p. 77), super-polynomial decay (`Thm. 2.2.3.4` pp. 82–83), global polar hyperplanes $\mathcal S_0(\mathbb A_F)$ (`Def. 2.2.4.4` p. 91). | Wave 1 stated & mostly proved in `mccorvie/riemann-masullo` `[Community]` |
| Ch. 3 Idelic Zeta Functions | pp. 117–154 | Tate's thesis, meromorphic continuation and functional equation (`Thm. 3.3.1.1`), eigendistributions and Weil's Identity (`Thm. 3.4.1.1` p. 143). | Wave 1 stated & mostly proved `[Community]` |
| Ch. 4 Periodic Schauder Bases | pp. 155–220 | Exponential Schauder bases on $\mathbb R_{>0}$-modulated locally compact abelian groups and periodic quotients. | Wave 1 stated & mostly proved `[Community]` |
| Chs. 5–6 Spaces of $\theta$/$Z$-functions & Local–Global | pp. 221–310 | Structure Theorems I–V (`Thm. 5.2.1.1` p. 230 to `Ch. 6` p. 296), Weil principal value operators $PV_v$ (`§5.3` pp. 240, 264). | Wave 2 in progress; printed proof of `Thm. 5.2.1.1` reported non-working as written `[Community]` `[Open]` |
| Chs. 7–8 Polar Multiplicities & Orbits | pp. 311–394 | Polar Multiplicities (`Thm. 7.1.3.2` p. 324, using $\mathbb Q$-independence of $\log p$), periodic Schauder bases of $S$-idelic zeta spaces, topological stacks. | `§7.1` stated in Wave 2; `§7.2–7.5` and `Ch. 8` open `[Community]` `[Open]` |
| Ch. 9 Hardy–Sobolev Topologies | pp. 395–432 | Weighted Sobolev spaces $W^{s,2}(G)$ (`Def. 9.1.1.1` p. 396), strip Hardy–Sobolev spaces $W_I^s(G)$ & Paley–Wiener theorems (`Thm. 9.2.1.2` p. 404), duality (`Prop. 9.2.1.8` p. 409), $D(G)$-modules (`§9.3` p. 419). | Wave 1 stated & mostly proved `[Community]` |
| Ch. 10 Trace Formula: Spectral Side | pp. 433–474 | $W_I^{s,2}$ completions of $\mathcal H_F$ (`§10.1` pp. 433–437), Spectral Markushevich Bases (`§10.2` pp. 438–447), **false `Terminology 10.2.1.2(2)` (`p. 444`)**, **public biorthogonal-bound gap on `p. 451` after `(10.3.1.18)` and `p. 463` `(10.4.2.24)`** (fn. 8 `p. 464`). | Pei (`doi:10.5281/zenodo.24409811`) unreviewed $I=\{0\}$ window proposal `[Community]`; **strip case $I=[-\alpha,\alpha]$ unrepaired `[Open]`** |
| Chs. 11–12 Shell Structure & Geometric Side | pp. 475–520 | Divisorial shells $\alpha_k$ (`§11.3.1` p. 492), Orbital Nuclearity & Traces (`Thms. 11.2.2.1`, `11.3.2.1` pp. 490, 495), $H$-indentations (`§12.1–12.2`), **omitted `§12.3` (`p. 514`)**, $S$-local $a = \frac{1}{2}$ Fourier trace (`§12.4` p. 518), **Main `Theorem 12.5.1.1` (`p. 519`)**. | Unverified; issues `#1358` (`pp. 495–496`), `#587` ($\mu_1(C_F^1)$ factor), and omitted `§12.3` `[Open]` |
| Ch. 13 Zeros of Hecke $L$-functions | pp. 521–522 | Two-page placeholder: `Theorem 13.3.1.1` (`p. 522`, fn. 1 *"Correct statement."*) restates trace formula; **`Theorem 13.3.1.2` (`p. 522`, fn. 2 *"Insert statement"*) unwritten** (Loeffler formalized RH from `Thm. 12.5.1.1` `[Community]`). | Unwritten in draft `[Paper; Masullo pp. 521–522]` `[Open]` |
| Ch. 14 Complements, Appendices A–E & Bibliography | pp. 523–940 | Zero-multiplicity bounds & Mordell CM curves (`§14.1` pp. 524–533), **breakdown over $\mathbb F_q(X)$ (`§14.2` pp. 534–536)**, higher rank (`§14.3` p. 536), Appendices A–E (`pp. 537–932`, `App. B` explicit formulas `pp. 587–654`), and Bibliography (`pp. 933–940`). | Apps. A, C, D in Wave 1; App. B in Wave 2 (`§B.4` local normalizations under review) `[Community]` `[Open]` |

**Summary of the chapter.** Starting from Tate's idelic zeta integral `[Tate1967]` on
$C_F = \mathbb A_F^\times / F^\times$ and the polar-free $\mathrm{GL}_1$ orbit sum
$\Phi_F(f)(g) = \sum_{\xi \in F^\times} f(g\xi)$ (`p. 77`), Masullo forms the quotient
$\mathcal H_F = \mathcal S_E(C_F) / \overline{\lvert \cdot \rvert_F^{1/2}\Phi_F(\mathcal S_0(\mathbb A_F))}$
(`§1.2.1` p. 13) whose Mellin spectrum is the zero set of $\Lambda(s, \chi)$, and completes it in
strip-weighted Hardy–Sobolev topologies $W_I^{s,2}(C_F)$ (`Ch. 9`) to filter zeros into strips
$\Re \rho \in \frac{1}{2} + I$ without invoking Weil positivity (`§1.4.6` p. 30) [Paper; Masullo
pp. 11–16, 30, 395–432]. Our hand-worked examples showed why $\lvert \cdot \rvert_F^{1/2}$ is forced
by matching multiplicative to additive Haar measure on the diagonal (`p. 518`), why strip-independence
of `Theorem 12.5.1.1` (`p. 519`, with $\varphi(C_F^1) = 0$) would immediately force GRH via one-sided
test functions $\varphi_{R,\varepsilon,z} \to t^{-z}\mathbf{1}_{t > 1}$ (`pp. 28–30`), and why
`Terminology 10.2.1.2(2)` (`p. 444`) fails with $\lVert \eta_{t_2} \rVert_{-s,2} \cdot \lVert \psi_{t_2} \rVert_{s,2} \ge \frac{\sqrt{s-3}}{t_2 - t_1}$
($s > 3$, giving $26.5$ at $s = 4, \Delta\gamma \approx 0.0377$) on close critical-line zeros — leaving the spectral nuclearity step (`pp. 451, 463`), the omitted
geometric assembly `§12.3` (`p. 514`), and placeholder Chapter 13 (`pp. 521–522`) open in the positive-width
strip case $I = [-\alpha, \alpha]$ `[Open]`. In Chapter 15 we place Alpöge–Claude's Lean proof and
Masullo's trace-formula route side by side across all five structural dimensions!
