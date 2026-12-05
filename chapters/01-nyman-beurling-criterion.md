# The Nyman–Beurling criterion and Báez-Duarte's discrete form

<a id="nyman-beurling"></a>

> **[Expository]** Classical companion to Chapter 1. It proves the Nyman–Beurling theorem: the Riemann hypothesis holds if and only if the indicator function $\chi$ of $(0,1)$ is a limit in $L^2(0,1)$ of linear combinations of the functions $\rho_\theta(x)=\{\theta/x\}-\theta\{1/x\}$, $0<\theta\le1$. It also proves Báez-Duarte's theorem that the functions with $\theta=1/n$ already suffice. Both directions are proved on this page. The direction "approximation implies RH" is elementary. The direction "RH implies approximation" is proved by a duality argument that needs no Hardy-space factorization: it uses the Mellin–Plancherel theorem, a monotonicity property of $\lvert\xi\rvert$ under RH, and the conditional bounds $\zeta(s)^{\pm1}=O(t^\varepsilon)$ of Littlewood, quoted with page numbers. The page then states Burnol's lower bound for the distance $d_N$ and the conjectured asymptotic $d_N^2\sim(2+\gamma-\log4\pi)/\log N$, with numerical tables, and gives anti-controls: changing the $L^2$ weight destroys the criterion, while dropping the term $\theta\{1/x\}$ does not. [Sources and declaration map](../sources/SOURCES.md#ch01-nyman-beurling-sources)

## Motivation

Chapter 1 checks that the archive's final theorem is Mathlib's `RiemannHypothesis`, a statement about the zeros of $\zeta$. The [Robin–Lagarias companion](01-robin-lagarias-criteria.md#robin-lagarias) turns that statement into inequalities about divisor sums. This page turns it into a statement about approximation in a Hilbert space.

Start from the fractional part $\{x\}=x-\lfloor x\rfloor$. Riemann's zeta function is hidden in its Mellin transform: for $0<\Re s<1$,
$$\int_0^\infty\Bigl\{\frac1x\Bigr\}x^{s-1}\,dx=-\frac{\zeta(s)}s .$$
Replacing $1/x$ by $\theta/x$ multiplies the transform by $\theta^s$. So a finite combination $f=\sum_kc_k\{\theta_k/x\}$ has transform $-\zeta(s)A(s)/s$ with $A(s)=\sum_kc_k\theta_k^s$. The transform of $\chi=\mathbf 1_{(0,1)}$ is $1/s$. If $f$ is close to $\chi$ in $L^2$, then $\zeta(s)A(s)$ is close to $1$ in a mean-square sense on the critical line. In other words, $A$ is an approximate inverse of $\zeta$.

A zero of $\zeta$ to the right of the critical line blocks every approximate inverse. Indeed, at such a zero $\rho$ the product $\zeta(\rho)A(\rho)$ is $0$, not $1$. Functions in $L^2(0,1)$ have transforms that are holomorphic for $\Re s>1/2$, and the value at a point $s$ with $\Re s>1/2$ is controlled by the $L^2$ norm. So the distance from $\chi$ to the span of the $\rho_\theta$ is at least a fixed positive number. Conversely, if there is no such zero, then $1/\zeta$ is holomorphic on $\Re s>1/2$ and can be approximated. Nyman (1950) and Beurling (1955) made this precise [Beurling1955, Theorem, p. 312]. Báez-Duarte (2003) showed that the dilations $\theta=1/n$ suffice [BaezDuarte2003, Theorem 1.1, arXiv p. 1].

Why subtract $\theta\{1/x\}$? For $x>1$ and $0<\theta\le1$ we have $\{\theta/x\}=\theta/x$ and $\{1/x\}=1/x$, so $\rho_\theta(x)=0$. The subtraction makes every $\rho_\theta$ vanish outside $(0,1]$, so the whole problem lives in $L^2(0,1)$. Proposition 7 below shows that this is a convenience and not the source of the criterion.

## Examples

All numbers below come from `numerics.py` in the run directory listed in the [source register](../sources/SOURCES.md#ch01-nyman-beurling-sources) (Python with mpmath, one thread, $136$ s CPU), and the no-argument `verify.py` reruns a reduced version with $14$ checks ($16$ s CPU). They are computations, not proofs. The Gram matrices use Vasyunin's closed formula for $\langle\{1/(jx)\},\{1/(kx)\}\rangle$ (Remark 3). We checked that formula to $40$ digits against an independent exact integration for five pairs $(j,k)$.

Throughout, $\langle f,g\rangle=\int f\,\overline g$ is the inner product of $L^2(0,1)$ or of $L^2(0,\infty)$, as indicated, and $f_n(x)=\{1/(nx)\}$ on $(0,\infty)$.

**1. The Mellin identity, checked exactly.** Lemma 2 below states that
$$\int_0^1\rho_\theta(x)x^{s-1}\,dx=-\zeta(s)\,\frac{\theta^s-\theta}s\qquad(\Re s>0,\ s\neq1).$$
The left side does not involve $\zeta$. After the substitution $y=1/x$, the function $\rho_\theta(1/y)=\theta\lfloor y\rfloor-\lfloor\theta y\rfloor$ is a step function. For rational $\theta=p/q$ it is periodic with period $q$. The integral is therefore a finite sum over one period plus a tail expressed through Hurwitz zeta functions $\zeta(w,a)$. This gives an evaluation that is independent of the right side. For $\theta\in\{1/2,1/3,2/3,3/7\}$ and $s\in\{0.3,\ 0.75+2i,\ 1.5+10i,\ 2.5-3i,\ \rho_1\}$, where $\rho_1=\tfrac12+14.1347251\ldots i$ is the first zero, the two sides agree to $10^{-40}$ in all $20$ cases. A few values:

| $\theta$ | $s$ | $\int_0^1\rho_\theta(x)x^{s-1}dx$ |
|---|---|---|
| $1/2$ | $0.3$ | $0.94150265241258$ |
| $1/2$ | $0.75+2i$ | $0.14022793039327-0.14745096234351i$ |
| $1/3$ | $1.5+10i$ | $-0.02118263878207-0.04418083270384i$ |
| $3/7$ | $2.5-3i$ | $0.07664769341461+0.08957848633778i$ |
| all four | $\rho_1$ | $0$ (absolute value below $4\cdot10^{-42}$) |

The last row is the obstruction in action: at a zero of $\zeta$ every $\rho_\theta$ has vanishing transform.

**2. The distance $d_N$ against $1/\log N$.** Define three squared distances, all minimized over real coefficients:

- $d_N^2=\min\bigl\lVert\chi-\sum_{n=1}^Nc_nf_n\bigr\rVert^2_{L^2(0,\infty)}$ (Báez-Duarte's form, [BCF2013, p. 1]);
- $d_N'^2=\min\bigl\lVert\chi-\sum_{n=2}^Nc_n\rho_{1/n}\bigr\rVert^2_{L^2(0,1)}$ (the form of this page);
- $d_N''^2=\min\bigl\lVert\chi-\sum_{n=1}^Nc_nf_n\bigr\rVert^2_{L^2(0,1)}$ (the $f_n$ restricted to $(0,1)$, no subtraction).

Lemma 4 gives $d''_N\le d_N\le d'_N\le(1+\sqrt{\log2\pi-\gamma})\,d_N$. The constant in the conjectured asymptotic is $C=2+\gamma-\log4\pi=0.0461914\ldots$.

| $N$ | $d_N^2$ | $d_N^2\log N$ | $d_N''^2$ | $d_N'^2$ | $d_N'^2\log N$ |
|---|---|---|---|---|---|
| $2$ | $0.289965$ | $0.2010$ | $0.173090$ | $0.306853$ | $0.2127$ |
| $5$ | $0.036102$ | $0.0581$ | $0.033623$ | $0.036319$ | $0.0585$ |
| $10$ | $0.023772$ | $0.0547$ | $0.022813$ | $0.023853$ | $0.0549$ |
| $20$ | $0.016504$ | $0.0494$ | $0.016084$ | $0.016538$ | $0.0495$ |
| $50$ | $0.011869$ | $0.0464$ | $0.011650$ | $0.011887$ | $0.0465$ |
| $100$ | $0.010189$ | $0.0469$ | $0.010028$ | $0.010202$ | $0.0470$ |
| $128$ | $0.009659$ | $0.0469$ | $0.009514$ | $0.009670$ | $0.0469$ |
| $200$ | $0.008921$ | $0.0473$ | $0.008797$ | $0.008931$ | $0.0473$ |

For $N\ge40$ the product $d_N^2\log N$ stays between $0.0464$ and $0.0482$, slightly above $C$. This is consistent with Burnol's lower bound and with the conjecture of §"The distance $d_N$" (both say $\liminf d_N^2\log N\ge C$ if RH holds and all zeros are simple). It says nothing about the limit. The value $d_2'^2=1-\log2$ can be checked by hand: $\rho_{1/2}=\frac12\mathbf 1_E$ with $E=\{x:\lfloor1/x\rfloor\text{ odd}\}$, so $d_2'^2=1-\lvert E\rvert$ and $\lvert E\rvert=1-\frac12+\frac13-\cdots=\log2$. For small $n$ the minimizing coefficients of $d_N$ drift slowly toward $-\mu(n)$: for $c_1,\dots,c_6$ they are $-0.953,\ 0.925,\ 0.909,\ 0.130,\ 0.768,\ -0.554$ at $N=20$ and $-0.974,\ 0.957,\ 0.951,\ 0.076,\ 0.863,\ -0.744$ at $N=200$.

**3. Explicit approximations by $\theta=1/n$.** The squared error $\lVert\chi+\sum_{n\le N}a_nf_n\rVert^2_{L^2(0,\infty)}$ for coefficient choices taken from the literature:

| $N$ | $a_n=\mu(n)$ | same, $\rho_{1/n}$ form in $L^2(0,1)$ | $\mu(n)n^{-1/4}$ | $\mu(n)n^{-1/10}$ | $\mu(n)(1-\frac{\log n}{\log N})$ |
|---|---|---|---|---|---|
| $10$ | $0.1372$ | $0.1092$ | $0.3372$ | $0.1981$ | $0.6715$ |
| $20$ | $0.0999$ | $0.0896$ | $0.1233$ | $0.0414$ | $0.4102$ |
| $50$ | $0.0589$ | $0.0568$ | $0.1510$ | $0.0394$ | $0.2432$ |
| $100$ | $0.1473$ | $0.1419$ | $0.2271$ | $0.1300$ | $0.1785$ |
| $200$ | $0.2622$ | $0.2562$ | $0.1508$ | $0.0886$ | $0.1347$ |

The natural Möbius approximation $\sum\mu(n)f_n$ tends to $-\chi$ pointwise, but its error grows from $N=50$ to $N=200$. Báez-Duarte notes that it has been shown to diverge in $L^2$ [BaezDuarte2003, arXiv p. 2] [Paper]. The column $\mu(n)n^{-\varepsilon}$ is the approximation used in Báez-Duarte's proof. For fixed small $\varepsilon$ it converges, as $N\to\infty$ and under RH, to a limit $f_\varepsilon\neq-\chi$, and the proof then lets $\varepsilon\to0$. The last column is the Selberg-type mollifier $V_N$ for which Bettin, Conrey and Farmer prove the conjectured asymptotic under extra hypotheses (§"The distance $d_N$"). At $N=200$ all three are far from the optimum $d_{200}^2=0.0089$.

### Anti-controls

**Changing the weight.** In $L^2\bigl((0,1),x^{2a-1}dx\bigr)$ the same functions satisfy the same Mellin identity, but the evaluation bound moves to the line $\Re s=a$. Proposition 6 shows that for $a<1/2$ the distance from $\chi$ to the span of all $\rho_\theta$ is at least $\sqrt{2(\frac12-a)}/\lvert\rho_1\rvert$, unconditionally, because $\rho_1$ lies to the right of the line $\Re s=a$. For $a=1/4$ this is $0.049995$ (squared $0.0024986$). The computed squared distances to the span of $\rho_{1/n}$, $2\le n\le N$ (exact step integration with Hurwitz-zeta tails):

| $N$ | $2$ | $4$ | $6$ | $8$ | $10$ | $12$ |
|---|---|---|---|---|---|---|
| $a=1/4$ | $0.7902$ | $0.2457$ | $0.1527$ | $0.1130$ | $0.1106$ | $0.1002$ |
| $a=1/2$ | $0.3069$ | $0.0660$ | $0.0362$ | $0.0242$ | $0.0239$ | $0.0205$ |
| $a=3/4$ | $0.1566$ | $0.0233$ | $0.0110$ | $0.0063$ | $0.0062$ | $0.0049$ |

The row $a=1/2$ agrees with $d_N'^2$ of Example 2, computed from Vasyunin's formula, to $10^{-12}$. Small $N$ cannot show the plateau for $a=1/4$. The bound $0.0025$ is a theorem, and no table can confirm or refute a limit.

**Dropping the subtraction.** The column $d_N''^2$ of Example 2 uses $\chi\cdot\{1/(nx)\}$ without subtracting $\frac1n\{1/x\}$. It is only slightly smaller than $d_N'^2$. Proposition 7 proves that the criterion survives this change: the span gains one direction, and the zeros of $\zeta$ come in conjugate pairs, so that one extra direction cannot cancel the obstruction.

## Definitions and inputs

Write $s=\sigma+it$. Let $H=L^2(0,\infty)$ and $H_0=L^2(0,1)$, viewed as the subspace of functions vanishing on $(1,\infty)$. Let $\chi=\mathbf 1_{(0,1)}$. For $0<\theta\le1$ let
$$\rho_\theta(x)=\Bigl\{\frac\theta x\Bigr\}-\theta\Bigl\{\frac1x\Bigr\}\quad(x>0),\qquad \mathcal N=\operatorname{span}\{\rho_\theta:0<\theta\le1\},\qquad \mathcal N_{\mathrm d}=\operatorname{span}\{\rho_{1/n}:n\ge2\}.$$
Note that $\rho_1=0$. The functions $f_n(x)=\{1/(nx)\}$ belong to $H$: they are bounded by $1$ and equal $1/(nx)$ for $x>1$.

In this page "RH" means: $\zeta(s)\neq0$ for $\Re s>1/2$. This is equivalent to Mathlib's `RiemannHypothesis` (`Mathlib/NumberTheory/LSeries/RiemannZeta.lean:185`), which is the statement checked in Chapter 1. Indeed, the nontrivial zeros are symmetric under $\rho\mapsto1-\rho$, and the zeros with $\Re s\le0$ are the trivial zeros ([Lemma 0 of the explicit-formula companion](04-truncated-explicit-formula-pnt.md#lemma-0-where-the-zeros-are) and [§1.2.3](01-statement-and-fidelity.md#123-the-excluded-points-are-exactly-the-trivial-zeros)) [Expository].

Inputs:

- **(I1) Plancherel.** If $\varphi\in L^1(\mathbb R)\cap L^2(\mathbb R)$ and $\widehat\varphi(t)=\int\varphi(u)e^{-iut}du$, then $\int\lvert\widehat\varphi(t)\rvert^2dt=2\pi\int\lvert\varphi\rvert^2$. [Lean] (pinned `Lp.norm_fourier_eq`, `Mathlib/Analysis/Fourier/LpSpace.lean:89`; the $L^1\cap L^2$ form is A2's `GlobalTheory.GallagherLemma.plancherel`, `Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IntegralNormSqLp.lean:41` [Lean, read]; Mathlib's transform is $\widehat\varphi(t/2\pi)$ in this notation).
- **(I2) The fractional-part formula.** For $\Re s>0$, $s\ne1$: $\zeta(s)=\dfrac s{s-1}-s\displaystyle\int_1^\infty\{u\}u^{-s-1}du$. [Lean, read] (A2 `GlobalTheory.ZetaHalfPlane.zeta_eq`, `Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/DifferentiableAtFractInt.lean:92`, from the case $\Re s>1$ by the identity theorem.)
- **(I3) Nonvanishing on $\Re s\ge1$**, and $1/\zeta(s)=\sum\mu(n)n^{-s}$ absolutely for $\Re s>1$. [Lean] (pinned `riemannZeta_ne_zero_of_one_le_re`, `Mathlib/NumberTheory/LSeries/Nonvanishing.lean:411`, and `LSeries_zeta_mul_Lseries_moebius`, `Mathlib/NumberTheory/LSeries/Dirichlet.lean:293`.)
- **(I4) Hadamard's product.** $\xi(s)=\tfrac12s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s)=\xi(0)e^{b_0s}\prod_\rho(1-s/\rho)e^{s/\rho}$, with $\sum_\rho\lvert\rho\rvert^{-2}<\infty$ and $b_0+\frac12\log\pi=\log2\pi-1-\frac12\gamma$ [Titchmarsh1930, (10)–(11), p. 3] [Paper]. The symmetries $\xi(s)=\xi(1-s)$, $\xi(\overline s)=\overline{\xi(s)}$ are [Lemma B of the Riemann–von Mangoldt companion](03-riemann-von-mangoldt-zero-counting.md#lemma-b-the-completed-function).
- **(I5) Stirling in a vertical strip.** For $0\le x\le b$ and $\lvert y\rvert\ge1$: $\log\lvert\Gamma(x+iy)\rvert=(x-\tfrac12)\log\lvert y\rvert-\tfrac\pi2\lvert y\rvert+\tfrac12\log2\pi+R$ with $\lvert R\rvert\le K_b(1)$ ([Proposition 4 of the convexity companion](04-phragmen-lindelof-convexity.md#proposition-4-stirlings-estimate-in-a-vertical-strip)).
- **(I6) Littlewood's conditional bounds.** If RH holds, then for every $\varepsilon>0$ and $\sigma_0>1/2$: $\zeta(s)=O(t^\varepsilon)$ and $1/\zeta(s)=O(t^\varepsilon)$ uniformly for $\sigma_0\le\sigma\le1$, and $\zeta(\tfrac12+it)=O(t^\varepsilon)$ [Titchmarsh1930, Theorem 53 and §5.13 (1)–(2), p. 77; Lindelöf function at $\sigma=\frac12$, p. 78] [Paper].
- **(I7) Morera's theorem** for continuous functions with vanishing triangle integrals ([Morera companion](MORERA_LOCAL_PRIMITIVES_AND_COUNTABLE_EXCEPTION_SUPPLY_TEXTBOOK_EN.md)), and the identity theorem.
- **(I8) Closures in Hilbert space.** For a subspace $V$ of a Hilbert space, $\overline V=(V^\perp)^\perp$. [Lean] (pinned `Submodule.orthogonal_orthogonal_eq_closure`, `Mathlib/Analysis/InnerProductSpace/Projection/Submodule.lean:87`.)

## Lemmas

**Lemma 1 (Mellin–Plancherel).** For $f\in H$ with $\int_0^\infty\lvert f(x)\rvert x^{-1/2}dx<\infty$ put
$$\mathcal Mf(t)=\int_0^\infty f(x)x^{s-1}dx,\qquad s=\tfrac12+it .$$
Then $\lVert f\rVert^2=\frac1{2\pi}\int\lvert\mathcal Mf(t)\rvert^2dt$. Hence $\mathcal M$ extends uniquely to an isometry $H\to L^2(\mathbb R,dt/2\pi)$, and $\langle f,g\rangle=\frac1{2\pi}\int\mathcal Mf\,\overline{\mathcal Mg}\,dt$ for all $f,g\in H$.

*Proof.* Put $x=e^{-u}$ and $\varphi(u)=e^{-u/2}f(e^{-u})$. Then $\int\lvert\varphi\rvert^2du=\int_0^\infty\lvert f\rvert^2dx$, $\int\lvert\varphi\rvert du=\int\lvert f\rvert x^{-1/2}dx<\infty$, and $\mathcal Mf(t)=\int\varphi(u)e^{-iut}du=\widehat\varphi(t)$. Apply (I1). Such $f$ are dense in $H$ (they include all bounded functions with compact support in $(0,\infty)$), and the inner-product formula follows by polarization. $\square$ [Expository]

**Lemma 2 (Mellin transforms).** (a) For $0<\sigma<1$: $\displaystyle\int_0^\infty\{1/x\}x^{s-1}dx=-\frac{\zeta(s)}s$ and $\displaystyle\int_0^\infty\{\theta/x\}x^{s-1}dx=-\theta^s\frac{\zeta(s)}s$ $(\theta>0)$.

(b) $\rho_\theta(x)=\theta\lfloor1/x\rfloor-\lfloor\theta/x\rfloor$, $\lvert\rho_\theta\rvert<1$, and $\rho_\theta=0$ on $(1,\infty)$. So $\rho_\theta\in H_0$.

(c) $F_\theta(s):=\int_0^1\rho_\theta(x)x^{s-1}dx$ is holomorphic on $\Re s>0$ and equals $-\zeta(s)(\theta^s-\theta)/s$ there (for $s\ne1$). Also $\int_0^1x^{s-1}dx=1/s$.

(d) On the critical line, $\mathcal M\rho_\theta(t)=-\zeta(s)(\theta^s-\theta)/s$, $\mathcal M\chi(t)=1/s$ and $\mathcal Mf_1(t)=-\zeta(s)/s$. In particular $t\mapsto\zeta(\frac12+it)/(\frac12+it)$ lies in $L^2(\mathbb R)$, with $\frac1{2\pi}\int\lvert\zeta(s)/s\rvert^2dt=\lVert f_1\rVert^2$.

*Proof.* (a) With $x=1/y$, the integral is $\int_0^\infty\{y\}y^{-s-1}dy=\int_0^1y^{-s}dy+\int_1^\infty\{y\}y^{-s-1}dy$. Both converge absolutely for $0<\sigma<1$. The first is $1/(1-s)$, and by (I2) the second is $(s/(s-1)-\zeta(s))/s=1/(s-1)-\zeta(s)/s$. The sum is $-\zeta(s)/s$. The second formula follows by the change of variables $x=\theta x'$.

(b) $\{\theta/x\}-\theta\{1/x\}=\theta/x-\lfloor\theta/x\rfloor-\theta/x+\theta\lfloor1/x\rfloor$. Both floors vanish for $x>1$. The value lies in $(-\theta,1)$.

(c) Since $\rho_\theta$ is bounded with support in $(0,1]$, $F_\theta$ is holomorphic on $\Re s>0$. For $0<\sigma<1$, (a) applied to the two terms of $\rho_\theta$ gives the formula. Both sides are holomorphic on $\Re s>0$ except possibly at $s=1$, so they agree there by the identity theorem.

(d) The functions are bounded near $0$ and $O(1/x)$ at infinity, so the integrals of Lemma 1 converge absolutely, and the values are those of (a)–(c) at $\sigma=\frac12$. $\square$ [Expository]

For $f\in\mathcal N$, say $f=\sum_kc_k\rho_{\theta_k}$, Lemma 2 gives $\int_0^1fx^{s-1}dx=-\zeta(s)A(s)/s$ with $A(s)=\sum_kc_k(\theta_k^s-\theta_k)$. For $\theta_k=1/n_k$, $A$ is a Dirichlet polynomial with $A(1)=0$.

**Lemma 3 (evaluation).** Let $0<a<1$ and $H_a=L^2\bigl((0,1),x^{2a-1}dx\bigr)$, so $H_{1/2}=H_0$. For $h\in H_a$ and $\Re s>a$,
$$\Bigl\lvert\int_0^1h(x)x^{s-1}dx\Bigr\rvert\le\frac{\lVert h\rVert_{H_a}}{\sqrt{2(\Re s-a)}} .$$

*Proof.* Write $x^{s-1}=x^{a-1/2}\cdot x^{s-a-1/2}$ and apply Cauchy–Schwarz: $\int_0^1x^{2\sigma-2a-1}dx=1/(2\sigma-2a)$. $\square$ [Expository]

**Lemma 4 (three distances).** With $d_N,d_N',d_N''$ as in Example 2,
$$d_N''\le d_N\le d_N'\le\bigl(1+\lVert f_1\rVert\bigr)d_N,\qquad\lVert f_1\rVert^2=\log2\pi-\gamma .$$
Consequently $\chi\in\overline{\mathcal N_{\mathrm d}}$ in $H_0$ if and only if $d_N\to0$, if and only if $\chi$ lies in the closure in $H$ of $\operatorname{span}\{f_n:n\ge1\}$. The same argument shows: $\chi\in\overline{\mathcal N}$ in $H_0$ if and only if $\chi$ lies in the closure in $H$ of $\operatorname{span}\{\{\theta/x\}:0<\theta\le1\}$.

*Proof.* Every $f=\sum_{n\le N}c_nf_n$ satisfies $\lVert\chi-f\rVert_H\ge\lVert\chi-f\rVert_{H_0}$, and $\chi f=\sum c_n\chi f_n$, so $d''_N\le d_N$. Since $\rho_{1/n}=f_n-\frac1nf_1$ is supported in $(0,1]$, the span in $d'_N$ is a subset of the span in $d_N$ with the same norm, so $d_N\le d'_N$. For the last inequality, let $f=\sum_{n\le N}c_nf_n$ and $A=\sum c_n/n$. For $x>1$ we have $f(x)=A/x$, so $\lVert\chi-f\rVert_H^2\ge\lvert A\rvert^2\int_1^\infty x^{-2}dx=\lvert A\rvert^2$. The function $g=f-Af_1=\sum_{n\ge2}c_n\rho_{1/n}$ lies in $\mathcal N_{\mathrm d}$, and $\lVert\chi-g\rVert\le\lVert\chi-f\rVert+\lvert A\rvert\lVert f_1\rVert\le(1+\lVert f_1\rVert)\lVert\chi-f\rVert$. Minimizing over $f$ gives $d'_N\le(1+\lVert f_1\rVert)d_N$. The value $\lVert f_1\rVert^2=\int_0^\infty\{y\}^2y^{-2}dy=\log2\pi-\gamma$ is Vasyunin's formula for $j=k=1$ (Remark 3), checked numerically in Example 2. Only its finiteness is used. The spans increase with $N$, so $\chi$ lies in a closure exactly when the corresponding distances tend to $0$. The continuous case is identical, with $A=\sum c_k\theta_k$ and $f(x)=A/x$ for $x>1$. $\square$ [Expository]

So this page's form of the criterion, Beurling's form in $L^2(0,1)$ [Beurling1955, p. 312], and Báez-Duarte's form in $L^2(0,\infty)$ [BaezDuarte2003, Theorem 1.1, arXiv p. 1] are the same statement.

**Lemma 5 (monotonicity of $\lvert\xi\rvert$ under RH).** Assume RH. For every real $t$, the function $\sigma\mapsto\lvert\xi(\sigma+it)\rvert$ is nondecreasing on $[\frac12,\infty)$. In fact, for $\sigma>\frac12$,
$$\frac\partial{\partial\sigma}\log\lvert\xi(\sigma+it)\rvert=\sum_\rho\frac{\sigma-\frac12}{(\sigma-\frac12)^2+(t-\gamma)^2}>0,\qquad\rho=\tfrac12+i\gamma .$$
Moreover $b_0=-\sum_\rho\Re(1/\rho)$, and $\sum_\rho m_\rho/\lvert\rho\rvert^2=2+\gamma-\log4\pi$, where $m_\rho$ is the multiplicity.

*Proof.* Taking the logarithmic derivative of (I4) gives
$$\frac{\xi'}\xi(s)=b_0+\sum_\rho\Bigl(\frac1{s-\rho}+\frac1\rho\Bigr),$$
with absolute and locally uniform convergence away from the zeros, since the summand is $s/(\rho(s-\rho))=O(\lvert\rho\rvert^{-2})$. The number $b_0$ is real, because $\xi$ is real on $\mathbb R$ and the zeros are symmetric under conjugation. Fix $t$ that is not an ordinate of a zero and put $s=\frac12+it$. Then $1-s=\overline s$. The relations $\xi(s)=\xi(1-s)$ and $\xi(\overline s)=\overline{\xi(s)}$ give $\frac{\xi'}\xi(s)=-\frac{\xi'}\xi(1-s)=-\overline{\frac{\xi'}\xi(s)}$, so $\Re\frac{\xi'}\xi(\frac12+it)=0$. Under RH, $\Re\frac1{\sigma+it-\rho}=\frac{\sigma-\frac12}{(\sigma-\frac12)^2+(t-\gamma)^2}$. This vanishes at $\sigma=\frac12$, and $\sum\Re(1/\rho)=\sum\frac{1/2}{1/4+\gamma^2}$ converges. Hence $0=b_0+\sum_\rho\Re(1/\rho)$. For $\sigma>\frac12$ there are no zeros on the horizontal line, and $\partial_\sigma\log\lvert\xi\rvert=\Re\frac{\xi'}\xi$ is the displayed positive sum. By continuity the monotonicity extends to $\sigma=\frac12$ (and is trivial if $\xi(\frac12+it)=0$). Finally, under RH $\overline\rho=1-\rho$, so $\lvert\rho\rvert^2=\rho(1-\rho)$ and $\frac1{\rho(1-\rho)}=\frac1\rho+\frac1{1-\rho}$. Summing over zeros with multiplicity, $\sum_\rho\lvert\rho\rvert^{-2}=2\sum_\rho\Re(1/\rho)=-2b_0=2+\gamma-\log4\pi$ by (I4). $\square$ [Expository]

The monotonicity is a classical consequence of the product formula. Bagchi uses it in the form $\lvert\xi(s)\rvert\le\lvert\xi(s+\varepsilon)\rvert$ [Bagchi2006, p. 141] [Paper], and notes that it is in fact equivalent to RH.

**Lemma 6 (two conditional bounds).** Assume RH.

(a) There is an absolute constant $C$ such that for $0<\delta\le\frac12$ and every real $t$ that is not an ordinate of a zero,
$$\Bigl\lvert\frac{\zeta(\frac12+it)}{\zeta(\frac12+\delta+it)}\Bigr\rvert\le C(1+\lvert t\rvert)^{\delta/2}\le C(1+\lvert t\rvert)^{1/4}.$$

(b) Let $D=\{\delta\in\mathbb C:0<\Re\delta<\frac34,\ \lvert\Im\delta\rvert<1\}$, let $\Lambda\subset D$ be compact and $\varepsilon>0$. There is $C_{\Lambda,\varepsilon}$ such that $\lvert1/\zeta(\frac12+\delta+it)\rvert\le C_{\Lambda,\varepsilon}(1+\lvert t\rvert)^{1/8+\varepsilon}$ for $\delta\in\Lambda$ and $t\in\mathbb R$.

*Proof.* Write $\Gamma_*(s)=\frac12s(s-1)\pi^{-s/2}\Gamma(s/2)$, so $\xi=\Gamma_*\zeta$ and $\Gamma_*$ has no zero on $\Re s\ge\frac12$ except $s=1$.

(a) Put $s=\frac12+it$. By Lemma 5, $\lvert\xi(s)\rvert\le\lvert\xi(s+\delta)\rvert$, so $\lvert\zeta(s)/\zeta(s+\delta)\rvert\le\lvert\Gamma_*(s+\delta)/\Gamma_*(s)\rvert$. For $\lvert t\rvert\ge4$, the rational factor $\lvert(s+\delta)(s+\delta-1)\rvert/\lvert s(s-1)\rvert$ is at most $5$, $\pi^{-\delta/2}\le1$, and (I5) with $b=1$ and $y=t/2$ gives $\lvert\Gamma(\frac{s+\delta}2)/\Gamma(\frac s2)\rvert\le e^{2K_1(1)}\lvert t/2\rvert^{\delta/2}$. For $\lvert t\rvert\le4$, the ratio $\lvert\Gamma_*(s+\delta)/\Gamma_*(s)\rvert$ is continuous on the compact set $[0,\frac12]\times[-4,4]$, because $\Gamma_*(\frac12+it)\ne0$.

(b) Write $\delta=\delta_1+i\eta$, $\sigma=\frac12+\delta_1$ and $T=t+\eta$. On $\Lambda$, $\sigma$ lies in a compact subinterval $[\frac12+\eta_0,\frac54-\eta_0]$, and $1+\lvert T\rvert\le2(1+\lvert t\rvert)$. If $\sigma\le1$, (I6) gives $\lvert1/\zeta(\sigma+iT)\rvert\le C(1+\lvert T\rvert)^\varepsilon$ for $\lvert T\rvert\ge T_0$. If $1\le\sigma\le\frac54$, Lemma 5 gives $\lvert\xi(\sigma+iT)\rvert\ge\lvert\xi(1+iT)\rvert$, hence
$$\Bigl\lvert\frac1{\zeta(\sigma+iT)}\Bigr\rvert\le\Bigl\lvert\frac{\Gamma_*(\sigma+iT)}{\Gamma_*(1+iT)}\Bigr\rvert\cdot\frac1{\lvert\zeta(1+iT)\rvert}\le C(1+\lvert T\rvert)^{(\sigma-1)/2+\varepsilon}$$
for $\lvert T\rvert\ge T_0$, by (I5) and (I6) at $\sigma=1$. Here $(\sigma-1)/2\le\frac18$. For $\lvert T\rvert\le T_0$ use continuity: under RH, $1/\zeta$ is continuous on the compact set $[\frac12+\eta_0,\frac54]\times[-T_0,T_0]$ (it vanishes at the pole $s=1$). $\square$ [Expository]

## Theorems and proofs

### Theorem 1 (approximation implies RH, with a quantitative bound)

**Theorem 1.** Let $\rho$ be a zero of $\zeta$ with $\beta=\Re\rho>\frac12$. Then $\lVert\chi-f\rVert_{H_0}\ge\sqrt{2\beta-1}/\lvert\rho\rvert$ for every $f\in\mathcal N$. Hence, if $\chi\in\overline{\mathcal N}$, then RH holds.

*Proof.* Let $f=\sum c_k\rho_{\theta_k}$. By Lemma 2(c), $\int_0^1f(x)x^{\rho-1}dx=-\zeta(\rho)A(\rho)/\rho=0$, while $\int_0^1\chi x^{\rho-1}dx=1/\rho$. Apply Lemma 3 with $a=\frac12$ and $h=\chi-f$: $1/\lvert\rho\rvert\le\lVert\chi-f\rVert/\sqrt{2\beta-1}$. $\square$ [Expository]

This is Beurling's argument for this direction, with Hölder's inequality in $L^p$ replaced by Cauchy–Schwarz [Beurling1955, (2)–(4), pp. 312–313]. Taking $\rho$ to be a hypothetical zero closest to the line $\Re s=1$ shows how a single zero keeps $\chi$ away from $\mathcal N$.

### Theorem 2 (RH implies approximation by $\theta=1/n$)

**Theorem 2.** If RH holds, then $\chi\in\overline{\mathcal N_{\mathrm d}}$ in $H_0$. Equivalently (Lemma 4), $d_N\to0$.

*Proof.* By (I8) it suffices to show: if $g\in H_0$ is orthogonal to every $\rho_{1/n}$ $(n\ge2)$, then $\langle\chi,g\rangle=0$. Fix such a $g$ and let $G=\mathcal Mg\in L^2(\mathbb R)$ (Lemma 1). Put $s=\frac12+it$ and
$$h(t)=\frac{\zeta(s)\,\overline{G(t)}}s .$$
*Step 1: $h\in L^1(\mathbb R)$.* This holds by Cauchy–Schwarz, since $\zeta(s)/s\in L^2$ (Lemma 2(d)) and $G\in L^2$. Let $c=\int h\,dt$.

*Step 2: the moment identity.* For every $n\ge1$,
$$\int_{-\infty}^\infty h(t)\,n^{-s}\,dt=\frac cn .$$
For $n=1$ this is the definition of $c$. For $n\ge2$, Lemmas 1 and 2(d) give $0=2\pi\langle\rho_{1/n},g\rangle=-\int(n^{-s}-n^{-1})h(t)\,dt$.

*Step 3: the shift $\delta>\frac12$.* Let $\frac12<\delta<\frac34$. On the critical line $\Re(s+\delta)>1$, so by (I3) $1/\zeta(s+\delta)=\sum_n\mu(n)n^{-\delta}n^{-s}$ with $\sum_n\lvert\mu(n)n^{-\delta}n^{-s}\rvert\le\zeta(\frac12+\delta)$. Since $h\in L^1$, we may integrate term by term, and Step 2 gives
$$\int h(t)\frac{dt}{\zeta(\frac12+\delta+it)}=c\sum_n\frac{\mu(n)}{n^{1+\delta}}=\frac c{\zeta(1+\delta)} .$$

*Step 4: analytic continuation in $\delta$.* For $\delta\in D$ (Lemma 6(b)) define
$$\psi(\delta)=\int h(t)\frac{dt}{\zeta(\frac12+\delta+it)}-\frac c{\zeta(1+\delta)} .$$
Under RH the integrand is holomorphic in $\delta\in D$ for each $t$, and $\zeta(1+\delta)$ is finite and nonzero for $\Re\delta>0$ by (I3). On a compact $\Lambda\subset D$, Lemma 6(b) and (I6) on the critical line bound the integrand by
$$C_\Lambda\,\lvert G(t)\rvert\,\frac{\lvert\zeta(\frac12+it)\rvert(1+\lvert t\rvert)^{1/8+\varepsilon}}{\lvert\frac12+it\rvert}\le C'_\Lambda\,\lvert G(t)\rvert(1+\lvert t\rvert)^{-7/8+2\varepsilon},$$
which is integrable by Cauchy–Schwarz when $\varepsilon<\frac3{16}$. By dominated convergence $\psi$ is continuous on $D$. By Fubini and Cauchy's theorem its integral over every triangle in $D$ vanishes, so $\psi$ is holomorphic by (I7). By Step 3, $\psi=0$ on the real segment $(\frac12,\frac34)$. Since $D$ is connected, $\psi\equiv0$ on $D$, in particular for $0<\delta\le\frac12$.

*Step 5: $\delta\to0^+$.* For real $0<\delta\le\frac12$ and $t$ not an ordinate of a zero,
$$h(t)\frac1{\zeta(s+\delta)}=\frac{\overline{G(t)}}s\cdot\frac{\zeta(s)}{\zeta(s+\delta)} .$$
By Lemma 6(a) this is bounded by $C\lvert G(t)\rvert(1+\lvert t\rvert)^{1/4}/\lvert s\rvert$, which is integrable by Cauchy–Schwarz. It tends to $\overline{G(t)}/s$ as $\delta\to0^+$ for every $t$ that is not an ordinate, that is, almost everywhere. Also $1/\zeta(1+\delta)\to0$, because $\zeta$ has a pole at $1$. Dominated convergence turns $\psi(\delta)=0$ into
$$\int\frac{\overline{G(t)}}{\frac12+it}\,dt=0,$$
that is, $2\pi\langle\chi,g\rangle=\int\mathcal M\chi\,\overline{\mathcal Mg}\,dt=0$ by Lemmas 1 and 2(d). $\square$ [Expository]

**Where RH enters.** RH is used three times: the integrand of Step 4 is holomorphic in $\delta$ on $D$; the bound (I6) dominates it there; and Lemma 5, through Lemma 6, controls the limit in Step 5. Steps 1–3 are unconditional.

**Comparison with the literature.** Báez-Duarte proves Theorem 2 by showing that $\sum_{n\le M}\mu(n)n^{-\varepsilon}f_n$ converges in $H$ as $M\to\infty$. For this he needs Littlewood's theorem that $\sum\mu(n)n^{-s}$ converges to $1/\zeta(s)$ for $\Re s>\frac12$ under RH, a uniform version due to Balazard and Saias, the Lindelöf hypothesis, and a Gamma-ratio bound [BaezDuarte2003, Lemmas 2.1–2.2 and §2.2, arXiv pp. 3–5] [Paper]. Bagchi's proof uses Lemma 5 in place of Báez-Duarte's functional-equation lemma, but still uses a uniform Littlewood lemma whose proof he omits [Bagchi2006, Lemma 3 and proof of Theorem 2, pp. 140–141] [Paper]. The proof above tests against the orthogonal complement instead of constructing approximants. It needs only the pointwise bound $1/\zeta=O(t^\varepsilon)$ of (I6), and it never sums $\sum\mu(n)n^{-s}$ outside its half-plane of absolute convergence. The price is that it gives no explicit approximating sequence. Beurling's own proof of this direction also goes through the dual space, but it uses his theorem on characters in dilation-invariant subspaces [Beurling1955, (5)–(9), pp. 313–314] [Paper].

### Theorem 3 (Nyman–Beurling) and Theorem 4 (Báez-Duarte)

**Theorem 3.** The Riemann hypothesis holds if and only if $\chi$ belongs to the closure of $\mathcal N=\operatorname{span}\{\rho_\theta:0<\theta\le1\}$ in $L^2(0,1)$.

**Theorem 4.** The Riemann hypothesis holds if and only if $\chi$ belongs to the closure of $\mathcal N_{\mathrm d}=\operatorname{span}\{\rho_{1/n}:n\ge2\}$ in $L^2(0,1)$; equivalently, if and only if $d_N\to0$.

*Proof of both.* If RH holds, Theorem 2 gives $\chi\in\overline{\mathcal N_{\mathrm d}}\subset\overline{\mathcal N}$. If $\chi\in\overline{\mathcal N}$ (in particular if $\chi\in\overline{\mathcal N_{\mathrm d}}$), Theorem 1 gives RH. The reformulation through $d_N$ is Lemma 4. $\square$ [Expository]

Theorem 3 is the $p=2$ case of Beurling's theorem [Beurling1955, Theorem, p. 312], stated there for the space $C$ of sums $\sum c_\nu\{\theta_\nu/x\}$ with $\sum c_\nu\theta_\nu=0$, which is exactly $\mathcal N$. Nyman's thesis (Uppsala, 1950) proved the $L^2$ case; we have not seen it. Theorem 4 is [BaezDuarte2003, Theorem 1.1, arXiv p. 1], stated there in $L^2(0,\infty)$ and transferred here by Lemma 4.

## The distance $d_N$

**Definition.** $d_N^2=\inf_{c\in\mathbb C^N}\bigl\lVert\chi-\sum_{n=1}^Nc_n\{1/(nx)\}\bigr\rVert^2_{L^2(0,\infty)}$. By Lemmas 1 and 2,
$$d_N^2=\inf_{A}\frac1{2\pi}\int_{-\infty}^\infty\bigl\lvert1-\zeta A(\tfrac12+it)\bigr\rvert^2\frac{dt}{\frac14+t^2},$$
where $A$ runs over Dirichlet polynomials $\sum_{n\le N}a_nn^{-s}$ [BCF2013, p. 1]. By Theorem 4, RH is equivalent to $d_N\to0$.

**Burnol's lower bound** [Paper]. Unconditionally,
$$\liminf_{N\to\infty}d_N^2\log N\ \ge\ \sum_{\Re\rho=1/2}\frac{m_\rho^2}{\lvert\rho\rvert^2},$$
the sum running over distinct zeros on the critical line, with $m_\rho$ the multiplicity. Burnol proves this for the distance $D(\lambda)$ from $\chi$ to the span of $\{\theta/x\}$, $\lambda\le\theta\le1$, in the form $\liminf_{\lambda\to0}D(\lambda)\sqrt{\log(1/\lambda)}\ge\bigl(\sum m_\rho^2/\lvert\rho\rvert^2\bigr)^{1/2}$ [Burnol2002, Theorem 1.3, arXiv p. 3]. The discrete statement follows because $\{1/(nx)\}$ with $n\le N$ is $\{\theta/x\}$ with $\theta=1/n\ge1/N$, so $d_N\ge D(1/N)$. The earlier bound of Báez-Duarte, Balazard, Landreau and Saias counts each zero once [BBLS2000], as quoted in [Burnol2002, Theorem 1.2, arXiv p. 3] and [BCF2013, pp. 1–2]. If RH fails, the left side is $+\infty$ by Theorem 1.

**The conjectured asymptotic** [Paper]. It is expected that
$$d_N^2\sim\frac1{\log N}\sum_{\Re\rho=1/2}\frac{m_\rho^2}{\lvert\rho\rvert^2}$$
[BCF2013, (1), p. 2]. Under RH with all zeros simple, Lemma 5 evaluates the sum, and the conjecture reads $d_N^2\sim(2+\gamma-\log4\pi)/\log N=0.0461914\ldots/\log N$. Bettin, Conrey and Farmer prove this asymptotic for the polynomial $V_N(s)=\sum_{n\le N}(1-\frac{\log n}{\log N})\mu(n)n^{-s}$, assuming RH and $\sum_{\lvert\gamma\rvert\le T}\lvert\zeta'(\rho)\rvert^{-2}\ll T^{3/2-\delta}$ [BCF2013, Theorem 1, p. 2]. Since $d_N$ is a minimum, this gives the conjectured upper bound under those hypotheses. Under RH alone, the upper bound they quote is $d_N^2\ll(\log\log N)^{5/2+\varepsilon}/\sqrt{\log N}$, due to Balazard and de Roton [BCF2013, p. 1]. Example 2 shows $d_N^2\log N\approx0.047$ for $40\le N\le200$, and Example 3 shows that $V_N$ itself is still far from optimal at $N=200$.

Burnol explains the constant with a finite model. If $Q$ is a polynomial with all its roots on the unit circle, the best $L^2(S^1)$ approximation of $1$ by $QA$ with $\deg A\le N$ has error $\sim N^{-1}\sum_\alpha m_\alpha^2$ [Burnol2002, Theorem 1.4, arXiv p. 3]. Here $\log N$ plays the role of $N$, and the weight $1/\lvert\rho\rvert^2$ comes from the factor $1/s$.

## Anti-controls with proofs

**Proposition 6 (weights and $L^p$).** (a) Let $0<a<\frac12$. For every $f\in\mathcal N$,
$$\lVert\chi-f\rVert_{H_a}\ge\frac{\sqrt{2(\frac12-a)}}{\lvert\rho_1\rvert},$$
so $\chi\notin\overline{\mathcal N}$ in $H_a$, unconditionally. For $a=\frac14$ the bound is $0.049995$.

(b) Let $\frac12<a<1$. If RH holds, then $\chi\in\overline{\mathcal N}$ in $H_a$. If $\chi\in\overline{\mathcal N}$ in $H_a$, then $\zeta\ne0$ on $\Re s>a$.

(c) Let $2<p<\infty$ and $q=p/(p-1)$. For every $f\in\mathcal N$, $\lVert\chi-f\rVert_{L^p(0,1)}\ge\bigl(q(\frac12-\frac1p)\bigr)^{1/q}/\lvert\rho_1\rvert$. For $p=4$ this is $0.0310$.

*Proof.* (a) $\rho_1$ is a zero with $\Re\rho_1=\frac12>a$. Argue as in Theorem 1, using Lemma 3 with this $a$. (b) On $(0,1)$, $x^{2a-1}\le1$, so $\lVert\cdot\rVert_{H_a}\le\lVert\cdot\rVert_{H_0}$, and Theorem 2 applies. The second statement follows from Lemma 3 as in Theorem 1. (c) By Hölder, $\lvert\int_0^1hx^{s-1}dx\rvert\le\lVert h\rVert_p\bigl(q(\sigma-\frac1p)\bigr)^{-1/q}$ for $\sigma>\frac1p$. Argue as in Theorem 1 at $\rho_1$. $\square$ [Expository]

So the exponent $2$ and the flat weight are what place the threshold exactly on the critical line. Beurling's theorem gives the full $L^p$ picture: $\mathcal N$ is dense in $L^p(0,1)$, $1<p<\infty$, if and only if $\zeta$ has no zeros in $\Re s>1/p$ [Beurling1955, Theorem, p. 312] [Paper]. For $p<2$ that is a zero-free half-plane strictly to the right of the critical line, so it is no longer RH. For $p>2$ it is false, and part (c) gives an explicit bound.

**Proposition 7 (dropping the subtraction does not matter).** Let $g_\theta=\chi\cdot\{\theta/x\}\in H_0$ and $\mathcal N^+=\operatorname{span}\{g_\theta:0<\theta\le1\}$. Then $\chi\in\overline{\mathcal N^+}$ if and only if RH holds. The same holds for $\theta=1/n$, $n\ge1$.

*Proof.* Since $g_\theta=\rho_\theta+\theta g_1$, we have $\mathcal N^+=\mathcal N+\mathbb Cg_1$, and $\overline{\mathcal N^+}=\overline{\mathcal N}+\mathbb Cg_1$ (a closed subspace plus a finite-dimensional one is closed). If RH holds, $\chi\in\overline{\mathcal N}\subset\overline{\mathcal N^+}$ by Theorem 3. Conversely, suppose $\chi-cg_1\in\overline{\mathcal N}$ for some $c\in\mathbb C$, and suppose $\zeta(\rho)=0$ with $\Re\rho>\frac12$. By (I2), for $0<\sigma<1$,
$$\int_0^1\{1/x\}x^{s-1}dx=-\frac{\zeta(s)}s-\int_1^\infty x^{s-2}dx=-\frac{\zeta(s)}s+\frac1{s-1},$$
and both sides continue holomorphically to $\Re s>0$, $s\ne1$. Every element of $\overline{\mathcal N}$ has transform vanishing at $\rho$ and at $\overline\rho$: this holds on $\mathcal N$ by Lemma 2(c), and passes to the closure by Lemma 3. Evaluating $\chi-cg_1$ at $\rho$ and $\overline\rho$ gives $\frac1\rho=\frac c{\rho-1}$ and $\frac1{\overline\rho}=\frac c{\overline\rho-1}$. Hence $c=1-\frac1\rho=1-\frac1{\overline\rho}$, so $\rho$ is real. But $\zeta(\sigma)<0$ for $0<\sigma<1$ ([Lemma B(c) of the Riemann–von Mangoldt companion](03-riemann-von-mangoldt-zero-counting.md#lemma-b-the-completed-function)), a contradiction. The discrete case is identical, with Theorem 4. $\square$ [Expository]

The obstruction is a linear condition at each zero. One extra direction can satisfy one such condition, but the zeros of $\zeta$ come in conjugate pairs. Numerically, $d_N''^2$ and $d_N'^2$ differ by less than $3\%$ for $N\ge20$ (Example 2).

## Remarks

1. **The Hardy-space picture (Bagchi).** Let $\Omega=\{\Re s>\frac12\}$. Bagchi observes that the Mellin transform maps $L^2(0,1)$ isometrically into the Hardy space $H^2(\Omega)$, that $\mathcal N$ maps to the span of $F_\lambda(s)=(\lambda^s-\lambda)\zeta(s)/s$, and that $\overline{\mathcal N}$ is invariant under multiplication by the inner functions $\mu^{s-1/2}$, $0<\mu\le1$ [Bagchi2006, Theorems 2 and 5, pp. 139 and 142; proof of Theorem 5, pp. 143–144] [Paper]. In this language, RH says that $\zeta$ has approximate inverses in the weighted Hardy space with weight $\lvert1/s\rvert^2$ [Bagchi2006, Remark 6, p. 144]. Bagchi also gives a sequence-space form: RH holds if and only if the sequences $(\{n/l\})_{n\ge1}$, $l\ge1$, are total in the weighted space $\ell^2(1/(n(n+1)))$ [Bagchi2006, Theorem 1, p. 137]. He notes that this totality form may be new. Its translation to $L^2(0,1)$ is Theorem 7 of his paper, on functions constant on each interval $(\frac1{n+1},\frac1n]$ [Bagchi2006, Theorem 7, p. 145] [Paper]. That these are step functions is Lemma 2(b).
2. **The classical route through Beurling–Lax.** Lemma 2 shows that $\overline{\mathcal N}$ is invariant under the dilations $f(x)\mapsto f(x/\mu)\mathbf 1_{(0,\mu)}$. Beurling notes this invariance, and it is the starting point of the original proofs [Beurling1955, p. 312]. In the Hardy space it becomes invariance under multiplication by $\mu^{s}$. A closed subspace of $H^2(\Omega)$ invariant under all these multiplications has the form $\Theta H^2(\Omega)$ for an inner function $\Theta$ (Lax's half-plane version of Beurling's theorem). The criterion then says that $\Theta$ is constant exactly under RH. Proving this needs the inner–outer factorization of the functions $F_\lambda$ on $\Omega$. Burnol remarks that what is at work in the theorem is the factorization of functions in the Hardy space of a half-plane [Burnol2002, arXiv p. 2]. This page avoids that route. The disk version of Beurling's theorem is proved in the [Chapter 14 companion](14-beurling-shift-invariant-subspaces.md); its half-plane form is not used here.
3. **Vasyunin's formula.** For coprime $m,n$,
$$mn\int_0^\infty\Bigl\{\frac1{nx}\Bigr\}\Bigl\{\frac1{mx}\Bigr\}dx=\frac{\log2\pi-\gamma}2(m+n)+\frac{m-n}2\log\frac nm-\frac\pi2\sum_{k=1}^{n-1}\Bigl\{\frac{mk}n\Bigr\}\cot\frac{\pi k}n-\frac\pi2\sum_{l=1}^{m-1}\Bigl\{\frac{nl}m\Bigr\}\cot\frac{\pi l}m,$$
and $\langle f_j,f_k\rangle=\langle f_{j/g},f_{k/g}\rangle/g$ with $g=\gcd(j,k)$. This is [Vasyunin1995], quoted from [DarsesHillion2021, p. 2], who cite [BBLS2000, p. 141] [Paper]. We did not prove it. We checked it to $40$ digits for $(m,n)\in\{(1,1),(1,2),(2,3),(3,5),(4,7)\}$ against an exact evaluation of the integral (the step-function method of Example 1), and our two computations of $d_N'^2$ for $N\le12$, one using the formula and one not, agree to $10^{-12}$. The cotangent sums are the subject of the Bettin–Conrey reciprocity formula. Vasyunin's paper is titled "On a biorthogonal system related with the Riemann hypothesis" [Vasyunin1995]; we have not read it.
4. **Why the convergence is slow.** Burnol's bound says that $d_N$ cannot decay faster than $(\log N)^{-1/2}$, whatever the coefficients. Every zero on the line contributes a fixed amount $m_\rho^2/\lvert\rho\rvert^2$ to $d_N^2\log N$, and the first zero alone contributes $1/(\frac14+\gamma_1^2)=0.0050$, about one ninth of $C$. A numerical value of $d_N$, however small, therefore gives no evidence for or against RH. A single zero off the line would make $d_N$ bounded below (Theorem 1), but by $\sqrt{2\beta-1}/\lvert\rho\rvert$, which is tiny for zeros near the line or high up.
5. **Status of the inputs.** Theorem 2 uses the conditional bound $1/\zeta(s)=O(t^\varepsilon)$, quoted from Titchmarsh's tract (I6). The tract proves it from Borel–Carathéodory and Hadamard's three-circles theorem applied to $\log\zeta$, which is holomorphic on $\Re s>\frac12$ under RH. The book has [Hadamard's three-circles theorem](HADAMARD_THREE_CIRCLES_LOG_CONVEXITY_TEXTBOOK_EN.md) but not this application, so (I6) stays [Paper].

## Relation to Chapter 1 and to the archive

Chapter 1 checks that the archive's final theorem `riemannHypothesis : RiemannHypothesis` (`src/Main.lean:4`) states Mathlib's `RiemannHypothesis` ([§1.2.1](01-statement-and-fidelity.md#121-the-definition)) [Lean, read]. Theorems 3 and 4 are equivalent to that same proposition. The equivalence is a theorem of analysis proved on this page, not a definitional unfolding. Our search of the archive found the following.

- **No Nyman–Beurling object.** A case-insensitive search of `src/` for `nyman`, `beurling`, `baez`, `burnol`, `vasyunin` and `bagchi` returns nothing. The archive defines no space spanned by dilated fractional parts and no distance $d_N$. The main proof does not pass through this criterion: `riemannHypothesis` is a terminal theorem, obtained from `UpperTheory.EveryCharacter` by `rhOfAll` ([§1.4.2](01-statement-and-fidelity.md#142-from-one-half-plane-to-five-theorems)).
- **Shared inputs on the main path.** Two inputs of this page are archive declarations reachable from `riemannHypothesis` (our export-closure check, 196 s CPU): the fractional-part formula (I2), `GlobalTheory.ZetaHalfPlane.zeta_eq`, which the archive uses for a bound on $\zeta$ near $\Re s=1$ on the way to the zero-free region and Linnik's theorem (`norm_zeta_sub_le` → `ZetaLocal.norm_zeta₁_le` → `ZeroFreePrincipal.zero_free`); and the $L^1\cap L^2$ Plancherel identity (I1), `GlobalTheory.GallagherLemma.plancherel`, which it uses for Gallagher's lemma and the hybrid large sieve (`GallagherLemma.exp_sum` → `gallagher` → `HybridLargeSieve.hybrid_large_sieve`). The archive uses both for purposes unrelated to the criterion. `GlobalTheory.ZetaHalfPlane.fractInt_eq_mellin` identifies the archive's integral $\int_1^\infty\{t\}t^{-s-1}dt$ with Mathlib's `mellin` of a cut-off fractional part, the same object as Lemma 2(a) after $x\mapsto1/x$.
- **What the archive does not have.** The $L^2$ Mellin isometry of Lemma 1, the conditional bounds (I6), and the Hadamard product (I4) do not occur in the archive in this form. These are the inputs a formalization of Theorem 2 would need.

## Notes

- **Status.** Lemmas 1–6, Theorems 1–4 and Propositions 6–7 are textbook proofs written for this page [Expository]. Their external inputs are labeled: (I1), (I3) and (I8) are [Lean] (pinned Mathlib `0df444a`), (I2) is [Lean, read] (A2), (I4) and (I6) are [Paper] with page numbers, and (I5), (I7) are proved on other pages of this book. Burnol's lower bound, the conjectured asymptotic, the Bettin–Conrey–Farmer theorem and Vasyunin's formula are stated only [Paper]. The tables are computations, not proofs; Vasyunin's formula enters only through them.
- **What was not read.** Nyman's 1950 Uppsala thesis, Vasyunin's 1995 paper, the BBLS 2000 article (Elsevier) and Balazard–Saias 1998 were not read. Their statements are quoted from Báez-Duarte, Burnol, Bagchi, Bettin–Conrey–Farmer and Darses–Hillion, with the quoting page given. Titchmarsh's 1951 monograph has no open copy, so the conditional bounds are taken from his 1930 tract, where they are Theorem 53 and §5.13.
- **Possible strengthening.** Step 4 of Theorem 2 needs $1/\zeta$ only to polynomial growth $(1+\lvert t\rvert)^{A}$ with $A<\frac12$ on compact subsets of $\Re s>\frac12$, given $\zeta(\frac12+it)=O(t^\varepsilon)$. A proof of such a bound from Lemma 5 and the zero count would remove (I6). We did not find one.
