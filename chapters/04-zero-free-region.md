# The de la Vallée Poussin zero-free region for $\zeta(s)$

> **[Lean, read]** Classical companion to Chapter 4. The theorem of this page is proved in the pinned archive as `Formalism.ZF.zeroFreeRegion` (`src/Formalism/ZeroFreeRegion/FinalZFR.lean:17–19`), and every proof body behind it that is not already read elsewhere in this book is read here at R3. The textbook proofs below follow the archive's route and constants, so the status tag covers the proofs, not only the statements. [Sources and declaration map](../sources/SOURCES.md#ch04-zero-free-region-sources)

## Motivation

Chapter 4 uses two kinds of zero-free statements. The first is the width-$1/400$ zero-free box of `PairGood` (Definition 4.2), a hypothesis about specific quadratic twists that the sieve of §4.4 must produce. The second is the classical region of Hadamard and de la Vallée Poussin, which is unconditional and is simply quoted in §4.7.5 as the input `ZFRDirichlet` of the Landau–Page step `page_across`. Section 4.7.5 records that this input is proved in the archive by `zFRDirichlet` (`src/Formalism/LandauZeroFreeBounds/NoZeroComplex.lean:32–33`) and leaves its body at R2. That body has a one-line shape: it feeds the zeta zero-free region `Formalism.ZF.zeroFreeRegion` into a Dirichlet-character version. This page reads the zeta half.

The statement is the following. There is $c>0$ such that

$$
\zeta(\sigma+it)\neq0\qquad\text{whenever}\qquad \sigma\ \ge\ 1-\frac{c}{\log(\lvert t\rvert+2)}\quad\text{and}\quad \sigma+it\ne1 .
$$

Three facts are combined. On $\Re s>1$ the Euler product makes $-\zeta'/\zeta$ a Dirichlet series with nonnegative coefficients, and the trigonometric inequality $3+4\cos\theta+\cos2\theta\ge0$ turns that positivity into an inequality between the values at $\sigma$, $\sigma+it$ and $\sigma+2it$. Near a hypothetical zero $\rho=\beta+it$, the function $-\zeta'/\zeta$ has a pole with residue $-m_\rho$, and the local Landau expansion of §4.8.8.3 shows that this pole dominates $-\Re\zeta'/\zeta(\sigma+it)$ from above, with an error of size $\log\lvert t\rvert$. On the real axis $-\zeta'/\zeta(\sigma)$ is at most $1/(\sigma-1)$ plus a constant. Choosing $\sigma-1$ of size $1/\log\lvert t\rvert$ makes the three estimates incompatible unless $\sigma-\beta$ is also of size $1/\log\lvert t\rvert$.

The region matters for Part I because it gives the prime number theorem with the error term $x\exp(-c'\sqrt{\log x})$, which is the shape of the unconditional inputs in §4.7.5 (`PNTAPRelW`) and of the archive's `GzPNT`. The last section of this page states that route and identifies the archive declarations, without proving it.

## Examples

**Example 1 (the trigonometric inequality and why the weights are $3,4,1$).** For every real $\theta$,

$$
3+4\cos\theta+\cos2\theta=3+4\cos\theta+2\cos^2\theta-1=2(1+\cos\theta)^2\ \ge\ 0 .
$$

A nonnegative combination $a_0+a_1\cos\theta+a_2\cos2\theta$ is useful in the proof only if $a_1>a_0$: the term with weight $a_0$ is evaluated on the real axis, where $-\zeta'/\zeta(\sigma)$ is about $1/(\sigma-1)$, and the term with weight $a_1$ carries the pole $-1/(\sigma-\beta)$ of a zero at $\beta+it$. The contradiction needs $a_1/(\sigma-\beta)$ to beat $a_0/(\sigma-1)$ even when $\beta$ is close to $1$, so $a_1>a_0$ is forced. The polynomial $2(1+\cos\theta)^2$ is the simplest such combination; its weights give the ratio $a_1/a_0=4/3$. Larger ratios are the subject of the literature on explicit constants (see the remarks).

**Example 2 (the three series at $\sigma=2$ and the first zero height).** Take $t=\gamma_1\approx14.134725$, the height of the first zero $1/2+i\gamma_1$ [Odlyzko]. Summing $\Lambda(n)n^{-2}\cos(kt\log n)$ for $n\le3\cdot10^5$, with a tail bounded by $8(\log N+1)/N<4\cdot10^{-4}$ (`verify.py`),

$$
-\frac{\zeta'}{\zeta}(2)\approx0.5700,\qquad
\Re\Bigl(-\frac{\zeta'}{\zeta}(2+it)\Bigr)\approx-0.3454,\qquad
\Re\Bigl(-\frac{\zeta'}{\zeta}(2+2it)\Bigr)\approx0.2425 ,
$$

and the combination $3\cdot0.5700-4\cdot0.3454+0.2425\approx0.5709$ is positive, as Lemma 1 requires. The middle value is negative: the zero at $1/2+i\gamma_1$ pulls $-\Re\zeta'/\zeta(\sigma+i\gamma_1)$ down, which is exactly the effect the proof exploits when $\sigma$ is close to $\beta$.

**Example 3 (the width of the region).** With the archive's constant $c=1/200000$ of Theorem 12, the region at height $t=\gamma_1$ is $\sigma\ge1-1/(200000\log(16.13))\approx0.9999982$, at $t=10^3$ it is $\sigma\ge0.99999928$, and at $t=10^6$ it is $\sigma\ge0.99999964$. The best published classical constant, $1/5.558691$ with $\log\lvert t\rvert$ in place of $\log(\lvert t\rvert+2)$ [MossinghoffTrudgianYang2024], gives $\sigma\ge0.932$, $0.974$ and $0.987$ at the same heights. The first zero has real part $1/2$ and is far from both boundaries. The width $c/\log(\lvert t\rvert+2)$ tends to $0$: the classical method never gives a zero-free strip of positive width, and it is not known that any such strip exists.

## Definitions

Throughout, $s=\sigma+it$, $L=L(t)=\log(\lvert t\rvert+2)$, and $\Lambda$ is the von Mangoldt function. For $\sigma>1$ the Euler product gives the absolutely convergent series

$$
-\frac{\zeta'}{\zeta}(s)=\sum_{n\ge1}\frac{\Lambda(n)}{n^{s}},
\qquad
\Re\Bigl(-\frac{\zeta'}{\zeta}(\sigma+it)\Bigr)=\sum_{n\ge1}\frac{\Lambda(n)}{n^{\sigma}}\cos(t\log n).
$$

In the pinned Mathlib this is `LSeries_vonMangoldt_eq_deriv_riemannZeta_div` (`Mathlib/NumberTheory/LSeries/Dirichlet.lean:436–442`), proved from the Euler products `riemannZeta_eulerProduct` and `LSeries_vonMangoldt_eq` of the same files, with summability `LSeriesSummable_vonMangoldt` (`:381`). The archive reads these statements only (R2) [Lean, read].

**Definition (zero-free region, `ZeroFreeRegion`).** The proposition `Formalism.ZF.ZeroFreeRegion` (`src/Formalism/ZeroFreeRegion/Statement.lean:9–10`) says: there is $c>0$ such that for every $s\ne1$ with $1-c/\log(\lvert\Im s\rvert+2)\le\Re s$ one has $\zeta(s)\ne0$. The exclusion $s\ne1$ is needed only because Lean assigns $\zeta(1)$ a junk value; the point $1$ is a pole.

**Definition (small-height zero-freeness, `SmallHeight`).** For every $T$ there is $c_2>0$ such that $\zeta(s)\ne0$ whenever $\lvert\Im s\rvert\le T$, $1-c_2\le\Re s$ and $s\ne1$ (`SmallHeightLogDeriv.lean:35–36`).

**Consumed statements.** Three published results of Chapter 4 are used without reproof.

- *Local Landau expansion* (Lemma 4.8.8.3; archive `LandauLocal`, `SmallHeightLogDeriv.lean:52–61`, proved by `landauLocal`, `FinalZFR.lean:15`). Let $r>0$, $M\ge1$, let $f$ be holomorphic on $\overline B(c,r)$ with $f(c)\ne0$ and $\lvert f(w)\rvert\le M\lvert f(c)\rvert$ on the disc. Then the set $Z$ of zeros of $f$ in $\overline B(c,r/3)$ is finite, each $\rho\in Z$ has order $m_\rho\ge1$ with $\sum_\rho m_\rho\le\log M/\log2$, and for every $z\in\overline B(c,r/6)$ with $f(z)\ne0$,
  $$\Bigl\lvert\frac{f'}{f}(z)-\sum_{\rho\in Z}\frac{m_\rho}{z-\rho}\Bigr\rvert\le\frac{72\log M}{r}.$$
- *Growth of $\zeta$* (Lemma 4.10.15; archive `growthBound`, `ZetaGrowth.lean:78–96`). For $\Re s>0$, $s\ne1$: $\lvert\zeta(s)\rvert\le1+1/\lvert s-1\rvert+\lvert s\rvert(1+1/\Re s)$.
- *Right half-plane bound* (Theorem 4.10.21; archive `logDerivBoundRightHalfPlane`, `LogDerivRight.lean:11–42`). There is $C_R\ge0$ with $\lvert\zeta'/\zeta(s)\rvert\le1/(\sigma-1)+C_R$ for all $\sigma>1$; §4.10.10 shows $C_R=22$ works. Lemma 2 below gives a smaller constant on the real axis, which is all this page needs.

## Lemmas

**Lemma 1 (Mertens' inequality; `mertensInequality`, `ThreeFourOne`) [Lean, read].** For $\sigma>1$ and real $t$,

$$
3\Bigl(-\frac{\zeta'}{\zeta}(\sigma)\Bigr)+4\,\Re\Bigl(-\frac{\zeta'}{\zeta}(\sigma+it)\Bigr)+\Re\Bigl(-\frac{\zeta'}{\zeta}(\sigma+2it)\Bigr)\ \ge\ 0 .
$$

*Proof.* Each of the three quantities is the sum of a convergent series of real terms: the $n$-th terms are $\Lambda(n)n^{-\sigma}$, $\Lambda(n)n^{-\sigma}\cos(t\log n)$ and $\Lambda(n)n^{-\sigma}\cos(2t\log n)$. The weighted sum of the three series is the series of $a_n(3+4\cos\theta_n+\cos2\theta_n)$ with $a_n=\Lambda(n)n^{-\sigma}\ge0$ and $\theta_n=t\log n$. By Example 1 every term is $2a_n(1+\cos\theta_n)^2\ge0$, so the sum is nonnegative. $\square$

*Archive.* `ThreeFourOne.lean:11–28` computes the real part of one term (`re_term_vonMangoldt`), `:30–36` identifies the real part of the series with the real part of $-\zeta'/\zeta$ via the Mathlib identity, `:38–41` is the inequality $3a+4a\cos\theta+a\cos2\theta\ge0$ (`comb_nonneg`, by `cos_two_mul` and $a(1+\cos\theta)^2\ge0$), and `:46–65` adds the three `HasSum` statements and applies `HasSum.nonneg`. Read in full.

**Lemma 2 (real-axis bound) [Expository].** For every real $\sigma>1$,

$$
0\le-\frac{\zeta'}{\zeta}(\sigma)\le\frac1{\sigma-1}+1+\frac1e .
$$

*Proof.* The function $x\mapsto x^{-\sigma}\log x$ on $[1,\infty)$ vanishes at $1$, increases up to $x=e^{1/\sigma}$ and decreases afterwards, with maximum $1/(e\sigma)\le1/e$. For a nonnegative function that increases then decreases, the sum over integers $n\ge2$ is at most the integral over $[1,\infty)$ plus the maximum. Hence

$$
-\zeta'(\sigma)=\sum_{n\ge2}\frac{\log n}{n^{\sigma}}\le\int_1^\infty\frac{\log x}{x^{\sigma}}\,dx+\frac1e=\frac1{(\sigma-1)^2}+\frac1e .
$$

Also $\zeta(\sigma)=\sum_{n\ge1}n^{-\sigma}\ge\sum_{n\ge1}\int_n^{n+1}x^{-\sigma}dx=1/(\sigma-1)$. For $1<\sigma\le2$ dividing gives $-\zeta'/\zeta(\sigma)\le1/(\sigma-1)+(\sigma-1)/e\le1/(\sigma-1)+1/e$. For $\sigma>2$ the series $\sum\Lambda(n)n^{-\sigma}$ is decreasing in $\sigma$, so $-\zeta'/\zeta(\sigma)\le-\zeta'/\zeta(2)\le1+1/e$. Both cases are covered by the stated bound. Nonnegativity is clear from the series. $\square$

The archive's `logDerivBoundRightHalfPlane` proves the complex version with an unspecified constant, by Mathlib's `log_deriv_riemannZeta_add_inv_sub_bounded` (`ZetaAsymp.lean:644–647`) near $1$ and monotonicity of $\lambda(\sigma)=\sum\Lambda(n)n^{-\sigma}$ away from $1$; §4.10.10 reads it. The explicit value $1+1/e<1.37$ is used here only to make the height threshold $t_0$ of Theorem 11 numerical.

**Lemma 3 (inverse bound; `zetaInvBound_statement`, `ZetaInvBound`) [Lean, read].** For $\sigma=\Re s>1$,

$$
\frac1{\lvert\zeta(s)\rvert}\le1+\frac1{\sigma-1}=\frac{\sigma}{\sigma-1}.
$$

*Proof.* For $\Re s>1$ the Dirichlet series of $1$ and of the Möbius function multiply to $1$, so $1/\zeta(s)=\sum_{n\ge1}\mu(n)n^{-s}$. Since $\lvert\mu(n)\rvert\le1$,

$$
\frac1{\lvert\zeta(s)\rvert}\le\sum_{n\ge1}n^{-\sigma}=1+\sum_{n\ge1}(n+1)^{-\sigma}\le1+\int_1^\infty x^{-\sigma}dx=1+\frac1{\sigma-1}.
$$

The comparison of the shifted sum with the integral is the inequality $(x+1)^{-\sigma}\le\int_x^{x+1}u^{-\sigma}du$ for $x\ge1$, summed over $x=1,2,\dots$. $\square$

*Archive.* `ZetaInvBound.lean:88–91` uses `LSeries_one_mul_Lseries_moebius` and `LSeries_one_eq_riemannZeta` (`Dirichlet.lean:319,309`) to write $1/\zeta$ as the Möbius series, `:76–81` bounds each term by the corresponding term of $\zeta(\sigma)$ (`abs_moebius_le_one`), and `:15–67` proves the telescoping integral comparison in the form $(x+1)^{-\sigma-1}\le(x^{-\sigma}-(x+1)^{-\sigma})/\sigma$ for the exponent $\sigma-1$, by induction on partial sums (`tsum_rpow_le`). Read in full.

**Lemma 4 (Borel–Carathéodory) [Expository].** Let $R>0$, $A>0$, let $g$ be holomorphic on $B(0,R)$ with $g(0)=0$ and $\Re g<A$ there. Then $\lvert g(z)\rvert\le2A\lvert z\rvert/(R-\lvert z\rvert)$ for $\lvert z\rvert<R$.

*Proof.* Put $w=g/(2A-g)$. The denominator has real part $\ge A>0$, so $w$ is holomorphic on $B(0,R)$. From $\Re g<A$ we get $\lvert g\rvert^2<\lvert2A-g\rvert^2$ (expand: the difference is $4A^2-4A\Re g>0$), so $\lvert w\rvert<1$, and $w(0)=0$. The Schwarz lemma applied to $w(Rz)$ gives $\lvert w(z)\rvert\le\lvert z\rvert/R$. Inverting, $g=2Aw/(1+w)$, hence $\lvert g(z)\rvert\le2A\lvert w\rvert/(1-\lvert w\rvert)\le2A\lvert z\rvert/(R-\lvert z\rvert)$. $\square$

This is `Complex.borelCaratheodory_zero` in the pinned Mathlib (`Mathlib/Analysis/Complex/BorelCaratheodory.lean:86–89`, Maksym Radziwiłł, 2026), stated with $\Re g\le M$ and $M>0$. The weak inequality follows from the strict one by applying it with $A>M$ and letting $A\to M$.

**Lemma 5 (logarithmic derivative on a half disc; `logDerivBoundOnBall`, `LogDerivBound`) [Lean, read].** Let $R>0$, $M\ge1$, let $f$ be holomorphic and zero-free on $\overline B(z_0,R)$ with $\lvert f\rvert\le M\lvert f(z_0)\rvert$ there. Then for $\lvert z-z_0\rvert\le R/2$,

$$
\Bigl\lvert\frac{f'}{f}(z)\Bigr\rvert\le\frac{24\log M}{R}.
$$

*Proof.* By the [normalized logarithm on a zero-free disk](03-landau-window-criterion.md#a-normalized-holomorphic-logarithm-on-a-zero-free-disk) there is $g$ holomorphic on $B(z_0,R)$ with $g(z_0)=0$, $f=f(z_0)e^{g}$ and $g'=f'/f$. Then $\Re g=\log\lvert f/f(z_0)\rvert\le\log M$. Fix $A>\log M$; then $A>0$. Lemma 4 applied to $u\mapsto g(z_0+u)$ gives, for $\lvert w-z_0\rvert\le3R/4$, $\lvert g(w)\rvert\le2A(3R/4)/(R/4)=6A$. For $\lvert z-z_0\rvert\le R/2$ the closed disc $\overline B(z,R/4)$ lies in $\overline B(z_0,3R/4)$, so Cauchy's estimate on the circle $\lvert w-z\rvert=R/4$ gives $\lvert g'(z)\rvert\le6A/(R/4)=24A/R$. Letting $A\downarrow\log M$ proves the claim. $\square$

*Archive.* `LogDerivBound.lean:42–120`: `zflb_exists_log` (`:12–40`) supplies $g$; `:50–58` bounds $\Re g$; `:66–87` is the Borel–Carathéodory step with `Complex.borelCaratheodory_zero` and the explicit factor $6A$ (`hbc`); `:94–112` is the Cauchy estimate `norm_deriv_le_of_forall_mem_sphere_norm_le` (`Mathlib/Analysis/Complex/Liouville.lean:76`); `:113–120` is the limit $A\downarrow\log M$ by `le_of_forall_pos_le_add`. Section 4.8.8.6 lists this body as read; the constants are checked here again.

**Lemma 6 (the Landau step for $\zeta$; `zfo_landau`) [Lean, read].** Let $\sigma>1$, $\tau$ real, $M\ge1$, and suppose $\zeta$ is holomorphic on $\overline B(s_0,1/2)$, $s_0=\sigma+i\tau$, with $\lvert\zeta(w)\rvert\le M\lvert\zeta(s_0)\rvert$ there. Then there is $S\ge0$ with

$$
\Re\Bigl(-\frac{\zeta'}{\zeta}(s_0)\Bigr)\le144\log M-S,
$$

and $S\ge1/(\sigma-\beta)$ for every real $\beta$ such that $\zeta(\beta+i\tau)=0$ and $\sigma-\beta\le1/6$.

*Proof.* $\zeta(s_0)\ne0$ because $\sigma>1$. Apply the local Landau expansion with $r=1/2$ at $c=s_0$ and evaluate at $z=s_0$: with $Z$ the zeros in $\overline B(s_0,1/6)$,

$$
\Bigl\lvert\frac{\zeta'}{\zeta}(s_0)-\sum_{\rho\in Z}\frac{m_\rho}{s_0-\rho}\Bigr\rvert\le\frac{72\log M}{1/2}=144\log M .
$$

Every $\rho\in Z$ has $\Re\rho<\sigma$ (no zeros on $\Re s>1$), so $\Re\bigl(m_\rho/(s_0-\rho)\bigr)=m_\rho(\sigma-\Re\rho)/\lvert s_0-\rho\rvert^2\ge0$. Set $S=\sum_{\rho\in Z}\Re\bigl(m_\rho/(s_0-\rho)\bigr)\ge0$. Taking real parts, $\Re(\zeta'/\zeta)(s_0)\ge S-144\log M$, which is the first claim. If $\zeta(\beta+i\tau)=0$ with $0<\sigma-\beta\le1/6$, then $\rho=\beta+i\tau\in Z$, $s_0-\rho=\sigma-\beta$ is real, and the single term $m_\rho/(\sigma-\beta)\ge1/(\sigma-\beta)$ is at most the full sum $S$ of nonnegative terms. $\square$

*Archive.* `ZfoTermReNonneg.lean:9–12` (zeros have real part below $\sigma$, by `riemannZeta_ne_zero_of_one_lt_re`), `:14–18` (nonnegativity of each term), `:20–63` (`zfo_landau`: the call to `LandauLocal` with $r=1/2$ at `:31`, the real-part step at `:36–41`, the single-term lower bound by `Finset.single_le_sum` at `:58–63`). Read in full.

**Lemma 7 (growth on the disc; `zfo_growth_ball`, `zfo_M_bound`) [Lean, read].** Let $1<\sigma\le2$, $T\ge3$, $3\le\lvert\tau\rvert\le2T$, and $2/(\sigma-1)\le20000(T+2)$. Then $\zeta$ is holomorphic on $\overline B(\sigma+i\tau,1/2)$, and for every $w$ in that disc

$$
\lvert\zeta(w)\rvert\le6(T+2)\qquad\text{and}\qquad\lvert\zeta(w)\rvert\le(T+2)^{10}\,\lvert\zeta(\sigma+i\tau)\rvert .
$$

*Proof.* On the disc, $\lvert\Im w-\tau\rvert\le1/2$ gives $\lvert\Im w\rvert\ge5/2$, so $w\ne1$ and $\zeta$ is holomorphic there (`differentiableAt_riemannZeta`). Also $\Re w\ge\sigma-1/2>1/2$, $\lvert w-1\rvert\ge\lvert\Im w\rvert\ge5/2$ and $\lvert w\rvert\le\sigma+\lvert\tau\rvert+1/2\le2T+5/2$. Lemma 4.10.15 gives

$$
\lvert\zeta(w)\rvert\le1+\frac25+\Bigl(2T+\frac52\Bigr)(1+2)=6T+\frac{89}{10}\le6(T+2).
$$

For the second bound, Lemma 3 at $s_0=\sigma+i\tau$ gives $1\le\lvert\zeta(s_0)\rvert\,\sigma/(\sigma-1)\le\lvert\zeta(s_0)\rvert\cdot2/(\sigma-1)\le20000(T+2)\lvert\zeta(s_0)\rvert$. Hence $\lvert\zeta(w)\rvert\le6(T+2)\cdot20000(T+2)\lvert\zeta(s_0)\rvert=120000(T+2)^2\lvert\zeta(s_0)\rvert$, and $120000(T+2)^2\le(T+2)^{10}$ because $(T+2)^8\ge5^8=390625$. $\square$

*Archive.* `ZfoGrowthBall.lean:9–25` (disc geometry), `:27–35` ($w\ne1$ and $\lvert\Im w\rvert\ge5/2$), `:37–40` (`zfo_diff_ball`), `:42–70` (`zfo_growth_ball`, the bound $6(T+2)$ from `ZetaGrowth`), `:72–106` (`zfo_M_bound`, with `pow_le_pow_left₀` for $5^8\le(T+2)^8$). Read in full.

**Lemma 8 (small heights; `zeroFreeBoundedHeight`, `SmallHeight`) [Lean, read].** For every $T>0$ there is $c_2>0$ such that $\zeta(s)\ne0$ whenever $\lvert\Im s\rvert\le T$, $\Re s\ge1-c_2$ and $s\ne1$.

*Proof.* Let $U=\{s:\ s\ne1\Rightarrow\zeta(s)\ne0\}$. It is open: at $s\ne1$ with $\zeta(s)\ne0$ continuity gives a neighbourhood of nonvanishing, and at $s=1$ the residue statement $(s-1)\zeta(s)\to1$ gives a punctured neighbourhood on which $\zeta\ne0$. The segment $K=\{1+iy:\ \lvert y\rvert\le T\}$ is compact and contained in $U$, because $\zeta(1+iy)\ne0$ for all real $y$ (Mathlib's `riemannZeta_ne_zero_of_one_le_re`, which includes the junk value at $y=0$). A compact subset of an open set has a closed $\delta$-thickening inside the open set for some $\delta>0$; take $c_2=\delta$. If $\lvert\Im s\rvert\le T$, $\Re s\ge1-\delta$ and $s\ne1$, then either $\Re s\ge1$, where nonvanishing holds directly, or $\lvert s-(1+i\Im s)\rvert=1-\Re s\le\delta$, so $s$ is in the thickening and $\zeta(s)\ne0$. $\square$

*Archive.* `SmallHeight.lean:9–44`, with `riemannZeta_residue_one` (`RiemannZeta.lean:242`), `riemannZeta_ne_zero_of_one_le_re` (`Nonvanishing.lean:411–415`) and `IsCompact.exists_cthickening_subset_open`. Read in full. The constant $c_2$ is not effective here; see Remark 3 for the computational way to make it so.

**Nonvanishing on the line $\Re s=1$ (Mathlib) [Lean].** The input to Lemma 8 is the pinned `riemannZeta_ne_zero_of_one_le_re`. Its proof (`Nonvanishing.lean:411–415`) reduces to `DirichletCharacter.LFunction_ne_zero_of_one_le_re` for the trivial character modulo $1$, and that theorem (`:385–401`) is proved by the same $3,4,1$ device in product form: `norm_LSeries_product_ge_one` (`:285`) shows $\lvert L(\chi^0,\sigma)^3L(\chi,\sigma+it)^4L(\chi^2,\sigma+2it)\rvert\ge1$ for $\sigma>1$, and `LFunction_isBigO_horizontal` (`:334`) bounds growth as $\sigma\to1^+$, so a zero of order $\ge1$ at $1+it$ would force the product to $0$. We read the statements and the proof skeleton (R2). The product inequality is the exponentiated form of Lemma 1 for $\zeta$.

## Theorem and proof

**Theorem 11 (large heights, explicit; `zfo_large`) [Lean, read].** Let $C\ge0$ be any constant with $-\zeta'/\zeta(\sigma)\le1/(\sigma-1)+C$ for all real $\sigma>1$, and put $t_0=\max(3,e^{3C})$. If $\lvert t\rvert\ge t_0$ and $\zeta(\beta+it)=0$, then

$$
\beta<1-\frac{1}{200000\,\log(\lvert t\rvert+2)} .
$$

With $C=1+1/e$ from Lemma 2 one may take $t_0=e^{3+3/e}\approx60.56$.

*Proof.* Write $L=\log(\lvert t\rvert+2)$. Since $\lvert t\rvert\ge3$, $L\ge\log5>1$; since $\lvert t\rvert\ge e^{3C}$, $3C\le L$; and $L\le\lvert t\rvert+2$ because $\log x\le x-1$. Put

$$
\sigma=1+\frac{1}{10000L},\qquad\text{so}\qquad\frac1{\sigma-1}=10000L,\quad 1<\sigma\le2,\quad\frac2{\sigma-1}=20000L\le20000(\lvert t\rvert+2).
$$

*Step 1 (the real point).* By hypothesis and $3C\le L$,
$$-\frac{\zeta'}{\zeta}(\sigma)\le10000L+C\le\Bigl(10000+\frac13\Bigr)L .$$

*Step 2 (the two complex points).* Apply Lemma 7 with $T=\lvert t\rvert$ and $\tau=t$, then with $\tau=2t$ (so $3\le\lvert\tau\rvert\le2T$ in both cases). In each case $\lvert\zeta(w)\rvert\le M\lvert\zeta(\sigma+i\tau)\rvert$ on $\overline B(\sigma+i\tau,1/2)$ with $M=(\lvert t\rvert+2)^{10}$, so $\log M=10L$. Lemma 6 gives $S_1,S_2\ge0$ with

$$
\Re\Bigl(-\frac{\zeta'}{\zeta}(\sigma+it)\Bigr)\le1440L-S_1,\qquad
\Re\Bigl(-\frac{\zeta'}{\zeta}(\sigma+2it)\Bigr)\le1440L-S_2\le1440L,
$$

and $S_1\ge1/(\sigma-\beta)$ whenever $\zeta(\beta+it)=0$ and $\sigma-\beta\le1/6$.

*Step 3 (combine).* Lemma 1 and Steps 1–2 give

$$
0\le3\Bigl(10000+\frac13\Bigr)L+4(1440L-S_1)+1440L=37201L-4S_1,
$$

so $S_1\le37201L/4$.

*Step 4 (locate the zero).* Let $\zeta(\beta+it)=0$. Then $\beta<\sigma$ because $\zeta\ne0$ on $\Re s>1$. If $\sigma-\beta\le1/6$, Step 2 gives $1/(\sigma-\beta)\le S_1\le37201L/4$, so

$$
\sigma-\beta\ge\frac{4}{37201L}>\frac{21}{200000L},\qquad
\beta<1+\frac{1}{10000L}-\frac{21}{200000L}=1-\frac{1}{200000L}.
$$

If instead $\sigma-\beta>1/6$, then $\beta<1+1/10000-1/6<1-1/200000\le1-1/(200000L)$, using $L>1$. $\square$

*Archive.* `ZfoNegReLeNorm.lean:14–93`. The witness $t_0=\max(3,e^{3C})$ is `:19`, with $C$ the constant of `LogDerivRight`; the choice of $\sigma$ is `:36`; the two Landau calls are `:58–61`; `hlogM` at `:66–70` is $\log M=10L$; Mertens' inequality is invoked at `:71`; the key estimate $4/(\sigma-\beta)\le37201L$ is `:83`; the comparison $21/200000<4/37201$ is `:85–87` and the final arithmetic `:88–93`. The exact rational inequalities are rechecked in `verify.py`. Read in full.

**Theorem 12 (de la Vallée Poussin's zero-free region; `zeroFreeRegion`, `classicalZeroFreeRegionOfBounds`) [Lean, read].** There is $c>0$ such that $\zeta(s)\ne0$ for every $s\ne1$ with

$$
\Re s\ \ge\ 1-\frac{c}{\log(\lvert\Im s\rvert+2)} .
$$

One may take $c=\min\bigl(1/200000,\ c_2\log2\bigr)$, where $c_2$ is the constant of Lemma 8 for $T=t_0$.

*Proof.* Let $s=\sigma+it\ne1$ with $\sigma\ge1-c/L$, $L=\log(\lvert t\rvert+2)\ge\log2$. If $\lvert t\rvert\le t_0$: from $c\le c_2\log2$ we get $c/L\le c_2$, so $\sigma\ge1-c_2$ and Lemma 8 gives $\zeta(s)\ne0$. If $\lvert t\rvert>t_0$ and $\zeta(s)=0$: Theorem 11 gives $\sigma<1-1/(200000L)\le1-c/L$, contradicting the hypothesis. $\square$

*Archive.* `ZeroFreeOf.lean:10–32` is exactly this case split, with the constant `min (1/200000) (c₂ * Real.log 2)` at `:15`; `FinalZFR.lean:17–19` discharges the six hypotheses of `ZeroFreeOf` by `mertensInequality`, `logDerivBoundRightHalfPlane`, `growthBound`, `zetaInvBound_statement`, `zeroFreeBoundedHeight` and `landauLocal`. Read in full.

## From the region to the prime number theorem (route, not proved here)

The archive continues from Theorem 12 to a bound for the Riesz-smoothed prime sum. With $S_\zeta(y)=\sum_{n\le y}\Lambda(n)(y/n-1)$ and

$$
G_\zeta(y)=S_\zeta(y)-y\log y+(1+\gamma)y
\qquad(\text{`Formalism.Gz`, `src/Formalism/StatementOC.lean:11–13`}),
$$

the statement `GzPNT` (`Statement.lean:16–18`) is: there are $c,K>0$ with $\lvert G_\zeta(y)\rvert\le Ky\exp(-c\sqrt{\log y})$ for $y\ge2$. Its proof `gzPNT` (`LogDerivRegion.lean:20–21`) is the composite `zetaPrimeSumErrorBoundOfBounds` of five inputs, and we read only the statements of those inputs [Lean]:

1. `zeroFreeRegion` (Theorem 12).
2. `logDerivRegion` (`LogDerivRegion`, `Statement.lean:12–14`): in the region of Theorem 12, $\lvert\zeta'/\zeta(s)+1/(s-1)\rvert\le C\log^2(\lvert\Im s\rvert+2)$. Its proof `logDerivBoundInRegionOfBounds` (`LogDerivRegionOf.lean:10`) reuses Lemmas 5–7 with a disc centred at $1+1/\log(\lvert t\rvert+2)+it$: inside the region, every zero in the small disc is at distance $\gg1/\log(\lvert t\rvert+2)$ from $s$, and the local expansion has at most $\log M/\log2\ll\log(\lvert t\rvert+2)$ terms.
3. `logDerivBoundRightHalfPlane` (Theorem 4.10.21).
4. `perron_formula` (`Perron`, `SmallHeightLogDeriv.lean:66–69`): for $y\ge1$ and $\sigma_0>1$, $S_\zeta(y)=\frac1{2\pi}\int_{\mathbb R}F_y(\sigma_0+iu)\,du$ with $F_y(w)=-\frac{\zeta'}{\zeta}(w)\,y^w/(w(w-1))$. The absolutely convergent Perron integral for a Riesz mean of order one.
5. `rectShift` (`RectShift`, `:83–87`): if $\zeta$ has no zeros in the rectangle $\sigma_1\le\Re w\le\sigma_0$, $\lvert\Im w\rvert\le T$ apart from the pole at $1$, then the integral of $F_y$ around the rectangle equals $2\pi i\bigl(y\log y-(1+\gamma)y\bigr)$. The residue at the double pole is `laurentExpansionAtOne` (`LaurentAtOne.lean:50`), read in §4.10.10 as Lemma 4.10.20 and its Laurent coefficients.

*The route.* Fix $y$ and a height $T\ge3$, and put $\sigma_1=1-c/\log(T+2)$ with the $c$ of Theorem 12. Move the line $\Re w=\sigma_0=1+1/\log y$ to the three sides of the rectangle through $\sigma_1$; item 5 produces the main term $y\log y-(1+\gamma)y$, so $G_\zeta(y)$ equals $\frac1{2\pi}$ times the sum of the two horizontal integrals, the left vertical integral and the two tails $\lvert\Im w\rvert>T$ on the right line. Items 2 and 3 bound $-\zeta'/\zeta$ on these pieces by $O(\log^2 T)$ on the left and horizontal sides and by $O(\log y)$ on the right tails. The factor $\lvert y^w/(w(w-1))\rvert$ contributes $y^{\sigma_1}/\lvert w\rvert^2$ on the left side and $y^{\sigma_0}/\lvert w\rvert^2$ on the tails, so

$$
\lvert G_\zeta(y)\rvert\ll y^{\,1-c/\log(T+2)}\log^2T+\frac{y\log y}{T}.
$$

Choosing $\log T=\sqrt{\log y}$ makes both terms of order $y\exp(-c'\sqrt{\log y})$ with $c'$ slightly below $\min(c,1)$; the archive's assembly (`GzPNTOf.lean:60–93`) takes the final exponent $c/8$ and the constant $K=\max(A,B)$, and treats $\sqrt{\log y}<8/c$ separately by the trivial bound.

*From $G_\zeta$ to $\psi$.* The classical statement $\psi(x)=x+O\bigl(x\exp(-c''\sqrt{\log x})\bigr)$ follows from the Riesz-mean bound by one de-smoothing step: $S_\zeta(y)=y\int_1^y\psi(u)u^{-2}du$, so $\psi$ is recovered from differences $S_\zeta(y+h)-S_\zeta(y)$ with $h=y\exp(-\tfrac12c\sqrt{\log y})$, using that $\psi$ is nondecreasing. The archive does not need this step for its own route: `gzPNT` is consumed directly by `psiChiBound` (`SiegelWalfiszAPOfSiegelLower.lean:23–24`, via `chebyshev_character_bound_of`) and by `analytic_input_conditional` (`src/Formalism/SizeWindowBrackets/ChainSlopeWindows/PrimeCongruenceConditions.lean:984–986`). For the textbook versions of the whole route see [MontgomeryVaughan2007, Ch. 6], [Davenport1980, Ch. 13 and Ch. 18] and [Titchmarsh1986, Ch. III]; this page proves only the region.

## Remarks

**Remark 1 (history).** Hadamard [Hadamard1896] and de la Vallée Poussin [ValleePoussin1896] proved $\zeta(1+it)\ne0$ and the prime number theorem independently in 1896. De la Vallée Poussin's 1899 memoir [ValleePoussin1899] proved the region $\sigma\ge1-c/\log t$ and derived the error term $x\exp(-c\sqrt{\log x})$; its reviewer in the Jahrbuch records the bound as "differing from unity by a quantity that tends to zero with $1/\beta$" in the memoir's notation. The inequality $3+4\cos\theta+\cos2\theta\ge0$ as a device for nonvanishing is due to Mertens [Mertens1898], which is why Lemma 1 carries his name in the archive (`mertensInequality`).

**Remark 2 (the constant is not optimal).** The constant $1/200000$ of Theorem 11 is a by-product of round choices in the archive: $\sigma-1=1/(10000L)$, the disc radius $1/2$, the growth exponent $10$, and the factor $144$ in Lemma 6. Optimising the trigonometric polynomial and the growth estimates gives $1/5.69693$ [Kadiri2005], $1/5.573412$ [MossinghoffTrudgian2015] and $1/5.558691$ [MossinghoffTrudgianYang2024] for $\lvert t\rvert\ge2$; the Vinogradov–Korobov method gives the wider region $\sigma\ge1-c/\bigl((\log\lvert t\rvert)^{2/3}(\log\log\lvert t\rvert)^{1/3}\bigr)$ for large $\lvert t\rvert$, with an explicit constant in the same paper. None of these is needed on the P13 route, where only the existence of some $c>0$ enters.

**Remark 3 (making the small-height constant effective) [Community].** Lemma 8 produces $c_2$ by compactness. If one accepts the computational verification that all zeros with $\lvert t\rvert\le3\cdot10^{12}$ lie on $\Re s=1/2$ [PlattTrudgian2021], then for $T=t_0\approx60.56$ any $c_2<1/2$ works, for instance $c_2=1/4$, and Theorem 12 holds with $c=\min(1/200000,\tfrac14\log2)=1/200000$. This page does not rely on that verification.

**Remark 4 (what fails without each input).** If $\zeta$ had a zero on $\Re s=1$, Lemma 8 would fail and the region could not include that line; this is why Mathlib's `riemannZeta_ne_zero_of_one_le_re` is the irreducible classical input. If Lemma 1 were replaced by the weaker $1+\cos\theta\ge0$, the real-axis term and the pole term would have equal weights and Step 4 would give only $\sigma-\beta\ge\sigma-1$, which is no information. If the growth bound of Lemma 7 were polynomial in $\lvert t\rvert$ of any fixed degree the proof would still work, since only $\log M\ll L$ is used; a bound like $\exp(\lvert t\rvert^{\varepsilon})$ would destroy it.

**Remark 5 (relation to the rest of Chapter 4).** The zero-free boxes of `PairGood` are not consequences of Theorem 12: they have fixed width $1/400$ for finitely many characters and are produced by the sieve with the zero-density input of §4.4. Theorem 12 enters the route only through `zFRDirichlet`, whose body `zeroFreeRegionExceptionalZeroOfBounds` (`NoZeroComplex.lean:32–33`) combines the zeta region with the character versions `noZeroComplex`, `realLargeT`, `realSmallT`, `twoReal` and the trivial-character reduction `trivialCharZerosOfZeta`; those bodies remain at R2 [Lean].

## Sources and reading boundary

Archive A2, joined SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`; paths below are relative to `src/Formalism/ZeroFreeRegion/` unless stated. Pinned Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, files hash-checked against the raw tree at the pin (`evidence/mathlib-hash-check.txt`).

| Statement on this page | Declaration and lines | Status |
| --- | --- | --- |
| Definitions `ZeroFreeRegion`, `LogDerivRegion`, `GzPNT` | `Statement.lean:9–18` | [Lean, read] |
| `LandauLocal`, `ZeroFactor`, `LogDerivBound`, `ThreeFourOne`, `LogDerivRight`, `ZetaGrowth`, `ZetaInvBound`, `SmallHeight`, `Perron`, `RectShift`, `LaurentAtOne`, `ZeroFreeOf`, `GzPNTOf` | `SmallHeightLogDeriv.lean:13–104` | [Lean, read] (statements) |
| Lemma 1 | `mertensInequality`, `ZetaLogDerivativeBounds/ThreeFourOne.lean:11–65` | [Lean, read], R3 here |
| Lemma 2 | textbook proof; archive uses `logDerivBoundRightHalfPlane`, `ZetaLogDerivativeBounds/LogDerivRight.lean:11–42` (Theorem 4.10.21) | [Expository] / consumed |
| Lemma 3 | `zetaInvBound_statement`, `ZetaLogDerivativeBounds/ZetaInvBound.lean:11–108` | [Lean, read], R3 here |
| Lemma 4 | textbook proof; Mathlib `Complex.borelCaratheodory_zero`, `Mathlib/Analysis/Complex/BorelCaratheodory.lean:86–89` | [Expository] / [Lean] |
| Lemma 5 | `logDerivBoundOnBall`, `ZetaLogDerivativeBounds/LogDerivBound.lean:42–120`; `norm_deriv_le_of_forall_mem_sphere_norm_le`, `Mathlib/Analysis/Complex/Liouville.lean:76` | [Lean, read] (also §4.8.8.6) |
| Local Landau expansion | Lemma 4.8.8.3; `landauLocal`, `FinalZFR.lean:15` | consumed |
| Lemma 6 | `zfo_zero_re_lt`, `zfo_term_re_nonneg`, `zfo_landau`, `ZetaLogDerivativeBounds/ZfoTermReNonneg.lean:9–63` | [Lean, read], R3 here |
| Lemma 7 | `zfo_ball_facts`, `zfo_ball_ne_one`, `zfo_diff_ball`, `zfo_growth_ball`, `zfo_M_bound`, `ZetaLogDerivativeBounds/ZfoGrowthBall.lean:9–106`; `growthBound` consumed from Lemma 4.10.15 | [Lean, read], R3 here |
| Lemma 8 | `zeroFreeBoundedHeight`, `ZetaLogDerivativeBounds/SmallHeight.lean:9–44` | [Lean, read], R3 here |
| Nonvanishing on $\Re s=1$ | `riemannZeta_ne_zero_of_one_le_re`, `Mathlib/NumberTheory/LSeries/Nonvanishing.lean:411–415`; `LFunction_ne_zero_of_one_le_re`, `:398–401`; `LFunction_ne_zero_of_re_eq_one`, `:385`; `norm_LSeries_product_ge_one`, `:285` | [Lean], statements and skeleton read (R2) |
| Dirichlet series of $-\zeta'/\zeta$, Euler product, Möbius inverse | `LSeries_vonMangoldt_eq_deriv_riemannZeta_div`, `LSeriesSummable_vonMangoldt`, `LSeries_one_mul_Lseries_moebius`, `LSeries_one_eq_riemannZeta`, `riemannZeta_ne_zero_of_one_lt_re`, `Mathlib/NumberTheory/LSeries/Dirichlet.lean:436,381,319,309,328`; `riemannZeta_eulerProduct`, `Mathlib/NumberTheory/EulerProduct/DirichletLSeries.lean:89–105`; `riemannZeta_residue_one`, `Mathlib/NumberTheory/LSeries/RiemannZeta.lean:242`; `differentiableAt_riemannZeta`, `:139` | [Lean], statements read |
| Theorem 11 | `zfo_neg_re_le_norm`, `zfo_large`, `ZetaLogDerivativeBounds/ZfoNegReLeNorm.lean:10–93` | [Lean, read], R3 here |
| Theorem 12 | `classicalZeroFreeRegionOfBounds`, `ZetaLogDerivativeBounds/ZeroFreeOf.lean:10–32`; `zeroFreeRegion`, `FinalZFR.lean:17–19` | [Lean, read], R3 here |
| Route to `GzPNT` | `logDerivRegion`, `rectShift`, `gzPNT`, `LogDerivRegion.lean:14–21`; `perron_formula`, `ZetaLogDerivativeBounds/Perron.lean:262`; `rectangleShiftOfResidue`, `RectShiftOf.lean:32`; `laurentExpansionAtOne`, `LaurentAtOne.lean:50`; `zetaPrimeSumErrorBoundOfBounds`, `GzPNTOf.lean:60–93` | [Lean], statements read; bodies R2 except `GzPNTOf.lean:60–93` |
| Direct consumers | `zFRDirichlet`, `src/Formalism/LandauZeroFreeBounds/NoZeroComplex.lean:32–33` (consumes `zeroFreeRegion`); `psiChiBound`, `src/Formalism/LandauZeroFreeBounds/SiegelWalfiszAPOfSiegelLower.lean:23–24` and `analytic_input_conditional`, `src/Formalism/SizeWindowBrackets/ChainSlopeWindows/PrimeCongruenceConditions.lean:984–986` (consume `gzPNT`); `ZetaLogDerivLandauBound.lean:122` (consumes `logDerivRegion`) | [Lean, read] call lines |

**Reading boundary.** Everything in the proofs of Lemmas 1, 3, 6, 7, 8 and Theorems 11–12 is read at R3 against the archive bodies cited. Lemma 5 and the local Landau expansion were read in §4.8.8; Lemma 4.10.15 and Theorem 4.10.21 in §4.10.9–4.10.10. Not read here: the bodies of `logDerivBoundInRegionOfBounds`, `perron_formula`, `rectangleShiftOfResidue`, `abs_zetaPrimeSumError_le_of_large`, and of the Dirichlet-character layer `zeroFreeRegionExceptionalZeroOfBounds` and its five other inputs. The RH consumption edge for Theorem 12 is `zFRDirichlet`. The export-closure tool of this run (query names against the archive's main-theorem export, 1478219 declarations reachable from `riemannHypothesis`) reports `Formalism.ZF.zeroFreeRegion`, `Formalism.ZF.mertensInequality` and `Formalism.ZF.gzPNT` all with `export=1 RH=1`: the zeta region reaches `riemannHypothesis` through `zFRDirichlet`, the private `pt_zero_free` of `MeanSquareBounds/PsiThin.lean`, `psi_thin`, `thin`, `thinH` and `hostOfField`; `gzPNT` reaches it through `psiChiBound`, `psi_relative_near_range`, `pnt_progressions_relative_weak_holds` and `stage`. Reachability shows the declarations are used; it does not by itself show which hypothesis they discharge, which is why the call lines are cited above.

Numerical claims in Examples 2–3 and all rational inequalities in the proofs are checked by `verify.py` in run `rhbook-ch04-zero-free-region-12052351` (stdlib only, no arguments) [Expository].
