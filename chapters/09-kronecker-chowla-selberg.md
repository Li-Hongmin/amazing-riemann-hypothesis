# Kronecker's first limit formula and the Chowla–Selberg formula

Chapter 9 names "Chowla–Selberg periods" as one of the three announced inputs to the period bound `LinkDIV` ([§9.3.3](09-heights-slopes-and-near-orthogonality.md#933-almost-orthogonal-frame-bounds-frameherm-and-global-inputs-linkg-linkdiv-links), [§9.4.4](09-heights-slopes-and-near-orthogonality.md#944-why-near-orthogonality-frameherm--links-inert-gains-linkg-and-period-bounds-linkdiv-close-the-loop)). This companion proves the two classical theorems behind that name: Kronecker's first limit formula for the Epstein zeta function of a positive definite binary quadratic form, and the Chowla–Selberg formula expressing the product of the CM values $y\,\lvert\eta(\tau)\rvert^4$ over the class group of an imaginary quadratic field by Gamma values at rational points. The archive contains a formal proof of the first theorem and of the logarithmic form of the second (Theorem 10 below); the Gamma-product step (Part III) is classical and is proved here from the Hurwitz zeta function, the Bohr–Mollerup theorem and one cited input, the sign of the quadratic Gauss sum.

**Status.** Theorem 7 and Theorem 10 are **[Lean, read]** against `GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/` (declarations `KroneckerLimit.full`, `ClassMean.full`; the archive proves Theorem 10 for prime discriminants $-d$ with $d\equiv 3 \bmod 4$). Everything else on this page is **[Expository]**: textbook proofs that consume the published Gamma, Hurwitz and Poisson material of Chapters 1 and 2 and do not re-prove it. No statement here is an input to any RH-facing declaration; see the scope notes at the end.

## Motivation

The Riemann zeta function has the Laurent expansion $\zeta(s)=1/(s-1)+\gamma+O(s-1)$ at $s=1$ ([§1.2.2.3](01-statement-and-fidelity.md#1223-the-laurent-constant-at-one-harmonic-sums-the-integral-error-and-the-stored-value)). Replace the integers by a two-dimensional lattice. For $\tau=x+iy$ in the upper half-plane $\mathbb H$ and real $s>1$ put
$$
E(\tau,s)=\sum_{(m,n)\ne(0,0)}\frac{y^{s}}{\lvert m\tau+n\rvert^{2s}} .
$$
The factor $y^s$ makes $E(\tau,s)$ depend only on the lattice $\mathbb Z\tau+\mathbb Z$ up to rotation and scaling, so $E(\gamma\tau,s)=E(\tau,s)$ for $\gamma\in SL_2(\mathbb Z)$. Kronecker asked for the analogue of $\gamma$: the residue of $E(\tau,s)$ at $s=1$ turns out to be $\pi$, independent of $\tau$, and the constant term is $2\pi(\gamma-\log 2)$ minus $2\pi\log(\sqrt y\,\lvert\eta(\tau)\rvert^2)$, where $\eta$ is Dedekind's function. The constant term therefore remembers the lattice through a modular function.

Now let $K=\mathbb Q(\sqrt D)$ be an imaginary quadratic field of discriminant $D<0$. Its Dedekind zeta function is a sum of $h=h(D)$ Epstein zeta functions, one for each ideal class, and it also factors as $\zeta(s)L(s,\chi_D)$. Comparing residues at $s=1$ gives Dirichlet's class number formula. Comparing constant terms gives the logarithmic derivative $L'/L(1,\chi_D)$ as an average of $\log(y\,\lvert\eta(\tau)\rvert^4)$ over the class group. The functional equation moves $L'/L(1,\chi_D)$ to $s=0$, where Hurwitz's zeta function turns it into a sum of $\log\Gamma(a/\lvert D\rvert)$. The outcome is a closed formula for the product of the CM periods $y\lvert\eta(\tau)\rvert^4$ by Gamma values, and in particular $\eta(i)$ in terms of $\Gamma(1/4)$ and $\eta(e^{2\pi i/3})$ in terms of $\Gamma(1/3)$.

## Three examples to keep in view

1. $D=-4$. The only reduced form is $m^2+n^2$, with $\tau=i$ and $y=1$. The theorem will give $\eta(i)=\Gamma(1/4)/(2\pi^{3/4})\approx 0.76822542$.
2. $D=-3$. The only reduced form is $m^2+mn+n^2$, with $\tau=\rho=(-1+\sqrt{-3})/2$ and $y=\sqrt3/2$. The theorem will give $\lvert\eta(\rho)\rvert=3^{1/8}\Gamma(1/3)^{3/2}/(2\pi)\approx 0.80057940$.
3. $D=-20$. There are two reduced forms, $m^2+5n^2$ with $\tau_1=\sqrt5\,i$ and $2m^2+2mn+3n^2$ with $\tau_2=(-1+\sqrt5\,i)/2$. Here $h=2$ and no single $\eta$ value is a Gamma product, but the product of the two is:
$$
50\,\lvert\eta(\tau_1)\eta(\tau_2)\rvert^{4}=\frac{1}{16\pi^2}\cdot\frac{\Gamma(\tfrac1{20})\Gamma(\tfrac3{20})\Gamma(\tfrac7{20})\Gamma(\tfrac9{20})}{\Gamma(\tfrac{11}{20})\Gamma(\tfrac{13}{20})\Gamma(\tfrac{17}{20})\Gamma(\tfrac{19}{20})}\approx 1.49655509 .
$$

## Definitions

**Forms and lattice parameters.** A form $Q(m,n)=am^2+bmn+cn^2$ with $a,b,c\in\mathbb Z$, $a>0$ and discriminant $D=b^2-4ac<0$ is positive definite. Its Epstein zeta function is $Z_Q(s)=\sum_{(m,n)\ne(0,0)}Q(m,n)^{-s}$ for real $s>1$. Its lattice parameter is
$$
\tau_Q=\frac{-b+i\sqrt{\lvert D\rvert}}{2a}\in\mathbb H,\qquad y_Q=\operatorname{Im}\tau_Q=\frac{\sqrt{\lvert D\rvert}}{2a}.
$$
A direct expansion gives $a\lvert m\tau_Q+n\rvert^2=cm^2-bmn+an^2=Q(n,-m)$. Since $(m,n)\mapsto(n,-m)$ permutes the nonzero lattice points,
$$
Z_Q(s)=a^{-s}\sum_{(m,n)\ne 0}\lvert m\tau_Q+n\rvert^{-2s}=(a\,y_Q)^{-s}E(\tau_Q,s)=\Bigl(\frac{2}{\sqrt{\lvert D\rvert}}\Bigr)^{s}E(\tau_Q,s). \tag{0.1}
$$
Two forms are properly equivalent if they differ by a substitution in $SL_2(\mathbb Z)$; then their lattice parameters differ by the corresponding Möbius transformation and the two Epstein zeta functions coincide.

**Dedekind's eta function.** For $\tau\in\mathbb H$ write $q=e^{2\pi i\tau}$, so $\lvert q\rvert=e^{-2\pi y}<1$, and
$$
\eta(\tau)=e^{2\pi i\tau/24}\prod_{k\ge1}(1-q^{k}),\qquad \lvert\eta(\tau)\rvert=e^{-\pi y/12}\prod_{k\ge1}\lvert 1-q^k\rvert>0 .
$$
The product converges absolutely because $\sum\lvert q\rvert^k<\infty$, and no factor vanishes. This is `ModularForm.eta` in the pinned Mathlib (`DedekindEta.lean:60`, nonvanishing at `:117`) [Lean]. Mathlib also proves that $\eta^{24}$ is a cusp form of weight $12$ for $SL_2(\mathbb Z)$ (`Discriminant.lean:50,237`) [Lean]; consequently $\lvert\eta(\gamma\tau)\rvert^{24}=\lvert c\tau+d\rvert^{12}\lvert\eta(\tau)\rvert^{24}$, and since $\operatorname{Im}\gamma\tau=y/\lvert c\tau+d\rvert^2$ the quantity $y\lvert\eta(\tau)\rvert^4$ is $SL_2(\mathbb Z)$-invariant. It is also invariant under $\tau\mapsto-\overline{\tau}$, because the $q$-expansion of $\eta$ has real coefficients, so $\eta(-\overline\tau)=\overline{\eta(\tau)}$.

**The field.** $D<0$ is a fundamental discriminant: $D\equiv1\bmod 4$ squarefree, or $D=4m$ with $m\equiv 2,3\bmod 4$ squarefree. Write $N=\lvert D\rvert$, $K=\mathbb Q(\sqrt D)$, $\mathcal O_K$ its ring of integers, $w=\lvert\mathcal O_K^\times\rvert$ ($w=4$ for $D=-4$, $w=6$ for $D=-3$, $w=2$ otherwise), $h$ the class number and $\chi_D(n)=(D/n)$ the Kronecker symbol, a primitive Dirichlet character modulo $N$ with $\chi_D(-1)=-1$. For an ideal class $C$ put $\zeta_C(s)=\sum_{\mathfrak b\in C}N\mathfrak b^{-s}$ ($s>1$), so that $\zeta_K(s)=\sum_C\zeta_C(s)$. We use the factorization $\zeta_K(s)=\zeta(s)L(s,\chi_D)$ on $\Re s>1$ as a cited input; it is the quadratic case of the abelian theorem of [§2.5.2.3](02-functional-equations-and-primitive-characters.md#2523-the-abelian-theorem), and the archive proves it as `Quadratic.dedekindZeta_eq_mul` (`GroundTheory/GlobalFields/AnalyticClassNumber/Quadratic.lean:156`) [Lean].

**Hurwitz's zeta function.** For $x>0$ and $s>1$, $\zeta(s,x)=\sum_{n\ge0}(n+x)^{-s}$. Its continuation to $\Re s>-1$ is constructed in Lemma 11; on the convergence region it agrees with Mathlib's `hurwitzZeta`, so by uniqueness the two continuations coincide.

## Part I. Kronecker's first limit formula

Fix $\tau=x+iy\in\mathbb H$. Throughout, $s$ is real.

**Lemma 1 (splitting into rows).** For $s>1$ the series defining $E(\tau,s)$ converges absolutely, and
$$
E(\tau,s)=2y^s\zeta(2s)+2y^s\sum_{m\ge1}\ \sum_{n\in\mathbb Z}\bigl((n+mx)^2+m^2y^2\bigr)^{-s},
$$
where every inner series and the outer series converge absolutely.

**Proof.** $\lvert m\tau+n\rvert^2=(n+mx)^2+m^2y^2$ is a positive definite quadratic form in $(m,n)$, hence at least $\lambda(m^2+n^2)$ for some $\lambda>0$ (its smallest eigenvalue). The number of integer pairs with $\max(\lvert m\rvert,\lvert n\rvert)=k\ge1$ is $8k$, and such pairs have $m^2+n^2\ge k^2$, so $\sum_{(m,n)\ne0}(m^2+n^2)^{-s}\le 8\sum_{k\ge1}k^{1-2s}<\infty$ for $s>1$. This proves absolute convergence, so the terms may be regrouped. The terms with $m=0$ give $\sum_{n\ne0}\lvert n\rvert^{-2s}=2\zeta(2s)$, and the terms with $m<0$ equal those with $m>0$ after $(m,n)\mapsto(-m,-n)$. $\square$

**Lemma 2 (the row integral).** For $a>0$ and $s>1/2$,
$$
\int_{-\infty}^{\infty}(t^2+a^2)^{-s}\,dt=c(s)\,a^{1-2s},\qquad c(s)=\frac{\sqrt\pi\,\Gamma(s-\tfrac12)}{\Gamma(s)} .
$$

**Proof.** Substitute $t=au$, then $v=u^2/(1+u^2)$ on $u>0$, so $1+u^2=(1-v)^{-1}$ and $du=\tfrac12v^{-1/2}(1-v)^{-3/2}dv$:
$$
\int_{-\infty}^{\infty}(t^2+a^2)^{-s}dt=2a^{1-2s}\int_0^\infty(1+u^2)^{-s}du=a^{1-2s}\int_0^1 v^{-1/2}(1-v)^{s-3/2}dv=a^{1-2s}B\bigl(\tfrac12,s-\tfrac12\bigr).
$$
The Beta integral $B(p,q)=\Gamma(p)\Gamma(q)/\Gamma(p+q)$ for $p,q>0$ is published in [§2.3.2.2](02-functional-equations-and-primitive-characters.md#2322-the-beta-integral-and-the-gamma-product-total-scale-and-proportion-coordinates), and $\Gamma(1/2)=\sqrt\pi$. $\square$

**Lemma 3 (a sum against its integral).** Let $g:\mathbb R\to[0,\infty)$ be continuous and integrable, nondecreasing on $(-\infty,t_0]$ and nonincreasing on $[t_0,\infty)$. Then $\sum_{n\in\mathbb Z}g(n)$ converges and
$$
\Bigl\lvert\sum_{n\in\mathbb Z}g(n)-\int_{-\infty}^{\infty}g(t)\,dt\Bigr\rvert\le g(t_0)=\sup g .
$$

**Proof.** Let $n_0=\lfloor t_0\rfloor$. For an integer $n\le n_0$ the function is nondecreasing on $[n-1,n]$, so $\int_{n-1}^{n}g\le g(n)\le\int_n^{n+1}g$ when also $n+1\le t_0$; for $n\ge n_0+1$ it is nonincreasing on $[n,n+1]$, so $\int_{n}^{n+1}g\le g(n)\le\int_{n-1}^{n}g$ when also $n-1\ge t_0$. Summing the upper bounds over $n\le n_0-1$ and over $n\ge n_0+2$ shows that the partial sums are bounded by $\int g+g(n_0)+g(n_0+1)$, so the series converges, and
$$
\sum_n g(n)\le\int_{-\infty}^{n_0}g+g(n_0)+g(n_0+1)+\int_{n_0+1}^{\infty}g=\int_{\mathbb R}g+\Bigl(g(n_0)+g(n_0+1)-\int_{n_0}^{n_0+1}g\Bigr).
$$
On $[n_0,t_0]$ one has $g\ge g(n_0)$ and on $[t_0,n_0+1]$ one has $g\ge g(n_0+1)$, so the last integral is at least $\min(g(n_0),g(n_0+1))$ and the bracket is at most $\max(g(n_0),g(n_0+1))\le g(t_0)$. Summing the lower bounds, $\sum_{n\le n_0}g(n)\ge\int_{-\infty}^{n_0}g$ and $\sum_{n\ge n_0+1}g(n)\ge\int_{n_0+1}^\infty g$, so $\sum_n g(n)\ge\int_{\mathbb R}g-\int_{n_0}^{n_0+1}g\ge\int_{\mathbb R}g-g(t_0)$. $\square$

Apply this to $g(t)=((t+u)^2+a^2)^{-s}$ with $a>0$, $s>1/2$, which is unimodal with maximum $a^{-2s}$ at $t=-u$. With Lemma 2:
$$
R(a,u,s):=\sum_{n\in\mathbb Z}\bigl((n+u)^2+a^2\bigr)^{-s}-c(s)\,a^{1-2s},\qquad \lvert R(a,u,s)\rvert\le a^{-2s}. \tag{1.1}
$$
This is the only estimate the proof needs: it is uniform in $u$ and in $s$ on compact sets, and it is the reason no Bessel functions appear.

**Lemma 4 (the row sum at $s=1$: Poisson summation in closed form).** For $a>0$ and $u\in\mathbb R$,
$$
\sum_{n\in\mathbb Z}\frac{1}{(n+u)^2+a^2}=\frac{\pi}{a}\Bigl(1+2\sum_{k\ge1}e^{-2\pi ka}\cos(2\pi ku)\Bigr)=\frac{\pi}{a}\Bigl(1+2\operatorname{Re}\sum_{k\ge1}e^{2\pi ik(u+ia)}\Bigr).
$$

**Proof.** Put $z=u+ia$ and $z'=u-ia$, so $(n+u)^2+a^2=(n+z)(n+z')$ and $z-z'=2ia$. Partial fractions give
$$
\frac{1}{(n+z)(n+z')}=\frac{1}{2ia}\Bigl(\frac{1}{n+z'}-\frac{1}{n+z}\Bigr).
$$
The left side is absolutely summable, so we may sum over $\lvert n\rvert\le M$ and let $M\to\infty$. For $\xi\notin\mathbb Z$ the symmetric partial sums of $\sum_n 1/(n+\xi)$ converge to $\pi\cot\pi\xi$; this is the partial-fraction expansion $\pi\cot\pi\xi=1/\xi+\sum_{n\ge1}\bigl(1/(\xi-n)+1/(\xi+n)\bigr)$, which the pinned Mathlib proves as `cot_series_rep` (`Trigonometric/Cotangent.lean:231`) [Lean]. Hence the sum equals $(\pi/2ia)\bigl(\cot\pi z'-\cot\pi z\bigr)$. For $\operatorname{Im}z>0$ write $q_z=e^{2\pi iz}$, $\lvert q_z\rvert<1$; then
$$
\cot\pi z=i\,\frac{e^{i\pi z}+e^{-i\pi z}}{e^{i\pi z}-e^{-i\pi z}}=i\,\frac{q_z+1}{q_z-1}=-i\,(1+q_z)\sum_{k\ge0}q_z^{k}=-i\Bigl(1+2\sum_{k\ge1}q_z^{k}\Bigr)
$$
(Mathlib: `pi_mul_cot_pi_q_exp`, `Cotangent.lean:58`) [Lean]. Since $\cot$ has real Taylor coefficients, $\cot\pi z'=\cot(\pi\overline z)=\overline{\cot\pi z}=i\bigl(1+2\sum_k\overline{q_z}^{\,k}\bigr)$. Therefore $\cot\pi z'-\cot\pi z=2i\bigl(1+2\operatorname{Re}\sum_{k\ge1}q_z^k\bigr)$, and multiplying by $\pi/(2ia)$ gives the claim; finally $q_z^k=e^{-2\pi ka}e^{2\pi iku}$. $\square$

**Lemma 5 (the logarithm of $\eta$).** For $\tau\in\mathbb H$ and $q=e^{2\pi i\tau}$,
$$
-\log\lvert\eta(\tau)\rvert=\frac{\pi y}{12}+\sum_{m\ge1}\frac1m\operatorname{Re}\sum_{k\ge1}q^{mk},
$$
and the double series converges absolutely.

**Proof.** From the product, $\log\lvert\eta(\tau)\rvert=-\pi y/12+\sum_{k\ge1}\log\lvert1-q^k\rvert$. For $\lvert z\rvert<1$, $\log\lvert 1-z\rvert=\operatorname{Re}\log(1-z)=-\operatorname{Re}\sum_{m\ge1}z^m/m$ (principal logarithm; Mathlib `hasSum_taylorSeries_neg_log'`, `Complex/LogBounds.lean:290`) [Lean]. The double series $\sum_{k,m}\lvert q\rvert^{km}/m$ is bounded by $\sum_k\lvert q\rvert^k/(1-\lvert q\rvert^k)\le(1-\lvert q\rvert)^{-1}\sum_k\lvert q\rvert^k<\infty$, so the order of summation may be exchanged. $\square$

**Lemma 6 (the main term).** With $c(s)$ as in Lemma 2 and $y>0$,
$$
\lim_{s\to1^+}\Bigl(2c(s)\,y^{1-s}\zeta(2s-1)-\frac{\pi}{s-1}\Bigr)=2\pi(\gamma-\log2)-\pi\log y .
$$

**Proof.** Three expansions as $s\to1^+$, with $\varepsilon=s-1$. First, $\zeta(2s-1)=\frac{1}{2\varepsilon}+\gamma+o(1)$, because $\zeta(w)-1/(w-1)\to\gamma$ as $w\to1^+$ ([§1.2.2.3](01-statement-and-fidelity.md#1223-the-laurent-constant-at-one-harmonic-sums-the-integral-error-and-the-stored-value); Mathlib `tendsto_riemannZeta_sub_one_div_nhds_right`, `Harmonic/ZetaAsymp.lean:316`) applied with $w=2s-1$. Second, $c$ is differentiable at $1$ with $c(1)=\sqrt\pi\,\Gamma(1/2)/\Gamma(1)=\pi$ and
$$
c'(1)=\sqrt\pi\,\frac{\Gamma'(\tfrac12)\Gamma(1)-\Gamma(\tfrac12)\Gamma'(1)}{\Gamma(1)^2}=\sqrt\pi\bigl(-\sqrt\pi(\gamma+2\log2)+\sqrt\pi\,\gamma\bigr)=-2\pi\log2,
$$
using $\Gamma'(1)=-\gamma$ and $\Gamma'(1/2)=-\sqrt\pi(\gamma+2\log 2)$ from [§1.2.2.4](01-statement-and-fidelity.md#1224-the-derivative-of-gamma-at-one-half-duplication-log-convexity-and-the-deligne-factor). Third, $y^{1-s}=1-\varepsilon\log y+o(\varepsilon)$. Multiplying,
$$
2c(s)y^{1-s}\zeta(2s-1)=2\bigl(\pi-(2\pi\log 2+\pi\log y)\varepsilon+o(\varepsilon)\bigr)\Bigl(\frac1{2\varepsilon}+\gamma+o(1)\Bigr)=\frac{\pi}{\varepsilon}+2\pi\gamma-2\pi\log2-\pi\log y+o(1). \qquad\square
$$

**Theorem 7 (Kronecker's first limit formula).** For every $\tau=x+iy\in\mathbb H$,
$$
\lim_{s\to1^+}\Bigl(E(\tau,s)-\frac{\pi}{s-1}\Bigr)=2\pi\Bigl(\gamma-\log 2-\log\bigl(\sqrt y\,\lvert\eta(\tau)\rvert^{2}\bigr)\Bigr).
$$
Equivalently, for a form $Q$ of discriminant $D<0$, by (0.1),
$$
Z_Q(s)=\frac{2\pi/\sqrt{\lvert D\rvert}}{s-1}+\frac{2}{\sqrt{\lvert D\rvert}}\Bigl(2\pi\bigl(\gamma-\log2-\log(\sqrt{y_Q}\,\lvert\eta(\tau_Q)\rvert^2)\bigr)+\pi\log\frac{2}{\sqrt{\lvert D\rvert}}\Bigr)+o(1).
$$

**Proof.** Restrict to $1<s<2$. For $m\ge1$ apply (1.1) with $a=my$, $u=mx$ and write $R_m(s)=R(my,mx,s)$, so that
$$
\sum_{n\in\mathbb Z}\bigl((n+mx)^2+m^2y^2\bigr)^{-s}=c(s)(my)^{1-2s}+R_m(s),\qquad \lvert R_m(s)\rvert\le (my)^{-2s}\le\max(y^{-2},y^{-4})\,m^{-2}. \tag{1.2}
$$
Both $\sum_m(my)^{1-2s}=y^{1-2s}\zeta(2s-1)$ and $\sum_m R_m(s)$ converge absolutely for $s>1$, so Lemma 1 can be rewritten as
$$
E(\tau,s)-\frac{\pi}{s-1}=2y^s\zeta(2s)+2y^s\sum_{m\ge1}R_m(s)+\Bigl(2c(s)y^{1-s}\zeta(2s-1)-\frac{\pi}{s-1}\Bigr). \tag{1.3}
$$
We let $s\to1^+$ in the three pieces.

*First piece.* $\zeta(2s)=\sum n^{-2s}$ converges uniformly for $s\ge1$ by the Weierstrass test, hence is continuous there, so $2y^s\zeta(2s)\to2y\zeta(2)=\pi^2y/3$ (Mathlib `hasSum_zeta_two`, `ZetaValues.lean:452`).

*Third piece.* Lemma 6 gives the limit $2\pi(\gamma-\log 2)-\pi\log y$.

*Second piece: interchange of limit and sum.* Each $R_m(s)$ is continuous in $s\in[1,2]$: the inner series in (1.2) converges uniformly on $[1,2]$ because its terms are bounded by $\max(B^{-1},B^{-2})$ with $B=(n+mx)^2+m^2y^2$, which is summable over $n$ (at most finitely many $n$ have $B<1$), and $c(s)(my)^{1-2s}$ is continuous. The bound in (1.2) is uniform in $s\in(1,2)$ and summable in $m$, so by the Weierstrass test $\sum_m R_m(s)$ converges uniformly on $(1,2)$, and a uniformly convergent series of continuous functions may be evaluated termwise in the limit: $\lim_{s\to1^+}\sum_mR_m(s)=\sum_mR_m(1)$. (This is the dominated-convergence step `tendsto_tsum_of_dominated_convergence` in the formal proof.)

*Second piece: the value at $s=1$.* Lemma 4 with $a=my$, $u=mx$ gives $\sum_n((n+mx)^2+m^2y^2)^{-1}=\frac{\pi}{my}\bigl(1+2\operatorname{Re}\sum_{k\ge1}e^{2\pi ik(mx+imy)}\bigr)=\frac{\pi}{my}\bigl(1+2\operatorname{Re}\sum_{k\ge1}q^{mk}\bigr)$, while $c(1)(my)^{-1}=\pi/(my)$. Hence $R_m(1)=\frac{2\pi}{my}\operatorname{Re}\sum_{k\ge1}q^{mk}$ and, by Lemma 5,
$$
2y\sum_{m\ge1}R_m(1)=4\pi\sum_{m\ge1}\frac1m\operatorname{Re}\sum_{k\ge1}q^{mk}=4\pi\Bigl(-\frac{\pi y}{12}-\log\lvert\eta(\tau)\rvert\Bigr)=-\frac{\pi^2y}{3}-4\pi\log\lvert\eta(\tau)\rvert .
$$

*Assembly.* Adding the three limits, the terms $\pm\pi^2y/3$ cancel and
$$
\lim_{s\to1^+}\Bigl(E(\tau,s)-\frac{\pi}{s-1}\Bigr)=2\pi(\gamma-\log2)-\pi\log y-4\pi\log\lvert\eta(\tau)\rvert=2\pi\Bigl(\gamma-\log2-\log\bigl(\sqrt y\lvert\eta(\tau)\rvert^2\bigr)\Bigr).
$$
For the second form multiply by $(2/\sqrt{\lvert D\rvert})^{s}=(2/\sqrt{\lvert D\rvert})\bigl(1+(s-1)\log(2/\sqrt{\lvert D\rvert})+o(s-1)\bigr)$. $\square$

**Remark (the Poisson–Bessel route).** [Expository] Siegel proves Theorem 7 by applying Poisson summation to every row with $s$ still variable: the $k$-th Fourier coefficient of $t\mapsto(t^2+a^2)^{-s}$ is $2\pi^s\Gamma(s)^{-1}(\lvert k\rvert/a)^{s-1/2}K_{s-1/2}(2\pi a\lvert k\rvert)$, and the resulting double series of Bessel functions converges absolutely and uniformly near $s=1$ because $K_\nu(t)=O(t^{-1/2}e^{-t})$. At $s=1$ one has $K_{1/2}(t)=\sqrt{\pi/2t}\,e^{-t}$ and the series collapses to Lemma 4. The proof above, which is the one in the archive, uses Poisson summation only at $s=1$ and replaces the Bessel estimates by the elementary bound (1.1); the price is nothing, because (1.1) is already summable in $m$. Siegel's version is Theorem 1 on p. 13 of his lectures, reached from the Euler summation lemma on p. 2 and the Bessel contour evaluation on pp. 11–12.

## Part II. Class group sums and the logarithmic Chowla–Selberg formula

**Lemma 8 (ideal classes and Epstein zeta functions).** Let $\mathfrak a$ be a nonzero ideal of $\mathcal O_K$ with $\mathbb Z$-basis $(\alpha,\beta)$, and define
$$
Q_{\mathfrak a}(m,n)=\frac{N_{K/\mathbb Q}(m\alpha+n\beta)}{N\mathfrak a}=\frac{\lvert m\alpha+n\beta\rvert^2}{N\mathfrak a}.
$$
Then (i) $Q_{\mathfrak a}$ is a primitive positive definite integral form of discriminant $D$; (ii) if $C$ is the ideal class of $\mathfrak a^{-1}$, then for $s>1$
$$
\zeta_C(s)=\frac1w\,Z_{Q_{\mathfrak a}}(s);
$$
(iii) replacing $\mathfrak a$ by $\lambda\mathfrak a$ ($\lambda\in K^\times$) or changing the basis replaces $Q_{\mathfrak a}$ by an equivalent form; in particular the invariant $y_{Q_{\mathfrak a}}\lvert\eta(\tau_{Q_{\mathfrak a}})\rvert^4$ depends only on the class of $\mathfrak a$.

**Proof.** (i) Every nonzero $\gamma\in\mathfrak a$ has $(\gamma)\subseteq\mathfrak a$, so $N\mathfrak a$ divides $N((\gamma))=N_{K/\mathbb Q}(\gamma)>0$; thus all values of $Q_{\mathfrak a}$ are nonnegative integers and $Q_{\mathfrak a}(m,n)>0$ for $(m,n)\ne0$. Its coefficients $a=Q(1,0)$, $c=Q(0,1)$, $b=Q(1,1)-a-c$ are integers. Writing $Q(m,n)=(m\alpha+n\beta)(m\overline\alpha+n\overline\beta)/N\mathfrak a$ gives $a=\alpha\overline\alpha/N\mathfrak a$, $b=(\alpha\overline\beta+\overline\alpha\beta)/N\mathfrak a$, $c=\beta\overline\beta/N\mathfrak a$, hence
$$
b^2-4ac=\frac{(\alpha\overline\beta-\overline\alpha\beta)^2}{N\mathfrak a^{2}}=\frac{\operatorname{disc}(\alpha,\beta)}{[\mathcal O_K:\mathfrak a]^2}=D,
$$
because the discriminant of a $\mathbb Z$-basis of a sublattice of index $N\mathfrak a$ is $N\mathfrak a^2$ times the discriminant of $\mathcal O_K$. If an integer $g>1$ divided $a,b,c$, the form $Q/g$ would be integral with discriminant $D/g^2\equiv0,1\bmod 4$, contradicting the fundamentality of $D$. So $Q_{\mathfrak a}$ is primitive.

(ii) Let $\mathfrak b$ run over the integral ideals in $C=[\mathfrak a]^{-1}$. Then $\mathfrak a\mathfrak b$ is principal, $\mathfrak a\mathfrak b=(\gamma)$ with $\gamma\in\mathfrak a\setminus\{0\}$ (as $\mathfrak a\mathfrak b\subseteq\mathfrak a$), and $\mathfrak b=(\gamma)\mathfrak a^{-1}$. Conversely every $\gamma\in\mathfrak a\setminus\{0\}$ gives the integral ideal $(\gamma)\mathfrak a^{-1}$ in the class $C$. Two generators give the same ideal exactly when they differ by a unit, so $\mathfrak b\mapsto\{\gamma\}$ is a bijection between the ideals of $C$ and the orbits of $\mathcal O_K^\times$ on $\mathfrak a\setminus\{0\}$, each orbit having exactly $w$ elements. Since $N\mathfrak b=N_{K/\mathbb Q}(\gamma)/N\mathfrak a=Q_{\mathfrak a}(m,n)$ when $\gamma=m\alpha+n\beta$,
$$
\zeta_C(s)=\sum_{\mathfrak b\in C}N\mathfrak b^{-s}=\frac1w\sum_{(m,n)\ne0}Q_{\mathfrak a}(m,n)^{-s}=\frac1w Z_{Q_{\mathfrak a}}(s).
$$
(iii) A change of $\mathbb Z$-basis is a substitution in $GL_2(\mathbb Z)$; multiplication by $\lambda$ multiplies the numerator by $\lvert\lambda\rvert^2$ and $N\mathfrak a$ by $N_{K/\mathbb Q}(\lambda)=\lvert\lambda\rvert^2$. An orientation-reversing substitution sends $\tau_Q$ to $-\overline{\tau_Q}$ up to $SL_2(\mathbb Z)$, and $y\lvert\eta(\tau)\rvert^4$ is invariant under both operations (Definitions). $\square$

Choose for every ideal class $C$ an ideal $\mathfrak a_C$ in $C^{-1}$, put $Q_C=Q_{\mathfrak a_C}$, $\tau_C=\tau_{Q_C}$, $y_C=y_{Q_C}$. By (ii) and the factorization of $\zeta_K$, for $s>1$
$$
\zeta(s)L(s,\chi_D)=\zeta_K(s)=\frac1w\sum_{C}Z_{Q_C}(s)=\frac1w\Bigl(\frac{2}{\sqrt N}\Bigr)^{s}\sum_C E(\tau_C,s). \tag{2.1}
$$
This is the identity Chowla and Selberg display as (1) on p. 109 of the 1967 paper, $\sum_{j=1}^hZ_{Q_j}(s)=w\,\zeta(s)L_d(s)$. (The classical statement that $C\mapsto[Q_C]$ is a bijection onto the proper equivalence classes of primitive forms of discriminant $D$ is not needed for (2.1); it only identifies our product over ideal classes with the product over reduced forms used in the examples. We use it there as a cited fact [Expository].)

**Corollary 9 (Dirichlet's class number formula).** $L(1,\chi_D)=\dfrac{2\pi h}{w\sqrt{N}}$.

**Proof.** By Theorem 7 each $E(\tau_C,s)$ has a simple pole at $s=1$ with residue $\pi$; the right side of (2.1) therefore has residue $(1/w)(2/\sqrt N)\,h\pi$. On the left, $\zeta$ has residue $1$ and $L(s,\chi_D)$ extends holomorphically through $s=1$ ([§1.3.2](01-statement-and-fidelity.md#132-from-the-finite-hurwitz-sum-to-the-classical-dirichlet-l-function)), so the residue is $L(1,\chi_D)$. $\square$

The archive proves this formula separately (`Quadratic.classNumber_eq_of_discr_neg`, `Quadratic.lean:254`) [Lean] and uses it inside the proof of Theorem 10; here it falls out of the same limit.

**Theorem 10 (logarithmic Chowla–Selberg formula).** With the notation above,
$$
\frac{L'}{L}(1,\chi_D)=\gamma-\log2-\frac12\log N-\frac1h\sum_{C}\log\bigl(y_C\,\lvert\eta(\tau_C)\rvert^{4}\bigr).
$$
Equivalently, in the normalization of the archive,
$$
\frac1h\sum_C\log\bigl(4\pi\,y_C\lvert\eta(\tau_C)\rvert^4\bigr)=\gamma+\log\frac{2\pi}{\sqrt N}-\frac{L'}{L}(1,\chi_D).
$$

**Proof.** Expand both sides of (2.1) at $s=1^+$, writing $\varepsilon=s-1$ and $K_C=2\pi(\gamma-\log2-\log(\sqrt{y_C}\lvert\eta(\tau_C)\rvert^2))$. Left side: $\zeta(s)=1/\varepsilon+\gamma+o(1)$ and $L(s,\chi_D)=L(1)+L'(1)\varepsilon+o(\varepsilon)$ give $L(1)/\varepsilon+\gamma L(1)+L'(1)+o(1)$. Right side: Theorem 7 gives $\sum_CE(\tau_C,s)=h\pi/\varepsilon+\sum_CK_C+o(1)$, and $(2/\sqrt N)^s=(2/\sqrt N)(1+\varepsilon\log(2/\sqrt N)+o(\varepsilon))$, so the right side is
$$
\frac{2}{w\sqrt N}\Bigl(\frac{h\pi}{\varepsilon}+h\pi\log\frac{2}{\sqrt N}+\sum_CK_C\Bigr)+o(1).
$$
The polar terms match by Corollary 9. Dividing the constant terms by $L(1)=2\pi h/(w\sqrt N)$,
$$
\gamma+\frac{L'}{L}(1)=\log\frac{2}{\sqrt N}+\frac{1}{h\pi}\sum_CK_C=\log\frac{2}{\sqrt N}+2\gamma-2\log2-\frac2h\sum_C\log\bigl(\sqrt{y_C}\lvert\eta(\tau_C)\rvert^2\bigr),
$$
which rearranges to the first display. For the second, add $\log 4\pi$ to both sides of $\frac1h\sum_C\log(y_C\lvert\eta_C\rvert^4)=\gamma-\log2-\frac12\log N-\frac{L'}{L}(1)$ and use $\log4\pi-\log2=\log 2\pi$. $\square$

**How the archive states this.** [Lean, read] `ClassMean.Statement` (`Statements.lean:137–141`) says, for a `PrimeDiscriminant` $K$ (discriminant $-d$ with $d$ prime, $d\equiv3\bmod4$) and an embedding $\sigma:K\to\mathbb C$, that `classMean σ`, the average over the class group of `logPeriod` of the ideal lattices, equals $\gamma+\log(2\pi/\sqrt d)-L'(1)/L(1)$ for the Kronecker character. Here `logPeriod Λ = log(area Λ/π) + (1/6) log|Δ(Λ)|` with the Weierstrass discriminant $\Delta$, and `PhTau` (`PPhTau.lean:27–42`, via `DeltaEta.proof` and the archive identity `discr_latticeOfTau`) evaluates it on $\mathbb Z\tau+\mathbb Z$ as $\log(4\pi y\lvert\eta(\tau)\rvert^4)$; `PhScale` removes the homothety. `ClassEpstein.proof` (`PClassEpstein.lean:171–204`) is Lemma 8(ii) in the form `partialZeta C s = w⁻¹ (2/√d)^s epsteinSum (idealLattice σ 𝔟) s`, and `ZetaFactor.proof` (`PZetaFactor.lean:15–56`) is the pair $\zeta_K=\zeta\cdot L$, $\zeta_K=\sum_C\zeta_C$. `ClassMean.proof` (`PClassMean.lean:145–285`) then performs exactly the expansion above, taking the slope of `LFunction` at $1$ from Mathlib's differentiability and $\zeta(s)-1/(s-1)\to\gamma$ from `ZetaAsymptotics`. The formal proof of Theorem 7 is `KroneckerLimit.proof` (`PKroneckerLimit.lean:123–221`) with the suppliers `KroneckerSplit` (Lemma 1), `PowerIntegral` (Lemma 2), `ShiftedSumIntegral` (Lemma 3 in the form of (1.1)), `CotangentSum` (Lemma 4), `LogEta` (Lemma 5) and `GammaZetaLimit` (Lemma 6); the read boundary is recorded in the source map.

## Part III. The Gamma product

**Lemma 11 (Hurwitz's zeta function near $s=0$).** Let $P_1(t)=\{t\}-\tfrac12$ and $P_2(t)=\tfrac12(\{t\}^2-\{t\}+\tfrac16)$, so $P_2$ is continuous and $1$-periodic, $P_2'=P_1$ off the integers, $P_2(0)=1/12$ and $\lvert P_2\rvert\le1/12$. For $x>0$ and $s>1$,
$$
\zeta(s,x)=\frac{x^{1-s}}{s-1}+\frac{x^{-s}}2+\frac{s}{12}x^{-s-1}-s(s+1)\int_0^\infty P_2(t)\,(t+x)^{-s-2}\,dt. \tag{3.1}
$$
The right side is holomorphic in $s$ on $\Re s>-1$ except for the simple pole at $s=1$, and defines the continuation of $\zeta(s,x)$ there. Moreover:
1. $\zeta(0,x)=\tfrac12-x$;
2. $F(x):=\partial_s\zeta(s,x)\big|_{s=0}=(x-\tfrac12)\log x-x+\dfrac1{12x}-\displaystyle\int_0^\infty\frac{P_2(t)}{(t+x)^2}\,dt$;
3. $F$ is twice continuously differentiable on $(0,\infty)$ with $F''(x)\ge 1/x>0$;
4. $F(x+1)=F(x)+\log x$.

**Proof.** *Euler's summation formula.* If $f$ is continuously differentiable on $[0,M]$ then $\sum_{n=0}^{M}f(n)=\int_0^Mf+\tfrac12(f(0)+f(M))+\int_0^MP_1f'$: on each $[n,n+1]$, integration by parts gives $\int_n^{n+1}(t-n-\tfrac12)f'(t)\,dt=\tfrac12(f(n)+f(n+1))-\int_n^{n+1}f$, and summing over $n$ telescopes. (This is also Siegel's Lemma on p. 2.) Take $f(t)=(t+x)^{-s}$ with $s>1$ and let $M\to\infty$: $f(M)\to0$, $\int_0^\infty f=x^{1-s}/(s-1)$, and $\int_0^\infty P_1f'$ converges absolutely since $\lvert P_1\rvert\le\tfrac12$ and $\lvert f'\rvert=s(t+x)^{-s-1}$. Integrate by parts once more, using $P_2'=P_1$, $P_2(M)f'(M)\to0$ and $f'(0)=-sx^{-s-1}$:
$$
\int_0^\infty P_1f'=\bigl[P_2f'\bigr]_0^\infty-\int_0^\infty P_2f''=\frac{s}{12}x^{-s-1}-s(s+1)\int_0^\infty P_2(t)(t+x)^{-s-2}dt .
$$
This is (3.1). *Continuation.* The integral $I(s,x)=\int_0^\infty P_2(t)(t+x)^{-s-2}dt$ converges absolutely and locally uniformly for $\Re s>-1$, since $\lvert P_2(t)(t+x)^{-s-2}\rvert\le\frac1{12}(t+x)^{-\Re s-2}$, so it is holomorphic there; the other terms are elementary. *Values.* At $s=0$ the four terms of (3.1) are $-x$, $\tfrac12$, $0$, $0$, giving (1). Differentiating each term at $s=0$: $\frac{d}{ds}\frac{x^{1-s}}{s-1}=x^{1-s}\bigl(-\frac{\log x}{s-1}-\frac1{(s-1)^2}\bigr)\to x\log x-x$; $\frac{d}{ds}\tfrac12x^{-s}\to-\tfrac12\log x$; $\frac{d}{ds}\frac{s}{12}x^{-s-1}\to\frac1{12x}$; $\frac{d}{ds}\bigl(-s(s+1)I(s,x)\bigr)\to-I(0,x)$. This is (2). *Convexity.* Differentiating (2) under the integral sign (the integrand is dominated by $\tfrac1{12}(t+x_0)^{-4}$ for $x\ge x_0>0$),
$$
F''(x)=\frac1x+\frac1{2x^2}+\frac1{6x^3}-6\int_0^\infty\frac{P_2(t)}{(t+x)^4}dt\ \ge\ \frac1x+\frac1{2x^2}+\frac1{6x^3}-\frac{6}{12}\cdot\frac{1}{3x^3}=\frac1x+\frac1{2x^2}.
$$
*Shift.* For $s>1$, $\zeta(s,x)-\zeta(s,x+1)=x^{-s}$ termwise. Both sides are holomorphic on $\Re s>-1$, so the identity persists there, and differentiating at $s=0$ gives $F(x)-F(x+1)=-\log x$. $\square$

The value in (1) agrees with Mathlib's `hurwitzZeta_neg_nat` family (`HurwitzZetaValues.lean:189`, the Bernoulli polynomial $-B_1(x)=\tfrac12-x$) [Lean]; the derivative in (2) is not in the pinned Mathlib.

**Lemma 12 (Lerch's formula, difference form).** For $x>0$, $\ \partial_s\zeta(s,x)\big|_{s=0}-\partial_s\zeta(s,1)\big|_{s=0}=\log\Gamma(x)$.

**Proof.** Put $G(x)=\exp(F(x)-F(1))$. Then $G>0$, $G(1)=1$, $G(x+1)=xG(x)$ by Lemma 11(4), and $\log G=F-F(1)$ is convex on $(0,\infty)$ by Lemma 11(3). The Bohr–Mollerup theorem ([§1.2.2.5, Theorem 5](01-statement-and-fidelity.md#1225-log-convexity-the-bohrmollerup-theorem-and-the-duplication-formula); Mathlib `Real.eq_Gamma_of_log_convex`, `BohrMollerup.lean:307`) gives $G=\Gamma$ on $(0,\infty)$. $\square$

With $\zeta'(0)=F(1)=-\tfrac12\log2\pi$ ([§1.2.2.3, Remark 3](01-statement-and-fidelity.md#1223-the-laurent-constant-at-one-harmonic-sums-the-integral-error-and-the-stored-value)) this is Lerch's formula $\zeta'(0,x)=\log\Gamma(x)-\tfrac12\log 2\pi$; the constant will cancel below, so only the difference form is used.

**Lemma 13 (an odd $L$-function at $s=0$).** Let $\chi$ be a nontrivial Dirichlet character modulo $N$. For $\Re s>1$, $L(s,\chi)=N^{-s}\sum_{a=1}^{N-1}\chi(a)\zeta(s,a/N)$; the right side continues $L(s,\chi)$ holomorphically to $\Re s>-1$, and
$$
L(0,\chi)=\sum_{a=1}^{N-1}\chi(a)\Bigl(\frac12-\frac aN\Bigr)=-\frac1N\sum_{a=1}^{N-1}a\chi(a),\qquad
L'(0,\chi)=-\log N\cdot L(0,\chi)+\sum_{a=1}^{N-1}\chi(a)\log\Gamma\Bigl(\frac aN\Bigr).
$$

**Proof.** Group $n=a+kN$ ($1\le a\le N-1$, $k\ge0$): $n^{-s}=N^{-s}(k+a/N)^{-s}$. The continuation follows from Lemma 11; the poles $N^{-s}x^{1-s}/(s-1)$ cancel because $\sum_a\chi(a)=0$ (this is the identification of [§1.3.2](01-statement-and-fidelity.md#132-from-the-finite-hurwitz-sum-to-the-classical-dirichlet-l-function)). Then $L(0,\chi)=\sum_a\chi(a)\zeta(0,a/N)$ by Lemma 11(1), and
$$
L'(0,\chi)=-\log N\cdot L(0,\chi)+\sum_a\chi(a)F(a/N)=-\log N\cdot L(0,\chi)+\sum_a\chi(a)\bigl(\log\Gamma(a/N)+F(1)\bigr),
$$
by Lemma 12, and $\sum_a\chi(a)F(1)=0$. $\square$

**Lemma 14 (the functional equation at both ends).** Let $\chi$ be a primitive character modulo $N\ge3$ with $\chi(-1)=-1$ and put $\Lambda(s,\chi)=(N/\pi)^{(s+1)/2}\Gamma\bigl(\tfrac{s+1}2\bigr)L(s,\chi)$. Then $\Lambda(1-s,\overline\chi)=\varepsilon(\chi)\Lambda(s,\chi)$ with $\varepsilon(\chi)=\tau(\chi)/(i\sqrt N)$, $\tau(\chi)=\sum_{a}\chi(a)e^{2\pi ia/N}$. If $\chi$ is real, then
$$
L(0,\chi)=\varepsilon(\chi)\frac{\sqrt N}{\pi}L(1,\chi),\qquad\text{and, if }L(0,\chi)\ne0,\qquad \frac{L'}{L}(1,\chi)=\gamma+\log 2\pi-\frac{1}{L(0,\chi)}\sum_{a=1}^{N-1}\chi(a)\log\Gamma\Bigl(\frac aN\Bigr).
$$

**Proof.** The functional equation is the odd branch of [§1.3.2.2](01-statement-and-fidelity.md#1322-producing-odd-theta-inversion-and-primitive-fourier-shifts): there $\mathcal C_\chi(s)=\pi^{-(s+1)/2}\Gamma(\tfrac{s+1}2)L(s,\chi)$ and $\mathcal C_\chi(1-s)=N^{s-1/2}\varepsilon(\chi)\mathcal C_{\chi^{-1}}(s)$; multiplying by $N^{(2-s)/2}$ gives $\Lambda(1-s,\chi)=\varepsilon(\chi)\Lambda(s,\chi)$ for real $\chi=\chi^{-1}$ (Mathlib: `completedLFunction_one_sub_odd`, `LSeries/ZMod.lean:507`). At $s=0$: $\Lambda(1)=(N/\pi)L(1)$ and $\Lambda(0)=(N/\pi)^{1/2}\sqrt\pi\,L(0)=\sqrt N\,L(0)$, so $L(0)=\varepsilon\sqrt N L(1)/\pi$. Taking logarithmic derivatives of $\Lambda(1-s)=\varepsilon\Lambda(s)$ at $s=0$ gives $\Lambda'/\Lambda(1)=-\Lambda'/\Lambda(0)$, and $\Lambda'/\Lambda(s)=\tfrac12\log(N/\pi)+\tfrac12\psi(\tfrac{s+1}2)+L'/L(s)$ with $\psi=\Gamma'/\Gamma$. Hence
$$
\frac{L'}{L}(1)=-\log\frac N\pi-\frac12\bigl(\psi(1)+\psi(\tfrac12)\bigr)-\frac{L'}{L}(0)=-\log\frac N\pi+\gamma+\log2-\frac{L'}{L}(0),
$$
using $\psi(1)=-\gamma$ and $\psi(\tfrac12)=-\gamma-2\log2$ ([§1.2.2.4](01-statement-and-fidelity.md#1224-the-derivative-of-gamma-at-one-half-duplication-log-convexity-and-the-deligne-factor)). Insert $L'/L(0)=-\log N+L(0)^{-1}\sum_a\chi(a)\log\Gamma(a/N)$ from Lemma 13. $\square$

**Input (the sign of the quadratic Gauss sum).** [Paper] For the Kronecker character $\chi_D$ of an imaginary quadratic field, $\tau(\chi_D)=i\sqrt{\lvert D\rvert}$, that is $\varepsilon(\chi_D)=1$. For a prime modulus $p\equiv3\bmod4$ this is Gauss's theorem $\sum_a(\tfrac ap)e^{2\pi ia/p}=i\sqrt p$ (stated, with the history, in K. Conrad's notes on Gauss and Jacobi sums, Appendix A, p. 18; Gauss's proof is not reproduced there or here). The general fundamental discriminant reduces to the prime-power cases by the multiplicativity of Gauss sums over coprime moduli. Mathlib at the pin proves only the square, $\tau(\chi)^2=\chi(-1)N$ (`gaussSum_sq`, `GaussSum.lean:222`). We use the sign as an input and note that the numerical certificate below confirms it for all $21$ discriminants tested: with $\varepsilon=-1$ the exponents in Theorem 15 would change sign and the two sides would disagree.

Combining Corollary 9 with the Input, $L(0,\chi_D)=\dfrac{\sqrt N}{\pi}\cdot\dfrac{2\pi h}{w\sqrt N}=\dfrac{2h}{w}$, which is nonzero.

**Theorem 15 (Chowla–Selberg formula).** Let $D<0$ be a fundamental discriminant, $N=\lvert D\rvert$, and let $\tau_C$ run over lattice parameters of the $h$ ideal classes as in Part II (equivalently, over the lattice parameters of a complete system of reduced primitive forms of discriminant $D$). Then
$$
\prod_{C}\Bigl(\sqrt{N}\;y_C\,\lvert\eta(\tau_C)\rvert^{4}\Bigr)=(4\pi)^{-h}\prod_{a=1}^{N-1}\Gamma\Bigl(\frac aN\Bigr)^{\!w\chi_D(a)/2}.
$$

**Proof.** Theorem 10 and Lemma 14 (with $L(0,\chi_D)=2h/w$) give two expressions for $L'/L(1,\chi_D)$:
$$
\gamma-\log2-\frac12\log N-\frac1h\sum_C\log\bigl(y_C\lvert\eta(\tau_C)\rvert^4\bigr)=\gamma+\log2\pi-\frac{w}{2h}\sum_{a=1}^{N-1}\chi_D(a)\log\Gamma\Bigl(\frac aN\Bigr).
$$
Multiply by $h$ and rearrange:
$$
\sum_C\log\bigl(y_C\lvert\eta(\tau_C)\rvert^4\bigr)=-h\log\bigl(4\pi\sqrt N\bigr)+\frac w2\sum_a\chi_D(a)\log\Gamma\Bigl(\frac aN\Bigr).
$$
Add $h\log\sqrt N=\sum_C\log\sqrt N$ to both sides and exponentiate. $\square$

**Corollary 16 (the form printed by Chowla and Selberg).** Writing $Q_C=[a_C,b_C,c_C]$, so that $y_C=\sqrt N/(2a_C)$,
$$
\prod_{C}a_C^{-6}\,\lvert\eta(\tau_C)\rvert^{24}=(2\pi N)^{-6h}\prod_{a=1}^{N-1}\Gamma\Bigl(\frac aN\Bigr)^{3w\chi_D(a)} .
$$
Indeed $\sqrt N y_C\lvert\eta_C\rvert^4=N\lvert\eta_C\rvert^4/(2a_C)$, so Theorem 15 reads $\prod_Ca_C^{-1}\lvert\eta_C\rvert^4=(2/N)^h(4\pi)^{-h}\prod\Gamma^{w\chi/2}=(2\pi N)^{-h}\prod\Gamma^{w\chi/2}$; take sixth powers. With $\Delta(\tau)=\eta(\tau)^{24}$ this is formula (2) on p. 110 of the 1967 paper, $\prod_{j=1}^h\Delta(\tau_j)=\prod_ja_j^{6}\,(2\pi\lvert d\rvert)^{-6h}\bigl\{\prod_{m=1}^{\lvert d\rvert}\Gamma(m/\lvert d\rvert)^{(d/m)}\bigr\}^{3w}$, and their formula for $L_d'(1)$ on the same page is Lemma 14 combined with Corollary 9.

## Worked examples

All numbers below are produced by the certificate script `scripts/verify.py` in the run directory, which evaluates $\eta$ from its product and the Gamma values in double precision and checks Theorem 15 for the fundamental discriminants $-3,-4,-7,-8,-11,-15,-19,-20,-23,-24,-31,-35,-39,-40,-43,-47,-56,-67,-71,-84,-163$ with relative error below $10^{-14}$ in every case.

**Example 1: $D=-4$, $\eta(i)$ and $\Gamma(1/4)$.** Here $h=1$, $w=4$, the class is represented by $m^2+n^2$, $\tau=i$, $y=1$, and $\chi_{-4}(1)=1$, $\chi_{-4}(3)=-1$. Theorem 15 reads
$$
2\,\eta(i)^4=\frac1{4\pi}\Bigl(\frac{\Gamma(1/4)}{\Gamma(3/4)}\Bigr)^{2}.
$$
The reflection formula $\Gamma(\tfrac14)\Gamma(\tfrac34)=\pi/\sin(\pi/4)=\pi\sqrt2$ gives $(\Gamma(\tfrac14)/\Gamma(\tfrac34))^2=\Gamma(\tfrac14)^4/(2\pi^2)$, hence $\eta(i)^4=\Gamma(\tfrac14)^4/(16\pi^3)$. Since $q=e^{-2\pi}$ is real and positive, every factor of the product is positive and $\eta(i)>0$, so
$$
\eta(i)=\frac{\Gamma(1/4)}{2\pi^{3/4}}=0.768225422326057\ldots
$$
The Kronecker constant for the square lattice is therefore $2\pi\bigl(\gamma+\log2+\tfrac32\log\pi-2\log\Gamma(\tfrac14)\bigr)\approx2.5850$.

**Example 2: $D=-3$, $\eta(\rho)$ and $\Gamma(1/3)$.** Here $h=1$, $w=6$, the class is represented by $m^2+mn+n^2$, $\tau=\rho=(-1+\sqrt{-3})/2$, $y=\sqrt3/2$, $\chi_{-3}(1)=1$, $\chi_{-3}(2)=-1$. Theorem 15 reads
$$
\sqrt3\cdot\frac{\sqrt3}2\,\lvert\eta(\rho)\rvert^4=\frac1{4\pi}\Bigl(\frac{\Gamma(1/3)}{\Gamma(2/3)}\Bigr)^{3}.
$$
With $\Gamma(\tfrac13)\Gamma(\tfrac23)=\pi/\sin(\pi/3)=2\pi/\sqrt3$ the right side is $\frac{1}{4\pi}\cdot\frac{3\sqrt3\,\Gamma(1/3)^6}{8\pi^3}$, so $\lvert\eta(\rho)\rvert^4=\sqrt3\,\Gamma(\tfrac13)^6/(16\pi^4)$ and
$$
\lvert\eta(\rho)\rvert=\frac{3^{1/8}\,\Gamma(1/3)^{3/2}}{2\pi}=0.800579402820038\ldots
$$
Here $q=e^{2\pi i\rho}=-e^{-\pi\sqrt3}$ is real and negative, so the product $\prod(1-q^k)$ is positive and $\eta(\rho)=e^{-\pi i/24}\lvert\eta(\rho)\rvert$.

**Example 3: $D=-20$, a class number two case.** The reduced primitive forms of discriminant $-20$ are $[1,0,5]$ and $[2,2,3]$, so $h=2$, $w=2$, $\tau_1=\sqrt5\,i$ ($y_1=\sqrt5$) and $\tau_2=(-1+\sqrt5\,i)/2$ ($y_2=\sqrt5/2$). The Kronecker symbol $(-20/a)$ is $+1$ for $a\in\{1,3,7,9\}$ and $-1$ for $a\in\{11,13,17,19\}$ (the residues $1,9$ are those of the primes represented by $[1,0,5]$, the residues $3,7$ those of the primes represented by $[2,2,3]$, and $11,13,17,19$ those of the inert primes, which neither form represents). Theorem 15 gives
$$
\sqrt{20}\cdot\sqrt5\,\lvert\eta(\tau_1)\rvert^4\cdot\sqrt{20}\cdot\frac{\sqrt5}{2}\lvert\eta(\tau_2)\rvert^4=50\,\lvert\eta(\tau_1)\eta(\tau_2)\rvert^4=\frac{1}{16\pi^2}\cdot\frac{\Gamma(\tfrac1{20})\Gamma(\tfrac3{20})\Gamma(\tfrac7{20})\Gamma(\tfrac9{20})}{\Gamma(\tfrac{11}{20})\Gamma(\tfrac{13}{20})\Gamma(\tfrac{17}{20})\Gamma(\tfrac{19}{20})}.
$$
Numerically $\lvert\eta(\tau_1)\rvert=0.556881939765$, $\lvert\eta(\tau_2)\rvert=0.746908741895$, the left side is $1.4965550900$ and the right side is $1.4965550900$; the two agree to $15$ digits (relative difference $2\cdot10^{-15}$), well beyond the eight requested. Neither $\eta(\tau_1)$ nor $\eta(\tau_2)$ alone is a Gamma product: the formula sees only the class group as a whole. (Each is an algebraic multiple of the other, by the theory of singular moduli, but that is outside this page.)

**Control: a non-fundamental discriminant.** For $D=-12$ the only primitive reduced form is $[1,0,3]$ and the recipe of Theorem 15 with the imprimitive symbol $(-12/a)$ would predict $6\lvert\eta(\sqrt3\,i)\rvert^4=(4\pi)^{-1}\Gamma(\tfrac1{12})\Gamma(\tfrac7{12})/(\Gamma(\tfrac5{12})\Gamma(\tfrac{11}{12}))$. The certificate script evaluates both sides and they differ (the left side is $0.97813$ and the right side $0.62292$). This is expected: Lemma 8(i) used that $D$ is fundamental, and $\zeta_K=\zeta L(\cdot,\chi_D)$ requires the primitive character of the maximal order. Orders of conductor $f>1$ have their own version of the formula with an extra Euler factor at the primes dividing $f$.

## Remarks

1. *Priority.* [Expository] The Gamma-product formula was found by M. Lerch in 1897 and rediscovered by Chowla and Selberg in 1949 (announcement in PNAS 35, 371–374); the full paper is Selberg–Chowla 1967. The name "Chowla–Selberg formula" is standard. The archive's name `ChowlaSelberg` for the directory and `ChowlaSelbergPeriod` for a hypothesis predicate in `Formalism/SharpRestriction/Divisibility/WeightFamilies.lean:387` follows that usage.
2. *Directions not taken here.* [Expository] Gross (Invent. Math. 45, 1978, 193–211, with an appendix by Rohrlich) interpreted the formula as a statement about periods of CM abelian varieties and conjectured the general CM analogue; Deninger (J. reine angew. Math. 351, 1984, 171–191) treated real quadratic fields; Gross and Zagier (J. reine angew. Math. 355, 1985, 191–220) computed the prime factorizations of differences of singular moduli; Colmez's period formula extends the Gamma product to arbitrary CM fields. None of these is claimed or used on this page.
3. *Why the eta invariant appears.* [Expository] The quantity $4\pi y\lvert\eta(\tau)\rvert^4=\operatorname{area}(\Lambda)\lvert\Delta(\Lambda)\rvert^{1/6}/\pi$ is the Faltings-type height normalization the archive calls `logPeriod`; it is scale-invariant and conjugation-invariant, which is why it can be attached to an ideal class rather than to a basis.
4. *What the formula does and does not say about the chain bound.* [Expository] Chapter 9's `LinkDIV` is stated in terms of a real field `L.logDerivativeAtOne` of `SizeData₂`, which `Formalism/SharpRestriction/Divisibility/LocalQuadraticParts.lean:592` relates to the derivative of a Dirichlet $L$-function at $1$; we did not read those consumers. In the imaginary quadratic case Theorem 10 identifies that number with an average of CM periods and Theorem 15 with Gamma values; neither theorem bounds the quantity `MAIN` of Chapter 5, which also involves the Siegel mass and Rallis inner products. We found no import of the `ChowlaSelberg` assembly into the `Formalism` or `Development` layers; the only importer is the aggregator `GroundTheory/HeightsAndTheta/Heights/LocalFiniteness/NumbersDVRC3ResidualContractionComponent.lean:14–20`, which does not use its theorems in a statement.

## Notes on sources and scope

The classical reference for Part I is C. L. Siegel, *Lectures on Advanced Analytic Number Theory*, Tata Institute Lecture Notes 23 (notes by S. Raghavan), Chapter I, §1, pp. 1–13: Proposition 1 (the Laurent constant of $\zeta$) on p. 1, the Euler summation lemma on p. 2, the Fourier–Bessel expansion (13) on pp. 8–11, the residue evaluation on pp. 11–12 and Theorem 1 (the first limit formula in exactly the normalization of Theorem 7) on p. 13. For Parts II and III the reference is A. Selberg and S. Chowla, "On Epstein's zeta-function", *J. reine angew. Math.* 227 (1967), 86–110: the class-sum identity (1) and the Laurent comparison on p. 109, the formula for $L_d'(1)$ and the product formula (2) on p. 110, read from the Göttingen digitization. A. Weil, *Elliptic Functions according to Eisenstein and Kronecker* (Ergebnisse 88, Springer 1976) treats the limit formulas in its second part; the Springer page is behind a login and we did not read it, so no page is cited from it. Exact URLs, SHA-256 hashes of the page images and the full claim-by-claim reading boundary are in the source map, [`sources/SOURCES.md#ch09-kronecker-chowla-selberg-sources`](../sources/SOURCES.md#ch09-kronecker-chowla-selberg-sources).

Consumed without re-proof: the Laurent constant $\gamma$ and $\zeta'(0)$ (§1.2.2.3), $\Gamma'(1)$ and $\Gamma'(1/2)$ (§1.2.2.4), Bohr–Mollerup (§1.2.2.5), the finite Hurwitz sum and the odd functional equation (§§1.3.2, 1.3.2.2), the Beta integral (§2.3.2.2), the quadratic case of the abelian factorization (§2.5.2.3). Nothing in this page is a new result; the reading of the archive adds the status [Lean, read] to Theorem 7 and Theorem 10 (prime discriminants) and leaves the Gamma product, which the archive does not state, as [Expository] with one [Paper] input.
