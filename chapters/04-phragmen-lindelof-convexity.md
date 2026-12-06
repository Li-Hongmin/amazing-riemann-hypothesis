# Phragmén–Lindelöf and the convexity bound for Dirichlet $L$-functions

## Why two lines control the critical line

For a primitive character $\chi$ modulo $q$ the Dirichlet series $\sum\chi(n)n^{-s}$ converges absolutely on $\Re s=1+\varepsilon$, so there $|L(s,\chi)|\le\zeta(1+\varepsilon)$, with no dependence on $q$ or on $t=\Im s$. On the line $\Re s=-\varepsilon$ the series diverges, but the functional equation expresses $L(-\varepsilon+it,\chi)$ through $L(1+\varepsilon-it,\overline\chi)$, a conductor power $q^{1/2+\varepsilon}$, and a ratio of two Gamma factors. Stirling's formula shows that this ratio grows like $|t|^{1/2+\varepsilon}$. So the exponent of $q(1+|t|)$ is $0$ on the right line and $1/2+\varepsilon$ on the left line. The critical line is exactly halfway, and the three-lines inequality interpolates exponents linearly. The result is the exponent $1/4+\varepsilon/2$ at $\sigma=1/2$. This is the convexity bound. Everything in this page is a classical calculation; the only analytic input is the [vertical-strip Phragmén–Lindelöf companion](04-vertical-strip-phragmen-lindelof.md), which is consumed and not reproved.

The three-lines inequality of that companion takes bounds that are constant along each boundary line. The bounds here grow polynomially in $|t|$. The first lemma below removes that restriction by multiplying with a holomorphic weight whose modulus is comparable to a prescribed power of $1+|t|$ on every vertical line. The second task is to pay for the Gamma-factor ratio. This is done by a complete proof of Stirling's estimate in a vertical strip, with explicit error terms, starting from the Gauss product and Stirling's formula for $n!$, both of which are in the pinned Mathlib.

## Example 1. The two boundary lines for $\zeta$

Take $\varepsilon=1/10$. On $\Re s=1.1$ the series gives $|\zeta(1.1+it)|\le\zeta(1.1)=10.5844\ldots$ for every $t$. The exponent of $|t|$ is $0$. On $\Re s=-0.1$ the functional equation
$$
\zeta(1-w)=2(2\pi)^{-w}\cos\Bigl(\frac{\pi w}2\Bigr)\Gamma(w)\zeta(w)
$$
with $w=1.1-it$ gives $|\zeta(-0.1+it)|=2(2\pi)^{-1.1}\lvert\cos(\pi w/2)\rvert\,|\Gamma(1.1-it)|\,|\zeta(1.1-it)|$. The cosine has modulus at most $\cosh(\pi t/2)\le e^{\pi|t|/2}$, and Proposition 4 below gives $|\Gamma(1.1-it)|\le e^{1.608}\sqrt{2\pi}\,|t|^{0.6}e^{-\pi|t|/2}$ for $|t|\ge1$. The exponential factors cancel exactly and the exponent of $|t|$ is $0.6=1/2+\varepsilon$. The chord joining the points $(1.1,0)$ and $(-0.1,0.6)$ passes through $(1/2,0.3)$. The theorem below turns this picture into the inequality $|\zeta(1/2+it)|\le C(1+|t|)^{0.3}$ with an explicit $C$ (Example 2). [Expository] [Pinned functional equation `riemannZeta_one_sub`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/LSeries/RiemannZeta.lean#L178-L180)

## Setting and the inputs consumed

Throughout, $s=\sigma+it$ with $\sigma,t$ real, and $\chi$ is a primitive Dirichlet character modulo $q\ge2$. The parity index is $\mathfrak a=0$ if $\chi(-1)=1$ and $\mathfrak a=1$ if $\chi(-1)=-1$. As in [Chapter 2, §2.3.2](02-functional-equations-and-primitive-characters.md#232-archimedean-gamma-factors-and-completed-l-functions), put
$$
\Gamma_{\mathbb R}(w)=\pi^{-w/2}\Gamma(w/2),\qquad
\gamma_\chi(s)=\Gamma_{\mathbb R}(s+\mathfrak a),\qquad
\Lambda(s,\chi)=\gamma_\chi(s)L(s,\chi).
$$
The following facts are used as inputs.

- **Continuation and series.** $L(s,\chi)$ is entire, because $q\ge2$ forces $\chi\ne1$, and $L(s,\chi)=\sum_{n\ge1}\chi(n)n^{-s}$ for $\sigma>1$. [Lean] [Pinned `differentiable_LFunction` and `LFunction_eq_LSeries`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/LSeries/DirichletContinuation.lean#L75-L99)
- **Functional equation.** For every $s$, $\Lambda(1-s,\chi)=q^{s-1/2}\varepsilon(\chi)\Lambda(s,\overline\chi)$, where $\varepsilon(\chi)=\tau(\chi)/(i^{\mathfrak a}\sqrt q)$ and $\tau(\chi)=\sum_{a\bmod q}\chi(a)e^{2\pi ia/q}$. Mathlib states this with $L=\Lambda/\gamma_\chi$ as the definition of the relation between the two functions, which agrees with $\Lambda=\gamma_\chi L$ wherever $\gamma_\chi\ne0$. [Lean] [Pinned `IsPrimitive.completedLFunction_one_sub` and `rootNumber`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/LSeries/DirichletContinuation.lean#L272-L285) · [Chapter 2, §2.4.2](02-functional-equations-and-primitive-characters.md#242-functional-equation-reflection-in-the-critical-strip)
- **Root number.** $|\tau(\chi)|=\sqrt q$, hence $|\varepsilon(\chi)|=1$. [Pólya–Vinogradov companion, Lemma 4](04-polya-vinogradov.md#lemmas)
- **Character sums.** $|\chi(n)|\le1$, and $\sum_{a\bmod q}\chi(a)=0$ because $\chi\ne1$. [Lean] [Pinned `norm_le_one`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/DirichletCharacter/Bounds.lean#L33) · [Pinned `MulChar.sum_eq_zero_of_ne_one`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/MulChar/Basic.lean#L607)
- **Gamma function.** The Gauss product $\Gamma(z)=\lim_n n^z\,n!/\prod_{k=0}^n(z+k)$, the recurrence $\Gamma(z+1)=z\Gamma(z)$ for $z\ne0$, the reflection formula $\Gamma(z)\Gamma(1-z)=\pi/\sin(\pi z)$, nonvanishing of $\Gamma$ away from the poles, and $\overline{\Gamma(z)}=\Gamma(\overline z)$. [Lean] [Pinned `GammaSeq_tendsto_Gamma`, `Gamma_mul_Gamma_one_sub`, `Gamma_ne_zero`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Gamma/Beta.lean#L230-L430) · [Pinned `Gamma_add_one`, `Gamma_conj`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Gamma/Basic.lean#L312-L357)
- **Stirling for factorials.** $n!/\bigl(\sqrt{2n}\,(n/e)^n\bigr)\to\sqrt\pi$, that is, $\log n!-(n+\tfrac12)\log n+n\to\tfrac12\log(2\pi)$. [Lean] [Pinned `Stirling.tendsto_stirlingSeq_sqrt_pi`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Stirling.lean#L56-L240)
- **Three-lines inequality.** Let $a<b$, $W=b-a$. Suppose $f$ is continuous on $a\le\Re z\le b$, holomorphic on $a<\Re z<b$, and satisfies the growth condition (1) of the strip companion: there are $c<\pi/W$, $B$, $A>0$, $T\ge0$ with $|f(x+iy)|\le A\exp(Be^{c|y|})$ for $a<x<b$, $|y|\ge T$. If $|f(a+iy)|\le M_a$ and $|f(b+iy)|\le M_b$ for all $y$, with $M_a,M_b>0$, then $|f(x+iy)|\le M_a^{1-\theta}M_b^\theta$ with $\theta=(x-a)/W$. A bound $Ke^{k|y|}$ on the open strip implies (1) for every $c\in(0,\pi/W)$. [Strip companion, two different boundary bounds](04-vertical-strip-phragmen-lindelof.md#two-different-boundary-bounds) · [Growth condition](04-vertical-strip-phragmen-lindelof.md#the-growth-condition)

**Definition (Lindelöf function).** For $f$ continuous on the part $\{\sigma+it:|t|\ge1\}$ of the line $\Re s=\sigma$, let $\mu_f(\sigma)\in[-\infty,+\infty]$ be the infimum of the real $\mu$ such that $\sup_{|t|\ge1}|f(\sigma+it)|\,|t|^{-\mu}<\infty$, with $\mu_f(\sigma)=+\infty$ if no such $\mu$ exists and $\mu_f(\sigma)=-\infty$ if every real $\mu$ qualifies. Only large heights enter. If $f$ is continuous on the whole line, the part $|t|\le1$ is compact and the condition is equivalent to $\sup_t|f(\sigma+it)|(1+|t|)^{-\mu}<\infty$, the form used in Lemma 1. For $\zeta$ this is Lindelöf's function $\mu(\sigma)$. The restriction to $|t|\ge1$ matters at $\sigma=1$: there $\zeta(1+it)\sim1/(it)$ as $t\to0$, so the supremum over all $t$ is infinite for every $\mu$.

## Lemma 1. Three lines with polynomial weights

**Lemma 1.** Let $a<b$ and let $f$ be continuous on $a\le\sigma\le b$, holomorphic on $a<\sigma<b$, and satisfy (1). Suppose that for real $\alpha,\beta$ and positive $M_a,M_b$,
$$
|f(a+it)|\le M_a(1+|t|)^\alpha,\qquad |f(b+it)|\le M_b(1+|t|)^\beta\qquad(t\in\mathbb R).
$$
Put $\theta=(\sigma-a)/(b-a)$, $\lambda(\sigma)=(1-\theta)\alpha+\theta\beta$, $c=1+\max(|a|,|b|)$, $\kappa=|\beta-\alpha|c/(b-a)$ and $m=\max(|\alpha|,|\beta|)$. Then for all $a\le\sigma\le b$ and all $t$,
$$
|f(\sigma+it)|\le e^{2\kappa}(2c^2)^m\,M_a^{1-\theta}M_b^{\theta}\,(1+|t|)^{\lambda(\sigma)}.
$$

*Proof.* Let $\lambda(s)=\alpha+(\beta-\alpha)(s-a)/(b-a)$ be the affine function with $\Re\lambda(\sigma+it)=\lambda(\sigma)$ and $\Im\lambda(\sigma+it)=(\beta-\alpha)t/(b-a)$. Put $w(s)=c^2-s^2$. For $s$ in the closed strip,
$$
\Re w(s)=c^2-\sigma^2+t^2\ge c^2-\max(a,b)^2+t^2\ge1+t^2,
$$
because $c^2-\max(|a|,|b|)^2=1+2\max(|a|,|b|)\ge1$. So $w$ takes values in the right half-plane, the principal logarithm $\operatorname{Log}w(s)$ is holomorphic on the open strip and continuous on the closed strip, and
$$
g(s)=\exp\Bigl(-\frac{\lambda(s)}2\operatorname{Log}w(s)\Bigr)
$$
is holomorphic on the open strip, continuous on the closed strip and never zero. Writing $\operatorname{Log}w=\log|w|+i\operatorname{Arg}w$ and taking real parts,
$$
\log|g(s)|=-\frac{\lambda(\sigma)}2\log|w(s)|+\frac{\Im\lambda(s)}2\operatorname{Arg}w(s).
$$
Since $\Re w\ge1+t^2>0$, $|\operatorname{Arg}w|\le|\Im w|/\Re w=2|\sigma||t|/(c^2-\sigma^2+t^2)\le2c|t|/(1+t^2)$. Hence
$$
\Bigl|\frac{\Im\lambda(s)}2\operatorname{Arg}w(s)\Bigr|\le\frac{|\beta-\alpha||t|}{2(b-a)}\cdot\frac{2c|t|}{1+t^2}\le\kappa,
$$
so that
$$
e^{-\kappa}\le|g(s)|\,|w(s)|^{\lambda(\sigma)/2}\le e^{\kappa}.
\tag{2}
$$
The size of $w$ is controlled on both sides: $|w|\ge\Re w\ge1+t^2\ge(1+|t|)^2/2$, and $|w|\le c^2+|s|^2\le2c^2+t^2\le2c^2(1+|t|)^2$. Therefore, for any real $\rho$,
$$
|w(s)|^{-\rho/2}\le(2c^2)^{|\rho|/2}(1+|t|)^{-\rho}.
\tag{3}
$$
Indeed, for $\rho\ge0$ use $|w|\ge(1+|t|)^2/2$ and $2^{\rho/2}\le(2c^2)^{\rho/2}$; for $\rho<0$ use $|w|\le2c^2(1+|t|)^2$.

Let $F=fg$. On $\sigma=a$, (2) and (3) with $\rho=\alpha$ give $|F(a+it)|\le M_a(1+|t|)^\alpha e^{\kappa}(2c^2)^{|\alpha|/2}(1+|t|)^{-\alpha}=M_a'$ with $M_a'=e^\kappa(2c^2)^{|\alpha|/2}M_a$, and similarly $|F(b+it)|\le M_b'=e^\kappa(2c^2)^{|\beta|/2}M_b$. By (2) and (3), $|g|\le e^{\kappa}(2c^2)^{m/2}(1+|t|)^{m}\le e^\kappa(2c^2)^{m/2}e^{m|t|}$ on the strip, so $F$ satisfies (1) with the same $c$ and a larger $B$, because $|t|\le e^{c|t|}/c$. The three-lines inequality applied to $F$ gives $|F(\sigma+it)|\le (M_a')^{1-\theta}(M_b')^\theta$. Finally $|f|=|F|/|g|$, and by (2) and (3) with $\rho=-\lambda(\sigma)$,
$$
\frac1{|g(s)|}\le e^{\kappa}|w(s)|^{\lambda(\sigma)/2}\le e^\kappa(2c^2)^{|\lambda(\sigma)|/2}(1+|t|)^{\lambda(\sigma)}.
$$
Collecting the constants, $|f(\sigma+it)|\le e^{2\kappa}(2c^2)^{(|\alpha|(1-\theta)+|\beta|\theta+|\lambda(\sigma)|)/2}M_a^{1-\theta}M_b^\theta(1+|t|)^{\lambda(\sigma)}$, and the exponent of $2c^2$ is at most $m$. $\square$

The device $(-is)^{-\lambda(s)}$ on a half-strip is Titchmarsh's, *Theory of Functions*, §5.65. The weight $(c^2-s^2)^{-\lambda(s)/2}$ used here does the same job on the whole strip, so that the companion's whole-strip theorem applies without a separate treatment of the two half-strips. [Expository] [Titchmarsh, pp. 180–181](https://personal.math.ubc.ca/~gor/ModularForms/titchmarsh.pdf#page=188)

## Corollary 2. Log-convexity on vertical lines and convexity of $\mu_f$

**Corollary 2.** Let $f$ be continuous on $a\le\sigma\le b$, holomorphic inside, and satisfy (1) on this strip.

1. If $M(\sigma)=\sup_t|f(\sigma+it)|$ is finite for $\sigma=a$ and $\sigma=b$, then $M$ is finite on $[a,b]$ and $\log M$ is convex there, with $\log0=-\infty$; the value $-\infty$ occurs only for $f\equiv0$.
2. If $\mu_f(a)<+\infty$ and $\mu_f(b)<+\infty$, then $\mu_f(\sigma)\le(1-\theta)\mu_f(a)+\theta\mu_f(b)$ for $\sigma=a+\theta(b-a)$, $0\le\theta\le1$. So $\mu_f<+\infty$ on $[a,b]$, and $\mu_f$ is convex there as a function with values in $[-\infty,+\infty)$. The value $-\infty$ does occur at interior points even when both endpoint values are finite: with $W=b-a$ and $f(s)=\exp\bigl(-\sin(\pi(s-a)/W)\bigr)$ one has $|f(\sigma+it)|=\exp\bigl(-\sin(\pi(\sigma-a)/W)\cosh(\pi t/W)\bigr)$, so $|f|\le1$ on the strip, $|f|=1$ on both boundary lines and $\mu_f(a)=\mu_f(b)=0$, while $|f|$ decays faster than every power of $|t|$ on each interior line and $\mu_f(\sigma)=-\infty$ for $a<\sigma<b$.

*Proof.* For (1), the three-lines inequality gives $M(\sigma)\le M(a)^{1-\theta}M(b)^\theta$, which is the convexity inequality for $\log M$ between the endpoints $a$ and $b$ (if $M(a)=0$, apply the inequality with any $\delta>0$ in place of $M(a)$ and let $\delta\to0$, so $f\equiv0$; likewise for $M(b)$). Applying the same to any sub-strip $[\sigma_1,\sigma_2]\subset[a,b]$, on which the hypotheses restrict, gives convexity of $\log M$ on all of $[a,b]$. For (2), take any real $\alpha>\mu_f(a)$ and $\beta>\mu_f(b)$ (if an endpoint value is $-\infty$, the corresponding number may be taken arbitrarily negative). Then the bounds of Lemma 1 hold with some $M_a,M_b$, so $\mu_f(\sigma)\le(1-\theta)\alpha+\theta\beta$. Letting $\alpha\downarrow\mu_f(a)$ and $\beta\downarrow\mu_f(b)$ gives $\mu_f(\sigma)\le(1-\theta)\mu_f(a)+\theta\mu_f(b)$, and restricting to sub-strips gives convexity. $\square$

For $\zeta$, the functional equation and Example 1 give $\mu(\sigma)=0$ for $\sigma\ge1$ and $\mu(\sigma)=1/2-\sigma$ for $\sigma\le0$, with no inequality lost in either range; at $\sigma=1$ this uses the large-height definition, since the pole at $s=1$ does not affect $|t|\ge1$. Corollary 2(2) is applied to the entire function $(s-1)\zeta(s)$ of Example 2, whose Lindelöf function is $\mu(\sigma)+1$. Convexity then bounds $\mu$ on $[0,1]$ by the chord $(1-\sigma)/2$. The value $1/4$ at $\sigma=1/2$ is the convexity bound; whether the true value is $0$ is the Lindelöf hypothesis, see the remarks at the end.

## Lemma 3. Bounds to the right of the critical line

**Lemma 3.** Let $\chi$ be primitive modulo $q\ge2$.

1. For $\sigma\ge1+\varepsilon$ with $\varepsilon>0$: $|L(s,\chi)|\le\zeta(1+\varepsilon)\le1+1/\varepsilon$.
2. For $\sigma>0$: $|L(s,\chi)|\le q|s|/\sigma$.

*Proof.* (1) is the triangle inequality on the absolutely convergent series together with $\sum_{n\ge2}n^{-1-\varepsilon}\le\int_1^\infty x^{-1-\varepsilon}dx=1/\varepsilon$.

For (2), let $S(x)=\sum_{n\le x}\chi(n)$. Any $q$ consecutive integers form a complete residue system, over which $\chi$ sums to $0$. So $S(x)$ equals a sum over at most $q-1$ integers, and $|S(x)|\le q$. For $\sigma>1$ and an integer $N\ge1$, summation by parts with $S(0)=0$ gives
$$
\sum_{n=1}^N\chi(n)n^{-s}=\sum_{n=1}^N\bigl(S(n)-S(n-1)\bigr)n^{-s}
=S(N)N^{-s}-\sum_{n=1}^{N-1}S(n)\bigl((n+1)^{-s}-n^{-s}\bigr)
=S(N)N^{-s}+s\int_1^NS(x)x^{-s-1}dx,
$$
because $S$ is constant on $[n,n+1)$ and $n^{-s}-(n+1)^{-s}=s\int_n^{n+1}x^{-s-1}dx$. Let $N\to\infty$. The left side tends to $L(s,\chi)$, $S(N)N^{-s}\to0$, and the integral converges absolutely because $|S(x)x^{-s-1}|\le qx^{-\sigma-1}$. Hence
$$
L(s,\chi)=s\int_1^\infty S(x)x^{-s-1}dx\qquad(\sigma>1).
\tag{4}
$$
The right side $G(s)$ is defined for $\sigma>0$. Each truncation $G_N(s)=s\int_1^NS(x)x^{-s-1}dx=\sum_{n=1}^{N-1}S(n)\bigl(n^{-s}-(n+1)^{-s}\bigr)$ is entire, and for $\sigma\ge\delta>0$ and $|s|\le R$ one has $|G(s)-G_N(s)|\le RqN^{-\delta}/\delta$. So $G_N\to G$ locally uniformly on $\sigma>0$ and $G$ is holomorphic there (Weierstrass's theorem on locally uniform limits). Both sides of (4) are holomorphic on the connected set $\sigma>0$ and agree on $\sigma>1$, so they agree on $\sigma>0$ by the identity theorem ([§4.10.34](04-auxiliary-prime-pairs-and-host-fields.md#p13-analytic-identity)). Finally $|G(s)|\le|s|q\int_1^\infty x^{-\sigma-1}dx=q|s|/\sigma$. $\square$ [Lean] [Pinned `TendstoLocallyUniformlyOn.differentiableOn`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Complex/LocallyUniformLimit.lean#L136) · [Pinned `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Analytic/Uniqueness.lean#L223)

The archive's hypothesis `PI.LBoundRight` is the same partial-summation estimate in the form $|L(s,\chi)|\le1+2(q+1)(1+|s|/\sigma)$ on $\sigma>0$; see the last section.

## Proposition 4. Stirling's estimate in a vertical strip

For $z=x+iy$ with $x>0$ define $P(u)=(\{u\}-\{u\}^2)/2$, where $\{u\}$ is the fractional part, and
$$
\mu(z)=\int_0^\infty\frac{P(u)}{(z+u)^2}\,du .
$$
The function $P$ is continuous, $1$-periodic, vanishes at the integers, and $0\le P\le1/8$. The integral converges absolutely because $|z+u|\ge x+u$.

**Proposition 4 (Stirling).** (a) For $\Re z>0$,
$$
\Gamma(z)=\exp\Bigl(\bigl(z-\tfrac12\bigr)\operatorname{Log}z-z+\tfrac12\log(2\pi)+\mu(z)\Bigr),
\qquad|\mu(z)|\le\frac{\pi}{16|y|}\quad(y\ne0).
$$
(b) Let $0\le\sigma\le b$ and $|y|\ge1$. Then
$$
\log|\Gamma(\sigma+iy)|=\bigl(\sigma-\tfrac12\bigr)\log|y|-\frac{\pi|y|}2+\frac12\log(2\pi)+R(\sigma+iy),
\qquad|R(\sigma+iy)|\le K_b(y):=\frac{\pi}{16|y|}+\frac{b^3}{3y^2}+\frac{(2b+1)b^2}{4y^2}.
$$
(c) Let $-1<\sigma<0$ and $|y|\ge1$. Then the same formula holds with $|R(\sigma+iy)|\le K_{\sigma+1}(y)+\sigma^2/(2y^2)$.

In particular, for $-1<a\le\sigma\le b$ and $|y|\ge1$, with $b_1=\max(b,1)$ and $K(b)=\pi/16+b_1^3/3+(2b_1+1)b_1^2/4+1/2$,
$$
e^{-K(b)}\sqrt{2\pi}\,|y|^{\sigma-1/2}e^{-\pi|y|/2}\le|\Gamma(\sigma+iy)|\le e^{K(b)}\sqrt{2\pi}\,|y|^{\sigma-1/2}e^{-\pi|y|/2},
\tag{5}
$$
and $R(\sigma+iy)\to0$ as $|y|\to\infty$, uniformly in $\sigma\in[a,b]$.

*Proof of (a).* Fix $z$ with $x=\Re z>0$ and an integer $n\ge1$. Since $\Re(z+k)>0$ for $k\ge0$, the principal logarithms $\operatorname{Log}(z+k)$ satisfy $\exp\sum_{k=0}^n\operatorname{Log}(z+k)=\prod_{k=0}^n(z+k)$. Put
$$
E_n=z\log n+\log n!-\sum_{k=0}^n\operatorname{Log}(z+k),
\qquad\text{so that}\qquad
e^{E_n}=\frac{n^z\,n!}{\prod_{k=0}^n(z+k)}\to\Gamma(z).
$$
Apply the first-order Euler–Maclaurin formula ([Euler–Maclaurin companion](04-euler-maclaurin.md#finite-eulermaclaurin-formula-expository), or directly: on $[k,k+1]$ integrate $(u-k-\tfrac12)h'(u)$ by parts) to $h(u)=\operatorname{Log}(z+u)$, which is $C^1$ on $[0,n]$ with $h'(u)=1/(z+u)$:
$$
\sum_{k=0}^n\operatorname{Log}(z+k)=\int_0^n\operatorname{Log}(z+u)\,du+\frac{\operatorname{Log}z+\operatorname{Log}(z+n)}2+\int_0^n\bigl(\{u\}-\tfrac12\bigr)\frac{du}{z+u}.
$$
The antiderivative of $\operatorname{Log}(z+u)$ is $(z+u)\operatorname{Log}(z+u)-(z+u)$, so the first integral equals $(z+n)\operatorname{Log}(z+n)-n-z\operatorname{Log}z$. Since $P'(u)=\tfrac12-\{u\}$ at non-integers and $P(0)=P(n)=0$, integration by parts gives
$$
\int_0^n\bigl(\{u\}-\tfrac12\bigr)\frac{du}{z+u}=-\Bigl[\frac{P(u)}{z+u}\Bigr]_0^n-\int_0^n\frac{P(u)}{(z+u)^2}du=-\int_0^n\frac{P(u)}{(z+u)^2}du .
$$
Substituting, and using $z\log n+(n+\tfrac12)\log n=(z+n+\tfrac12)\log n$,
$$
E_n=\bigl(z-\tfrac12\bigr)\operatorname{Log}z+\Bigl[\log n!-\bigl(n+\tfrac12\bigr)\log n+n\Bigr]+\bigl(z+n+\tfrac12\bigr)\bigl(\log n-\operatorname{Log}(z+n)\bigr)+\int_0^n\frac{P(u)}{(z+u)^2}du .
$$
As $n\to\infty$: the bracket tends to $\tfrac12\log(2\pi)$ by Stirling's formula for $n!$; the last integral tends to $\mu(z)$; and $\log n-\operatorname{Log}(z+n)=-\operatorname{Log}(1+z/n)$, because $z+n$ and $1+z/n$ have the same argument and positive real part. For $n\ge2|z|$ put $v=z/n$, $|v|\le1/2$. Then $\operatorname{Log}(1+v)=v-v^2/2+\rho$ with $|\rho|\le\sum_{k\ge3}|v|^k/k\le\tfrac23|v|^3$, and
$$
\bigl(z+n+\tfrac12\bigr)\operatorname{Log}(1+v)=z+\frac{z^2}{2n}+\frac{z}{2n}-\frac{z^3}{2n^2}-\frac{z^2}{4n^2}+\bigl(n+z+\tfrac12\bigr)\rho\longrightarrow z,
$$
since $|(n+z+\tfrac12)\rho|\le(n+|z|+\tfrac12)\cdot\tfrac23|z|^3/n^3\to0$. Hence $E_n\to\Phi(z):=(z-\tfrac12)\operatorname{Log}z-z+\tfrac12\log(2\pi)+\mu(z)$, and by continuity of $\exp$, $\Gamma(z)=\lim e^{E_n}=e^{\Phi(z)}$.

For the bound on $\mu$, use $0\le P\le1/8$ and $|z+u|^2=(x+u)^2+y^2\ge u^2+y^2$ for $x\ge0$:
$$
|\mu(z)|\le\frac18\int_0^\infty\frac{du}{u^2+y^2}=\frac{\pi}{16|y|}.
$$

*Proof of (b).* First let $\sigma>0$. Taking real parts in (a), with $\operatorname{Log}z=\log|z|+i\operatorname{Arg}z$,
$$
\log|\Gamma(z)|=\bigl(\sigma-\tfrac12\bigr)\log|z|-y\operatorname{Arg}z-\sigma+\tfrac12\log(2\pi)+\Re\mu(z).
$$
Here $\operatorname{Arg}z=\arctan(y/\sigma)$, and $y\arctan(y/\sigma)=|y|\arctan(|y|/\sigma)=|y|\bigl(\tfrac\pi2-\arctan(\sigma/|y|)\bigr)$. So
$$
\log|\Gamma(z)|=\bigl(\sigma-\tfrac12\bigr)\log|y|-\frac{\pi|y|}2+\frac12\log(2\pi)+R(z),
\qquad
R(z)=\bigl(\sigma-\tfrac12\bigr)\log\frac{|z|}{|y|}+\Bigl(|y|\arctan\frac{\sigma}{|y|}-\sigma\Bigr)+\Re\mu(z).
$$
The three terms of $R$ are bounded separately. First, $0\le\log(|z|/|y|)=\tfrac12\log(1+\sigma^2/y^2)\le\sigma^2/(2y^2)$, so the first term has modulus at most $(b+\tfrac12)b^2/(2y^2)$. Second, $u-u^3/3\le\arctan u\le u$ for $u\ge0$, applied to $u=\sigma/|y|$, gives $-\sigma^3/(3y^2)\le|y|\arctan(\sigma/|y|)-\sigma\le0$. Third, $|\Re\mu|\le\pi/(16|y|)$ by (a). Adding the three bounds gives $|R|\le K_b(y)$. The case $\sigma=0$, $y\ne0$ follows by continuity: both $\log|\Gamma(\sigma+iy)|$ and the main term are continuous in $\sigma$ at $\sigma=0$, since $iy$ is not a pole, and the bound $K_b(y)$ is continuous.

*Proof of (c).* For $-1<\sigma<0$ write $\Gamma(z)=\Gamma(z+1)/z$ with $\Re(z+1)=\sigma+1\in(0,1)$. By (b) at $z+1$ with $b=\sigma+1$,
$$
\log|\Gamma(z)|=\bigl(\sigma+\tfrac12\bigr)\log|y|-\frac{\pi|y|}2+\frac12\log(2\pi)+R(z+1)-\log|z|,
$$
and $\log|z|=\log|y|+\tfrac12\log(1+\sigma^2/y^2)\in[\log|y|,\log|y|+\sigma^2/(2y^2)]$. So the formula holds with $R(z)=R(z+1)-\tfrac12\log(1+\sigma^2/y^2)$ and $|R(z)|\le K_{\sigma+1}(y)+\sigma^2/(2y^2)$.

The uniform statement (5) follows from (b) and (c) with $|y|\ge1$: the bounds $K_b(y)$ and $K_{\sigma+1}(y)+\sigma^2/(2y^2)$ are at most $K(b)$ in the two cases, because $\sigma+1<1\le b_1$ and $\sigma^2/2<1/2$. Each bound is $O(1/|y|)$ uniformly in $\sigma\in[a,b]$, which gives $R\to0$. $\square$

**Hand check at $\sigma=1/2$.** The reflection formula with $z=\tfrac12+iy$ and $1-z=\overline z$ gives $|\Gamma(\tfrac12+iy)|^2=\pi/\cosh(\pi y)$, an identity that archive A2 proves as `PI.EF.norm_sq_Gamma_half` [Lean, read]. Hence $|\Gamma(\tfrac12+iy)|=\sqrt{2\pi}\,e^{-\pi|y|/2}(1+e^{-2\pi|y|})^{-1/2}$, that is, $R(\tfrac12+iy)=-\tfrac12\log(1+e^{-2\pi|y|})\in(-0.001,0)$ for $|y|\ge1$, well inside $K_{1/2}(y)\le0.37$. The main term of (b) is therefore exact up to an exponentially small correction on the line $\sigma=1/2$. [Expository]

**Numerical check.** On a grid of $135$ points with $\sigma\in[-0.9,3]$ and $1\le|y|\le1000$, the remainder $R$ computed from a Lanczos evaluation of $\log|\Gamma|$ never exceeds $0.49$ of the bound $K_b(y)$ (or its shifted version). The uniform constant for the strip $[-1/4,5/4]$ used below is $K(5/4)=2.7146\ldots$, so $e^{2K(5/4)}<228$. [Checked, `check.py`]

Whittaker and Watson derive the same expansion from Binet's second formula in §12.33 of *A Course of Modern Analysis*. The route above through the Gauss product and Euler–Maclaurin at order one is the one in Ahlfors's chapter on the Gamma function and needs only the two pinned limits listed above. [Whittaker–Watson, 3rd ed. (1920), §12.33, p. 251](https://archive.org/details/courseofmodernan00whit)

The [Chapter 2 sector companion](02-stirling-in-a-sector.md) extends (a) to the slit plane $\mathbb C\setminus(-\infty,0]$ with $|\mu(z)|\le1/(8|z|\cos^2(\tfrac12\operatorname{Arg}z))$, and proves the strip formula of (b) for every real $\sigma$ without the shift used in (c).

## Lemma 5. The ratio of the two Gamma factors

**Lemma 5.** Let $0<\varepsilon\le1/2$ and $\mathfrak a\in\{0,1\}$. For real $t$ put
$$
R_{\mathfrak a}(t)=\frac{|\gamma_\chi(1+\varepsilon-it)|}{|\gamma_\chi(-\varepsilon+it)|}
=\pi^{-(1+2\varepsilon)/2}\,\frac{|\Gamma\bigl(\tfrac{1+\varepsilon+\mathfrak a}2-\tfrac{it}2\bigr)|}{|\Gamma\bigl(\tfrac{-\varepsilon+\mathfrak a}2+\tfrac{it}2\bigr)|}.
$$
Then $R_{\mathfrak a}(t)\le\cosh(\pi)\,\pi^{-1/2-\varepsilon}<6.6$ for $|t|\le2$, and $R_{\mathfrak a}(t)\le\pi^{-(1+2\varepsilon)/2}e^{2K(5/4)}(|t|/2)^{1/2+\varepsilon}$ for $|t|\ge2$. In particular
$$
R_{\mathfrak a}(t)\le C_1(1+|t|)^{1/2+\varepsilon}\qquad(t\in\mathbb R),\qquad C_1=228 .
$$

*Proof.* The displayed form of $R_{\mathfrak a}$ comes from $|\pi^{-w/2}|=\pi^{-\Re w/2}$ and $(1+\varepsilon+\mathfrak a)-(-\varepsilon+\mathfrak a)=1+2\varepsilon$. The denominator never vanishes: $\Gamma$ has no zeros, and the only pole that could be met is $0$, which would need $\varepsilon=0$. Write $w_1=\tfrac{1+\varepsilon+\mathfrak a}2-\tfrac{it}2$ and $w_0=\tfrac{-\varepsilon+\mathfrak a}2+\tfrac{it}2$. Their real parts lie in $[\tfrac12,\tfrac54]$ and $[-\tfrac14,\tfrac12]$ respectively.

*Case $|t|\ge2$.* Both imaginary parts have modulus $|t|/2\ge1$, so (5) applies with $a=-1/4$, $b=5/4$ to both: the numerator is at most $e^{K}\sqrt{2\pi}(|t|/2)^{\Re w_1-1/2}e^{-\pi|t|/4}$ and the denominator at least $e^{-K}\sqrt{2\pi}(|t|/2)^{\Re w_0-1/2}e^{-\pi|t|/4}$. The exponentials and the $\sqrt{2\pi}$ cancel, and $\Re w_1-\Re w_0=\tfrac12+\varepsilon$, which gives the second bound.

*Case $|t|\le2$.* For the numerator use $|\Gamma(w)|\le\Gamma(\Re w)$ for $\Re w>0$ ([Chapter 2, §2.3.2.3](02-functional-equations-and-primitive-characters.md#2323-eulers-integral-for-gamma-convergence-at-both-ends-and-what-gamma_eq_integral-actually-proves)), and $\Gamma\le\Gamma(1/2)=\sqrt\pi$ on $[\tfrac12,\tfrac54]$, since $\Gamma$ decreases on $(0,1.46]$. For the denominator use the reflection formula: $|\Gamma(w_0)|=\pi/(|\sin\pi w_0|\,|\Gamma(1-w_0)|)$. Here $\Re(1-w_0)\in[\tfrac12,\tfrac54]$, so $|\Gamma(1-w_0)|\le\Gamma(\Re(1-w_0))\le\sqrt\pi$ again, and $|\sin(\pi w_0)|\le\cosh(\pi\Im w_0)\le\cosh\pi$ because $|\Im w_0|=|t|/2\le1$. Hence $|\Gamma(w_0)|\ge\pi/(\sqrt\pi\cosh\pi)$ and $R_{\mathfrak a}(t)\le\pi^{-(1+2\varepsilon)/2}\sqrt\pi\cdot\sqrt\pi\cosh(\pi)/\pi=\cosh(\pi)\pi^{-1/2-\varepsilon}$, and $\cosh\pi<11.6$, $\sqrt\pi>1.77$.

For the uniform statement, $e^{2K(5/4)}<228$ and $\pi^{-(1+2\varepsilon)/2}2^{-1/2-\varepsilon}<1$ give $R_{\mathfrak a}(t)\le228|t|^{1/2+\varepsilon}$ for $|t|\ge2$, while $6.6<228$ covers $|t|\le2$. $\square$

The constant $228$ comes from the crude uniform $K(5/4)$. On the actual lines the remainder is much smaller; Example 2 evaluates it for $\zeta$.

## Lemma 6. A priori polynomial growth in the strip

**Lemma 6.** Let $\chi$ be primitive modulo $q\ge2$ and $0<\varepsilon\le1/2$. For $-\varepsilon\le\sigma\le1+\varepsilon$ and $|t|\ge2$,
$$
|L(s,\chi)|\le2e^{2K(5/4)}q^{3/2+\varepsilon}(2+|t|)^{3/2+\varepsilon}<456\,q^{3/2+\varepsilon}(2+|t|)^{3/2+\varepsilon}.
$$
Consequently $L(\cdot,\chi)$ satisfies the growth condition (1) on this strip for every $c\in(0,\pi/(1+2\varepsilon))$.

*Proof.* For $\tfrac12\le\sigma\le1+\varepsilon$, Lemma 3(2) gives $|L(s,\chi)|\le q|s|/\sigma\le2q(2+|t|)$, which is below the claimed bound. For $-\varepsilon\le\sigma\le\tfrac12$ and $t\ne0$ apply the functional equation at the point $1-s$: $\Lambda(s,\chi)=q^{1/2-s}\varepsilon(\chi)\Lambda(1-s,\overline\chi)$. Since $\Re(1-s)\ge\tfrac12$, $\gamma_{\overline\chi}(1-s)=\gamma_\chi(1-s)\ne0$ (same parity, [Chapter 2, Lemma 2.3](02-functional-equations-and-primitive-characters.md#242-functional-equation-reflection-in-the-critical-strip)), and $\gamma_\chi(s)\ne0$ because $s+\mathfrak a$ is not a non-positive even integer when $t\ne0$. Dividing,
$$
|L(s,\chi)|=q^{1/2-\sigma}\,\frac{|\gamma_\chi(1-s)|}{|\gamma_\chi(s)|}\,|L(1-s,\overline\chi)| .
\tag{6}
$$
By Lemma 3(2) for $\overline\chi$, $|L(1-s,\overline\chi)|\le q|1-s|/\Re(1-s)\le2q(2+|t|)$. For the ratio, $\gamma_\chi(1-s)/\gamma_\chi(s)=\pi^{\sigma-1/2}\Gamma(w_1)/\Gamma(w_0)$ with $w_1=\tfrac{1-s+\mathfrak a}2$, $w_0=\tfrac{s+\mathfrak a}2$, whose real parts lie in $[-\tfrac14,\tfrac54]$ and whose imaginary parts have modulus $|t|/2\ge1$. By (5), the ratio is at most $\pi^{\sigma-1/2}e^{2K(5/4)}(|t|/2)^{1/2-\sigma}\le e^{2K(5/4)}(|t|/2)^{1/2-\sigma}$, using $\sigma\le\tfrac12$. Therefore $|L(s,\chi)|\le e^{2K(5/4)}q^{1/2-\sigma}(|t|/2)^{1/2-\sigma}\cdot2q(2+|t|)\le2e^{2K(5/4)}q^{3/2+\varepsilon}(2+|t|)^{3/2+\varepsilon}$. For the last claim: on $|t|\le2$ the entire function $L(\cdot,\chi)$ is bounded on the compact rectangle, and $(2+|t|)^{m}=2^m(1+|t|/2)^m\le2^me^{m|t|/2}$, so the growth is at most $Ke^{k|t|}$ with $k=(3/2+\varepsilon)/2$, which meets (1). $\square$

Reflection alone gives exponent $3/2+\varepsilon$ at every point of the left half of the strip. The point of Phragmén–Lindelöf is to replace this by the linear interpolation between the two boundary exponents.

## Theorem 7. The convexity bound

**Theorem 7.** Let $\chi$ be a primitive Dirichlet character modulo $q\ge2$ and $0<\varepsilon\le1/2$. Put $D(\varepsilon)=e^{2+\varepsilon}\bigl(2(2+\varepsilon)^2\bigr)^{1/2+\varepsilon}\zeta(1+\varepsilon)$ and let $C_1=228$ be the constant of Lemma 5. For $-\varepsilon\le\sigma\le1+\varepsilon$ and all real $t$,
$$
|L(\sigma+it,\chi)|\le D(\varepsilon)\,C_1^{(1+\varepsilon-\sigma)/(1+2\varepsilon)}\,\bigl(q(1+|t|)\bigr)^{(1+\varepsilon-\sigma)/2}\le D(\varepsilon)\,C_1\,\bigl(q(1+|t|)\bigr)^{(1+\varepsilon-\sigma)/2}.
$$
In particular, on the critical line,
$$
|L(\tfrac12+it,\chi)|\le C(\varepsilon)\bigl(q(1+|t|)\bigr)^{1/4+\varepsilon/2}\ll_\varepsilon\bigl(q(1+|t|)\bigr)^{1/4+\varepsilon},
\qquad C(\varepsilon)=D(\varepsilon)\,C_1^{1/2}.
$$

*Proof.* Apply Lemma 1 to $f=L(\cdot,\chi)$ on the strip $a=-\varepsilon$, $b=1+\varepsilon$, of width $1+2\varepsilon$. The function is entire, and Lemma 6 supplies the growth condition (1).

*Right line.* By Lemma 3(1), $|f(1+\varepsilon+it)|\le\zeta(1+\varepsilon)$: take $M_b=\zeta(1+\varepsilon)$, $\beta=0$.

*Left line.* At $s=-\varepsilon+it$, identity (6) holds for every $t$ (also at $t=0$, since $-\varepsilon+\mathfrak a$ is not a pole of $\gamma_\chi$), and $1-s=1+\varepsilon-it$. Lemma 3(1) for $\overline\chi$ and Lemma 5 give
$$
|f(-\varepsilon+it)|=q^{1/2+\varepsilon}R_{\mathfrak a}(t)\,|L(1+\varepsilon-it,\overline\chi)|\le C_1\zeta(1+\varepsilon)\,q^{1/2+\varepsilon}(1+|t|)^{1/2+\varepsilon}.
$$
Take $M_a=C_1\zeta(1+\varepsilon)q^{1/2+\varepsilon}$, $\alpha=\tfrac12+\varepsilon$.

*Interpolation.* With $\theta=(\sigma+\varepsilon)/(1+2\varepsilon)$ we have $1-\theta=(1+\varepsilon-\sigma)/(1+2\varepsilon)$, hence
$$
\lambda(\sigma)=(1-\theta)\bigl(\tfrac12+\varepsilon\bigr)=\frac{1+\varepsilon-\sigma}2,
\qquad
M_a^{1-\theta}M_b^\theta=C_1^{1-\theta}\zeta(1+\varepsilon)\,q^{(1+\varepsilon-\sigma)/2}.
$$
The constants of Lemma 1 are $c=1+\max(\varepsilon,1+\varepsilon)=2+\varepsilon$, $\kappa=(\tfrac12+\varepsilon)(2+\varepsilon)/(1+2\varepsilon)=(2+\varepsilon)/2$ and $m=\tfrac12+\varepsilon$. Lemma 1 gives
$$
|L(\sigma+it,\chi)|\le e^{2+\varepsilon}\bigl(2(2+\varepsilon)^2\bigr)^{1/2+\varepsilon}C_1^{(1+\varepsilon-\sigma)/(1+2\varepsilon)}\zeta(1+\varepsilon)\,\bigl(q(1+|t|)\bigr)^{(1+\varepsilon-\sigma)/2},
$$
which is the strip bound, since the exponent of $C_1$ lies in $[0,1]$. At $\sigma=\tfrac12$ one has $\theta=\tfrac12$ exactly, which gives the critical-line bound with $C_1^{1/2}$. The final $\ll_\varepsilon$ form follows from $(q(1+|t|))^{\varepsilon/2}\le(q(1+|t|))^{\varepsilon}$. $\square$

For $q=1$ the same argument applies to $(s-1)\zeta(s)$; Example 2 carries it out with all constants. At $\varepsilon=1/10$, $C(\varepsilon)=4818.8\ldots$, so the theorem reads $|L(\tfrac12+it,\chi)|\le4819\,(q(1+|t|))^{0.3}$ for every primitive $\chi$ modulo $q\ge2$. [Checked, `check.py`]

## Why the exponent $1/4$ is called the convexity exponent

The exponent $\lambda(\sigma)=(1+\varepsilon-\sigma)/2$ in Theorem 7 is the chord of the graph of the Lindelöf function through the two boundary points, and the proof is Corollary 2(2) made explicit. The right endpoint is exact: $\mu_L(\sigma)=0$ for $\sigma>1$. The left endpoint is exact as well: by (6) and Proposition 4, $|L(\sigma+it,\chi)|$ is comparable to $(q|t|)^{1/2-\sigma}|L(1-\sigma-it,\overline\chi)|$ for $\sigma<0$ and $|t|\ge2$, with constants depending only on $\sigma$, so $\mu_L(\sigma)=\tfrac12-\sigma$ for $\sigma<0$. Letting $\varepsilon\to0$, convexity gives $\mu_L(\sigma)\le(1-\sigma)/2$ on $[0,1]$, and $1/4$ at $\sigma=1/2$. No better bound can come from convexity alone, because the two endpoint values are the true values. Improving on $1/4$ requires information about $L$ inside the critical strip, which is what the subconvexity literature supplies.

## Example 2. $\zeta(\tfrac12+it)$ with explicit constants

Fix $\varepsilon=\tfrac1{10}$ and let $f(s)=(s-1)\zeta(s)$, an entire function. The strip is $-0.1\le\sigma\le1.1$, of width $1.2$. The numbers below are computed in `check.py`.

*Right line $\sigma=1.1$.* $|\zeta(1.1+it)|\le\zeta(1.1)=10.5844$, and $|s-1|\le0.1+|t|\le1+|t|$. So $|f(1.1+it)|\le M_b(1+|t|)^1$ with $M_b=10.5844$, $\beta=1$.

*Left line $\sigma=-0.1$.* With $w=1.1-it$ the functional equation of Example 1 gives $|\zeta(-0.1+it)|=2(2\pi)^{-1.1}|\cos(\pi w/2)|\,|\Gamma(w)|\,|\zeta(w)|$. For $|t|\ge1$: $|\cos(\pi w/2)|\le\cosh(\pi t/2)\le e^{\pi|t|/2}$, $|\Gamma(1.1-it)|\le e^{K_{1.1}(t)}\sqrt{2\pi}|t|^{0.6}e^{-\pi|t|/2}$ by Proposition 4(b), and $K_{1.1}(t)\le K_{1.1}(1)=1.6080$. The exponentials cancel and
$$
|\zeta(-0.1+it)|\le2(2\pi)^{-1.1}e^{1.608}\sqrt{2\pi}\,\zeta(1.1)\,|t|^{0.6}=35.09\,|t|^{0.6}\qquad(|t|\ge1).
$$
With $|s-1|=|{-1.1}+it|\le1.1(1+|t|)$ this gives $|f(-0.1+it)|\le38.60\,(1+|t|)^{1.6}$. For $|t|\le1$: $|\Gamma(1.1-it)|\le\Gamma(1.1)<1$, $|\cos(\pi w/2)|\le\cosh(\pi/2)=2.509$, $|s-1|\le\sqrt{1.1^2+1}$, giving $|f(-0.1+it)|\le9.95$. So $M_a=38.60$, $\alpha=1.6$.

*Growth condition.* On $\tfrac12\le\sigma\le1.1$ the partial-summation formula $\zeta(s)=\frac{s}{s-1}-s\int_1^\infty\{x\}x^{-s-1}dx$ (the $q=1$ analogue of (4), see [Chapter 4, §4.10.9](04-auxiliary-prime-pairs-and-host-fields.md#4109-uniform-polynomial-growth-in-the-half-plane-lfunction_polynomial_growth-and-exlf_growth)) gives $|f(s)|\le|s|+|s-1||s|/\sigma$, a polynomial bound, and the left half of the strip is handled by the functional equation and (5) exactly as in Lemma 6.

*Interpolation.* Lemma 1 with $a=-0.1$, $b=1.1$: $c=2.1$, $\kappa=0.6\cdot2.1/1.2=1.05$, $m=1.6$, so $e^{2\kappa}(2c^2)^m=265.9$. At $\sigma=\tfrac12$, $\theta=\tfrac12$ and $\lambda(\tfrac12)=(1.6+1)/2=1.3$. Hence
$$
|(s-1)\zeta(s)|\le265.9\cdot\sqrt{38.60\cdot10.5844}\,(1+|t|)^{1.3}=5375\,(1+|t|)^{1.3}\qquad(s=\tfrac12+it).
$$
Dividing by $|s-1|=\sqrt{1/4+t^2}\ge|t|\ge(1+|t|)/2$ for $|t|\ge1$,
$$
|\zeta(\tfrac12+it)|\le1.08\cdot10^4\,(1+|t|)^{0.3}\qquad(|t|\ge1),
$$
and for $|t|\le1$ the bound holds trivially since $|\zeta(\tfrac12+it)|\le1.47$ there. The constant is poor: the factor $265.9$ from the weight and $e^{1.608}$ from the uniform Stirling remainder are both far from sharp. The exponent $0.3=1/4+\varepsilon/2$ is what the method gives. For comparison, computed values are

| $t$ | $1$ | $10$ | $100$ | $1000$ | $5000$ |
| --- | --- | --- | --- | --- | --- |
| $\lvert\zeta(\tfrac12+it)\rvert$ | $0.736$ | $1.549$ | $2.693$ | $0.998$ | $0.804$ |
| $\lvert\zeta(\tfrac12+it)\rvert/(1+t)^{0.3}$ | $0.598$ | $0.755$ | $0.674$ | $0.126$ | $0.063$ |

The values were computed by Euler–Maclaurin summation with $2|t|+30$ direct terms and twelve Bernoulli corrections, checked against $\zeta(2)=\pi^2/6$ and $\zeta(1/2)=-1.4603\ldots$. [Checked, `check.py`] [Expository]

## Example 3. The $q$-direction at the central point

The theorem is uniform in $q$, and the $q$-exponent at $\sigma=\tfrac12$ is also $1/4+\varepsilon/2$. The following values of $L(\tfrac12,\chi_q)$ for the real primitive character $\chi_q=(\cdot/q)$ modulo a prime $q$ were computed from the Hurwitz decomposition $L(s,\chi)=q^{-s}\sum_{r=1}^{q-1}\chi(r)\zeta(s,r/q)$ with Euler–Maclaurin evaluation of each $\zeta(\tfrac12,r/q)$, checked against the Dirichlet beta value $L(\tfrac12,\chi_{-4})=0.66769\ldots$ and against a second choice of truncation parameters.

| $q$ | $5$ | $7$ | $13$ | $23$ | $101$ | $103$ | $1009$ | $1013$ | $10007$ |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| $L(\tfrac12,\chi_q)$ | $0.2318$ | $1.1466$ | $0.4396$ | $2.4554$ | $0.5443$ | $2.3914$ | $5.0208$ | $0.4279$ | $6.7340$ |
| $\lvert L\rvert/q^{1/4}$ | $0.155$ | $0.705$ | $0.232$ | $1.121$ | $0.172$ | $0.751$ | $0.891$ | $0.076$ | $0.673$ |

Over all $99$ nonprincipal characters modulo $101$, the largest central value is $4.135$ (mean $1.242$), which is $1.30\,q^{1/4}$; over all $1007$ nonprincipal characters modulo $1009$, the largest is $8.310$ (mean $1.548$), which is $1.47\,q^{1/4}$. All of these lie far below the explicit bound $4819\,q^{0.3}$ of Theorem 7 at $t=0$. The ratios to $q^{1/4}$ do not show growth across this range, in line with the expectation that the convexity exponent is not sharp in the $q$-aspect; see the remarks. The individual values fluctuate by a factor of about $20$ between neighbouring primes such as $1009$ and $1013$, so single values are not evidence for any exponent. [Checked, `check.py`] [Expository]

## Example 4. The growth hypothesis cannot be dropped

Let $W=1+2\varepsilon$, $k=\pi/W$, $m=\tfrac12$ be the width, rate and midline of the strip of Theorem 7, and $F(s)=\exp\bigl(e^{-ik(s-m)}\bigr)$. Then $\log|F(\sigma+it)|=e^{kt}\cos(k(\sigma-m))$. On both boundary lines $k(\sigma-m)=\pm\pi/2$, so $|F|=1$ there, and the three-lines inequality would give $|F|\le1$ in the strip. On the midline $\log|F(\tfrac12+it)|=e^{kt}$, which for $\varepsilon=\tfrac1{10}$ and $t=3$ already equals $2576$. The function satisfies every hypothesis of Lemma 1 except (1): its growth rate $c=k=\pi/W$ sits exactly at the excluded threshold. The [strip companion](04-vertical-strip-phragmen-lindelof.md#what-fails-when-a-hypothesis-is-deleted) shows that no $c<\pi/W$ works for this function and gives the two-sided variant $\exp(\sin(k(s-a)))$. Dirichlet $L$-functions escape because Lemma 6 gives polynomial growth, which satisfies (1) for every positive $c$. [Checked, `check.py`] [Expository]

## Remarks. The Lindelöf hypothesis and subconvexity

The Lindelöf hypothesis asserts $\mu_\zeta(\tfrac12)=0$, that is, $\zeta(\tfrac12+it)\ll_\varepsilon(1+|t|)^\varepsilon$; the Riemann hypothesis implies it, and it is open. Any exponent below $1/4$ is called a subconvexity bound. The following records are given as literature pointers only; none of them is used or re-derived in this book.

- The classical Weyl bound $\mu_\zeta(\tfrac12)\le 1/6$ concerns pointwise growth of the Riemann zeta function as $t\to+\infty$. Littlewood announced $\zeta(\tfrac12+it)=O_\varepsilon(t^{1/6+\varepsilon})$ in his report of 10 February 1921 (printed p. xxiv, §4), crediting joint work with Hardy. Titchmarsh's 1930 tract gives $O(t^{1/6}\log^{3/2} t)$ in Theorem 15(2) and the bound for $\mu_\zeta$ in §1.67, both on printed p. 25. Hardy and Littlewood's 1921 *Math. Z.* paper is cited for critical-line zero counts and the approximate functional equation. [Littlewood, p. xxiv](https://archive.org/details/london-mathematical-society-proceedings_1921-1922_20/page/n27/mode/1up) · [Titchmarsh, p. 25](https://archive.org/details/zetafunctionofri032076mbp/page/25/mode/1up) · [Source register](../sources/SOURCES.md#ch04-phragmen-lindelof-convexity-sources)
- Bourgain, *J. Amer. Math. Soc.* **30** (2017), pp. 205–224, proved $\mu_\zeta(\tfrac12)\le13/84$ by decoupling. [Record](https://doi.org/10.1090/jams/860)
- In the $q$-aspect, Burgess, *Proc. London Math. Soc.* (3) **13** (1963), pp. 524–536, proved $L(\tfrac12+it,\chi)\ll_{t,\varepsilon}q^{3/16+\varepsilon}$. [Record](https://doi.org/10.1112/plms/s3-13.1.524)
- Heath-Brown, *Invent. Math.* **47** (1978), pp. 149–170, gave hybrid bounds in $q$ and $t$ together. [Record](https://doi.org/10.1007/BF01578069)
- Conrey and Iwaniec, *Ann. of Math.* **151** (2000), pp. 1175–1216, proved the Weyl-strength exponent $1/6$ in $q$ for real characters; Petrow and Young, *Ann. of Math.* **192** (2020), pp. 437–486, and *Duke Math. J.* **172** (2023), pp. 1879–1960, extended it to all Dirichlet characters. [Record](https://doi.org/10.2307/121132) · [Record](https://doi.org/10.4007/annals.2020.192.2.3) · [Record](https://doi.org/10.1215/00127094-2022-0069)

Masullo's Appendix B.1 states the convexity exponent $[F:\mathbb Q](1-\sigma)/2+\varepsilon$ for Hecke $L$-functions of a number field $F$ and cites Iwaniec–Kowalski for the fixed-strip polynomial bound; the strip companion records those printed conditions, and the case $F=\mathbb Q$ is Theorem 7. Bibliographic data were checked against the Crossref records on 2026-12-05. For the Weyl bound, the printed pages and reading scope are recorded above. The other articles in the remarks are cited at the level of the stated exponents. The general convexity statement with exponent $(1-\sigma)/2$ for a degree-one $L$-function is Chapter 5 of Iwaniec and Kowalski, *Analytic Number Theory*, and Rademacher's version of the weighted three-lines inequality is in *Math. Z.* **72** (1959), pp. 192–204. [Record](https://doi.org/10.1090/coll/053/06) · [Record](https://doi.org/10.1007/BF01162949)

## Where the archive stands

Archive A2 does not contain the convexity bound. Its strip-growth producer for Dirichlet $L$-functions is the file `src/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ExplicitFormula/`, read in full for this page [Lean, read]:

- `LGrowthGamma.lean:9–19` proves $|\Gamma(w)|\le\Gamma(\Re w)$ (the Chapter 2 modulus estimate); `:28–43` proves $|\Gamma(\tfrac12+it)|^2=\pi/\cosh(\pi t)$ by the reflection formula; `:45–66` deduces $|\Gamma(\tfrac12+it)|e^{\pi|t|/2}\le3$. Lines `:68–241` then apply the pinned `PhragmenLindelof.vertical_strip` to the auxiliary function $\Gamma(w)e^{-i\pi w/2}/(w+1)^5$ on $\tfrac12\le\Re w\le\tfrac{11}2$, with equal boundary bound $3$ on both lines (the right line reduced to the left by the recurrence $\Gamma(w+5)=(w+4)\cdots w\,\Gamma(w)$) and the growth witness $c=\tfrac12<\pi/5$, obtaining `Gamma_decay`: $|\Gamma(w)|e^{\pi|\Im w|/2}\le3|w+1|^5$ on that strip. This is a Phragmén–Lindelöf substitute for Proposition 4, with exponent $5$ in place of $\Re w-\tfrac12$.
- `LGrowthFE.lean:49–136` (`norm_L_one_sub_le`) applies the pinned `ZMod.LFunction_one_sub` at level $N$, bounds the Gauss sum trivially by $N$, the Fourier-transformed characters by `IsPrimitive.fourierTransform_eq_inv_mul_gaussSum`, and uses `Gamma_decay` at `:116–117` to obtain $|L(1-w,\chi)|\le6N^5|w+1|^5|L(w,\chi^{-1})|$ for $\tfrac12\le\Re w\le5$. This is the archive's version of identity (6).
- `LGrowthMain.lean:15–31` (`L_right`) turns the hypothesis `PI.LBoundRight` (`src/Formalism/PeriodIntegrals/ZerosWindowIn.lean:5–7`, the partial-summation bound of Lemma 3(2) in the form $1+2(q+1)(1+|s|/\Re s)$) into $|L(w,\chi)|\le37N(|\Im w|+2)$ on $\tfrac12\le\Re w\le8$; `:33–74` (`L_nontriv_growth`) combines it with the reflection to get $|L(s,\chi)|\le53946\,(N(|\Im s|+2))^7$ on $-4\le\Re s\le8$; `:76–99` and `LGrowthZeta.lean:12–134` treat $q=1$ with $(s-1)\zeta(s)$ and a disc argument near $s=0$; `LGrowthFinal.lean:6–9` packages `LGrowth 7 300000` (`GoodHeightExists.lean:139–141`) from the two right-half-plane hypotheses.

So the archive proves polynomial growth with exponent $7$ by elementary reflection, which is Lemma 6 with cruder constants, and never interpolates. The companion `NormCompletedHeckeLCMOneLePhragmenLindelof.lean` consumes `vertical_strip` once more for a Hecke $L$-value, as recorded in the strip companion. A search of the archive for Stirling-type estimates of complex $\Gamma$, for convexity or subconvexity bounds, and for the Lindelöf hypothesis found only the real-factorial Stirling calls in `MertensLogSum/LogFactorialEqSumLog.lean` and `ChebyshevPrimeBounds/LogFactorialLe.lean`. The archive's inverse-Gamma strip bounds `GlobalTheory.CompanionTheory.InvGammaStrip.exists_norm_inv_Gamma_le` (`NormInvGammaLeReflect.lean:99–117`) and `DigammaStrip.norm_inv_Gamma_le` (`DigammaBoundVerticalStrip.lean:31`) use the same reflection-and-recurrence argument as the small-$|t|$ case of Lemma 5. None of these files is in the reading closure of the main theorem as far as this page asserts; their reachability is not re-derived here. The pinned Mathlib has Stirling's formula only for $n!$ and has no asymptotic for complex $\Gamma$ in strips, no Lindelöf function and no convexity bound. [Declaration and evidence register](../sources/SOURCES.md#ch04-phragmen-lindelof-convexity-sources)

## Sources and reading boundary

Lemmas 1, 3, 5, 6, Proposition 4, Theorem 7, Corollary 2 and the four examples are classical proofs written for this page [Expository]. Their inputs are the published strip companion, the Pólya–Vinogradov companion, the Euler–Maclaurin companion, and the pinned Mathlib declarations listed above [Lean], together with the archive declarations read at R3 [Lean, read] in the preceding section. The numerical values in Examples 2 and 3 and the hand checks are reproduced by `check.py` in the run directory, which passes $603$ assertions [Checked]. Independent mathematical review, Lean kernel replay of the cited declarations, compiled reachability from `Main` and scholarly peer review are [Open] for this page.
