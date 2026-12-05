# Stirling's formula in a sector: a uniform $O(1/|s|)$ remainder and every vertical strip

## Why the published strip estimate is not quite enough

[Chapter 2, §2.3.2](02-functional-equations-and-primitive-characters.md#232-archimedean-gamma-factors-and-completed-l-functions) completes a Dirichlet $L$-function by the archimedean factor $\gamma_\chi(s)=\Gamma_{\mathbb R}(s+\mathfrak a)$, where $\Gamma_{\mathbb R}(w)=\pi^{-w/2}\Gamma(w/2)$ and $\mathfrak a\in\{0,1\}$ is the parity of $\chi$. Every later use of the functional equation away from the real axis has to know how large $\Gamma$ is at complex points. This holds when $L=\Lambda/\gamma_\chi$ is bounded on a vertical line, when the ratio $\gamma_\chi(1-s)/\gamma_\chi(s)$ is compared with a power of $|t|$, and when a contour is moved across a strip.

The book already proves the parts of this that it has needed. The Bohr–Mollerup theorem and the duplication formula are in [Chapter 1, §1.2.2.5](01-statement-and-fidelity.md#1225-log-convexity-the-bohrmollerup-theorem-and-the-duplication-formula). Euler's reflection formula and the absence of zeros are in [Chapter 2, §2.3.2.1](02-functional-equations-and-primitive-characters.md#2321-why-gamma-has-no-zeros-in-the-right-half-plane). Stirling's formula on the right half-plane is in the convexity companion of Chapter 4: [Proposition 4](04-phragmen-lindelof-convexity.md#proposition-4-stirlings-estimate-in-a-vertical-strip) there proves
$$
\Gamma(z)=\exp\Bigl(\bigl(z-\tfrac12\bigr)\operatorname{Log}z-z+\tfrac12\log(2\pi)+\mu(z)\Bigr)\qquad(\Re z>0)
$$
with $|\mu(x+iy)|\le\pi/(16|y|)$. It deduces the vertical-strip asymptotic for $-1<\sigma\le b$ with one shift $\Gamma(z)=\Gamma(z+1)/z$. This page uses those results as given and does not prove them again.

The bound $\pi/(16|y|)$ has two defects. It is useless near the real axis: at $z=10$ it is infinite, while the truth is $\mu(10)=0.00833\ldots$. And it says nothing about the left half-plane; each further strip to the left costs another shift. The classical statement removes both defects at once. For every $\delta>0$,
$$
\log\Gamma(s)=\bigl(s-\tfrac12\bigr)\log s-s+\tfrac12\log(2\pi)+O_\delta\bigl(1/|s|\bigr)\qquad\text{uniformly in }|\arg s|\le\pi-\delta .
$$
Whittaker and Watson prove it from Binet's integral and Hermite's formula (§§12.33 and 13.6); DLMF records it as 5.11.1. This page proves it with explicit constants. The proof adds one inequality of plane geometry to the integral that the Chapter 4 proof already produced. Three consequences follow: the next term $1/(12s)$ with an explicit remainder, the asymptotic $|\Gamma(\sigma+it)|\sim\sqrt{2\pi}\,|t|^{\sigma-1/2}e^{-\pi|t|/2}$ on every vertical line, and the exact size of the Gamma-factor ratio used by the convexity bound.

## Inputs consumed

- **Gamma.** The Gauss product $\Gamma(z)=\lim_n n^z n!/\prod_{k=0}^n(z+k)$; $\Gamma$ is complex-differentiable at every $z\notin\{0,-1,-2,\dots\}$; the recurrence $\Gamma(z+1)=z\Gamma(z)$; the reflection formula $\Gamma(z)\Gamma(1-z)=\pi/\sin(\pi z)$; $\Gamma(z)\ne0$ off the poles; $\overline{\Gamma(z)}=\Gamma(\overline z)$. [Lean] [Pinned `GammaSeq_tendsto_Gamma`, `Gamma_mul_Gamma_one_sub`, `Gamma_ne_zero`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Gamma/Beta.lean#L335-L430) · [Pinned `differentiableAt_Gamma`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Gamma/Deriv.lean#L65) · [Pinned `Gamma_add_one`, `Gamma_conj`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Gamma/Basic.lean#L312-L357)
- **Stirling on the right half-plane.** The identity displayed above for $\Re z>0$, with $\mu$ defined below. Its proof uses the Gauss product, Euler–Maclaurin at order one and Stirling's formula for $n!$. [Chapter 4 convexity companion, Proposition 4(a)](04-phragmen-lindelof-convexity.md#proposition-4-stirlings-estimate-in-a-vertical-strip) · [Lean] [Pinned `Stirling.tendsto_stirlingSeq_sqrt_pi`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Stirling.lean#L239)
- **Complex analysis.** A locally uniform limit of holomorphic functions is holomorphic, and two holomorphic functions on a connected open set that agree on a nonempty open subset agree everywhere. [Lean] [Pinned `TendstoLocallyUniformlyOn.differentiableOn`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Complex/LocallyUniformLimit.lean#L136) · [Pinned `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Analytic/Uniqueness.lean#L223)
- **The Deligne factor.** $\Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2)$. [Lean] [Pinned `Complex.Gammaℝ`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Gamma/Deligne.lean#L43-L45)

The pinned Mathlib has no Stirling estimate for the complex Gamma function. Its `Stirling.lean` concerns $n!$ only.

## Examples first

All numbers below come from `check.py` in the run directory. That script evaluates $\Gamma$ by an independent Lanczos formula and $\mu$ by the closed-form sum of Lemma 2. The two evaluations of $\mu$ agree to $4\cdot10^{-12}$ at seven test points. [Checked]

**Example 1 (the real axis).** For $x>0$ Artin proves $\Gamma(x)=\sqrt{2\pi}\,x^{x-1/2}e^{-x+\mu(x)}$ with $\mu(x)=\theta/(12x)$, $0<\theta<1$ ([Artin, Eq. (3.9), p. 24]). The table compares this with the bound $1/(8x)$ that Corollary 4 below gives on the positive axis.

| $x$ | $\mu(x)$ | $1/(12x)$ | $1/(8x)$ | $x\mu(x)$ |
| --- | --- | --- | --- | --- |
| 1 | 0.0810614668 | 0.0833333333 | 0.125 | 0.081061 |
| 2 | 0.0413406960 | 0.0416666667 | 0.0625 | 0.082681 |
| 10 | 0.0083305634 | 0.0083333333 | 0.0125 | 0.083306 |
| 100 | 0.0008333306 | 0.0008333333 | 0.00125 | 0.083333 |

The column $x\mu(x)$ tends to $1/12$. This is the second-order term of Theorem 5. Already at $x=1$ the first-order bound $1/(8x)$ is not sharp, while the Chapter 4 bound $\pi/(16|y|)$ is infinite at every real point.

**Example 2 (the critical line, exactly).** With $z=\tfrac12+it$ we have $1-z=\overline z$. Reflection gives $|\Gamma(\tfrac12+it)|^2=\pi/\cosh(\pi t)$, hence
$$
|\Gamma(\tfrac12+it)|=\sqrt{2\pi}\,e^{-\pi|t|/2}\bigl(1+e^{-2\pi|t|}\bigr)^{-1/2}.
$$
The main term $\sqrt{2\pi}|t|^{\sigma-1/2}e^{-\pi|t|/2}$ of Corollary 6 is exact here up to a factor $1+O(e^{-2\pi|t|})$. Archive A2 proves this identity as `PI.EF.norm_sq_Gamma_half` [Lean, read].

**Example 3 (the imaginary axis, exactly).** Reflection at $z=it$ gives $\Gamma(it)\Gamma(1-it)=\pi/\sin(\pi it)=\pi/(i\sinh\pi t)$, and $\Gamma(1-it)=-it\,\Gamma(-it)=-it\,\overline{\Gamma(it)}$. Taking moduli,
$$
|\Gamma(it)|^2=\frac{\pi}{|t|\sinh(\pi|t|)},\qquad |\Gamma(it)|=\sqrt{2\pi}\,|t|^{-1/2}e^{-\pi|t|/2}\bigl(1-e^{-2\pi|t|}\bigr)^{-1/2}.
$$
Again the main term with $\sigma=0$ is exact up to an exponentially small factor. For a generic $\sigma$ the correction is a power of $1/|t|$; see Example 4. [Checked to $10^{-10}$ at $t=0.5,2,10$]

**Example 4 (a line in the left half-plane).** The table lists the ratio $|\Gamma(\sigma+it)|/\bigl(\sqrt{2\pi}|t|^{\sigma-1/2}e^{-\pi|t|/2}\bigr)$, together with the logarithmic remainder $R$ and the bound of Corollary 6.

| $\sigma$ | $t$ | ratio | $\lvert R\rvert$ | bound of Corollary 6 |
| --- | --- | --- | --- | --- |
| $-2.5$ | 10 | 0.9582121683 | $4.27\cdot10^{-2}$ | $2.31\cdot10^{-1}$ |
| $-2.5$ | 100 | 0.9995627061 | $4.37\cdot10^{-4}$ | $1.00\cdot10^{-2}$ |
| $-2.5$ | 1000 | 0.9999956250 | $4.37\cdot10^{-6}$ | $8.69\cdot10^{-4}$ |
| $3$ | 10 | 1.0248902380 | $2.46\cdot10^{-2}$ | $2.88\cdot10^{-1}$ |
| $3$ | 100 | 1.0002499888 | $2.50\cdot10^{-4}$ | $1.06\cdot10^{-2}$ |
| $3$ | 1000 | 1.0000025000 | $2.50\cdot10^{-6}$ | $8.74\cdot10^{-4}$ |

The ratio tends to $1$ on a line that the Chapter 4 statement does not cover; reaching it from there would take three shifts. The remainder decays like $1/t^2$, faster than the bound; Remark 2 explains why. [Checked]

## Definitions

Write $\mathbb C^-=\mathbb C\setminus(-\infty,0]$ for the slit plane, $\operatorname{Log}$ for the principal logarithm and $\operatorname{Arg}z\in(-\pi,\pi)$ for the principal argument on $\mathbb C^-$. For $0<\delta\le\pi$ the closed sector is
$$
S_\delta=\{z\ne0:\ |\operatorname{Arg}z|\le\pi-\delta\}\subset\mathbb C^- .
$$
As in Chapter 4, $\{u\}$ is the fractional part, and
$$
P(u)=\tfrac12\bigl(\{u\}-\{u\}^2\bigr),\qquad Q(u)=-\tfrac1{12}\{u\}\bigl(2\{u\}-1\bigr)\bigl(\{u\}-1\bigr).
$$
Both are continuous and $1$-periodic and vanish at the integers. Moreover $0\le P\le\tfrac18$, $\int_0^1P=\tfrac1{12}$, and $Q'=P-\tfrac1{12}$ at every point, including the integers, where both one-sided derivatives of $Q$ equal $-\tfrac1{12}$. The maximum of $|Q|$ is $\sqrt3/216$, attained at $u=(3\pm\sqrt3)/6$. Finally put
$$
\mu(z)=\int_0^\infty\frac{P(u)}{(z+u)^2}\,du,\qquad
\Phi(z)=\bigl(z-\tfrac12\bigr)\operatorname{Log}z-z+\tfrac12\log(2\pi)+\mu(z).
$$
Lemma 2 shows that $\mu$ converges and is holomorphic on all of $\mathbb C^-$. On $\Re z>0$ it is the function $\mu$ of Chapter 4.

*Check of the facts about $P$ and $Q$.* On $[0,1]$, $P(u)=(u-u^2)/2$ has maximum $1/8$ at $u=\tfrac12$, and $\int_0^1P=\tfrac14-\tfrac16=\tfrac1{12}$. Also $Q(u)=\tfrac{u^2}4-\tfrac{u^3}6-\tfrac u{12}$, so $Q'(u)=\tfrac{u-u^2}2-\tfrac1{12}=P(u)-\tfrac1{12}$, and $Q(0)=Q(1)=0$. The critical points of $Q$ solve $6u^2-6u+1=0$. At $u=(3-\sqrt3)/6$ one computes $Q=-\sqrt3/216$, and $Q(1-u)=-Q(u)$ gives $+\sqrt3/216$ at the other root. [Checked exactly in $\mathbb Q(\sqrt3)$]

## Lemma 1. Distance from a sector to the negative axis

**Lemma 1.** Let $z=re^{i\theta}$ with $r>0$, $|\theta|<\pi$, and let $u\ge0$. Then
$$
|z+u|\ge(r+u)\cos(\theta/2)>0 .
$$
In particular $|z+u|\ge(|z|+u)\sin(\delta/2)$ for $z\in S_\delta$.

*Proof.* Put $c=\cos\theta$. Then $|z+u|^2=r^2+2urc+u^2$ and $\cos^2(\theta/2)=(1+c)/2$. Expanding,
$$
r^2+2urc+u^2-(r+u)^2\frac{1+c}2=\frac{1-c}2\,(r-u)^2\ge0 .
$$
Since $|\theta|<\pi$, $\cos(\theta/2)>0$, so the square root may be taken. For $z\in S_\delta$, $|\theta|/2\le(\pi-\delta)/2$ and $\cos(\theta/2)\ge\cos\bigl(\tfrac\pi2-\tfrac\delta2\bigr)=\sin(\delta/2)$. $\square$ [Expository; the polynomial identity is checked exactly in `check.py`]

Equality holds at $u=r$. On $\Re z>0$ one has $\cos(\theta/2)>1/\sqrt2$. Near the slit, $\cos(\theta/2)\to0$, and every bound below degenerates; the anti-control at the end of the page shows that this degeneration is real.

## Lemma 2. The remainder is holomorphic and $O(1/|z|)$ on the slit plane

**Lemma 2.** The integral $\mu(z)$ converges absolutely for every $z\in\mathbb C^-$, $\mu$ is holomorphic on $\mathbb C^-$, and with $\theta=\operatorname{Arg}z$,
$$
|\mu(z)|\le\frac{1}{8\,|z|\cos^2(\theta/2)} .
$$

*Proof.* By Lemma 1 and $0\le P\le\tfrac18$,
$$
\int_N^\infty\frac{P(u)}{|z+u|^2}\,du\le\frac{1}{8\cos^2(\theta/2)}\int_N^\infty\frac{du}{(|z|+u)^2}=\frac{1}{8\cos^2(\theta/2)\,(|z|+N)}\qquad(N\ge0).
$$
With $N=0$ this gives absolute convergence and the bound.

For holomorphy, split $\mu=\sum_{k\ge0}m(z+k)$ with
$$
m(w)=\int_0^1\frac{v(1-v)}{2(w+v)^2}\,dv=\tfrac12(1+2w)\bigl(\operatorname{Log}(w+1)-\operatorname{Log}w\bigr)-1 .
$$
The closed form follows from the identity $v-v^2=-(w+v)^2+(1+2w)(w+v)-w(1+w)$, integrated term by term, and from $\int_0^1dv/(w+v)=\operatorname{Log}(w+1)-\operatorname{Log}w$. The last equation holds because the segment $[w,w+1]$ lies in $\mathbb C^-$, where $\operatorname{Log}$ is holomorphic with derivative $1/\xi$. If $z\in\mathbb C^-$ then $z+k\in\mathbb C^-$ for every $k\ge0$, so each partial sum $\mu_N=\sum_{k<N}m(z+k)$ is holomorphic on $\mathbb C^-$.

Let $K\subset\mathbb C^-$ be compact. The function $\cos(\operatorname{Arg}z/2)$ is continuous and positive on $\mathbb C^-$, so it has a positive minimum $c_K$ on $K$. The tail estimate gives $\sup_K|\mu-\mu_N|\le1/(8c_K^2N)\to0$. Hence $\mu_N\to\mu$ locally uniformly on $\mathbb C^-$, and $\mu$ is holomorphic by Weierstrass's theorem. $\square$ [Expository]

## Theorem 3. Stirling's formula on the slit plane

**Theorem 3.** For every $z\in\mathbb C^-$,
$$
\Gamma(z)=e^{\Phi(z)}=\exp\Bigl(\bigl(z-\tfrac12\bigr)\operatorname{Log}z-z+\tfrac12\log(2\pi)+\mu(z)\Bigr).
$$
$\Phi$ is the unique holomorphic logarithm of $\Gamma$ on $\mathbb C^-$ that is real on $(0,\infty)$. We write $\log\Gamma:=\Phi$ on $\mathbb C^-$.

*Proof.* The poles $0,-1,-2,\dots$ of $\Gamma$ lie on the removed half-line, so $\Gamma$ is holomorphic on $\mathbb C^-$. $\operatorname{Log}$ is holomorphic on $\mathbb C^-$ and $\mu$ is by Lemma 2, so $e^\Phi$ is holomorphic on $\mathbb C^-$. The two functions agree on the open half-plane $\Re z>0$ by [Chapter 4, Proposition 4(a)](04-phragmen-lindelof-convexity.md#proposition-4-stirlings-estimate-in-a-vertical-strip). The slit plane is connected: it is star-shaped about $1$, since the segment from $1$ to $z\in\mathbb C^-$ meets $(-\infty,0]$ only if $z$ does. By the identity theorem, $\Gamma=e^\Phi$ on $\mathbb C^-$.

For uniqueness, let $G$ be another holomorphic logarithm of $\Gamma$ on $\mathbb C^-$. Then $(G-\Phi)/(2\pi i)$ is continuous and integer-valued on a connected set, hence constant. If $G$ is real on $(0,\infty)$, the constant is $0$, because $\Phi$ is real there: $P\ge0$ makes $\mu(x)$ real for $x>0$. $\square$ [Expository]

In particular $\Gamma$ has no zeros on $\mathbb C^-$, which agrees with the pinned `Gamma_ne_zero`. In general $\log\Gamma(z)$ is not the principal logarithm of the number $\Gamma(z)$. For example, $\Im\Phi(10i)=-\tfrac12\cdot\tfrac\pi2+10\log10-10+\Im\mu(10i)=12.232\ldots$, outside $(-\pi,\pi]$. [Checked]

## Corollary 4. The uniform $O(1/|s|)$ remainder in a sector

**Corollary 4.** Let $0<\delta\le\pi$. For every $s\in S_\delta$,
$$
\Bigl|\log\Gamma(s)-\Bigl(\bigl(s-\tfrac12\bigr)\operatorname{Log}s-s+\tfrac12\log(2\pi)\Bigr)\Bigr|\le\frac{1}{8\sin^2(\delta/2)\,|s|}.
$$

*Proof.* The left side is $|\mu(s)|$ by Theorem 3. On $S_\delta$, $\cos(\operatorname{Arg}s/2)\ge\sin(\delta/2)$ by Lemma 1, and Lemma 2 applies. $\square$ [Expository]

For $\delta=\pi/2$ (the closed right half-plane minus $0$) the constant is $1/4$. For $\delta=\pi/4$ it is $1/(8\sin^2(\pi/8))=(2+\sqrt2)/4<0.854$. As $\delta\to0$ it grows like $1/(2\delta^2)$. One constant serves the whole sector and every $|s|$, including small ones.

## Theorem 5. The second term $1/(12s)$

**Theorem 5.** For $z\in\mathbb C^-$ with $\theta=\operatorname{Arg}z$,
$$
\mu(z)=\frac1{12z}+\nu(z),\qquad|\nu(z)|\le\frac{\sqrt3}{216\,|z|^2\cos^3(\theta/2)} .
$$
Consequently, on $S_\delta$,
$$
\log\Gamma(s)=\bigl(s-\tfrac12\bigr)\operatorname{Log}s-s+\tfrac12\log(2\pi)+\frac1{12s}+O\Bigl(\frac{1}{\sin^3(\delta/2)\,|s|^2}\Bigr),
$$
with implied constant $\sqrt3/216<0.0081$.

*Proof.* By Lemma 1, $z+u\ne0$ for $u\ge0$, so $u\mapsto-1/(z+u)$ is $C^1$ on $[0,\infty)$ with derivative $1/(z+u)^2$, and it tends to $0$ as $u\to\infty$. Hence $\int_0^\infty du/(z+u)^2=1/z$, and
$$
\nu(z)=\mu(z)-\frac1{12z}=\int_0^\infty\frac{P(u)-\tfrac1{12}}{(z+u)^2}\,du .
$$
On $[0,N]$, $Q$ is $C^1$ with $Q'=P-\tfrac1{12}$, so integration by parts gives
$$
\int_0^N\frac{P(u)-\tfrac1{12}}{(z+u)^2}\,du=\Bigl[\frac{Q(u)}{(z+u)^2}\Bigr]_0^N+2\int_0^N\frac{Q(u)}{(z+u)^3}\,du=2\int_0^N\frac{Q(u)}{(z+u)^3}\,du,
$$
since $Q(0)=Q(N)=0$. Let $N\to\infty$ and use $|Q|\le\sqrt3/216$ with Lemma 1:
$$
|\nu(z)|\le\frac{2\sqrt3}{216\cos^3(\theta/2)}\int_0^\infty\frac{du}{(|z|+u)^3}=\frac{\sqrt3}{216\,|z|^2\cos^3(\theta/2)} .\qquad\square
$$
[Expository]

On the positive axis the theorem gives $\mu(x)=1/(12x)+O(x^{-2})$, which matches Example 1. Artin's sharper statement $0<\mu(x)<1/(12x)$ comes from a series for $\mu(x)$ whose terms are positive on the real axis (Ch. 3, pp. 21–24); the sign argument does not extend to complex $z$. Whittaker and Watson continue the same integration by parts to all orders and obtain Stirling's series with the Bernoulli numbers (§12.33, pp. 252–253). DLMF 5.11.1 states that series on $|\operatorname{ph}z|\le\pi-\delta$.

**Numerical check.** On a polar grid of 120 points ($|z|\in\{0.5,1,2,5,20,100\}$, $|\theta|/\pi\in\{0,0.2,\dots,0.98\}$), the ratio of $|\mu|$ to the bound of Lemma 2 never exceeds $0.667$. The ratio of $|\nu|$ to the bound of Theorem 5 never exceeds $0.413$. On the ray $|z|=10$:

| $\theta/\pi$ | $\lvert\mu\rvert$ | Lemma 2 bound | $\lvert\mu-1/(12z)\rvert$ | Theorem 5 bound |
| --- | --- | --- | --- | --- |
| 0 | $8.331\cdot10^{-3}$ | $1.250\cdot10^{-2}$ | $2.770\cdot10^{-6}$ | $8.019\cdot10^{-5}$ |
| 0.5 | $8.336\cdot10^{-3}$ | $2.500\cdot10^{-2}$ | $2.786\cdot10^{-6}$ | $2.268\cdot10^{-4}$ |
| 0.75 | $8.333\cdot10^{-3}$ | $8.536\cdot10^{-2}$ | $2.778\cdot10^{-6}$ | $1.431\cdot10^{-3}$ |
| 0.9 | $8.331\cdot10^{-3}$ | $5.108\cdot10^{-1}$ | $2.769\cdot10^{-6}$ | $2.095\cdot10^{-2}$ |
| 0.99 | $1.413\cdot10^{-1}$ | $5.066\cdot10^{1}$ | $1.496\cdot10^{-1}$ | $2.069\cdot10^{1}$ |

[Checked] Up to $\theta=0.9\pi$, $\mu$ is essentially $1/(12z)$ and the bounds are pessimistic. At $\theta=0.99\pi$ the point $10e^{0.99\pi i}\approx-9.995+0.314i$ is within $0.32$ of the slit, and $\mu$ is no longer small.

## Corollary 6. Every vertical strip

**Corollary 6.** Let $\sigma,t$ be real with $t\ne0$ and $|t|\ge|\sigma|$. Then
$$
\log|\Gamma(\sigma+it)|=\bigl(\sigma-\tfrac12\bigr)\log|t|-\frac{\pi|t|}2+\frac12\log(2\pi)+R,
\qquad
|R|\le\frac{2+\sqrt2}{4|t|}+\Bigl(\frac{|\sigma-\frac12|}2+\frac{|\sigma|}3\Bigr)\frac{\sigma^2}{t^2}.
$$
Hence, for any $a\le b$, uniformly in $\sigma\in[a,b]$ as $|t|\to\infty$,
$$
|\Gamma(\sigma+it)|=\sqrt{2\pi}\,|t|^{\sigma-1/2}e^{-\pi|t|/2}\bigl(1+O_{a,b}(1/|t|)\bigr).
$$

*Proof.* Put $z=\sigma+it\in\mathbb C^-$ and $\theta=\operatorname{Arg}z$. Since $|t|\ge|\sigma|$, $|\theta|\le3\pi/4$, so $z\in S_{\pi/4}$. Corollary 4 gives $|\mu(z)|\le(2+\sqrt2)/(4|z|)\le(2+\sqrt2)/(4|t|)$. Take real parts in Theorem 3, using $|\Gamma(z)|=e^{\Re\Phi(z)}$ and $\Re\bigl((z-\tfrac12)\operatorname{Log}z\bigr)=(\sigma-\tfrac12)\log|z|-t\operatorname{Arg}z$:
$$
\log|\Gamma(z)|=\bigl(\sigma-\tfrac12\bigr)\log|z|-t\operatorname{Arg}z-\sigma+\tfrac12\log(2\pi)+\Re\mu(z).
$$
For every real $\sigma$ and $t\ne0$, $\operatorname{Arg}z=\operatorname{sgn}(t)\bigl(\tfrac\pi2-\arctan(\sigma/|t|)\bigr)$. For $\sigma\ge0$ this is $\arctan(|t|/\sigma)=\tfrac\pi2-\arctan(\sigma/|t|)$. For $\sigma<0$ it is $\pi-\arctan(|t|/|\sigma|)=\tfrac\pi2+\arctan(|\sigma|/|t|)$. Therefore $t\operatorname{Arg}z=\tfrac\pi2|t|-|t|\arctan(\sigma/|t|)$, and
$$
R=\bigl(\sigma-\tfrac12\bigr)\tfrac12\log\Bigl(1+\frac{\sigma^2}{t^2}\Bigr)+\Bigl(|t|\arctan\frac{\sigma}{|t|}-\sigma\Bigr)+\Re\mu(z).
$$
The first term has modulus at most $|\sigma-\tfrac12|\sigma^2/(2t^2)$ since $0\le\log(1+x)\le x$. For every real $u$, $|\arctan u-u|=\bigl|\int_0^u v^2/(1+v^2)\,dv\bigr|\le|u|^3/3$, so the second term has modulus at most $|\sigma|^3/(3t^2)$. The third is at most $(2+\sqrt2)/(4|t|)$. For $\sigma\in[a,b]$ and $|t|\ge\max(|a|,|b|,1)$ the bound is $O_{a,b}(1/|t|)$, and $e^R=1+O(R)$ for bounded $R$. $\square$ [Expository]

This is DLMF 5.11.9 with explicit constants. Compared with Chapter 4's estimate (5), it needs no shift for $\sigma\le0$ and no lower limit $\sigma>-1$. Its constant does not grow with $b$; only the second-order term does.

## Corollary 7. The ratio of Gamma factors

**Corollary 7.** Let $\mathfrak a\in\{0,1\}$, $\gamma(s)=\Gamma_{\mathbb R}(s+\mathfrak a)$, and $s=\sigma+it$ with $t\ne0$ and $|t|\ge\max(|\sigma+\mathfrak a|,|1-\sigma+\mathfrak a|)$. Then
$$
\Bigl|\frac{\gamma(1-s)}{\gamma(s)}\Bigr|=\Bigl(\frac{|t|}{2\pi}\Bigr)^{1/2-\sigma}e^{E},\qquad
|E|\le\frac{2+\sqrt2}{|t|}+\frac{4\bigl(B(x_1)+B(x_0)\bigr)}{t^2},
$$
where $x_1=(1-\sigma+\mathfrak a)/2$, $x_0=(\sigma+\mathfrak a)/2$ and $B(x)=\bigl(\tfrac12|x-\tfrac12|+\tfrac13|x|\bigr)x^2$. In particular $|\gamma(1-s)/\gamma(s)|\sim(|t|/2\pi)^{1/2-\sigma}$ uniformly for $\sigma$ in compact sets, with equality for every $t$ when $\sigma=\tfrac12$.

*Proof.* Write $w_1=(1-s+\mathfrak a)/2=x_1-it/2$ and $w_0=(s+\mathfrak a)/2=x_0+it/2$. Since $|\pi^{-w/2}|=\pi^{-\Re w/2}$,
$$
\Bigl|\frac{\gamma(1-s)}{\gamma(s)}\Bigr|=\pi^{\sigma-1/2}\frac{|\Gamma(w_1)|}{|\Gamma(w_0)|}.
$$
Both points satisfy the hypothesis of Corollary 6 with $|t|/2$ in place of $|t|$, because $|t|/2\ge|x_j|$. Subtracting the two expansions, with $x_1-x_0=\tfrac12-\sigma$,
$$
\log|\Gamma(w_1)|-\log|\Gamma(w_0)|=\bigl(\tfrac12-\sigma\bigr)\log\frac{|t|}2+R_1-R_0,\qquad|R_j|\le\frac{2+\sqrt2}{2|t|}+\frac{4B(x_j)}{t^2}.
$$
Then $\pi^{\sigma-1/2}(|t|/2)^{1/2-\sigma}=(|t|/2\pi)^{1/2-\sigma}$ and $E=R_1-R_0$. When $\sigma=\tfrac12$, $w_1=\overline{w_0}$, so the two moduli are equal by $\Gamma(\overline w)=\overline{\Gamma(w)}$. $\square$ [Expository]

The table gives $|\gamma(1-s)/\gamma(s)|\,(|t|/2\pi)^{\sigma-1/2}$ at $t=10,100,1000$:

| $\mathfrak a$ | $\sigma$ | $t=10$ | $t=100$ | $t=1000$ |
| --- | --- | --- | --- | --- |
| 0 | $-0.1$ | 1.00011008 | 1.00000110 | 1.00000001 |
| 0 | $0.5$ | 1.00000000 | 1.00000000 | 1.00000000 |
| 0 | $1.1$ | 0.99988993 | 0.99999890 | 0.99999999 |
| 1 | $-0.1$ | 1.00011008 | 1.00000110 | 1.00000001 |
| 1 | $1.1$ | 0.99988993 | 0.99999890 | 0.99999999 |

[Checked] The two parities agree to the eight digits shown.

## Remarks

**Remark 1 (where Chapters 2 and 4 use this).** (a) On a fixed vertical line Corollary 6 gives
$$
|\gamma_\chi(\sigma+it)|=\pi^{-(\sigma+\mathfrak a)/2}\sqrt{2\pi}\,\Bigl(\frac{|t|}2\Bigr)^{(\sigma+\mathfrak a-1)/2}e^{-\pi|t|/4}\bigl(1+O(1/|t|)\bigr).
$$
So the identity $L=\Lambda/\gamma_\chi$ of [Chapter 2, Definition 2.2](02-functional-equations-and-primitive-characters.md#232-archimedean-gamma-factors-and-completed-l-functions) costs exactly a factor $e^{\pi|t|/4}$ times a power of $|t|$. A polynomial bound for $L$ on a line is therefore the same as a bound $e^{-\pi|t|/4}|t|^{O(1)}$ for $\Lambda$ there. (b) Under the functional equation of [Chapter 2, §2.4.2](02-functional-equations-and-primitive-characters.md#242-functional-equation-reflection-in-the-critical-strip), $|L(s,\chi)|=q^{1/2-\sigma}|\gamma_\chi(1-s)/\gamma_\chi(s)|\,|L(1-s,\overline\chi)|$, and Corollary 7 identifies the middle factor as $(|t|/2\pi)^{1/2-\sigma}(1+O(1/|t|))$. The [convexity companion's Lemma 5](04-phragmen-lindelof-convexity.md#lemma-5-the-ratio-of-the-two-gamma-factors) bounds the same ratio by $228(1+|t|)^{1/2+\varepsilon}$ at $\sigma=-\varepsilon$. Corollary 7 shows that the exponent there is exact and that the constant $228$ is an artefact of the uniform $K(5/4)$; asymptotically the constant is $(2\pi)^{-1/2-\varepsilon}$. The convexity exponent $1/4$ does not change.

**Remark 2 (why the vertical remainder is $O(1/t^2)$).** In Example 4 the remainder decays like $1/t^2$ although Corollary 6 only promises $1/|t|$. The reason is that the leading part $1/(12z)$ of $\mu$ is almost purely imaginary on a vertical line: $\Re\bigl(1/(12z)\bigr)=\sigma/(12|z|^2)$. Collecting the $t^{-2}$ terms of the three parts of $R$ gives
$$
t^2R\to\frac{\sigma^2(\sigma-\frac12)}2-\frac{\sigma^3}3+\frac{\sigma}{12}=\frac{\sigma(\sigma-1)(2\sigma-1)}{12},
$$
provided $\nu=O(|z|^{-3})$, which is the next term of Stirling's series (DLMF 5.11.1) and is not proved on this page. The limit vanishes at $\sigma=0,\tfrac12,1$, consistent with Examples 2 and 3. Numerically, at $t=1000$, $t^2R=-4.37499,\,-0.50000,\,+2.50000$ for $\sigma=-2.5,-1,3$, against $-4.375,-0.5,2.5$. [Paper] [Checked]

**Remark 3 (the archive's Gamma bound).** A2 never proves Stirling's formula. Its only growth statement for $\Gamma$ off the real axis is `PI.EF.Gamma_decay`: $|\Gamma(w)|e^{\pi|\Im w|/2}\le3|w+1|^5$ for $\tfrac12\le\Re w\le\tfrac{11}2$. It is proved by Phragmén–Lindelöf applied to $\Gamma(w)e^{-i\pi w/2}/(w+1)^5$. The boundary data come from `half_line`, which is Example 2 with $\sqrt{2\pi}<3$, and from five applications of the recurrence on $\Re w=\tfrac{11}2$. Corollary 6 shows the true size $\sqrt{2\pi}|\Im w|^{\Re w-1/2}$. So the archive's exponent $5$ is sharp only on the right edge, and its constant $3$ is just above the value $\sqrt{2\pi}=2.5066\ldots$ on the left edge. The single consumer is `LGrowthFE.lean:116–117`, in the exponent-$7$ polynomial growth bound for $L$ discussed in the [convexity companion](04-phragmen-lindelof-convexity.md#where-the-archive-stands). [Lean, read]

## Anti-controls

**The sector condition cannot be dropped.** On the slit itself the remainder does not tend to $0$. Let $x>0$ be a non-integer and let $z\to-x$ from the upper half-plane. Reflection and the recurrence give $|\Gamma(-x)|=\pi/(|\sin\pi x|\,\Gamma(1+x))$. On the upper edge, $\Re\bigl((z-\tfrac12)\operatorname{Log}z-z\bigr)\to(-x-\tfrac12)\log x+x$. Expanding $\log\Gamma(1+x)$ by Theorem 3 on the positive axis,
$$
\Re\mu(-x+i0)=-\log\lvert2\sin\pi x\rvert+\Bigl[1-\bigl(x+\tfrac12\bigr)\log\bigl(1+\tfrac1x\bigr)\Bigr]-\mu(1+x)=-\log\lvert2\sin\pi x\rvert+O(1/x).
$$
At half-integers $x=n+\tfrac12$ this tends to $-\log2$, and near the integers it is unbounded. The script finds $\Re\mu=-0.708282,\,-0.694797,\,-0.693314$ for $n=5,50,500$ (target $-0.693147$), with matching values from the quadrature at $z=-(n+\tfrac12)+10^{-9}i$. At $x=50.001$ it finds $5.0682$, against $-\log|2\sin\pi x|=5.0699$. So no bound $C/|z|$ holds up to the slit, and the factor $\sin^{-2}(\delta/2)$ in Corollary 4 must blow up as $\delta\to0$. [Expository] [Checked]

**The exponential factor is not optional.** On the real axis $\Gamma(3)=2$, but $\log_{10}|\Gamma(3+10i)|=-3.912$ and $\log_{10}|\Gamma(3+100i)|=-62.820$. Dividing $|\Gamma(3+it)|$ by $\sqrt{2\pi}\,t^{5/2}$ alone leaves $\log$-values $-15.68,\,-157.08,\,-1570.80$ at $t=10,100,1000$, which match $-\pi t/2=-15.71,\,-157.08,\,-1570.80$. A polynomial normalisation without the factor $e^{-\pi|t|/2}$ misses by an exponential. The cancellation of exactly this factor between $\gamma_\chi(1-s)$ and $\gamma_\chi(s)$ is what makes Corollary 7 polynomial. [Checked]

## Where the archive stands

The pinned Mathlib proves the Gauss product, reflection, the recurrence, non-vanishing, differentiability off the poles, Bohr–Mollerup and duplication for real arguments, the Deligne factors, and Stirling's formula for $n!$. It has no complex Stirling formula, no sector estimate and no vertical-strip asymptotic. Archive A2 adds `Gamma_decay` (Remark 3), which suffices for its exponent-$7$ growth bound, and nothing sharper. Every statement on this page beyond the cited inputs is a textbook proof written for this book [Expository]. None is formalised.

## Sources and reading boundary

- E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 3rd ed. (Cambridge, 1920): Binet's second formula and Stirling's series for $\Re z\ge\delta$, §12.33, pp. 251–253; the extension to $|\arg z|\le\pi-\Delta$, §13.6, pp. 276–279; the duplication formula, §12.15, p. 240. [Paper] [archive.org text](https://archive.org/details/courseofmodernan00whit)
- E. Artin, *The Gamma Function*, transl. M. Butler (Holt, Rinehart and Winston, 1964): Stirling's formulas for real $x$, Eq. (3.9), and Legendre's relation, Eq. (3.11), p. 24; the reflection formula, Eq. (4.5), p. 26. [Paper] [nLab scan](https://ncatlab.org/nlab/files/Artin-TheGammaFunction.pdf)
- NIST Digital Library of Mathematical Functions, §5.11, eqs. 5.11.1 and 5.11.9. [Paper] [dlmf.nist.gov/5.11](https://dlmf.nist.gov/5.11)
- Mathlib at the A2 pin `0df444a360eaa60ab8c11dca51a86af692955474`; the five files used were hash-compared against the raw files at that commit. A2 `src/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ExplicitFormula/LGrowthGamma.lean`, lines 1–242, read in full; consumer `LGrowthFE.lean:116–117`. [Lean, read]
- Versions, hashes and the run directory: [Sources](../sources/SOURCES.md#ch02-gamma-stirling-sector-sources).
