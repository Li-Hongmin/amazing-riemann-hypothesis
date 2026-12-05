# Computing zeros on the critical line: the approximate functional equation, the Riemann–Siegel formula and Turing's method

<a id="riemann-siegel-turing"></a>

> **[Expository]** Classical companion to Chapter 3. It proves the Hardy–Littlewood approximate functional equation $\zeta(s)=\sum_{n\le x}n^{-s}+\chi(s)\sum_{n\le y}n^{s-1}+O(x^{-\sigma})+O(t^{1/2-\sigma}y^{\sigma-1})$, $2\pi xy=t$, with explicit constants for $0<\sigma<1$. From it the main term of the Riemann–Siegel formula $Z(t)=2\sum_{n\le\sqrt{t/2\pi}}n^{-1/2}\cos(\theta(t)-t\log n)+R(t)$ follows, with $\lvert R(t)\rvert\le73\,(t/2\pi)^{-1/4}$. The first correction term $C_0$ and Gabcke's bound $0.127\,t^{-3/4}$ are stated from the sources, and the page proves that any such correction must absorb the jumps of the main sum, which forces $\Psi(0)+\Psi(1)=2\cos\frac\pi8$. Turing's method is then derived from a published bound for $\int S(t)\,dt$: if $Z$ has the expected signs on a short stretch after a Gram point $g_n$, then $N(g_n)\le n+1$. Together with $n+1$ observed sign changes this proves that every zero below $g_n$ is simple and on the line. A complete numerical certificate does this at $g_{648}=1000.4756$, so $N(1000)=649$ and all these zeros lie on the line. Three anti-controls show how sign changes are lost when the sampling, the Riemann–Siegel sum or the Turing window is cut too short. Hardy's $Z$, $\theta$ and Gram points come from the published [Hardy page](03-hardy-critical-line.md#hardy-critical-line), and $N(T)$, $S(T)$ from the [Riemann–von Mangoldt page](03-riemann-von-mangoldt-zero-counting.md#riemann-von-mangoldt). [Sources and declaration map](../sources/SOURCES.md#ch03-riemann-siegel-turing-sources)

## Motivation

The [Hardy page](03-hardy-critical-line.md#theorem-8-hardy-1914) proves that $Z(t)=e^{i\theta(t)}\zeta(\frac12+it)$ changes sign infinitely often, and the [Riemann–von Mangoldt page](03-riemann-von-mangoldt-zero-counting.md#theorem-1-the-exact-counting-identity) counts all nontrivial zeros up to height $T$ exactly: $N(T)=\theta(T)/\pi+1+S(T)$. A statement such as "the first $649$ zeros lie on the critical line" needs both, used in opposite directions. Sign changes of $Z$ give a *lower* bound for the number of zeros on the line. Only $N(T)$ can give an *upper* bound for all zeros, and both $\theta$ and $S$ enter it. If the two bounds agree, no zero can be off the line, and none can be multiple.

Two problems remain. The first is speed. Evaluating $\zeta(\frac12+it)$ by the Euler–Maclaurin formula costs about $t$ terms, but the Riemann–Siegel formula needs only $\sqrt{t/2\pi}$. Riemann knew this formula, and Siegel found it in Riemann's papers in 1932 [Siegel1932, GA p. 290]. Its main term is a corollary of the approximate functional equation of Hardy and Littlewood [HardyLittlewood1929, Theorem I, p. 82]. The second problem is that $N(T)$ contains $S(T)$, and no evaluation of $Z$ on the line can compute $S(T)$ exactly. Turing (1953) used instead the fact that $S$ has mean zero in a quantitative sense: $\int_{t_1}^{t_2}S(t)\,dt$ is bounded by a constant plus a small multiple of $\log t_2$. A few more sign changes beyond $T$ then force $S(T)\le0$.

## Examples

All numbers come from the no-argument script `check.py` in the run directory listed in the [source register](../sources/SOURCES.md#ch03-riemann-siegel-turing-sources). It is pure Python, and all 44 assertions pass in 1.4 s of CPU time. $Z$ is evaluated by the Euler–Maclaurin formula with the explicit remainder bound of Lemma 8, and a sign is accepted only if $\lvert Z\rvert$ exceeds that bound plus a floating-point allowance of $10^{-9}$. Odlyzko's table of zeros is used only for comparison. [Checked]

**1. The approximate functional equation.** Let $E=\zeta(s)-\sum_{n\le x}n^{-s}-\chi(s)\sum_{n\le y}n^{s-1}$ with $2\pi xy=t$. For $\sigma\in\{0.25,0.5,0.75\}$, $t\in\{100,1000\}$ and $x/y$ ranging from $1/50$ to $50$ with $x,y\ge1$ (24 cases), the ratio $\lvert E\rvert/(x^{-\sigma}+t^{1/2-\sigma}y^{\sigma-1})$ is at most $0.555$. At $\sigma=\frac12$, $t=1000$, $x=y=12.616$ it is $\lvert E\rvert=0.1143$. The explicit bound of Theorem 1(a) is $20.3$ there, so its constants are far from sharp, but the shape is right.

**2. Riemann–Siegel at $t=1000$.** Here $\sqrt{t/2\pi}=12.6157$, so $N=12$ and $p=0.6157$. The main sum $2\sum_{n\le12}n^{-1/2}\cos(\theta-t\log n)$ is $1.112105$, the first correction $(-1)^{N-1}(t/2\pi)^{-1/4}\Psi(p)$ is $-0.114435$, and $Z(1000)=0.997795$. The remainder after the correction is $1.25\cdot10^{-4}$, while Gabcke's bound $0.127\,t^{-3/4}$ is $7.1\cdot10^{-4}$. On a grid of $[200,1103]$ the largest value of $\lvert Z-\text{main}-C_0\text{ term}\rvert\,t^{3/4}$ is $0.1217<0.127$. Gabcke states that his constant is optimal [Gabcke1979, Satz 3.2.2], and the grid comes close to it. On a grid of $[2\pi,1116]$, $\lvert R(t)\rvert(t/2\pi)^{1/4}\le0.9271$, compared with the proved constant $73$ of Theorem 2.

**3. Gram's law and Gram blocks up to $1000$.** Among the Gram points $g_{-1},\ldots,g_{648}$, Gram's law $(-1)^nZ(g_n)>0$ fails exactly at $n=126,134,195,211,232,254,288,367,377,379,397,400,461,507,518,529,567,578,595,618,626,637$ (22 points), and next at $n=654$. Each failure sits in a Gram block $[g_{n-1},g_{n+1}]$ of length $2$, and each such block contains exactly $2$ sign changes of $Z$ (Rosser's rule, Definition below). At Gram points only, $Z$ shows $605=649-2\cdot22$ sign changes in $(g_{-1},g_{648}]$. Refining the 23 blocks below $g_{662}$ on a grid of step $0.01$ gives $649$.

**4. Turing's window at $g_{648}$.** With $g_{648}=1000.475576$ and $K=8$ further points (Gram points, except one adjusted point $1008.0078$ inside the block around $g_{654}$), Theorem 5 below gives $(A+J)/L=0.7606<1$, with $A=2.4752$, $J=5.0582$, $L=9.9040$. Hence $N(g_{648})\le649$. Since $649$ sign changes were found, $N(g_{648})=649$ and all these zeros are simple and on the line (Theorem 7). With $\theta(1000)/\pi+1=648.616242$ the exact identity gives $S(1000)=0.383758$.

## Definitions

Throughout, $s=\sigma+it$ with $t>0$, and $\psi(u)=\{u\}-\frac12$ is the sawtooth function.

- **The factor $\chi$.** $\chi(s)=2^s\pi^{s-1}\sin(\frac{\pi s}2)\,\Gamma(1-s)$.
- **Hardy's function, $\theta$, Gram points.** $\theta(t)$, $Z(t)=e^{i\theta(t)}\zeta(\frac12+it)$ and the Gram points $g_n$ ($n\ge-1$, $\theta(g_n)=n\pi$) are those of the [Hardy page](03-hardy-critical-line.md#definitions).
- **Counting functions.** $N(T)=\#\{\rho:0<\gamma<T\}$ with multiplicity, for every real $T$, and $S(T)=N(T)-\theta(T)/\pi-1$. Away from ordinates this is the $S(T)$ of the [Riemann–von Mangoldt page](03-riemann-von-mangoldt-zero-counting.md#definitions), by its Theorem 1. Ordinates form a discrete set, so the convention there does not affect integrals of $S$.
- **Riemann–Siegel notation.** For $t\ge2\pi$: $a=\sqrt{t/2\pi}$, $N=\lfloor a\rfloor$, $p=a-N\in[0,1)$, and
$$\Psi(p)=\frac{\cos\bigl(2\pi(p^2-p-\frac1{16})\bigr)}{\cos(2\pi p)},$$
which is continuous on $[0,1]$: at $p=\frac14,\frac34$ the numerator vanishes too, and $\Psi(\frac14)=\Psi(\frac34)=\frac12$.
- **Good and bad Gram points; Gram blocks.** $g_n$ is *good* if $(-1)^nZ(g_n)>0$ and *bad* otherwise. A *Gram block of length $k$* is an interval $[g_j,g_{j+k})$ whose endpoints are good Gram points and whose interior Gram points are bad. It satisfies *Rosser's rule* if $Z$ has at least $k$ zeros in it [Brent1979, §3, p. 1364; the notion is due to Rosser, Yohe and Schoenfeld].

**Inputs consumed.** Each is proved elsewhere in the book, in the pinned Mathlib, or in the cited paper.

- **(K1) Hardy's function.** $\pi^{-s/2}\Gamma(\frac s2)=g(t)e^{i\theta(t)}$ at $s=\frac12+it$ with $g(t)>0$; $Z$ is real, even and continuous; $\theta'(t)>0$ for $t\ge8$, so $g_n$ is well defined for $n\ge-1$ and $\theta$ is increasing on $[8,\infty)$. [Hardy page, Lemmas 1 and 7](03-hardy-critical-line.md#lemma-7-gram-points) [Expository].
- **(K2) A first formula for $\zeta$.** For $\sigma>0$, $s\ne1$ and integers $N\ge1$: $\zeta(s)=\sum_{n\le N}n^{-s}+\frac{N^{1-s}}{s-1}-s\int_N^\infty\{u\}u^{-s-1}\,du$. [Hardy page, Lemma 4(a)](03-hardy-critical-line.md#lemma-4-an-approximate-formula-and-a-bound-for-ζ) [Expository].
- **(K3) Counting.** $N(T)=\theta(T)/\pi+1+S(T)$ for $T$ not an ordinate, and $\theta(T)=\frac T2\log\frac T{2\pi}-\frac T2-\frac\pi8+E(T)$ with $\lvert E(T)\rvert\le\frac{11}{16T}$. [Riemann–von Mangoldt page, Theorem 1 and Lemma C](03-riemann-von-mangoldt-zero-counting.md#lemma-c-the-gamma-term) [Expository].
- **(K4) Functional equation and reflection.** For $s\notin\{0,1,2,\ldots\}$: $\zeta(s)=2(2\pi)^{s-1}\Gamma(1-s)\cos(\frac\pi2(1-s))\zeta(1-s)$, which is `riemannZeta_one_sub` (`NumberTheory/LSeries/RiemannZeta.lean:178`) with $s$ replaced by $1-s$; $\Gamma(z)\Gamma(1-z)=\pi/\sin\pi z$, `Complex.Gamma_mul_Gamma_one_sub` (`Analysis/SpecialFunctions/Gamma/Beta.lean:398`); $\zeta(\overline s)=\overline{\zeta(s)}$, `riemannZeta_conj` (`NumberTheory/Harmonic/ZetaAsymp.lean:458`); and $\Lambda(1-s)=\Lambda(s)$, `completedRiemannZeta_one_sub` (`RiemannZeta.lean:106`). Pinned Mathlib [Lean].
- **(K5) Stirling.** For $\Re z\ge0$, $z\ne0$: $\log\lvert\Gamma(z)\rvert=\Re\bigl((z-\frac12)\operatorname{Log}z-z\bigr)+\frac12\log2\pi+\Re\mu(z)$ with $\lvert\mu(z)\rvert\le1/(4\lvert z\rvert)$. [Stirling page, Corollary 4](02-stirling-in-a-sector.md#corollary-4-the-uniform-o1s-remainder-in-a-sector) [Expository].
- **(K6) The mean of $S$.** If $t_2>t_1>168\pi$, then $\bigl\lvert\int_{t_1}^{t_2}S(t)\,dt\bigr\rvert\le2.067+0.059\log t_2$ [Trudgian2011, Theorem 2.2, p. 2261] [Paper]. Turing proved such a bound with constants $(2.07,0.128)$ and Lehman corrected his argument; Trudgian's footnote notes that $t_1>128\pi$ would suffice.

## Lemmas

### Lemma 1 (the factor chi)

**Lemma 1.** (a) $\zeta(s)=\chi(s)\zeta(1-s)$ for $s\notin\{0,1,2,\ldots\}$.
(b) $\chi(s)\chi(1-s)=1$ and $\chi(\overline s)=\overline{\chi(s)}$.
(c) $\chi(\frac12+it)=e^{-2i\theta(t)}$ for real $t$.
(d) For $0\le\sigma\le1$ and $t\ge1$, $\lvert\chi(\sigma+it)\rvert\le3.07\,(t/2\pi)^{1/2-\sigma}$.

*Proof.* (a) $2(2\pi)^{s-1}\cos(\frac\pi2-\frac{\pi s}2)=2^s\pi^{s-1}\sin\frac{\pi s}2$, so this is (K4).
(b) $\chi(s)\chi(1-s)=2\pi^{-1}\sin\frac{\pi s}2\cos\frac{\pi s}2\,\Gamma(1-s)\Gamma(s)=\pi^{-1}\sin(\pi s)\cdot\pi/\sin(\pi s)=1$ by reflection. Every factor of $\chi$ is real on the real axis, so $\chi(\overline s)=\overline{\chi(s)}$.
(c) Put $\gamma(s)=\pi^{-s/2}\Gamma(\frac s2)$. By (K4), $\gamma(s)\zeta(s)=\gamma(1-s)\zeta(1-s)$, and by (a) $\zeta(s)=\chi(s)\zeta(1-s)$. Where $\zeta(1-s)\ne0$ this gives $\chi(s)=\gamma(1-s)/\gamma(s)$. Both sides are meromorphic and the exceptional set is discrete, so the identity holds everywhere. At $s=\frac12+it$ we have $1-s=\overline s$, so (K1) gives $\gamma(1-s)=\overline{\gamma(s)}=g(t)e^{-i\theta(t)}$ and $\chi(s)=e^{-2i\theta(t)}$.
(d) First, for $0\le u\le1$ and $v\ge1$, $\lvert\Gamma(u\pm iv)\rvert\le3.84\,v^{u-1/2}e^{-\pi v/2}$. Indeed, for $z=u+iv$, $\operatorname{Arg}z=\frac\pi2-\arctan\frac uv$ and $v\arctan\frac uv\le u$, so $\Re((z-\frac12)\operatorname{Log}z-z)=(u-\frac12)\log\lvert z\rvert-v\operatorname{Arg}z-u\le(u-\frac12)\log\lvert z\rvert-\frac{\pi v}2$. Also $\lvert(u-\frac12)\log\lvert z\rvert-(u-\frac12)\log v\rvert\le\frac14\log2$, and $\lvert\mu(z)\rvert\le\frac14$. By (K5), $\lvert\Gamma(z)\rvert\le\sqrt{2\pi}\,e^{0.174+0.25}v^{u-1/2}e^{-\pi v/2}$, and $\Gamma(\overline z)=\overline{\Gamma(z)}$. Now take $u=1-\sigma$, $v=t$, and use $\lvert\sin\frac{\pi s}2\rvert\le\cosh\frac{\pi t}2\le e^{\pi t/2}$: $\lvert\chi(s)\rvert\le2^\sigma\pi^{\sigma-1}\cdot3.84\,t^{1/2-\sigma}=3.84\sqrt{2/\pi}\,(t/2\pi)^{1/2-\sigma}$. $\square$ [Expository]

The script finds $\max\lvert\chi(s)\rvert(t/2\pi)^{\sigma-1/2}=1.044$ for $\sigma\in\{0,\frac14,\frac12,\frac34,1\}$ and $1\le t\le1000$, and checks (b) and (c) to $10^{-12}$. [Checked]

### Lemma 2 (Euler summation from a real point)

**Lemma 2.** For $\sigma>0$, $s\ne1$ and real $x\ge1$,
$$\zeta(s)=\sum_{n\le x}n^{-s}-\frac{x^{1-s}}{1-s}+\psi(x)x^{-s}-s\int_x^\infty\psi(u)u^{-s-1}\,du .$$

*Proof.* Write $\lfloor u\rfloor=u-\frac12-\psi(u)$. For an integer $X>x$, Stieltjes integration by parts gives $\sum_{x<n\le X}n^{-s}=\int_x^Xu^{-s}du-\int_x^Xu^{-s}d\psi(u)=\frac{X^{1-s}-x^{1-s}}{1-s}+\psi(x)x^{-s}+\frac12X^{-s}-s\int_x^X\psi(u)u^{-s-1}du$, since $\psi(X)=-\frac12$. By (K2), $\sum_{n\le X}n^{-s}-\frac{X^{1-s}}{1-s}\to\zeta(s)$ as $X\to\infty$, because $\lvert s\int_X^\infty\{u\}u^{-s-1}du\rvert\le\lvert s\rvert X^{-\sigma}/\sigma$. Let $X\to\infty$; the integral converges absolutely. $\square$ [Expository]

### Lemma 3 (the sawtooth and the logarithm)

**Lemma 3.** (a) For every real $u$ and $K\ge1$, $\bigl\lvert\sum_{\nu=1}^K\frac{\sin2\pi\nu u}\nu\bigr\rvert\le1+\pi$, and for $u\notin\mathbb Z$, $\psi(u)=-\sum_{\nu\ge1}\frac{\sin2\pi\nu u}{\pi\nu}$.
(b) For $0<\xi<1$, $\sum_{j\ge1}\frac{e^{2\pi ij\xi}}j=-\log(2\sin\pi\xi)+i\pi(\frac12-\xi)$.

*Proof.* (a) The bound: put $v=2\pi u$, reduced to $(0,\pi]$ by oddness and periodicity (it is trivial at $v=0$), and $m=\lfloor1/v\rfloor$. Then $\sum_{\nu\le m}\lvert\sin\nu v\rvert/\nu\le mv\le1$. For $\nu>m$, Abel's inequality with $\lvert\sum_{\nu=a}^b\sin\nu v\rvert\le1/\sin\frac v2\le\pi/v$ gives at most $\frac1{m+1}\cdot\frac\pi v<\pi$. The two identities in (a) and (b) are classical: $-\log(1-z)=\sum_{j\ge1}z^j/j$ for $\lvert z\rvert<1$, the series converges at $z=e^{2\pi i\xi}\ne1$ by Dirichlet's test, Abel's limit theorem gives (b), and the imaginary part of (b) is (a). $\square$ [Expository]

### Lemma 4 (the dual terms)

**Lemma 4.** For $0<\sigma<1$ and $\lambda>0$, $\int_0^\infty\sin(\lambda u)\,u^{-s-1}\,du=-\lambda^{s}\Gamma(-s)\sin\frac{\pi s}2$. Consequently, for every integer $\nu\ge1$,
$$\frac s{\pi\nu}\int_0^\infty\sin(2\pi\nu u)\,u^{-s-1}\,du=\chi(s)\,\nu^{s-1}.$$

*Proof.* For $0<\Re w<1$, Cauchy's theorem on the quarter annulus $\varepsilon\le\lvert z\rvert\le R$, $0\le\arg z\le\frac\pi2$, applied to $z^{w-1}e^{iz}$ gives $\int_0^\infty u^{w-1}e^{\pm iu}du=\Gamma(w)e^{\pm i\pi w/2}$ (for the minus sign use the lower quarter). The large arc contributes at most $R^{\Re w}e^{\pi\lvert\Im w\rvert/2}\cdot\pi/(2R)\to0$ by $\sin\phi\ge2\phi/\pi$, and the small arc tends to $0$ because $\Re w>0$. Hence $\int_0^\infty u^{w-1}\cos u\,du=\Gamma(w)\cos\frac{\pi w}2$. Now let $w=-s$, so $-1<\Re w<0$. Integrating by parts, with boundary terms $u^w\sin u/w$ that vanish at $0$ (since $\Re w>-1$) and at $\infty$ (since $\Re w<0$),
$$\int_0^\infty u^{w-1}\sin u\,du=-\frac1w\int_0^\infty u^{w}\cos u\,du=-\frac{\Gamma(w+1)}w\cos\frac{\pi(w+1)}2=\Gamma(w)\sin\frac{\pi w}2 .$$
With $w=-s$ and $u\mapsto\lambda u$ this is the first claim. For the second, $-s\Gamma(-s)=\Gamma(1-s)$, so the left side equals $\frac{(2\pi\nu)^s}{\pi\nu}\Gamma(1-s)\sin\frac{\pi s}2=\chi(s)\nu^{s-1}$. $\square$ [Expository]

### Lemma 5 (oscillatory integrals)

Let $F$ be real and $C^3$ and $G\ge0$ be $C^2$ on an interval $I$ with endpoints $a<b$ ($b=\infty$ allowed, with integrals over $I$ read as limits).

**Lemma 5.** (a) If $F'$ is monotone and $\lvert F'\rvert\ge m>0$ on $[a,b]$, then $\lvert\int_a^be^{iF}\rvert\le3/m$.
(b) If $F''\ge r>0$ on $[a,b]$, then $\lvert\int_a^be^{iF}\rvert\le8/\sqrt r$.
(c) If moreover $G$ is decreasing, then $\lvert\int_a^bGe^{iF}\rvert\le6G(a)/m$ under (a) and $\le16G(a)/\sqrt r$ under (b).
(d) Suppose $F'\ne0$ on $I$, put $T_1=G'/F'^2$ and $T_2=GF''/F'^3$, and let $x$ be one endpoint and $e$ the other. If $G/F'$, $T_1$ and $T_2$ tend to $0$ at $e$ and $T_1,T_2$ are monotone on $I$, then
$$\int_IGe^{iF}=\pm\frac{G(x)e^{iF(x)}}{iF'(x)}+\rho,\qquad\lvert\rho\rvert\le2\bigl(\lvert T_1(x)\rvert+\lvert T_2(x)\rvert\bigr),$$
with the sign $+$ if $x$ is the right endpoint and $-$ if it is the left endpoint. Without the monotonicity, $\lvert\rho\rvert\le\lvert T_1(x)\rvert+\lvert T_2(x)\rvert+\int_I\lvert(T_1-T_2)'\rvert$.

*Proof.* (a) $\int_a^be^{iF}=\bigl[\frac{e^{iF}}{iF'}\bigr]_a^b-\int_a^be^{iF}d\bigl(\frac1{iF'}\bigr)$. Since $1/F'$ is monotone of one sign, the total variation is $\lvert1/F'(b)-1/F'(a)\rvert\le1/m$, and the boundary terms are at most $2/m$.
(b) $F'$ increases with slope at least $r$, so $\{\lvert F'\rvert<\sqrt r\}$ is an interval of length at most $2/\sqrt r$. On it use the trivial bound; on the at most two remaining intervals use (a) with $m=\sqrt r$.
(c) Apply Bonnet's second mean value theorem to the real and imaginary parts: $\int_a^bG\cos F=G(a)\int_a^c\cos F$ for some $c\in[a,b]$, and similarly for $\sin F$. Then use (a) or (b) on $[a,c]$.
(d) Two integrations by parts give the exact identity
$$\int_IGe^{iF}=\Bigl[\frac{Ge^{iF}}{iF'}+e^{iF}(T_1-T_2)\Bigr]_{\partial I}-\int_Ie^{iF}(T_1-T_2)'\,du,$$
because $(G/F')'/F'=T_1-T_2$. The terms at $e$ vanish. A monotone function that tends to $0$ at $e$ has total variation $\lvert T_j(x)\rvert$ on $I$. $\square$ [Expository]

### Lemma 6 (a principal-value sum)

**Lemma 6.** Let $y\ge1$, $M=\lfloor y\rfloor$, and $\xi$ real. Then the symmetric limit $\Sigma'=\lim_{K\to\infty}\sum_{\lvert\nu\rvert\le K,\ \nu\notin\{0,M,M+1\}}\frac{e^{2\pi i\nu\xi}}{\nu-y}$ exists, and $\lvert\Sigma'\rvert\le7.2$.

*Proof.* Put $\vartheta=y-M\in[0,1)$ and group $\nu=M+1+j$ with $\nu=M-j$, $j\ge1$; the term $\nu=0$ ($j=M$) has to be removed again, and it equals $-1/y$. Changing from symmetric windows $\lvert\nu\rvert\le K$ to the windows $j\le J$ changes the partial sums by at most $2M$ terms of size $O(1/K)$, so it does not affect the limit. After the factor $e^{2\pi iM\xi}$, the $j$-th pair is
$$\frac{e^{2\pi i(j+1)\xi}}{j+1-\vartheta}-\frac{e^{-2\pi ij\xi}}{j+\vartheta}=\frac{e^{2\pi i(j+1)\xi}-e^{-2\pi ij\xi}}j+O_j,\qquad\lvert O_j\rvert\le\frac{1-\vartheta}{j^2}+\frac\vartheta{j^2}=\frac1{j^2}.$$
If $\xi\in\mathbb Z$ the main part vanishes. Otherwise Lemma 3(b), with $L=-\log\lvert2\sin\pi\xi\rvert+i\pi(\frac12-\{\xi\})$, gives $\sum_j\frac{e^{2\pi i(j+1)\xi}-e^{-2\pi ij\xi}}j=e^{2\pi i\xi}L-\overline L=-(e^{2\pi i\xi}-1)\log\lvert2\sin\pi\xi\rvert+i\pi(\frac12-\{\xi\})(e^{2\pi i\xi}+1)$. Since $\lvert e^{2\pi i\xi}-1\rvert=\lvert2\sin\pi\xi\rvert$ and $\lvert w\log w\rvert\le2\log2$ for $0<w\le2$, this is at most $2\log2+\pi<4.53$ in absolute value. Adding $\sum_j j^{-2}<1.65$ and $1/y\le1$ gives $7.2$. $\square$ [Expository]

## The approximate functional equation

### Theorem 1 (Hardy–Littlewood, with constants)

**Theorem 1.** Let $0<\sigma<1$, $x\ge1$, $y\ge1$ and $2\pi xy=t$, and put
$$E=\zeta(s)-\sum_{n\le x}n^{-s}-\chi(s)\sum_{n\le y}n^{s-1}.$$
(a) If $x\ge y$, then $\lvert E\rvert\le\bigl(6+\frac3{(1-\sigma)t}\bigr)x^{-\sigma}+66\,t^{1/2-\sigma}y^{\sigma-1}$.
(b) In general, $\lvert E\rvert\le\bigl(508+\frac3{(1-\sigma)t}\bigr)x^{-\sigma}+\bigl(66+\frac{24}{\sigma t}\bigr)t^{1/2-\sigma}y^{\sigma-1}$. In particular $E=O(x^{-\sigma})+O(t^{1/2-\sigma}y^{\sigma-1})$ uniformly for $\sigma$ in any closed subinterval of $(0,1)$.

Hardy and Littlewood state this for $-\frac12\le\sigma\le\frac32$ and $x,y>A$, with constants depending only on $A$ [HardyLittlewood1929, Theorem I, p. 82]; their first version has $\sum_{n<x}$, $\sum_{n<y}$ [HardyLittlewood1923, Theorem A, p. 39]. The proof below is a self-contained route through the Fourier series of $\psi$ and does not follow their paper.

*Proof of (a).* Let $M=\lfloor y\rfloor\ge1$. Write $G(u)=u^{-\sigma}$ and, for $\varepsilon=\pm1$, $F_\varepsilon(u)=2\pi\varepsilon\nu u-t\log u$, so that $2\cos(2\pi\nu u)u^{-s}=G(e^{iF_+}+e^{iF_-})$, $F_\varepsilon'(u)=2\pi\varepsilon\nu-t/u$, $F_\varepsilon''(u)=t/u^2$ and $F_\varepsilon'(x)=2\pi(\varepsilon\nu-y)$.

*Step 1: Fourier expansion.* By Lemma 3(a) the partial sums of $-\sum_\nu\frac{\sin2\pi\nu u}{\pi\nu}$ are bounded by $(1+\pi)/\pi$ and converge to $\psi(u)$ off $\mathbb Z$. Dominated convergence on $[x,\infty)$ with the majorant $\lvert s\rvert u^{-\sigma-1}$ and Lemma 2 give
$$\zeta(s)=\sum_{n\le x}n^{-s}-\frac{x^{1-s}}{1-s}+\psi(x)x^{-s}+\sum_{\nu\ge1}\frac s{\pi\nu}\int_x^\infty\sin(2\pi\nu u)u^{-s-1}du .$$

*Step 2: the dual sum.* For $\nu\le M$ write $\int_x^\infty=\int_0^\infty-\int_0^x$; both converge because $\lvert\sin(2\pi\nu u)u^{-s-1}\rvert\le2\pi\nu u^{-\sigma}$ near $0$. By Lemma 4 the parts $\int_0^\infty$ add up to $\chi(s)\sum_{\nu\le M}\nu^{s-1}=\chi(s)\sum_{n\le y}n^{s-1}$.

*Step 3: one integration by parts.* Since $su^{-s-1}=-(u^{-s})'$ and $\sin(2\pi\nu u)u^{-s}\to0$ at $0$ and at $\infty$,
$$-\frac s{\pi\nu}\int_0^x\sin(2\pi\nu u)u^{-s-1}du=\frac{\sin2\pi\nu x}{\pi\nu}x^{-s}+c_\nu,\qquad\frac s{\pi\nu}\int_x^\infty\sin(2\pi\nu u)u^{-s-1}du=\frac{\sin2\pi\nu x}{\pi\nu}x^{-s}+c_\nu,$$
with $c_\nu=-2\int_0^x\cos(2\pi\nu u)u^{-s}du$ for $\nu\le M$ and $c_\nu=2\int_x^\infty\cos(2\pi\nu u)u^{-s}du$ for $\nu>M$. By Lemma 3(a), $\sum_\nu\frac{\sin2\pi\nu x}{\pi\nu}$ equals $-\psi(x)$ if $x\notin\mathbb Z$ and $0$ if $x\in\mathbb Z$. So the boundary terms cancel $\psi(x)x^{-s}$ up to at most $\frac12x^{-\sigma}$, and
$$E=-\frac{x^{1-s}}{1-s}+\eta+\sum_{\nu\ge1}c_\nu,\qquad\lvert\eta\rvert\le\tfrac12x^{-\sigma},$$
where the series converges as a difference of convergent series. Also $\lvert x^{1-s}/(1-s)\rvert\le x^{1-\sigma}/t=x^{-\sigma}/(2\pi y)\le0.16x^{-\sigma}$.

*Step 4: splitting $c_\nu$.* Write $c_\nu=c_{\nu,+}+c_{\nu,-}$, where $c_{\nu,\varepsilon}=-\int_0^xGe^{iF_\varepsilon}$ for $\nu\le M$ and $c_{\nu,\varepsilon}=\int_x^\infty Ge^{iF_\varepsilon}$ for $\nu>M$. Call $(M,+)$ and $(M+1,+)$ *resonant*: these are the only pairs for which $F_\varepsilon'$ can be small near $x$. For every other pair apply Lemma 5(d) with $x$ as the finite endpoint. On $(0,x]$, $G/F'\sim-u^{1-\sigma}/t\to0$ at $0$; on $[x,\infty)$, $G/F'\to0$ at $\infty$. With the sign conventions of Lemma 5(d), both ranges give the same leading term,
$$c_{\nu,\varepsilon}=b_{\nu,\varepsilon}+\rho_{\nu,\varepsilon},\qquad b_{\nu,\varepsilon}=-\frac{G(x)e^{iF_\varepsilon(x)}}{iF_\varepsilon'(x)}=-\frac{x^{-s}}{2\pi i}\cdot\frac{e^{2\pi i\varepsilon\nu x}}{\varepsilon\nu-y}.$$

*Step 5: the leading terms.* Map $(\nu,-)$ to the integer $-\nu$. Then $\sum b_{\nu,\varepsilon}$, taken over $\nu\le K$, is $-\frac{x^{-s}}{2\pi i}$ times the symmetric partial sum of Lemma 6. Since $\sum_\nu c_\nu$ converges and $\sum\rho_{\nu,\varepsilon}$ converges absolutely (Steps 6–7), $\sum b$ converges to $-\frac{x^{-s}}{2\pi i}\Sigma'$, and $\lvert\sum b\rvert\le7.2x^{-\sigma}/(2\pi)<1.15x^{-\sigma}$.

*Step 6: the remainders for $\varepsilon=+$.* Let $k=\lvert\nu-y\rvert$; for nonresonant $\nu$, $k\ge1$. If $\nu\ge M+2$, on $[x,\infty)$ we have $F'>0$ increasing, so $\lvert T_1\rvert=\sigma u^{-\sigma-1}/F'^2$ and $T_2=tu^{-\sigma-2}/F'^3$ are decreasing and tend to $0$. If $\nu\le M-1$, on $(0,x]$ we have $\lvert T_1\rvert=\sigma u^{1-\sigma}/(t-2\pi\nu u)^2$ and $\lvert T_2\rvert=tu^{1-\sigma}/(t-2\pi\nu u)^3$, both increasing from $0$, since $t-2\pi\nu u\ge2\pi x(y-\nu)>0$. Lemma 5(d) gives $\lvert\rho_{\nu,+}\rvert\le2x^{-\sigma-1}\bigl(\frac\sigma{4\pi^2k^2}+\frac y{4\pi^2k^3}\bigr)$, using $t/x=2\pi y$. On each side of $y$ the values of $k$ are at least $1,2,3,\ldots$, so the sum over $\nu$ is at most $x^{-\sigma-1}\bigl(\frac{\sigma\zeta(2)}{\pi^2}+\frac{\zeta(3)}{\pi^2}y\bigr)\le x^{-\sigma-1}(0.17+0.122y)\le0.3x^{-\sigma}$, because $1\le y\le x$.

*Step 7: the remainders for $\varepsilon=-$.* Here $\lvert F'\rvert=2\pi\nu+t/u\ge\max(2\pi\nu,t/u)$, and we use the second form of Lemma 5(d). Differentiating, $(T_1-T_2)'=G''/F'^2-3G'F''/F'^3-GF'''/F'^3+3GF''^2/F'^4$, so $\lvert(T_1-T_2)'\rvert\le5u^{-\sigma-2}\sum_{j=0}^2(t/u)^j\lvert F'\rvert^{-2-j}\le15u^{-\sigma-2}\lvert F'\rvert^{-2}$. For $\nu>M$ on $[x,\infty)$ this gives $\lvert\rho_{\nu,-}\rvert\le\frac{2x^{-\sigma-1}}{(2\pi\nu)^2}+\frac{15x^{-\sigma-1}}{(1+\sigma)(2\pi\nu)^2}\le\frac{0.44x^{-\sigma-1}}{\nu^2}$, and in total at most $0.73x^{-\sigma}$. For $\nu\le M$ on $(0,x]$, use $\lvert F'\rvert\ge t/u$ in the integral and $\lvert F'(x)\rvert\ge2\pi y$ at $x$. This gives $\lvert\rho_{\nu,-}\rvert\le\frac{15x^{1-\sigma}}{(1-\sigma)t^2}+\frac{x^{-\sigma-1}}{2\pi^2y^2}$, and summing over $\nu\le y$ gives at most $x^{-\sigma}\bigl(\frac{2.4}{(1-\sigma)t}+\frac{0.32}t\bigr)$.

*Step 8: the resonant pairs.* For $(M,+)$ on $(0,x/2]$, $F'<0$ and $\lvert G/F'\rvert=u^{1-\sigma}/(t-2\pi Mu)$ is increasing, so one integration by parts gives at most $2(x/2)^{1-\sigma}/(t-\pi Mx)\le4x^{1-\sigma}/t$, using $\pi Mx\le\pi xy=t/2$. On $[x/2,x]$, $F''\ge t/x^2$, and Lemma 5(c) gives at most $16(x/2)^{-\sigma}x/\sqrt t\le32x^{1-\sigma}/\sqrt t$. For $(M+1,+)$ on $[x,2x]$, $F''\ge t/(4x^2)$ gives at most $32x^{1-\sigma}/\sqrt t$. On $[2x,\infty)$, $F'\ge2\pi(M+1)-\pi y\ge\pi y$ is increasing, and Lemma 5(c) gives at most $6x^{-\sigma}/(\pi y)\le2x^{-\sigma}$. Since $x^{1-\sigma}/\sqrt t=(2\pi)^{\sigma-1}t^{1/2-\sigma}y^{\sigma-1}$, the resonant pairs contribute at most $66\,t^{1/2-\sigma}y^{\sigma-1}+2x^{-\sigma}$ (using $4/\sqrt t<2$).

*Total.* $0.16+0.5+1.15+0.3+0.73+0.06+2<6$, with the term $\frac{2.4}{(1-\sigma)t}$ kept separately. This proves (a).

*Proof of (b).* If $x<y$, apply (a) at $s'=1-\sigma+it$ with the roles of $x$ and $y$ exchanged; this is allowed since $0<1-\sigma<1$ and $y>x\ge1$. Take complex conjugates: $\overline{\zeta(s')}=\zeta(1-s)$, $\overline{n^{-s'}}=n^{s-1}$, $\overline{n^{s'-1}}=n^{-s}$ and $\overline{\chi(s')}=\chi(1-s)$ by (K4) and Lemma 1(b). So $\zeta(1-s)=\sum_{n\le y}n^{s-1}+\chi(1-s)\sum_{n\le x}n^{-s}+\overline{E'}$ with $\lvert E'\rvert\le(6+\frac3{\sigma t})y^{\sigma-1}+66\,t^{\sigma-1/2}x^{-\sigma}$. Multiply by $\chi(s)$ and use Lemma 1(a), (b): $E=\chi(s)\overline{E'}$. By Lemma 1(d) and $(2\pi)^{\sigma-1/2}\le\sqrt{2\pi}$, $\lvert E\rvert\le7.7(6+\frac3{\sigma t})t^{1/2-\sigma}y^{\sigma-1}+3.07\cdot66\sqrt{2\pi}\,x^{-\sigma}$. Combine with (a). $\square$ [Expository]

## The Riemann–Siegel formula

### Theorem 2 (the main term)

**Theorem 2.** For $t\ge2\pi$, with $N=\lfloor\sqrt{t/2\pi}\rfloor$,
$$Z(t)=2\sum_{n\le N}\frac{\cos(\theta(t)-t\log n)}{\sqrt n}+R(t),\qquad R(t)\in\mathbb R,\quad\lvert R(t)\rvert\le73\Bigl(\frac t{2\pi}\Bigr)^{-1/4}.$$

*Proof.* Apply Theorem 1(a) with $\sigma=\frac12$ and $x=y=a=\sqrt{t/2\pi}\ge1$: $\zeta(\frac12+it)=\sum_{n\le N}n^{-1/2-it}+\chi(\frac12+it)\sum_{n\le N}n^{-1/2+it}+E$ with $\lvert E\rvert\le(6+\frac6t)a^{-1/2}+66a^{-1/2}\le73a^{-1/2}$. Multiply by $e^{i\theta(t)}$ and use $\chi(\frac12+it)=e^{-2i\theta(t)}$ (Lemma 1(c)): $e^{i\theta}n^{-1/2-it}+e^{-i\theta}n^{-1/2+it}=2n^{-1/2}\cos(\theta-t\log n)$. So $R=e^{i\theta}E$ has $\lvert R\rvert=\lvert E\rvert$, and it is real because $Z$ and the sum are. $\square$ [Expository]

The cost is the point: Theorem 2 needs $\sqrt{t/2\pi}$ terms, about $13$ at $t=1000$, against about $t/\pi$ for Euler–Maclaurin. Siegel's form of the formula is eq. (44)–(45) [Siegel1932, GA p. 290]; he notes that "one essentially finds the above in Riemann" and that the new contribution is the remainder estimate. The bound $O(t^{-1/4})$ for $R$ itself is (62) on GA p. 296.

### Proposition 3 (the correction term absorbs the jumps of the main sum)

The main sum jumps whenever $N=\lfloor\sqrt{t/2\pi}\rfloor$ does, while $Z$ is continuous. So $R$ must jump by exactly the opposite amount, and any correction term has to reproduce that jump.

**Proposition 3.** Let $N\ge1$, $t_*=2\pi(N+1)^2$, $M(t)$ the main sum of Theorem 2 and $C(t)=(-1)^{\lfloor a\rfloor-1}a^{-1/2}\Psi(a-\lfloor a\rfloor)$ with $a=\sqrt{t/2\pi}$. Then
$$M(t_*+)-M(t_*-)=2(-1)^{N+1}(N+1)^{-1/2}\cos\bigl(\tfrac\pi8-E(t_*)\bigr),\qquad C(t_*+)-C(t_*-)=2(-1)^{N}(N+1)^{-1/2}\cos\tfrac\pi8,$$
so the jump of $M$ has absolute value at least $1.79(N+1)^{-1/2}$, while the jump of $M+C$ is at most $\frac{11}8(N+1)^{-1/2}/t_*$. In particular, if $R(t)=(-1)^{N-1}a^{-1/2}F(p)+o(t^{-1/4})$ with $F$ continuous on $[0,1]$, then $F(0)+F(1)=2\cos\frac\pi8$; the function $\Psi$ has $\Psi(0)=\Psi(1)=\cos\frac\pi8$.

*Proof.* As $t$ crosses $t_*$ the term $n=N+1$ enters the sum, so $M$ jumps by $2(N+1)^{-1/2}\cos(\theta(t_*)-t_*\log(N+1))$. Since $t_*\log(N+1)=\frac{t_*}2\log\frac{t_*}{2\pi}$, (K3) gives $\theta(t_*)-t_*\log(N+1)=-\pi(N+1)^2-\frac\pi8+E(t_*)$, and $(N+1)^2\equiv N+1\pmod2$. For $C$: $a^{-1/2}=(N+1)^{-1/2}$ at $t_*$, $\lfloor a\rfloor$ changes from $N$ to $N+1$, $p$ changes from $1^-$ to $0$, and $\Psi(0)=\Psi(1)=\cos(-\frac\pi8)$. The sum of the two jumps is $2(-1)^{N+1}(N+1)^{-1/2}(\cos(\frac\pi8-E)-\cos\frac\pi8)$, of absolute value at most $2(N+1)^{-1/2}\lvert E(t_*)\rvert$. For the last claim, $Z$ is continuous, so $R$ jumps by $-(M(t_*+)-M(t_*-))=2(-1)^N(N+1)^{-1/2}\cos(\frac\pi8-E)$. The assumed form jumps by $(-1)^N(N+1)^{-1/2}(F(0)+F(1))+o((N+1)^{-1/2})$. Compare and let $N\to\infty$. $\square$ [Expository]

The script checks this at $N=3,\ldots,13$: the jump of $M$ is at least $1.8478(N+1)^{-1/2}$, and the jump of $M+C$ is at most $0.012$ times the bound. [Checked]

### Theorem 4 (the first correction and Gabcke's bound)

**Theorem 4** [Paper]. For $t\ge200$,
$$\Bigl\lvert R(t)-(-1)^{N-1}\Bigl(\frac t{2\pi}\Bigr)^{-1/4}\Psi(p)\Bigr\rvert<0.127\,t^{-3/4}.$$

This is Gabcke's Satz 3.2.2(b): $\lvert R_0(t)\rvert<0.127\,t^{-3/4}$ for $t\ge200$, where his $R_0$ is $Z$ minus the main sum minus $(-1)^{N-1}a^{-1/2}C_0(z)$ with $z=1-2p$ and $C_0(z)=\cos(\frac\pi2(z^2+\frac34))/\cos(\pi z)$ [Gabcke1979, (3.26) p. 53, Satz 3.2.2 pp. 54–55]. Substituting $z=1-2p$ gives $\frac\pi2(z^2+\frac34)=2\pi(p^2-p-\frac1{16})+\pi$ and $\cos\pi z=-\cos2\pi p$, so $C_0(1-2p)=\Psi(p)$. Part (a) of the same Satz gives $0.47\,t^{-3/4}$ without power series, and Gabcke says that for $K\le4$ his constants are optimal. Siegel writes the expansion as $R\sim C_0+C_1t^{-1/2}+C_2t^{-1}+\cdots$ with $C_0=F(\delta)$, $F(x)=\cos(x^2+\frac{3\pi}8)/\cos(\sqrt{2\pi}x)$, $\delta=\sqrt t-(m+\frac12)\sqrt{2\pi}$ [Siegel1932, (44)–(45), GA p. 290]; this is the same function in another variable. The proof, a saddle-point analysis of Riemann's contour integral, is not reproduced here. The page uses Theorem 4 only in Example 2 and the anti-controls, never in the certificate. Proposition 3 explains the boundary values of $\Psi$, and Example 2 checks the constant on a grid. [Paper], [Checked]

## Turing's method

### Theorem 5 (Turing's criterion)

**Theorem 5.** Let $g_n>168\pi$, $K\ge1$, and let $t_n=g_n<t_{n+1}<\cdots<t_{n+K}$ satisfy $(-1)^mZ(t_m)>0$ for $n\le m\le n+K$. Put $L=t_{n+K}-g_n$, $A=2.067+0.059\log t_{n+K}$ and
$$J=\sum_{m=n}^{n+K-1}\int_{t_m}^{t_{m+1}}\Bigl(\frac{\theta(t)-\theta(g_n)}\pi-(m-n)\Bigr)dt .$$
If $A+J<L$, then $N(g_n)\le n+1$.

*Proof.* For $n\le j<n+K$, $Z(t_j)$ and $Z(t_{j+1})$ have opposite signs, so $\zeta$ has a zero $\frac12+i\gamma$ with $t_j<\gamma<t_{j+1}$ (K1). Hence, for $t\in[t_m,t_{m+1})$, at least $m-n$ ordinates lie in $[g_n,t)$, and $N(t)\ge N(g_n)+m-n$. Since $\theta(g_n)=n\pi$,
$$S(t)=N(t)-\frac{\theta(t)}\pi-1\ge S(g_n)+(m-n)-\frac{\theta(t)-\theta(g_n)}\pi .$$
Integrating over $[g_n,t_{n+K}]$ gives $\int_{g_n}^{t_{n+K}}S\ge L\,S(g_n)-J$. By (K6) the integral is at most $A$, so $S(g_n)\le(A+J)/L<1$. But $S(g_n)=N(g_n)-n-1$ is an integer, so $S(g_n)\le0$. $\square$ [Expository, given (K6)]

If all $t_m$ are Gram points, the integrand runs from $0$ to $1$ on each Gram interval and $J\approx L/2$. The condition becomes roughly $L>2A$: a stretch of about $2A\approx5$ in $t$, which is four or five Gram intervals near $t=1000$. Brent's form of the criterion counts Gram blocks satisfying Rosser's rule instead [Brent1979, Theorem 3.2, pp. 1364–1365], and Trudgian's constants reduce the number of blocks needed [Trudgian2011, Theorem 2.1 and Corollary 2.3, pp. 2261–2262]. Choosing points $t_m$ inside a block, as above, is equivalent and makes the integrality step explicit.

**Computing $J$ rigorously.** On $[t_m,t_{m+1}]\subset[8,\infty)$ the integrand is increasing because $\theta$ is (K1). So a right-endpoint Riemann sum on any subdivision is an upper bound for $J$, and an upper bound is all that Theorem 5 needs.

### Corollary 6 (zeros counted by sign changes)

**Corollary 6.** Suppose in addition that $Z$ has at least $n+1$ sign changes in $(0,g_n)$, that is, there are points $0<u_0<u_1<\cdots<u_{n+1}<g_n$ with $Z(u_i)Z(u_{i+1})<0$. Then $N(g_n)=n+1$, every nontrivial zero with $0<\gamma<g_n$ is simple and lies on the critical line, and each interval $(u_i,u_{i+1})$ contains exactly one of them.

*Proof.* Each $(u_i,u_{i+1})$ contains a zero of $Z$ of odd order, so the $n+1$ disjoint intervals carry total multiplicity at least $n+1$, and Theorem 5 gives at most $n+1$. Equality leaves no room for a second zero in any interval, for a multiple zero, or for a zero off the line. $\square$ [Expository]

### Theorem 7 (a certificate at height 1000)

**Theorem 7** [Checked]. The $649$ nontrivial zeros of $\zeta$ with $0<\gamma<g_{648}=1000.4756$ are simple and lie on the critical line. In particular $N(1000)=649$, and $N(1000)$ equals the number of sign changes of $Z$ on $(0,1000)$.

*Certificate.* `check.py` computes $g_{-1},\ldots,g_{662}$ by bisection on $\theta$ and certifies the sign of $Z$ at each of them. It refines each of the 23 Gram blocks of length $2$ below $g_{662}$ on a grid of step $0.01$ (6252 certified samples), and every block satisfies Rosser's rule. The certified samples show $649$ sign changes in $(g_{-1},g_{648}]$. For Theorem 5 at $n=648$ it uses $K=8$ points: $g_{648},\ldots,g_{653}$, the point $1008.0078$ (where $Z>0$, between the two zeros in $[g_{653},g_{655})$), $g_{655}$ and $g_{656}$. A right-endpoint sum with step $0.001$ gives $J\le5.0582$, with $A=2.4752$ and $L=9.9040$, so $(A+J)/L=0.7606<1$. Corollary 6 applies with $n=648$. Finally $Z(1000)=0.997795$ is certified, and the samples below $1000$ show $649$ sign changes, so no zero lies in $[1000,g_{648})$. [Checked]

*Comparison.* Odlyzko's table gives $N(1000)=649$ and $\gamma_{649}=999.7916$, $\gamma_{650}=1001.3495$ [Community]. With (K3), $\theta(1000)/\pi+1=648.616242$, and the smooth term $\frac T{2\pi}\log\frac T{2\pi e}+\frac78$ of the Riemann–von Mangoldt formula is $648.616235$. So $S(1000)=0.383758$.

The status of the certificate is a [Checked] computation. Theorem 5 and Corollary 6 are proofs, (K6) is a published bound [Paper], and the signs are computed in double precision. Each Euler–Maclaurin value carries the rigorous truncation bound of Lemma 8, below $10^{-12}$ here. Floating-point rounding is covered only by the a-posteriori allowance $10^{-9}$, not by interval arithmetic. The smallest certified $\lvert Z\rvert$ among the 6910 samples up to $1011$ is $4.45\cdot10^{-5}$, far above that allowance.

### Lemma 8 (Euler–Maclaurin with a remainder bound)

**Lemma 8.** For integers $N\ge1$, $m\ge0$ and $\sigma>-2m$, $s\ne1$,
$$\zeta(s)=\sum_{n<N}n^{-s}+\frac{N^{1-s}}{s-1}+\frac{N^{-s}}2+\sum_{k=1}^m\frac{B_{2k}}{(2k)!}\,s(s+1)\cdots(s+2k-2)\,N^{-s-2k+1}+R_{m,N}(s),$$
$$\lvert R_{m,N}(s)\rvert\le\frac{2\zeta(2m+1)\,\lvert s(s+1)\cdots(s+2m)\rvert}{(2\pi)^{2m+1}(\sigma+2m)\,N^{\sigma+2m}}.$$

*Proof sketch.* Repeated integration by parts in (K2), with the periodic Bernoulli functions $\overline B_k$ in place of $\{u\}-\frac12$, gives the formula with $R_{m,N}(s)=-\frac{s(s+1)\cdots(s+2m)}{(2m+1)!}\int_N^\infty\overline B_{2m+1}(u)u^{-s-2m-1}du$, first for $\sigma>1$ and then by analytic continuation. The Fourier series $\overline B_k(u)=-k!\sum_{\nu\ne0}e^{2\pi i\nu u}/(2\pi i\nu)^k$ gives $\lvert\overline B_{2m+1}\rvert\le2(2m+1)!\,\zeta(2m+1)/(2\pi)^{2m+1}$. [Expository]

The script uses $m=20$ and $N=\lfloor(t+41)/\pi\rfloor+1$, so the bound is below $10^{-12}$ for $t\le1100$. Its values agree with Theorem 2 plus the $C_0$ term within Gabcke's bound at every grid point (Example 2).

## Anti-controls: how sign changes are lost

Each anti-control keeps all but one ingredient of the certificate. All numbers are from `check.py`. [Checked]

1. **Sampling too coarse.** Using only the Gram points, $Z$ shows $605$ sign changes in $(g_{-1},g_{648}]$, two fewer for each of the 22 bad Gram points. Turing's bound still says $N(g_{648})\le649$, so the certificate does not close: $605<649$. It does not give a wrong answer, it gives none. This is how Turing's method detects missed zeros, and it is why Gram blocks must be refined.
2. **Riemann–Siegel sum cut too short.** On a grid of step $0.02$ on $[10,1000]$, $Z$ has $649$ sign changes. Dropping the $C_0$ term leaves $641$, and dropping in addition the last term of the main sum leaves $613$. A concrete instance: on $[g_{210},g_{211}]=[414.1019,415.6015]$, $Z$ has the two zeros $415.0188$ and $415.4552$ with $\min Z=-0.1962$, while the main sum without $C_0$ stays positive (minimum $0.0352$). At the minimum $t=415.2459$ the omitted term $(-1)^{N-1}(t/2\pi)^{-1/4}\Psi(p)$ equals $-0.2312$, with $(t/2\pi)^{-1/4}=0.3507$: a correction of the size allowed by Theorem 2 is larger than the depth of the dip. Gabcke makes the same point near $t=221.08$, where the main sum alone has a pair of complex zeros instead of two close real zeros of $Z$ [Gabcke1979, footnote 9, p. 5].
3. **Turing window too short.** At $n=648$ with Gram points only, $(A+J)/L=2.498,\ 1.499,\ 1.166$ for $K=1,2,3$, so Theorem 5 gives nothing. $K=4$ is borderline ($0.99992$), and $K=5,\ldots,8$ succeed ($0.900$ to $0.761$). The constant $A$ is the price of not knowing $S$: the window must be long enough that the average $\frac12$ of $\theta/\pi-m$ beats $A/L$.

## Remarks

**Large-scale verification.** Odlyzko and Schönhage showed that $\zeta(\sigma+it)$ can be computed at the roughly $T^{1/2}$ points of $[T,T+T^{1/2}]$ needed for Gram-block checks in average time $O(T^{\varepsilon})$ each, after a precomputation of $O(T^{1/2+\varepsilon})$ operations [OdlyzkoSchoenhage1988, Theorem 1.1, p. 799] [Paper]. Platt and Trudgian verified with interval arithmetic and a variant of Turing's method that the Riemann hypothesis holds up to height $3\,000\,175\,332\,800$: the lowest $12\,363\,153\,437\,138$ nontrivial zeros have real part $\frac12$ [PlattTrudgian2021, Theorem 1, arXiv p. 2] [Paper]. Neither result is reproduced or used here.

**The constants of $\int S$.** Turing's constants were $(2.07,0.128)$ with $t_1>168\pi$. Lehman's corrected bound is quoted by Brent as $\lvert\int_u^vS\rvert<0.114\log v+1.71$ [Brent1979, Theorem 3.1, p. 1364] and by Trudgian with $1.7$ [Trudgian2011, p. 2261]. Trudgian's $(2.067,0.059)$ is used here because it is the smallest of the three at height $1000$. We did not read Turing's or Lehman's papers; their constants are taken from these two accounts.

**What the approximate functional equation does not give.** Theorem 1 at $\sigma=\frac12$ gives $\zeta(\frac12+it)=O(t^{1/4})$ only through the trivial bound of the two sums. Better bounds need cancellation in $\sum n^{-1/2-it}$, which is the subject of the van der Corput method, a separate component.

**Sources not read.** Titchmarsh's book (1951; 2nd ed. 1986) and Edwards' book (1974) have no open copy that we could find. Their proofs of the approximate functional equation, of the Riemann–Siegel formula and of Backlund's Euler–Maclaurin bound are not cited by page. Gabcke's thesis was read in the re-typeset 2015 eDiss edition; its page numbers may differ from the 1979 typescript.

## Relation to Chapter 3 and to the archive

**Chapter 3.** The [Landau-window criterion](03-landau-window-criterion.md#345-the-landau-window-criterion-landau_window-lemmal-zerofree_of_rpow_window) produces statements "no zero with $\Re s>\theta$". The [Hardy page](03-hardy-critical-line.md#relation-to-chapter-3-and-to-the-archive) shows that $\theta=\frac12$ cannot be lowered. Theorem 7 is the finite-height complement: for $0<\gamma<1000.47$ there is no zero off the line at all.

**The archive.** The A2 archive contains no numerical evaluation of $\zeta$ and no Hardy function. A search of `src/Formalism` and `src/Development` for `riemannSiegel`, `riemann_siegel`, `hardyZ`, `HardyZ`, `Turing`, `approx_functional`, `ZFunction`, `criticalLine` and `zetaEval` found nothing. The names `gram_point` and `zeta_eval` occur, but they are a Gram-matrix lemma (`zero_of_gram_point_exists`, `TermTiesEmptyOfLargeIndex.lean:589`, and its consumers) and a divisor-measure lemma (`ExistsLinearLift.lean:20`), unrelated to $\zeta$. The pinned Mathlib has no Riemann–Siegel formula or Gram points. The zero counts that the archive does have are asymptotic. The statements below were read locally (R2); paths are relative to `src/Formalism/GL3MeanSquares/GenusMeanAsymptotics/JacobiCharacterSums/`.

| Archive declaration | Content | Relation to this page |
|---|---|---|
| `Count0` (`PNTDensSt.lean:97–102`), produced by `zero_count_first` (`ZeroCountFirst.lean:90`) | there are $C$, $q_0$ such that for $M\ge3$, $T\ge2$, $\sigma\ge\frac34$ and $q_0\le\lceil MT\rceil$, every finite set of zeros of $L(s,\chi_0\bmod M)$ with $\sigma\le\Re\rho<1$, $\lvert\gamma\rvert\le T$, pairwise $1$-separated in height, has at most $C(MT)^{24(1-\sigma)}\log^{10}(MT)$ elements | For $\Re\rho>0$ these are zeros of $\zeta$. Theorem 7 and conjugate symmetry show that the sets in `Count0` are empty when $T\le1000$. This changes no constant: $C$ and $q_0$ are existential and large heights are assumed. |
| `Detect0` (`PNTDensSt.lean:82–88`), produced by `zero_detection_first` (`OneSubTwoCpowLower.lean:59`) | each such zero with $\Re\rho\ge\frac34$ makes one of $O(\log(MT))$ dyadic Dirichlet polynomial blocks `blkD` large | A detection device, the opposite of a sign-change count: it bounds the number of zeros off the line from above and never locates a zero |
| `Count1` (`PNTDensSt.lean:90–95`), `zero_count_second` (`SecondBlockCount.lean:87`); `log_density_bound` (`PNTDens.lean:19`) | the same for nontrivial characters; combined into `LogDensityM` | Not affected |

`zero_count_first` proves `Count0` by splitting the zeros among the blocks of `Detect0` and counting each block with `count_block0` (`ZeroCountFirst.lean:13–88`). The archive's density estimates start at $\sigma\ge\frac34$, so they never see the critical line. The main theorems of this page have no archive counterpart [Open], and nothing here changes the status of an archive declaration or adds an RH dependency edge.

## Sources and reading boundary

| Statement on this page | Source | Status |
|---|---|---|
| Lemma 1 | (K4), (K5), (K1) | [Expository]; inputs [Lean], [Expository] |
| Lemma 2 | (K2) | [Expository] |
| Lemmas 3–6 | proofs here; classical Fourier series in Lemma 3 | [Expository] |
| Theorem 1 | Lemmas 1–6; statement [HardyLittlewood1929, Theorem I, p. 82], [HardyLittlewood1923, Theorem A, p. 39] | [Expository], statement [Paper] |
| Theorem 2, Proposition 3 | Theorem 1, Lemma 1, (K3); [Siegel1932, (44)–(45), (62), GA pp. 290, 296] | [Expository] |
| Theorem 4 | [Gabcke1979, Satz 3.2.2, pp. 54–55]; [Siegel1932, GA p. 290] | [Paper], [Checked] |
| Theorem 5, Corollary 6 | (K1), (K3), (K6) = [Trudgian2011, Theorem 2.2, p. 2261]; [Brent1979, §3, pp. 1364–1365] | [Expository] given [Paper] |
| Theorem 7, Examples, anti-controls | `check.py` (44 assertions); Lemma 8; Odlyzko's table for comparison | [Checked], [Community] data |
| Lemma 8 | (K2); periodic Bernoulli functions | [Expository], sketch |
| Remarks | [OdlyzkoSchoenhage1988, Theorem 1.1, p. 799]; [PlattTrudgian2021, Theorem 1]; [Brent1979, Theorem 3.1]; Turing 1953 and Lehman 1970 metadata only | [Paper] |
| `Count0`, `Count1`, `Detect0`, `zero_count_first`, `zero_count_second`, `log_density_bound` | archive A2 | [Lean], statements read (R2) |

Bibliographic details, retrieval dates and hashes are in the [source register](../sources/SOURCES.md#ch03-riemann-siegel-turing-sources).

**Reading boundary.** The proofs of Lemmas 1–6, Theorems 1, 2 and 5, Proposition 3 and Corollary 6 are complete given (K1)–(K6). Lemma 8 is sketched. Theorem 4 is quoted, not proved. Theorem 7 is a computation whose rounding control is a-posteriori. We did not re-read the proofs behind (K1)–(K5); they carry the statuses of the pages and files cited.
