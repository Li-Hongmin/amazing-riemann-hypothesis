# 15.4.3.22 Haar approximate identities and simultaneous L¹ and L² approximation

<a id="haar-approximate-identities"></a>

A half-density turns the positive real norm coordinate into a function of a logarithmic variable. In Chapter 14, the integral transform uses the $L^1$ norm in that variable, while the extended transform uses the $L^2$ norm. A single approximation must control both norms so that its transforms have a common limit. On a Haar group the estimate comes from averaging translations. At a jump, small norm error can coexist with a large pointwise error. [Mellin–Plancherel in §14.4.2.6](14-masullos-trace-formula-route.md#mellinplancherel-on-the-positive-multiplicative-group) · [Half-density normalization in §15.4.3.1](15-two-proofs-side-by-side.md#15431-half-densities-the-modulus-the-multiplicative-haar-measure-and-the-diagonal-weight)

## An interval and an exponential

**Example 1 (an interval boundary).** Use Lebesgue measure on $\mathbb R$. For $f=\mathbf 1_{[0,1]}$ and $b_\epsilon=(2\epsilon)^{-1}\mathbf 1_{[-\epsilon,\epsilon]}$, where $0<\epsilon\le 1/2$, the value of $b_\epsilon*f$ at $x$ is the length of $[x-\epsilon,x+\epsilon]\cap[0,1]$ divided by $2\epsilon$. The difference is confined to strips of width $2\epsilon$ at the two boundaries. Each strip has two sides. On each side, at distance $r\in(0,\epsilon)$ from the boundary, the absolute error is $(\epsilon-r)/(2\epsilon)$. Integrating the $p$th power on the four sides gives
$$
 \|b_\epsilon*f-f\|_p^p=\frac{4\epsilon}{2^p(p+1)}
 \quad(1\le p<\infty).
$$
The $L^1$ error is $\epsilon$, the $L^2$ error is $\sqrt{\epsilon/3}$, and the essential supremum error is $1/2$ for every $\epsilon$.

**Example 2 (an input and a kernel with tails).** Put $f(x)=e^{-|x|}$ and $k_\epsilon(y)=(2\epsilon)^{-1}e^{-|y|/\epsilon}$. These have noncompact support and $\|f\|_p=(2/p)^{1/p}$. The kernel's mass is one, its tail outside $(-r,r)$ is $e^{-r/\epsilon}$, and integration by parts gives first absolute moment $\epsilon$. The function $f$ is absolutely continuous on bounded intervals and $|f'|=f$ a.e. Integrating the derivative over an interval of length $|y|$, followed by integral Minkowski and translation invariance, gives $\|f(\cdot-y)-f\|_p\le |y|(2/p)^{1/p}$. The averaging estimate below then gives
$$
 \|k_\epsilon*f-f\|_1\le 2\epsilon,\qquad
 \|k_\epsilon*f-f\|_2\le \epsilon.
$$
At $x=0$, integrating the two exponentials on each half-line gives the value $(1+\epsilon)^{-1}$, with error $\epsilon/(1+\epsilon)$ there.

## Concentration and the Bochner average

**Definition.** Let $G$ be a second-countable locally compact Hausdorff abelian group with identity $e$ and fixed nonzero Radon Haar measure $m$. Use its Borel measure and a.e. classes, with the completion allowed for representatives. Let $B$ be a real or complex Banach space. For $1\le p<\infty$, let $L^p(G,m;B)$ consist of a.e. strongly measurable functions of finite $p$-norm, modulo null equality. Write $\tau_y f=[x\mapsto f(y^{-1}x)]$. A concentrating family is a net $(\kappa_i)$ of nonnegative scalar functions in $L^1(G,m)$ with
$$
 \int_G\kappa_i\,dm=1,\qquad
 a_i(U):=\int_{G\setminus U}\kappa_i\,dm\longrightarrow0
 \quad\text{for every open neighborhood }U\text{ of }e.
$$
This condition allows noncompact support.

**Translation input [Lean, read].** The two spaces in the pinned composition theorem are both $G$, with source and target measure $m$. Hausdorff implies $R_1$. The Radon hypotheses give compact inner regularity on finite-measure Borel sets and local finiteness. Left translations preserve $m$. The map $y\mapsto(x\mapsto y^{-1}x)$ is continuous into the compact-open space. If the image of a compact set lies in an open set, continuity of multiplication and inversion and a finite neighborhood cover give the same inclusion for nearby $y$. The exponent meets $1\le p$ and $p\ne\infty$. Applying the composition theorem to a constant $L^p$ input gives a continuous orbit with $\|\tau_y f\|_p=\|f\|_p$. Chapter 9 supplies the proof through finite-measure indicators and simple functions. [Translation source map](../notes/proof-map.md#ch15-haar-approximation-proof) · [Pinned composition theorem, lines 31–106](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/LpSpace/ContinuousCompMeasurePreserving.lean#L31-L106)

**Lemma (norm convergence for one kernel family) [Expository].** For every admissible $p$ and $f$, the Bochner average $A_i f=\int_G\kappa_i(y)\tau_y f\,dm(y)$ is the class of
$$
 j_i(x)=\int_G\kappa_i(y)f(y^{-1}x)\,dm(y)
$$
where the section is Bochner integrable, which holds for $m$-almost every $x$. On $L^1\cap L^2$ the same section represents the two averages. With $d_f(y)=\|\tau_y f-f\|_p$, the estimates are
$$
 \|A_i f\|_p\le\|f\|_p,\qquad
 \|A_i f-f\|_p
 \le\int_G\kappa_i(y)d_f(y)\,dm(y)
 \le \sup_{y\in U}d_f(y)+2\|f\|_p a_i(U).
$$
In particular $A_i f\to f$ in $L^p$.

**Proof.** Fix a nonnegative Borel version of the kernel and a Borel separably valued representative of the input. For the latter, take the limit of Borel simple approximants on their Borel convergence set and put zero elsewhere. Completed-measure simple functions admit Borel versions. The orbit of the fixed class has separable range because $G$ is second-countable and the orbit is continuous. Hence multiplication by the Borel scalar $\kappa_i(y)$ produces a strongly measurable class-valued function, even for nonseparable $B$. Its norm is $\kappa_i(y)\|f\|_p$, which is integrable. This uses the scalar specialization of the Chapter 14 Bochner production argument. [Bochner convolution in §14.4.2.8](14-masullos-trace-formula-route.md#bochner-production-of-convolution-and-its-representatives)

For the representative, use the same exchange argument on finite-measure restrictions. The joint function of $(y,x)$ is Borel and separably valued by continuity of $(y,x)\mapsto y^{-1}x$, the countable product base and the chosen versions. A countable cover by relatively compact open sets gives a countable finite-measure exhaustion. For Borel $D$ with $0<m(D)<\infty$, Hölder gives
$$
 \int_D \|\kappa_i(y) f(y^{-1}x)\|_B\,dm(x)
 \le m(D)^{1-1/p}\kappa_i(y)\|f\|_p .
$$
The factor is one for $p=1$, and on null $D$ the left side is zero. This supplies product Bochner integrability on $G\times D$, so Fubini gives a.e. section integrability and an integrable output on $D$. Apply this on the exhaustion and put zero on the exceptional set. The map $v\mapsto\int_D v\,dm$ is bounded on $L^p$ by the same bound. Commuting it through the average and using Fubini shows $\int_D A_i f\,dm=\int_D j_i\,dm$ for every such $D$. The Banach-valued uniqueness result for finite-set integrals identifies the representatives a.e. It uses real dual tests on a separable a.e. range, in place of the Hilbert indicator pairing used to commute the integral in the archive. [Banach-valued uniqueness, lines 229–282](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/AEEqOfIntegral.lean#L229-L282)

Changing $f$ on a null set changes the section only on a null set of $y$ for each fixed $x$. Indeed, $y\mapsto y^{-1}x$ preserves $m$. Inversion takes Haar measure to Haar measure by abelianness, and the positive scaling constant squares to one by applying inversion twice. Changes to the kernel on a null set also preserve the section and class average. On $L^1\cap L^2$ take the same representative and the same section for both exponents. The common a.e. equality is for each fixed kernel. [Haar uniqueness on open sets](15-haar-open-set-uniqueness.md)

The Bochner norm inequality gives contractivity. The mass-one identity allows subtraction of $f$ inside the average. The norm inequality for this difference is integral Minkowski in $L^p$. On $U$ bound the integrand by $\kappa_i(y)\sup_U d_f$, and on its complement by $2\kappa_i(y)\|f\|_p$. Given an error tolerance, first choose $U$ using continuity of $d_f$ at $e$, then take $i$ far enough into the net to bound the tail term. The zero class has zero error. This proves convergence for each admissible exponent with the same kernel family. $\square$

**Remark.** In additive notation the pinned <code>convolution_lsmul</code> gives the section with $f(x-y)$. Its <code>Integrable.convolution_integrand</code> uses global product integrability for two $L^1$ inputs. The finite-measure restriction permits general $L^p$ input here. The point-value theorem in §15.4.3.9 also controls the kernel uniformly away from the sampling point to treat unbounded inputs. The circle Fejér theorem and local finite-quotient inversion supply their own reconstruction results. [Pinned convolution production](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Convolution.lean#L266-L427) · [Point-value recovery](15-two-proofs-side-by-side.md#ch15-concentrating-kernels) · [Circle Fejér theorem, §14.4.2.1](14-masullos-trace-formula-route.md#14421-fourier-completeness-on-the-circle-and-pointwise-reconstruction) · [Local inversion, §3.7](03-landau-window-criterion.md#local-fourier-plancherel)

## Constructing one smooth sequence on the line

<a id="one-smooth-sequence"></a>

**Lemma [Expository].** For every $f\in L^1(\mathbb R,du;B)\cap L^2(\mathbb R,du;B)$ there is a sequence $h_n\in C_c^\infty(\mathbb R;B)$ with $\|h_n-f\|_1+\|h_n-f\|_2\to0$.

**Proof.** Choose a fixed $\eta$ by normalizing $e^{-1/(1-u^2)}$ on $|u|<1$ and extending by zero. Its integral before normalization is finite and positive. Interior derivatives are bounded by powers of $(1-u^2)^{-1}$ times the exponential, so the derivatives extend by zero at both endpoints. Set $\eta_\delta(y)=\delta^{-1}\eta(y/\delta)$, of mass one and support in $[-\delta,\delta]$.

For $n\ge1$ put $f_n=\mathbf 1_{[-n,n]}f$. The cutoff error is $\|f_n-f\|_p=(\int_{|u|>n}\|f(u)\|_B^p\,du)^{1/p}\to0$ for both $p=1,2$. Write $\omega_p(f,\delta)=\sup_{|y|\le\delta}\|f(\cdot-y)-f\|_p$. Choose $\delta_n=2^{-j_n}$, where $j_n$ is the first integer $j\ge n$ for which both $\omega_1(f,2^{-j})$ and $\omega_2(f,2^{-j})$ are at most $2^{-n}$. Translation continuity ensures that such an integer exists. Define the same function for both norms by
$$
 h_n(x)=\int_{-n}^n\eta_{\delta_n}(x-u)f(u)\,du.
$$
The truncated input is in $L^1$. Difference quotients of any derivative of the fixed-scale kernel are bounded by the next derivative's supremum times $\|f_n(u)\|_B$ in the integrand. Bochner dominated convergence gives all derivatives of $h_n$, and the support lies in $[-n-\delta_n,n+\delta_n]$. The substitution $y=x-u$ identifies this expression with the established convolution. Contractivity and Minkowski give for each $p=1,2$
$$
 \|h_n-f\|_p
 \le\|\eta_{\delta_n}*(f_n-f)\|_p+\|\eta_{\delta_n}*f-f\|_p
 \le \|f_n-f\|_p+2^{-n}.
$$
Both errors use the same cutoff, scale and pointwise function. $\square$

For the interval in Example 1 the cutoff is exact for $n\ge1$, and the translated intervals have symmetric difference of measure $2|y|$ for $|y|\le1$. Thus for $\delta\le1$ the smooth convolution errors are at most $2\delta$ and $\sqrt{2\delta}$ in $L^1$ and $L^2$. For the exponential the cutoff errors at $n$ are $2e^{-n}$ and $e^{-n}$. The smooth convolution errors are at most $2e^{-n}+2\delta$ and $e^{-n}+\delta$, since the first absolute moment of $\eta_\delta$ is at most $\delta$. Both examples permit $\delta=2^{-n}$ directly for convergence.

## Recovering the original Mellin integral

<a id="same-sequence-mellin"></a>

**Proposition [Expository].** Use $d^\times x=dx/x$ and $u=\log x$ on the positive real factor. In §14.4.2.6, set $h(u)=f(e^u)$ for a Haar-side input or $h(u)=e^{u/2}g(e^u)$ for an input in the $dx$ picture. If the corresponding $h$ is in $L^1(du)\cap L^2(du)$, the respective original integral
$$
 \int_0^\infty f(x)x^{it}\,\frac{dx}{x},
 \qquad
 \int_0^\infty g(x)x^{-1/2+it}\,dx
$$
converges absolutely for every $t$ and agrees a.e. with the corresponding $L^2$ extension for $dt/(2\pi)$.

**Proof.** Both formulas give, for the respective $h$, the function $H(t)=\int_{\mathbb R}h(u)e^{itu}\,du=\widehat h(-t/(2\pi))$ in Chapter 14's negative-exponent Fourier convention. Apply the previous lemma to $h$. Its smooth approximants are Schwartz, and pull back to $h_n(\log x)$ or $x^{-1/2}h_n(\log x)$, respectively. Put $H_n(t)=\int h_n(u)e^{itu}\,du$. If $H_2$ denotes the existing extension, then
$$
 \sup_t |H_n(t)-H(t)|\le \|h_n-h\|_1,\qquad
 \|H_n-H_2\|_{L^2(dt/(2\pi))}=\|h_n-h\|_{L^2(du)} .
$$
The first bound uses the unit-modulus phase. The second uses the existing Plancherel isometry and the absolute Jacobian for $\xi=-t/(2\pi)$. Choose a subsequence with summable squared $L^2$ errors. For any representative of $H_2$, Tonelli makes the pointwise sum of squared errors finite a.e., so the subsequence converges to that representative there. Its uniform limit is $H$.

For the inverse, take the smooth sequence for the frequency input in the variable $\xi=-t/(2\pi)$, with the measure $dt/(2\pi)$ corresponding to $d\xi$ under the change of variables. The same $L^1$ estimate uses $e^{-itu}$ and the same subsequence argument uses inverse Plancherel. At each frequency truncation the $L^1$ condition follows by Cauchy–Schwarz. Moving the inverse result back to the $dx$ picture also applies the factor $x^{-1/2}$. $\square$

**Haar scalar and half-density.** Let $d\nu=a\,dx$ and $d\mu=b\,dx/x$ on the positive real factor, with $a,b>0$. Then $d\mu=c x^{-1}d\nu$ with $c=b/a$. The normalized half-density sends $g$ to $Ug=c^{-1/2}x^{1/2}g$. Apply the same sequence argument to $h=(Ug)\circ\exp$ when it belongs to the indicated intersection. Its $L^p$ norm on the logarithmic Haar measure is $b^{1/p}$ times its norm for $du$. Writing $\mathcal M_b$ for the Haar integral with $d\mu$, we have
$$
 \mathcal M_b(Ug)(it)=b\int_{\mathbb R}h(u)e^{itu}\,du
 =c^{1/2}\int_0^\infty g(x)x^{-1/2+it}\,d\nu(x).
$$
Its spectral measure is $dt/(2\pi b)$, since the transform acquires the factor $b$ and the input norm squared acquires $b$. The ordinary integral against $d\nu$ therefore has spectral measure $dt/(2\pi a)$. For $a=b=1$ both give Chapter 14's measure. The ordinary integral against $dx$ is $(ab)^{-1/2}\mathcal M_b(Ug)(it)$.

For the product over $S$ in Theorem 15.6, $d\mu_S=c_S\Delta_S^{-1}\,d\nu_S$ on $G_S$, with $c_S=\prod_{v\in S_f}q_v/(q_v-1)$. The normalized input is $U_Sg=c_S^{-1/2}\Delta_S^{1/2}g$. For a unitary character $\chi$ and $U_Sg\in L^1(\mu_S)$ the absolute integrals satisfy
$$
 \int_{G_S} U_Sg(x)\chi(x)\,d\mu_S(x)
 =c_S^{1/2}\int_{G_S} g(x)\Delta_S(x)^{-1/2}\chi(x)\,d\nu_S(x).
$$
The unnormalized diagonal weight is $\Delta_S\,d\mu_S=c_S\,d\nu_S$. Under $\nu_S'=\lambda\nu_S$ and $\mu_S'=\varkappa\mu_S$ the calibrated constant is $c_S'=\varkappa c_S/\lambda$. For a Haar rescaling $m'=b m$ alone, the same averaging measures are obtained with $\kappa_i/b$. [Theorem 15.6](15-two-proofs-side-by-side.md#15432-from-real-linear-haar-determinants-to-density-weighted-l2-transport) · [Corollary 15.9](15-two-proofs-side-by-side.md#15433-uniqueness-of-haar-measure-proportionality-normalization-and-the-constant-in-the-half-density-transport) · [Paper, Masullo, equation (12.4.1.17), p. 518](https://math216.wordpress.com/wp-content/uploads/2026/11/the-music-of-the-primes.pdf#page=518)

**The two examples on the Mellin line.** For the interval in the logarithmic variable, $g(x)=x^{-1/2}\mathbf 1_{[1,e]}(x)$ gives $H(t)=(e^{it}-1)/(it)$, continued by $1$ at $t=0$. For the exponential, $g(x)=x^{-1/2}e^{-|\log x|}$ and integrating separately on the two logarithmic half-lines gives $H(t)=(1-it)^{-1}+(1+it)^{-1}=2/(1+t^2)$. In each case the bounds for the smooth approximants above control the uniform integral error by the indicated $L^1$ error and the spectral norm error by the indicated $L^2$ error.

## Boundaries of the statement

- **$L^\infty$.** The interval example has essential-supremum error exactly $1/2$ even for positive centered kernels supported in shrinking neighborhoods. For an input with $\|\tau_y f-f\|_\infty\to0$ the near/far bound still holds. For each $y$ the integrand difference in $x$ is bounded a.e. by its essential supremum. On the two regions use the respective uniform bounds $\sup_{y\in U}\|\tau_y f-f\|_\infty$ and $2\|f\|_\infty$. Joint measurability and Tonelli transfer these bounds to a.e. $x$ for a.e. $y$, permitting integration in $y$. The interval input lacks this translation property.
- **Concentration.** For positive unit-mass kernels, the tail condition is necessary for convergence on every scalar $L^p$ at any fixed finite $p$ in the stated range. Given open $U\ni e$, take a relatively compact open neighborhood $W$ with $WW^{-1}\subset U$. If $x\in W$ and $y^{-1}x\in W$, then $y\in WW^{-1}\subset U$. Thus on $W$ the convolution with $\mathbf 1_W$ is at most $1-a_i(U)$. The error is at least $m(W)^{1/p}a_i(U)$, so convergence for this input forces $a_i(U)\to0$. For instance, the fixed unit-mass kernel $\mathbf 1_{[2,3]}$ on $\mathbb R$ sends $\mathbf 1_{[0,1]}$ to a function supported in $[2,4]$ and leaves error at least one in every such norm.
- **Normalization.** Multiplying the box kernels by $2$ leaves their shrinking support and gives limit $2f$, with limiting error $\|f\|_p$ relative to $f$. More generally, let the nonnegative kernels have masses $m_i\to M<\infty$ and vanishing tails. Subtract $m_i f$ inside the average. The near term is bounded by $m_i\sup_U d_f$ and the far term by $2\|f\|_p a_i(U)$. The masses are eventually bounded, giving limit $Mf$, including $M=0$. For nonzero $f$ the limit equals $f$ exactly when $M=1$. Using the old kernel after rescaling Haar alone is such a mass error.

## Sources and verification

The local Haar density behind the half-density is visible in A2's <code>LocalFourier.lean:135–186</code> (<code>multHaarConst</code>, <code>multHaar</code>, <code>lintegral_multHaar</code> and <code>integral_multHaar</code>) and its integral use in <code>LocalZetaTate.lean:51–102</code>. Chapter 15 applies this type of density to $L^2$ through Theorem 15.6. In the separate A2 scattering proof, <code>Planch.lean:38–42</code> constructs its input $u\mapsto e^u\kappa(u)v$ in $L^1$ and $L^2$. Lines 53–73 use <code>fourAe</code> on that input, obtaining the symbol at $1-2\pi i\xi$. The A2 comparison in <code>FourAe.lean:9–28</code> uses smooth tests and the distributional Fourier identity. The sequence in this section supplies the Chapter 14 textbook comparison. A2's translation and operator-valued convolution use the $x+t$ convention in <code>Carries.lean:50–66</code>, <code>ConvSpec.lean:12–45</code> and <code>AeIntegral.lean:6–41</code>. [Source ledger](../sources/SOURCES.md#ch15-haar-approximation-sources)

The near/far estimate has a classical precedent in Stein and Shakarchi's *Fourier Analysis: An Introduction* (Princeton University Press, 2003), Chapter 2 §4, pp. 48–50, and Chapter 5 §1, pp. 139–140. Their first setting is the circle, and their real-line Gaussian application treats Schwartz inputs. The general Haar norm argument, the common smooth sequence and both error calculations are this book's exposition [Expository]. [Stein and Shakarchi](https://tildesites.bowdoin.edu/~tpietrah/hugo/math2805/pdfs/stein_shakarchi.pdf)

[Lean, read] records local reading of Levent Alpöge with Claude's A2 archive and the pinned Mathlib composition and convolution bodies. The archive SHA-256 is <code>9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc</code>, with Mathlib <code>0df444a360eaa60ab8c11dca51a86af692955474</code> fixed in <code>lean/lake-manifest.json:6–13</code>. The Mathlib file headers credit Yury Kudryashov and Floris van Doorn for the composition and convolution files respectively. The textbook proofs are at author review level. Kernel replay, compiled <code>Main</code> reachability, independent final review and peer review each require separate evidence. The positive-width strip trace comparison and strip-parameter independence remain [Open]. [Proof map](../notes/proof-map.md#ch15-haar-approximation-proof)
