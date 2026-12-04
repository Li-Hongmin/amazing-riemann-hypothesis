# The central limit theorem for iid real variables

**Chapter 12 · P12 probability companion · [Expository]**

## Motivation

A binomial sum lives on a lattice. A sum of waiting times has a density. After centering and scaling by the standard deviation of the sum, both have the same limiting law. At a fixed Fourier frequency, independence turns addition into multiplication. Centering removes the linear term of the one-variable characteristic function, and the quadratic term survives when the frequency is divided by $\sqrt n$ and the result is raised to the $n$th power.

We use the positive-phase convention of the [preceding lesson](12-characteristic-functions-and-levy-continuity.md#definitions), $\phi_X(t)=\mathbb E e^{itX}$. The [Gaussian kernel lemma](12-characteristic-functions-and-levy-continuity.md#lemma-the-gaussian-kernel) identifies $e^{-t^2/2}$ as the characteristic function of $\gamma=\mathcal N(0,1)$. The [real-line Lévy theorem](12-characteristic-functions-and-levy-continuity.md#theorem-lévys-continuity-theorem-on-the-real-line) converts pointwise convergence to this function into weak convergence of the laws.

## Two worked examples

### Bernoulli trials

Fix $0<p<1$ and write $q=1-p$. A Bernoulli variable $B$ takes the values $0,1$ with probabilities $q,p$. Its transform is $\phi_B(u)=q+pe^{iu}$. Since $\mathbb E B=\mathbb E B^2=p$, its variance is $p-p^2=pq$. The standardized variable $Y=(B-p)/\sqrt{pq}$ takes the values $-p/\sqrt{pq}$ and $q/\sqrt{pq}$. Thus
$$
\phi_Y(u)=q e^{-iup/\sqrt{pq}}+p e^{iuq/\sqrt{pq}}.
$$
The constant term is $q+p=1$. The coefficient of $iu$ is $(-qp+pq)/\sqrt{pq}=0$, and the coefficient of $-u^2/2$ is
$$
\frac{qp^2+pq^2}{pq}=p+q=1.
$$
The exponential series at each of the two fixed atoms gives $\phi_Y(u)=1-u^2/2+O_p(|u|^3)$, where the constant may depend on the fixed $p$.

For independent copies $B_1,\ldots,B_n$, the probability of exactly $k$ successes is $\binom{n}{k} p^k q^{n-k}$, since each of the $\binom{n}{k}$ choices of success positions has that same probability. Put $K_n=\sum_{j=1}^n B_j$ and $Z_n=(K_n-np)/\sqrt{npq}$. The binomial theorem gives the exact transform
$$
\phi_{Z_n}(t)=
e^{-itnp/\sqrt{npq}}\left(q+pe^{it/\sqrt{npq}}\right)^n
=\phi_Y(t/\sqrt n)^n.
$$
For each fixed $t$, the base is $1-t^2/(2n)+O_{p,t}(n^{-3/2})$. The [integer-power lemma below](#lemma-integer-powers-of-complex-numbers-near-one) gives $\phi_{Z_n}(t)\to e^{-t^2/2}$, including $t=0$ where the transform is exactly one. Lévy gives $\mathcal L(Z_n)\Rightarrow\gamma$.

### Centered exponential waiting times

Let $T$ have rate $\lambda>0$ and density $\lambda e^{-\lambda x}\mathbf 1_{\{x\ge0\}}$. Set $U=\lambda T$. The substitution $v=\lambda x$ gives $U$ density $e^{-v}\mathbf 1_{\{v\ge0\}}$. Integration by parts gives
$$
\mathbb E U=\int_0^\infty v e^{-v}\,dv=1,
\qquad
\mathbb E U^2=\int_0^\infty v^2 e^{-v}\,dv
=2\int_0^\infty v e^{-v}\,dv=2 .
$$
The boundary terms $v e^{-v}$ and $v^2e^{-v}$ vanish at both ends. Hence $T$ has mean $1/\lambda$ and variance $1/\lambda^2$. The standardized variable is $Y=\lambda T-1$. The real part of $\lambda-iu$ is $\lambda>0$, so evaluating the antiderivative at zero and infinity gives
$$
\phi_T(u)=\int_0^\infty \lambda e^{-(\lambda-iu)x}\,dx=\frac{\lambda}{\lambda-iu},
\qquad
\phi_Y(u)=\frac{e^{-iu}}{1-iu}.
$$
For independent waiting times $T_1,\ldots,T_n$ with this law, put $Z_n=(\lambda\sum_{j=1}^n T_j-n)/\sqrt n$. The product formula proved below yields
$$
\phi_{Z_n}(t)=e^{-it\sqrt n}(1-it/\sqrt n)^{-n}.
$$
At fixed $t$, write $u=t/\sqrt n$. For large $n$, $|u|\le 1/2$. The local logarithm at $1$ satisfies $\operatorname{Log}(1-iu)=-iu+u^2/2+O(|u|^3)$ by its series, whose tail from degree three has modulus at most $2|u|^3$. Thus the exact integer power with the centering phase is
$$
\exp\bigl(n[-iu-\operatorname{Log}(1-iu)]\bigr)
=\exp\bigl(-t^2/2+O_t(n^{-1/2})\bigr).
$$
The exponent tends to $-t^2/2$, with $t=0$ again immediate. Lévy gives $\mathcal L(Z_n)\Rightarrow\gamma$.

## Definitions

On a probability space $(\Omega,\mathcal F,\mathbb P)$, a real random variable $X$ is measurable into the Borel real line. Its law $\mathcal L(X)=X_\#\mathbb P$ satisfies $\mathcal L(X)(A)=\mathbb P(X\in A)$ on Borel sets. For bounded Borel $f$, or integrable $f$ under this law, $\mathbb E f(X)=\int f\,d\mathcal L(X)$. The pushforward identity follows first for indicators, then for nonnegative tests by simple approximation, and for integrable real or complex tests by decomposition. In particular,
$$
\phi_X(t)=\int_{\mathbb R} e^{itx}\,d\mathcal L(X)(x).
$$
With $\widehat\nu(\xi)=\int e^{-2\pi i\xi x}\,d\nu(x)$ this is $\widehat{\mathcal L(X)}(-t/(2\pi))$. Weak convergence of laws means convergence of the integrals of every bounded continuous real test.

For integrable $X$ its mean is $\mu=\mathbb E X$. The variance is the nonnegative integral $\mathbb E(X-\mu)^2$, allowed to be infinite. If $\mathbb EX^2<\infty$, then $X$ is integrable by Cauchy–Schwarz on the probability space, and expansion gives $\operatorname{Var}X=\mathbb E X^2-\mu^2$. Conversely, if the mean exists and the variance is finite, $X^2\le2(X-\mu)^2+2\mu^2$ implies $\mathbb E X^2<\infty$.

A sequence is **independent** if for every finite subfamily with distinct indices and every choice of Borel sets $A_j$, the joint event $X_j\in A_j$ has probability $\prod_j\mathbb P(X_j\in A_j)$. It is **identically distributed** if the marginal laws are equal. Both properties pass to the sequence obtained by applying the same Borel map to each variable, by pulling back the sets in the independence condition and in the marginal law.

## Lemma. Independence and the product of transforms

For independent real $X_1,\ldots,X_n$ and real $b,c$,
$$
\phi_{\,c\sum_{j=1}^n X_j+b}(t)=e^{itb}\prod_{j=1}^n \phi_{X_j}(ct).
$$

**Proof.** Let $\nu_j$ be the law of $X_j$. The joint law of $(X_1,\ldots,X_n)$ on $\mathbb R^n$ and the product probability $\bigotimes_{j=1}^n\nu_j$ agree on every Borel rectangle by independence. The rectangles are closed under finite intersections and generate the Borel sigma algebra on $\mathbb R^n$. The $\pi$–$\lambda$ theorem gives equality of the two probabilities. The character of the sum is the product $\prod_j e^{itc x_j}$. It is measurable of modulus one, so Fubini on the product probability gives the product of the integrals. Translating by $b$ supplies $e^{itb}$. $\square$

## Lemma. A quadratic expansion from a second moment

If $\mathbb EX^2<\infty$, then as real $u\to0$,
$$
\phi_X(u)=1+iu\,\mathbb E X-\frac{u^2}{2}\mathbb EX^2+o(u^2).
$$

**Proof.** Apply the fundamental theorem of calculus twice on $[0,1]$ to $s\mapsto e^{isx}$ for real $x$. This gives
$$
e^{ix}=1+ix-x^2\int_0^1 (1-s)e^{isx}\,ds .
$$
Set $r(x)=\int_0^1(1-s)(1-e^{isx})\,ds$. Then $e^{ix}=1+ix-x^2/2+x^2 r(x)$, with $|r(x)|\le 2\int_0^1(1-s)\,ds=1$. Also $r(x)\to0$ as $x\to0$, for instance by $|1-e^{isx}|\le s|x|$. Substituting $x=uX$ and integrating, the remainder divided by $u^2$ for $u\ne0$ is $\mathbb E[X^2r(uX)]$. Its integrand tends pointwise to zero and is dominated in modulus by the integrable function $X^2$. Dominated convergence, applied to both real and imaginary parts, proves the expansion. In particular a centered unit-variance law has $\phi_X(u)=1-u^2/2+o(u^2)$. The domination uses only the second moment. $\square$

## Lemma. Integer powers of complex numbers near one

If $z_n\in\mathbb C$ and $nz_n\to a$ as $n\to\infty$, then $(1+z_n)^n\to e^a$.

**Proof.** On the disk $|z|<1$ choose the logarithm at $1$ given by
$$
L(z)=\operatorname{Log}(1+z)=\sum_{k=1}^{\infty}\frac{(-1)^{k+1}z^k}{k}.
$$
This converges locally uniformly, with $L(0)=0$ and $L'(z)=(1+z)^{-1}$ by the geometric series. Differentiating $e^{L(z)}/(1+z)$ makes its derivative zero on the disk. Its value at zero is $1$, so $e^{L(z)}=1+z$. For $|z|\le1/2$, the series gives $|L(z)-z|\le2|z|^2$. The disk centered at $1$ of radius one lies in the open right half-plane, where this branch agrees with the principal logarithm normalized at $1$.

Eventually $|z_n|\le1/2$ since $z_n=O(1/n)$. For those $n$, ordinary integer powers satisfy $(1+z_n)^n=e^{nL(z_n)}$ exactly. The difference $nL(z_n)-nz_n$ tends to zero by the quadratic bound. Continuity of the exponential then gives the limit. The power was formed before any branch choice, and the branch was used only for the eventual bases in the disk. $\square$

## Theorem. The finite-variance iid central limit theorem

Let $X_1,X_2,\ldots$ be independent and identically distributed real random variables with mean $\mu$ and variance $0<\sigma^2<\infty$. For $n\ge1$,
$$
\mathcal L\left(\frac{\sum_{j=1}^n X_j-n\mu}{\sigma\sqrt n}\right)
\Rightarrow \mathcal N(0,1)
\qquad (n\to\infty).
$$

**Proof.** Put $Y_j=(X_j-\mu)/\sigma$. These variables are still iid, with $\mathbb EY_1=0$ and $\mathbb EY_1^2=1$. The variable in the theorem is $n^{-1/2}\sum_{j=1}^n Y_j$. Its characteristic function at $t$ is $\phi_{Y_1}(t/\sqrt n)^n$ by the product lemma.

Fix $t\ne0$. The quadratic expansion gives $\phi_{Y_1}(t/\sqrt n)=1+z_n$, where
$$
nz_n=-\frac{t^2}{2}+n\,o(t^2/n)\longrightarrow-\frac{t^2}{2}.
$$
Here the remainder divided by $t^2/n$ tends to zero, and $t^2$ is fixed. The integer-power lemma gives the transform limit $e^{-t^2/2}$. At $t=0$ every transform is one. The limit is continuous at zero and is the transform of the standard normal by the published Gaussian kernel lemma. The published real-line Lévy theorem gives the claimed weak convergence. $\square$

## Notes and hypothesis boundaries

**From weak convergence to probabilities.** If $Z_n$ is the variable in the theorem, then $\mathbb P(Z_n\le x)\to\gamma((-\infty,x])$ for each real $x$. To apply the published compact metric Portmanteau theorem within its stated domain, take $R>|x|$ and clip at the endpoints of $[-R,R]$ by $c_R(y)=\max(-R,\min(y,R))$. Composition with $c_R$ takes continuous tests on this compact interval to bounded continuous tests on $\mathbb R$, so the clipped laws converge weakly to $(c_R)_\#\gamma$. The relative boundary of $[-R,x]$ is $\{x\}$, which has zero mass since $c_R^{-1}(\{x\})=\{x\}$ and $\gamma$ has a density. The inverse image of $[-R,x]$ is precisely $(-\infty,x]$. [Compact metric Portmanteau, continuity-set implication](12-compact-metric-portmanteau.md#proof-of-the-theorem)

**Variance zero.** If $\mathbb E(X_1-\mu)^2=0$, then for each integer $m\ge1$ the event $|X_1-\mu|>1/m$ has probability at most $m^2\mathbb E(X_1-\mu)^2=0$. Identical distribution and a countable union of null sets give $X_j=\mu$ simultaneously for all $j$ almost surely. Division by $\sigma=0$ is undefined. The centered sums divided by $\sqrt n$ instead have law $\delta_0$ for every $n$. For positive variance, the same centered sums divided by $\sqrt n$ converge to $\mathcal N(0,\sigma^2)$, by composing the bounded continuous tests in the theorem with $x\mapsto\sigma x$. For the Bernoulli example the endpoints $p=0$ and $p=1$ are exactly the constant cases.

### The fixed square-root scale requires a second moment

Suppose the iid real variables instead satisfy $\mathbb E X_1^2=\infty$. When a finite mean exists, the variance is infinite. A general real law may lack a mean altogether. For **every** fixed $c>0$ and every deterministic real sequence $b_n$, the laws of $(\sum_{j=1}^n X_j-b_n)/(c\sqrt n)$ have no weakly convergent subsequence of probabilities.

**Proof.** Work with independent coordinates $X,X'$ on the product of the common law with itself. There is $A>0$ with $\mathbb P(|X'|\le A)>0$. On $|X|\ge2A$ and $|X'|\le A$, one has $|X-X'|\ge |X|/2$. Independence and $\mathbb E[X^2\mathbf 1_{\{|X|\ge2A\}}]=\infty$ give $\mathbb E(X-X')^2=\infty$. Writing $\phi=\phi_X$, the product lemma applied to $X$ and $-X'$ gives $\phi_{X-X'}(u)=\phi(u)\phi(-u)=|\phi(u)|^2$. For any sequence of nonzero $u$ tending to zero, Fatou applied to $(1-\cos(u(X-X')))/u^2\ge0$ gives
$$
\liminf_{\substack{u\to0\\u\ne0}}\frac{1-|\phi(u)|^2}{u^2}
\ \ge\ \frac12\mathbb E(X-X')^2=\infty .
$$
Thus at each fixed $t\ne0$, with $u_n=t/(c\sqrt n)$, we have $n(1-|\phi(u_n)|^2)\to\infty$. Translation contributes a phase of modulus one. By $v\le e^{-(1-v)}$ for $0\le v\le1$, the modulus of the normalized-sum transform is bounded by
$$
|\phi(u_n)|^n\le \exp\bigl(-n(1-|\phi(u_n)|^2)/2\bigr)\longrightarrow0.
$$
At zero the transform is one. Any weakly convergent subsequence would have a transform continuous at zero by the converse of the published Lévy theorem. The modulus limit makes that impossible. By the forward direction of the published Helly criterion, no subsequence is uniformly tight either. $\square$ [Real-line subsequence criterion](12-real-line-tightness.md#theorem-the-real-line-subsequence-criterion)

### Cauchy stability

The standard Cauchy density is $1/[\pi(1+x^2)]$, normalized by the arctangent integral. Its first absolute moment diverges since $\int_1^R x/(1+x^2)\,dx$ grows like $\log R$. The positive and negative first-moment parts both diverge, and the second moment is infinite as $x^2/(1+x^2)\ge1/2$ for $|x|\ge1$.

For $t>0$ integrate $e^{itz}/(1+z^2)$ along $[-R,R]$ and the positively oriented upper semicircle of radius $R>1$. On the arc the exponential has modulus at most one and $|1+z^2|\ge R^2-1$, so the arc contribution is bounded by $\pi R/(R^2-1)\to0$. The only enclosed pole is $i$, with residue $e^{-t}/(2i)$. The residue theorem and absolute convergence on the real line give $\phi_X(t)=e^{-t}$. The density is even, so its transform is even, and $\phi_X(0)=1$. Therefore $\phi_X(t)=e^{-|t|}$ for all real $t$.

For independent standard Cauchy variables, $\phi_{S_n/n}(t)=(e^{-|t|/n})^n=e^{-|t|}$, where $S_n=\sum_{j=1}^n X_j$. The published uniqueness theorem gives the same Cauchy law for each average. At scale $\sqrt n$, the transform of $S_n/\sqrt n$ is $e^{-|t|\sqrt n}$, illustrating the discontinuous limit above. [Published uniqueness theorem](12-characteristic-functions-and-levy-continuity.md#theorem-the-characteristic-function-determines-the-probability)

### A Gaussian limit with infinite variance at a different scale

Consider iid $X_j$ with symmetric density $|x|^{-3}\mathbf 1_{\{|x|\ge1\}}$. It is a probability since $2\int_1^\infty x^{-3}\,dx=1$. Its first absolute moment is $2\int_1^\infty x^{-2}\,dx=2$, so its mean is zero by symmetry, and its second moment is $2\int_1^\infty dx/x=\infty$. This gives a counterexample at the fixed square-root scale even when centering by the mean is available.

We compute a different scale directly. The characteristic function is real by symmetry. For $0<|u|<1$, changing variables in its cosine integral gives
$$
1-\phi_X(u)
=2\int_1^\infty \frac{1-\cos(ux)}{x^3}\,dx
=2u^2\int_{|u|}^\infty\frac{1-\cos v}{v^3}\,dv
=u^2\log(1/|u|)+O(u^2).
$$
Indeed, on $0<v\le1$ the integrand after extracting $2u^2$ is $1/(2v)+O(v)$ by Taylor's theorem for cosine with fourth derivative bounded by one. The error contributes a bounded integral on $(0,1]$. On $[1,\infty)$ the integrand is bounded by $2/v^3$, with finite integral. The logarithm is thus the entire leading term.

Write $S_n=\sum_{j=1}^n X_j$ and put $a_n=\sqrt{n\log n}$ for $n\ge2$. For fixed $t\ne0$ the expansion gives
$$
n(1-\phi_X(t/a_n))
=\frac{t^2}{\log n}\bigl(\log a_n-\log|t|\bigr)
   +O\left(\frac{t^2}{\log n}\right)
\longrightarrow \frac{t^2}{2},
$$
since $\log a_n=(\log n+\log\log n)/2$. By independence and the integer-power lemma, the transforms of $S_n/a_n$ converge to $e^{-t^2/2}$, also at $t=0$. Lévy gives $\mathcal L(S_n/a_n)\Rightarrow\gamma$. Thus finite variance is required for a weak probability subsequence at a fixed positive multiple of $\sqrt n$ in this iid setting. A Gaussian limit under a different normalization is compatible with infinite variance. [Classical precedent and calculation sources](../sources/SOURCES.md#ch12-iid-clt-sources)

### Where the measure results enter

The [compact probability lesson](12-weak-sequential-compactness-of-probabilities.md#a-single-subsequence-and-its-representing-measure) produces a candidate limit on a fixed compact metric space by representing a positive normalized functional using real Riesz–Markov–Kakutani. The CLT on the full real line uses the published Lévy theorem, whose existence step uses real-line tightness and Helly selection. Compact metric Portmanteau enters above for the clipped probabilities after a limit has been identified.

**The A2 measure. [Lean, read]** The operator-algebra factorization in Gelf.lean closes a commutative operator range and takes its weak-dual character space $S$. The interface in OneStepOf.lean gives compact Hausdorff $S$. In AeZero.lean, the spectral construction installs its Borel structure and chooses a nonzero vector $w$. Specmeas.lean represents $f\mapsto\langle w,\pi(f)w\rangle$ by one finite regular Borel measure $\nu$ on $S$, using RealRMK on the positive real restriction and then recovering complex tests. Applying the integral identity to the constant one gives $\nu(S)=\|w\|^2$. The same $\nu$ gives the $L^2(\nu)$ isometry, the almost-everywhere spectral estimates, and the measure passed to the next two consumers in OneStepOf.lean. The spectral declarations supply a fixed-vector measure and these estimates. The real iid sequence, its finite product laws and the normalized-sum limit belong to this classical probability companion and have no role in the RH argument. [Fixed archive declarations](../sources/SOURCES.md#ch12-iid-clt-sources)

**Mathlib comparison. [Lean, read]** The pinned characteristic function uses the same positive phase. Mathlib has a centered unit-variance theorem and a public centered-sum theorem whose target variance is that of the summands, including the zero-variance branch. The positive-variance helper uses affine standardization. The formal proof obtains the second-order expansion via differentiation of the Fourier integral, then uses the library's complex power limit and weak-convergence theorem. The integral remainder and the proofs of the examples and boundary claims here are textbook arguments. [Fixed Mathlib declarations and reading scope](../sources/SOURCES.md#ch12-iid-clt-sources)

[The independent-array companion](12-lindeberg-central-limit-theorem.md) extends the quadratic remainder and characteristic-function product to centered rows with varying laws and total variance one. [Expository]
