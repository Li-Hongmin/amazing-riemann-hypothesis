# The Hilbert transform on the real line

## Motivation

An integrable convolution kernel gives an $L^p$ bound by [Young's inequality](14-young-convolution.md#youngs-inequality). The Hilbert kernel $1/(\pi t)$ has infinite absolute mass both near zero and at infinity. Its oddness gives a different route. On the Fourier side it gives a bounded multiplier. In physical space it pairs with functions of mean zero, so that the difference of two kernel values becomes integrable away from the support. The two facts together give the weak endpoint estimate.

This is a classical real-analysis companion to the [Fourier and integral-operator background of Chapter 14](14-masullos-trace-formula-route.md#bochner-production-of-convolution-and-its-representatives). We use the chapter's additive Fourier normalization throughout.

<a id="interval-example"></a>

## Example: the transform of an interval

Take $f=\mathbf 1_{[0,1]}$. The kernel calculation below will identify the following ordinary limits with the multiplier-defined $Hf$ almost everywhere. For $x<0$ or $x>1$, once the cutoff radius is smaller than the distance to $[0,1]$, the integral is
$$
 \frac1\pi\int_0^1\frac{dy}{x-y}
   =\frac1\pi\bigl(\log|x|-\log|x-1|\bigr).
$$
For $0<x<1$ and $0<\epsilon<\min(x,1-x)$, the integral over $[0,x-\epsilon]$ is $\log x-\log\epsilon$ before the factor $1/\pi$, and the integral over $[x+\epsilon,1]$ is $\log\epsilon-\log(1-x)$. Thus the same formula holds on the interior. At $x=0$ the truncated value is $\log\epsilon/\pi$, and at $x=1$ it is $-\log\epsilon/\pi$, for $0<\epsilon<1$. The finite representative of the $L^2$ class can take any finite values at these two points.

The answer is negative for $x<1/2$ and positive for $x>1/2$, with the two endpoints excluded and a zero at $1/2$. Its absolute value is locally integrable since $\int_0^1(-\log u)\,du=1$. For $x>1$ the value is $\pi^{-1}\log(1+1/(x-1))$. Since $\log(1+s)=\int_0^s (1+u)^{-1}\,du\ge s/(1+s)$ for $s\ge0$, this is at least $1/(\pi x)$. The integral over $(2,R)$ is therefore at least $\pi^{-1}\log(R/2)$, which diverges. The input has $L^1$ norm one, so even on $L^1\cap L^2$ there can be no strong $(1,1)$ estimate. The logarithmic divergence near the two endpoints also makes the essential supremum infinite for this bounded input.

## Definitions and theorem

All measures and integrals below are Lebesgue on $\mathbb R$. Write $|E|$ for the measure of $E$ and $L^0$ for measurable classes finite almost everywhere. For $h\in L^0$, the weak $L^1$ size is $\sup_{\lambda>0}\lambda|\{|h|>\lambda\}|$. We choose finite Borel representatives when writing pointwise integrals. Every Lebesgue class in use admits one, and changing it on a null set leaves the integrals with a fixed cutoff radius unchanged at each $x$.

Use $\widehat f(\xi)=\int_{\mathbb R} f(x)e^{-2\pi i x\xi}\,dx$ on $L^1$. Write $\mathcal F_2$ for the [unitary Plancherel extension](14-masullos-trace-formula-route.md#mellinplancherel-on-the-positive-multiplicative-group), with inverse phase $e^{2\pi i x\xi}$. The integral and Plancherel transforms agree almost everywhere on $L^1\cap L^2$, with the same compatibility for the inverse. Put $m(\xi)=-i\operatorname{sgn}\xi$, with $\operatorname{sgn}0=0$, and define $H_2 f=\mathcal F_2^{-1}(m\mathcal F_2 f)$.

For $0<\epsilon<R$ put $k_{\epsilon,R}(t)=\mathbf 1_{\{\epsilon<|t|<R\}}/(\pi t)$, with value zero at zero. For $f\in L^2$ define the one-cutoff representative by
$$
 H_\epsilon f(x)=\frac1\pi\int_{|t|>\epsilon}\frac{f(x-t)}{t}\,dt .
$$
At fixed $\epsilon$ this is an absolutely convergent integral for every $x$, by Cauchy–Schwarz and $\int_{|t|>\epsilon}|t|^{-2}\,dt=2/\epsilon$. It is also absolutely convergent for $L^1$ inputs, using $|t|^{-1}\le 1/\epsilon$. The two conventions agree on the intersection. Joint measurability in the integration variable and in $x$ gives measurability of the section integral by Tonelli on the positive and negative parts of its real and imaginary components.

**Theorem.** The operator $H_2$ is an isometry, satisfies $H_2^2=-\mathrm{Id}$, and is skew-adjoint. For each $f\in L^2$ the functions $H_\epsilon f$ represent $L^2$ classes and converge in $L^2$ to $H_2 f$ as $\epsilon\downarrow0$. For each $f\in C_c^\infty(\mathbb R)$ the full limit exists at every $x$ and represents $H_2 f$. There is a unique linear extension $H_1:L^1\to L^0$ agreeing on $L^1\cap L^2$ and satisfying a weak $(1,1)$ bound. For every $1<p<\infty$ there is a bounded linear $H_p:L^p\to L^p$, and every pair of these operators, including $H_1$, agrees as classes on the intersection of its domains.

<a id="truncations"></a>

## Lemma 1: the Fourier multiplier of the symmetric truncation

For each $f\in L^2$, the finite convolution satisfies
$$
 \mathcal F_2(k_{\epsilon,R}*f)(\xi)
   =m_{\epsilon,R}(\xi)\mathcal F_2 f(\xi),
 \qquad
 m_{\epsilon,R}(\xi)=-\frac{2i}{\pi}\int_\epsilon^R
                   \frac{\sin(2\pi\xi t)}{t}\,dt .
$$
Here the convolution uses the input $f(x-t)$, and the multiplier identity is an equality almost everywhere.

**Proof.** The kernel is in $L^1$. For $f\in L^1\cap L^2$, Young gives both $L^1$ and $L^2$ membership, and Fubini applies to the integral transform since the absolute double integral is $\|k_{\epsilon,R}\|_1\|f\|_1$. The transform is the product. The cosine part of the kernel transform cancels between the two half-lines, leaving the displayed sine integral. The identity extends to $L^2$ by the published Young $(1,2,2)$ estimate, density of [finite-measure simple classes](14-masullos-trace-formula-route.md#144231-finite-measure-simple-functions-in-lp), and boundedness of the multiplier for each pair of cutoffs.

For $1\le A<B$, integration by parts gives
$$
 \left|\int_A^B\frac{\sin u}{u}\,du\right|
 \le A^{-1}+B^{-1}+\int_A^B u^{-2}\,du=2/A .
$$
On $(0,1)$ the integrand has absolute value at most one. Changing variables $u=2\pi|\xi|t$ for $\xi\ne0$ thus bounds all $|m_{\epsilon,R}|$ by $6/\pi$, including $\xi=0$ where the multiplier is zero. For fixed $\epsilon$ the limit $m_\epsilon(\xi)$ as $R\to\infty$ exists by the same tail estimate. Dominated convergence with weight $|\mathcal F_2 f|^2$ gives $L^2$ convergence of the convolutions to $\mathcal F_2^{-1}(m_\epsilon\mathcal F_2 f)$. The omitted physical tail is bounded by $\pi^{-1}(2/R)^{1/2}\|f\|_2$ for every $x$. The pointwise limit is therefore $H_\epsilon f$, which agrees almost everywhere with the $L^2$ limit by passage to an almost everywhere convergent subsequence.

To evaluate the small-cutoff limit, let $a>0$. Using $\sin u/u=\int_0^1\cos(su)\,ds$, Fubini with the damping factor gives
$$
 \int_0^\infty e^{-au}\frac{\sin u}{u}\,du
 =\int_0^1\frac{a}{a^2+s^2}\,ds=\arctan(1/a).
$$
For $u\ge A\ge1$, the positive weight $e^{-au}/u$ decreases to zero, and integration by parts with primitive $-\cos u$ bounds the damped tail by $2e^{-aA}/A$. On $[0,A]$ dominated convergence applies as $a\downarrow0$. Letting $A\to\infty$ then gives the ordinary improper integral $\int_0^\infty \sin u\,du/u=\pi/2$. It follows that $m_\epsilon(\xi)\to -i\operatorname{sgn}\xi$ at every $\xi$. The same uniform multiplier bound gives $\|H_\epsilon f-H_2 f\|_2\to0$.

Since $|m|=1$ off the null singleton $\{0\}$, Plancherel gives $\|H_2 f\|_2=\|f\|_2$. Also $m^2=-1$ almost everywhere. With the pairing $\langle f,g\rangle=\int f\overline g$, the equality $\overline m=-m$ gives
$$
 \langle H_2 f,g\rangle=-\langle f,H_2 g\rangle\qquad(f,g\in L^2).
$$

For smooth compactly supported $f$, the small-$t$ portion equals
$$
 \frac1\pi\int_\epsilon^1\frac{f(x-t)-f(x+t)}{t}\,dt .
$$
The integrand before $1/\pi$ is bounded by $2\|f'\|_\infty$. The tail $|t|\ge1$ is absolutely integrable at every $x$. The pointwise limit therefore exists, and $L^2$ convergence identifies it as a representative of $H_2 f$. These arguments also apply to smooth $L^2$ functions with bounded derivative. Finally, if $f$ is supported in a bounded interval $I$ up to a null set, then at each $x\notin\overline I$ and for sufficiently small $\epsilon$ the cutoff integral is the ordinary integral over $I$. Along an almost everywhere convergent $L^2$ subsequence this identifies $H_2 f$ almost everywhere off $\overline I$. The same subsequence argument validates the interval example, whose limit was computed everywhere except at $0$ and $1$. $\square$

<a id="smooth-test"></a>

**A smooth Fourier test.** For $a>0$ let $F_a(\xi)=e^{-2\pi a|\xi|}$ in $L^1\cap L^2$. Splitting into positive and negative frequencies, direct inverse integration gives the smooth input $P_a(x)=a/(\pi(a^2+x^2))$, since
$$
 P_a(x)=2\int_0^\infty e^{-2\pi a s}\cos(2\pi x s)\,ds
       =2\operatorname{Re}\frac{1}{2\pi(a-ix)} .
$$
Thus $\mathcal F_2P_a=F_a$. The multiplier weights are $-i$ on the positive half-line and $i$ on the negative half-line. The inverse is
$$
 Q_a(x)=2\int_0^\infty e^{-2\pi a s}\sin(2\pi x s)\,ds
       =\frac{x}{\pi(a^2+x^2)} .
$$
The output is positive for $x>0$ and $H_2P_a=Q_a$ as classes. The same value follows directly from the symmetric cutoff, since
$$
 \frac{P_a(x-t)-P_a(x+t)}{t}
 =\frac{4ax}{\pi(a^2+(x-t)^2)(a^2+(x+t)^2)} .
$$
For $x\ne0$, write $D_-=a^2+(x-t)^2$ and $D_+=a^2+(x+t)^2$. The identity
$$
 \frac{1}{D_-D_+}
 =\frac{1}{4(a^2+x^2)}
   \left(\frac{2-t/x}{D_-}+\frac{2+t/x}{D_+}\right)
$$
follows by multiplication. Integrated from $0$ to $R$, the bracket equals
$$
 \int_{-R}^{R}\frac{dt}{a^2+(t-x)^2}
 -\frac{1}{2x}\log\frac{a^2+(R-x)^2}{a^2+(R+x)^2}.
$$
The first term tends to $\pi/a$ by the arctangent primitive and the logarithm tends to zero. Substituting this into the paired integral with the outer factor $1/\pi$ gives $Q_a(x)$. For $x=0$ the paired integrand is zero by evenness. This checks the sign and the factor $1/\pi$ in physical space.

<a id="cz-decomposition"></a>

## Lemma 2: the dyadic Calderón–Zygmund decomposition

Let $f\in L^1$ and $\alpha>0$. There are pairwise disjoint dyadic intervals $I_j$, a good function $g$, and bad pieces $b_j$, with $f=g+b$ and $b=\sum_j b_j$ in $L^1$, such that
$$
 \begin{aligned}
 \alpha&< |I_j|^{-1}\int_{I_j}|f|\le2\alpha,
 & \sum_j |I_j|&\le\alpha^{-1}\|f\|_1,\\
 \|g\|_\infty&\le2\alpha,
 & \|g\|_2^2&\le2\alpha\|f\|_1,\\
 \operatorname{supp} b_j&\subseteq\overline I_j,\qquad \int b_j=0,
 & \sum_j\|b_j\|_1&\le2\|f\|_1 .
 \end{aligned}
$$
If $f\in L^2$ as well, the sum defining $b$ converges in $L^2$.

**Proof.** Use the half-open grid $[k2^n,(k+1)2^n)$ for integers $k,n$. Select inclusion-maximal intervals among those on which the average of $|f|$ is strictly greater than $\alpha$. Every interval with that property is contained in a maximal one, because intervals with length at least $\|f\|_1/\alpha$ have average at most $\alpha$. Two dyadic intervals that meet are nested, so the maximal intervals are disjoint. The dyadic parent of a maximal interval has twice its length and average at most $\alpha$. Its integral bounds that over the child, giving the factor two. Summing the lower average inequality gives the length bound. The grid is countable, and the selection allows an empty family.

Write $\Omega=\bigcup_j I_j$. Outside $\Omega$, all dyadic intervals containing the point have average at most $\alpha$. At almost every point the [differentiation of interval averages](03-landau-window-criterion.md#almost-everywhere-differentiation-of-an-interval-integral) applies to $|f|$ on shrinking dyadic intervals, giving $|f|\le\alpha$ there. Set $f_{I_j}=|I_j|^{-1}\int_{I_j}f$, let $g=f$ off $\Omega$ and $g=f_{I_j}$ on $I_j$, and put $b_j=(f-f_{I_j})\mathbf 1_{I_j}$. Thus $\int b_j=0$ also for complex $f$. The triangle inequality gives $\|g\|_1\le\|f\|_1$, $\|g\|_\infty\le2\alpha$ and $\|b_j\|_1\le2\int_{I_j}|f|$. Multiplying the first good bound by the second proves the squared $L^2$ estimate. Absolute summability in $L^1$ and disjointness identify the sum with $f-g$. If $f\in L^2$, then $b=f-g\in L^2$. The squared $L^2$ error of a finite partial sum is the integral of $|b|^2$ over the unused intervals, which tends to zero by dominated convergence. $\square$

<a id="weak-endpoint"></a>

## Proof of weak type $(1,1)$

Start with $f\in L^1\cap L^2$. Decompose at $\alpha=\lambda>0$. If $I_j$ has center $c_j$ and length $\ell_j$, let $I_j^*$ be the open concentric interval of length $3\ell_j$ and let $E=\bigcup_j I_j^*$. Then $|E|\le3\|f\|_1/\lambda$. By Lemma 1 the following ordinary integral represents $H_2 b_j$ on the complement of $I_j^*$ up to a null set. Using $\int b_j=0$, it becomes
$$
 H_2 b_j(x)=\frac1\pi\int_{I_j} b_j(y)
       \left(\frac1{x-y}-\frac1{x-c_j}\right)dy .
$$
Here $|x-c_j|\ge3\ell_j/2$ and $|y-c_j|\le\ell_j/2$, so $|x-y|\ge(2/3)|x-c_j|$. Subtract the fractions to obtain
$$
 |H_2 b_j(x)|\le\frac{3\ell_j}{4\pi |x-c_j|^2}\|b_j\|_1,\qquad
 \int_{\mathbb R\setminus I_j^*}|H_2 b_j|\le\frac1\pi\|b_j\|_1.
$$
In the last integral the two rays contribute $\int_{|s|\ge3\ell_j/2}s^{-2}\,ds=4/(3\ell_j)$. The estimate is independent of the length of the bad interval.

For finite partial sums the triangle inequality gives an integral bound by $\pi^{-1}\sum_j\|b_j\|_1$ on $\mathbb R\setminus E$. By Lemma 2 the bad partial sums converge in $L^2$, so their transforms converge to $H_2 b$ in $L^2$. Extract an almost everywhere convergent subsequence and use Fatou on $\mathbb R\setminus E$. This gives $\int_{\mathbb R\setminus E}|H_2 b|\le (2/\pi)\|f\|_1$. Countability permits using a common null set for the single-interval identities. The bound obtained by Fatou is for the transform of the full bad part.

By linearity and Chebyshev, the good part contributes at most $4\lambda^{-2}\|H_2 g\|_2^2\le8\|f\|_1/\lambda$ at threshold $\lambda/2$. The contribution of the bad part off $E$ is at most $2\lambda^{-1}\int_{\mathbb R\setminus E}|H_2 b|$. Adding the exceptional set gives
$$
 |\{|H_2 f|>\lambda\}|
 \le A\,\|f\|_1/\lambda,\qquad A=11+4/\pi .
$$
This elementary constant is sufficient for interpolation.

**Passage to all of $L^1$.** Take $f_n\in L^1\cap L^2$ tending to $f$ in $L^1$, for instance by finite-measure simple-class density. The bound on differences shows that $u_n=H_2 f_n$ is Cauchy in measure on the whole line, in the sense that $|\{|u_n-u_m|>\delta\}|\to0$ for every $\delta>0$. Choose an increasing subsequence $n_j$ with $|\{|u_{n_{j+1}}-u_{n_j}|>2^{-j}\}|\le2^{-j}$. The union of these exceptional sets from index $J$ onward has measure tending to zero as $J\to\infty$. Almost everywhere, the subsequence is consequently pointwise Cauchy with a finite limit $u$. The entire sequence converges to $u$ in measure. Indeed, for $n,m$ sufficiently large the measure of $\{|u_n-u_m|>\delta/2\}$ is arbitrarily small, and Fatou along $m=n_j$ gives the same upper bound for $\{|u_n-u|>\delta\}$. Uniqueness in measure and the difference bound applied to any two approximating sequences identify the same class $u$.

Set $H_1 f=u$. Addition and scalar multiplication preserve convergence in measure, by superlevel inclusion, so $H_1$ is linear. Constant approximation verifies agreement with $H_2$ on the intersection. At almost every point where $|u|>\lambda$ the converging subsequence eventually has modulus greater than $\lambda$. Fatou on this strict superlevel gives $|\{|H_1 f|>\lambda\}|\le A\|f\|_1/\lambda$. This bound on differences proves uniqueness among linear extensions with a weak $(1,1)$ bound. It also gives an explicit continuity statement for $L^1$ approximation in the topology of convergence in measure.

<a id="strong-bounds"></a>

## Proof of the strong bounds and agreement on intersections

On $L^1+L^2$ define $Tf=H_1 f_1+H_2 f_2$ for $f=f_1+f_2$ with $f_1\in L^1$ and $f_2\in L^2$. For any two splittings the difference of their first components is the negative of the difference of their second components and belongs to both endpoint spaces. Endpoint agreement makes the formula independent of the splitting. The map is linear into $L^0$, hence sublinear in modulus. Its two weak bounds are $(1,1)$ with constant $A$ and $(2,2)$ with constant one by the isometry. The published [diagonal Marcinkiewicz theorem](14-marcinkiewicz-interpolation.md#proof-of-the-finite-endpoint-theorem) applies directly. For every $1<p<2$, $L^p\subset L^1+L^2$ by the high- and low-amplitude split, and $H_p=T|_{L^p}$ is bounded into $L^p$. Thus all the operators with indices at most two are restrictions of the same $T$.

For $2<p<\infty$ let $q=p/(p-1)$, so $1<q<2$. Use the integral pairing linear in the first argument. For each $f\in L^p$, the conjugate-linear functional $g\mapsto-\int f\overline{H_q g}$ on $L^q$ has norm at most $\|H_q\|\,\|f\|_p$ by Hölder. By $L^q$ duality it has a unique representing class $H_p f\in L^p$, with the same bound, and this construction is linear in $f$.

For $f\in L^p\cap L^2$ and a finite-measure simple class $g$, we have $g\in L^q\cap L^2$ and $H_q g=H_2 g$. The representation formula and skew-adjointness then give $\int (H_p f-H_2 f)\overline g=0$. Both outputs are locally integrable by Hölder. Testing on the indicators of measurable subsets of each $[-N,N]$ shows the difference vanishes almost everywhere there. Its real and imaginary parts each have zero integral on their positive and negative sets. Let $N\to\infty$ to obtain $H_p f=H_2 f$. This also proves the extension property and, by simple-class density, uniqueness of the bounded operator agreeing with $H_2$ on the core.

Finally let $1\le p,r<\infty$ and $f\in L^p\cap L^r$. Put $f_n=f\mathbf 1_{[-n,n]}\mathbf 1_{\{|f|\le n\}}$. These bounded finite-support inputs lie in $L^2$ and converge to $f$ in both endpoint norms by dominated convergence, including at exponent one. Their transforms coincide with $H_2 f_n$ for every index. Norm convergence of the outputs for indices above one implies convergence in measure by Chebyshev. The weak estimate gives the same convergence at index one. Uniqueness in measure shows $H_p f=H_r f$ on the intersection.

## Notes on limits and on Chapter 14

The weak endpoint is a class obtained by approximating the input in $L^1$ and taking the output limit in measure. For arbitrary $L^2$ data the kernel argument gives an $L^2$ limit of the full family $H_\epsilon f$, which also implies convergence in measure and allows almost everywhere subsequences. The proof gives the full pointwise limit for the smooth inputs and for the interval example where it is finite. A maximal truncation estimate and almost everywhere convergence of the full principal-value family for general $L^1$ inputs are outside the theorem's scope. The [maximal truncation companion](14-maximal-hilbert-transform.md#the-maximal-theorem) proves both results and identifies the principal value with this same class.

Masullo's Hardy–Sobolev setup uses Fourier–Mellin analysis in logarithmic coordinates and a specified strip. Here the input is a scalar function on the additive line, and the only singular integral is the Hilbert transform. In the pinned A2 production, the auxiliary scattering coordinates instead carry an operator using $\int\kappa(t)u(x+t)\,dt$ under a continuous compact-support kernel hypothesis. In standard convolution coordinates that kernel is $k(t)=\kappa(-t)$. The pinned proof first produces a Bochner integral in an $L^2$ space and then identifies a representative by finite-measure tests. In this companion, Young applies to each finite annular kernel, and the multiplier limit, followed by cancellation, supplies the singular operator. This classical [Expository] result gives background for Chapter 14. The source-reading record identifies the actual formal convolution and its consumers. In particular, the identity $H_2^2=-\mathrm{Id}$ describes the multiplier operator here. A2’s idempotent and trace inputs retain their original hypotheses and status. [Source ledger](../sources/SOURCES.md#ch14-hilbert-transform-sources)

**Classical references.** Calderón and Zygmund developed the decomposition in *On the existence of certain singular integrals*. Grafakos treats the real-line Hilbert kernel and its multiplier in *Classical Fourier Analysis*, third edition, §5.1, and the decomposition and weak bound for singular integrals in §5.3. The present proof uses Chapter 3 differentiation and the Chapter 14 interpolation theorem. [Bibliographic details](../sources/SOURCES.md#ch14-hilbert-transform-sources)

The [Hardy boundary companion](14-hardy-boundary-and-riesz-projections.md) uses the same Hilbert transform to identify the boundary values of upper-half-plane Hardy functions.
