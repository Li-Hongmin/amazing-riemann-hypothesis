# The real-line $L^2$ Paley–Wiener theorem

The theorem and proof in this companion are classical textbook mathematics [Expository].

[Whittaker–Shannon sampling and aliasing](WHITTAKER_SHANNON_SAMPLING_TEXTBOOK_EN.md) uses this canonical entire representative to study lattice samples, reconstruction and the effect of changing the sample spacing.

## Motivation

A Fourier integral over a finite interval makes sense at a complex argument. Moving the argument from $x$ to $x+iy$ multiplies the integrand at frequency $t$ by $e^{2\pi yt}$. A finite band therefore gives an entire function whose growth is controlled by the ends of the band. The converse is subtler. A radial bound on an entire function gives no decay along a long vertical edge of a contour. The real-axis $L^2$ condition will help turn radial growth into a bound that works with a contour shift against a smooth test function.

This is a classical companion to Chapter 3. Hadamard factorization uses exponential growth to describe an entire function in terms of its zeros. Here exponential growth and a real-axis norm describe the support of its inverse Fourier transform. The two results have different inputs and conclusions. [Hadamard factorization for entire functions of exponential type](ENTIRE_EXPONENTIAL_TYPE_HADAMARD_FACTORIZATION_TEXTBOOK_EN.md)

## Two frequency windows

Use the forward sign $e^{-2\pi izt}$ and fix $A>0$.

**The symmetric rectangle.** Let $g=\mathbf 1_{[-A,A]}$. Integration over $t$ gives, for $z\ne0$,
$$
 F(z)=\frac{e^{2\pi iAz}-e^{-2\pi iAz}}{2\pi iz}
     =\frac{\sin(2\pi Az)}{\pi z}
     =2A\,\operatorname{sinc}(2Az),
 \qquad \operatorname{sinc}(w)=\frac{\sin(\pi w)}{\pi w}.
$$
At zero the integral has value $2A$, so we use $\operatorname{sinc}(0)=1$. The norm of $g$ is $\sqrt{2A}$. By the horizontal norm identity proved below,
$$
 \int_{\mathbb R}|F(x+iy)|^2\,dx
 =\int_{-A}^{A} e^{4\pi yt}\,dt
 =\begin{cases}
   \sinh(4\pi Ay)/(2\pi y),& y\ne0,\\
   2A,&y=0.
  \end{cases}
$$
On the real axis the same identity and $u=2Ax$ give $\int_{\mathbb R}|\operatorname{sinc}(u)|^2\,du=1$. On the imaginary axis,
$$
 F(iy)=\frac{\sinh(2\pi Ay)}{\pi y}\qquad (y\ne0).
$$
Since $\sinh(2\pi A|y|)$ grows as $e^{2\pi A|y|}/2$, we have $\log|F(iy)|/|y|\to 2\pi A$. The exponential rate $2\pi A$ is attained even though there is a factor of order $|y|^{-1}$ in front of the exponential.

**An asymmetric rectangle.** Take $g=\mathbf 1_{[-A/2,A]}$ with length $L=3A/2$ and midpoint $c=A/4$. Substituting $t=c+u$ gives
$$
 F(z)=L e^{-2\pi icz}\operatorname{sinc}(Lz)
     =\tfrac{3A}{2}e^{-\pi iAz/2}\operatorname{sinc}(3Az/2),
 \qquad F(0)=\tfrac{3A}{2}.
$$
Its real-axis squared norm is $3A/2$. At height $y\ne0$ the squared norm is
$$
 \int_{-A/2}^{A}e^{4\pi yt}\,dt
   =\frac{e^{4\pi Ay}-e^{-2\pi Ay}}{4\pi y}.
$$
In particular the expression is positive for either sign of $y$ and tends to $3A/2$ at zero. Directly on the imaginary axis,
$$
 F(iy)=\frac{e^{2\pi Ay}-e^{-\pi Ay}}{2\pi y}\qquad(y\ne0).
$$
The rates of $\log|F(iy)|/|y|$ are $2\pi A$ as $y\to+\infty$ and $\pi A$ as $y\to-\infty$. The phase from shifting the window has modulus one on the real axis and changes the two growth rates in opposite directions off it.

## Definitions and theorem

All real-line integrals use Lebesgue measure. Use the pair
$$
 \mathcal Fh(x)=\int_{\mathbb R} h(t)e^{-2\pi ixt}\,dt,\qquad
 \mathcal F^{-1}k(t)=\int_{\mathbb R} k(x)e^{2\pi ixt}\,dx
$$
when the input is integrable. On $L^2(\mathbb R)$ these symbols denote inverse unitary operators. For an input in $L^1\cap L^2$, the integral represents the corresponding $L^2$ class almost everywhere. We use this published Plancherel and integral-compatibility result throughout. The variable $t$ is the frequency coordinate of the representation here. The function $g$ is obtained from the real-axis data by $\mathcal F^{-1}$ with the sign just fixed. [Chapter 14, §14.4.2.6](14-masullos-trace-formula-route.md#mellinplancherel-on-the-positive-multiplicative-group)

An $L^2$ class is **supported in** a closed interval if it vanishes almost everywhere off it. An entire function has **exponential type at most $\tau$**, for $\tau\ge0$, if for every $\epsilon>0$ there is a finite $C_\epsilon>0$ such that
$$
 |F(z)|\le C_\epsilon e^{(\tau+\epsilon)|z|}\qquad(z\in\mathbb C).
$$
The quantifier allows growth bounds at rates strictly larger than $\tau$. An estimate with $\epsilon=0$ is a stronger input than we need.

**Theorem (classical Paley–Wiener on the real line).** Fix $A>0$. For an entire function $F$ the following conditions are equivalent.

1. There is a $g\in L^2(\mathbb R)$ supported in $[-A,A]$ such that
   $$
   F(z)=\int_{-A}^{A}g(t)e^{-2\pi izt}\,dt\qquad(z\in\mathbb C).
   $$
2. Its real restriction $f=F|_{\mathbb R}$ lies in $L^2(\mathbb R)$, and $F$ has exponential type at most $2\pi A$.

The integral in condition 1 always constructs an entire function. In either condition the unique class is $g=\mathcal F^{-1} f$ and $\|g\|_2=\|f\|_2$. For $z=x+iy$ the stronger bounds and identity are
$$
 \begin{aligned}
 |F(x+iy)| &\le \|g\|_1 e^{2\pi A|y|}
              \le \sqrt{2A}\,\|g\|_2 e^{2\pi A|y|},\\
 \|F(\cdot+iy)\|_2^2
    &=\int_{-A}^{A}|g(t)|^2 e^{4\pi yt}\,dt
      \le e^{4\pi A|y|}\|g\|_2^2 .
 \end{aligned}
$$
The exponent $2\pi A$ in the pointwise and norm bounds is sharp as a uniform rate for this class, as the symmetric rectangle shows. Equivalently one may require the bound $|F(x+iy)|\le C e^{2\pi A|y|}$ together with $f\in L^2$. [Classical sources and declaration map](../sources/SOURCES.md#ch03-paley-wiener-sources)

## Lemmas for the converse

### A bound in a quadrant

Let $H$ be holomorphic in the interior of a quadrant and continuous on its closure, including the origin. Suppose $|H(z)|\le C e^{K|z|}$ there for finite $C,K\ge0$, and $|H|\le M$ on its two boundary rays, where $M>0$. Then $|H|\le M$ throughout.

**Proof.** Write $\theta_0$ for the middle angle of the quadrant and $w=e^{-i\theta_0}z$. In the rotated sector $|\arg w|\le\pi/4$, choose the holomorphic branch of $w^{3/2}$ with this range of arguments for $w$. Extend the power continuously by zero at the vertex. Then
$$
 \operatorname{Re} w^{3/2}\ge |w|^{3/2}\cos(3\pi/8).
$$
For $\delta>0$ apply the maximum modulus principle on the quadrant cut off at radius $R$ to $H(z)e^{-\delta w^{3/2}}$. The bound on the straight edges is $M$. On the arc it is at most $C\exp(KR-\delta R^{3/2}\cos(3\pi/8))$, which is at most $M$ for all sufficiently large $R$. Any fixed interior point is in all sufficiently large truncated quadrants. Letting $\delta$ tend to zero gives the claimed bound at that point. $\square$

### From radial type to vertical growth

Suppose condition 2 holds. For every $B>A$ there is $D_B<\infty$ such that
$$
 |F(x+iy)|\le D_B(2+|x+iy|)e^{2\pi B|y|}.
$$

**Proof.** Put $\beta=2\pi B$ and choose $\alpha$ with $2\pi A<\alpha<\beta$. Then $|F(z)|\le C e^{\alpha |z|}$ for some $C>0$. Let $Q$ be the entire primitive of $F$ with $Q(0)=0$. The integral on the straight segment to $z$ gives $|Q(z)|\le C |z|e^{\alpha |z|}$. On the real axis Cauchy–Schwarz on the segment with endpoints $0$ and $x$ gives $|Q(x)|\le \|f\|_2\sqrt{|x|}$.

In the upper half-plane use $H_+(z)=e^{i\beta z}Q(z)/(z+i)$. In the lower half-plane use $H_-(z)=e^{-i\beta z}Q(z)/(z-i)$. Each denominator has modulus at least one in its corresponding closed half-plane. On the real axis its modulus is $\sqrt{x^2+1}\ge\sqrt{|x|}$, so both functions are bounded there by $\|f\|_2$. At $z=iy$ in the corresponding half-plane, the denominator has modulus $1+|y|$ and the exponential factor has modulus $e^{-\beta|y|}$. The straight-segment estimate bounds each function there by $C e^{-(\beta-\alpha)|y|}$. In the half-plane of definition each function has at most exponential growth $C|z|e^{\alpha|z|}\le C e^{(\alpha+1)|z|}$. Applying the preceding lemma in both quadrants of each half-plane gives $|H_\pm|\le M$ for $M=\max(1,C,\|f\|_2)$. Consequently
$$
 |Q(z)|\le M(1+|z|)e^{\beta|\operatorname{Im}z|}.
$$
Cauchy's derivative estimate on the circle of radius one centered at $z$ gives $|F(z)|=|Q'(z)|\le M e^\beta(2+|z|)e^{\beta|\operatorname{Im}z|}$. Here we used the primitive to obtain the real-axis boundary control needed by the quadrant lemma. $\square$

## Proof of the theorem

### From a finite band to an entire function

Cauchy–Schwarz on $[-A,A]$ gives $\|g\|_1\le\sqrt{2A}\|g\|_2$. Choose a representative zero off that interval. Changing it on a null set changes none of the integrals. For $|z|\le R$, the sum of the absolute terms of the power series of $e^{-2\pi izt}$ is at most $e^{2\pi RA}$ on the band. Thus integration term by term gives
$$
 F(z)=\sum_{n=0}^\infty\frac{(-2\pi i)^n z^n}{n!}
                       \int_{-A}^{A}t^n g(t)\,dt .
$$
The same majorant gives absolute and uniform convergence on every such disk. This is an entire function. Taking absolute values in the integral gives the asserted pointwise bound since $|e^{-2\pi i(x+iy)t}|=e^{2\pi yt}\le e^{2\pi A|y|}$ on the band. In particular the radial bound holds with no $\epsilon$ loss.

For each fixed real $y$, the tilt $g_y(t)=e^{2\pi yt}g(t)$ belongs to $L^1\cap L^2$, and the whole horizontal line is given by the integral Fourier transform of $g_y$. Integral compatibility identifies this continuous function with $\mathcal F g_y$ almost everywhere in $x$. Plancherel gives the exact norm formula and its bound. At $y=0$ it gives both the real-axis condition and the norm equality.

### From an entire function to a finite band

Set $g=\mathcal F^{-1}f$ in $L^2$. To locate its support, take a nonzero complex test function $\varphi$ that is smooth with compact support in $(A,\infty)$ or in $(-\infty,-A)$. In the first case put $\sigma=1$ and in the second put $\sigma=-1$. Choose $b>A$ such that $\sigma t\ge b$ on the support of $\varphi$ and then fix $B$ with $A<B<b$. Use the entire test transform
$$
 \Psi(z)=\int_{\mathbb R}\overline{\varphi(t)}e^{2\pi izt}\,dt .
$$
Its entireness follows from the same compact-support power-series argument. The positive sign is the inverse Fourier sign. At $z=x+i\sigma v$ with $v\ge0$, its kernel has modulus $e^{-2\pi v\sigma t}\le e^{-2\pi b v}$ on the support. For every integer $N\ge1$ and $z\ne0$, integrating by parts $N$ times gives
$$
 \Psi(z)=\frac{(-1)^N}{(2\pi iz)^N}
          \int_{\mathbb R}\overline{\varphi^{(N)}(t)}e^{2\pi izt}\,dt .
$$
All boundary terms vanish by compact support and every derivative is supported within the original support. Use this estimate for $|z|\ge1$ and the defining integral for $|z|\le1$. There is a constant $E_N$ depending on $\varphi$ and $N$ such that
$$
 |\Psi(x+i\sigma v)|\le E_N(1+|x+i\sigma v|)^{-N} e^{-2\pi b v}
 \qquad(x\in\mathbb R,\ v\ge0).
$$
In particular the estimate holds uniformly in $v$. Take $N=4$ and apply the vertical growth lemma at $B$. For a constant $K$ independent of $x,v$ this gives
$$
 |F(x+i\sigma v)\Psi(x+i\sigma v)|
 \le K(1+|x+i\sigma v|)^{-3}e^{-2\pi(b-B)v}.
$$

For a fixed $Y>0$ use Cauchy's theorem for $F\Psi$ on the rectangle with horizontal sides from $-R$ to $R$ and from $-R+i\sigma Y$ to $R+i\sigma Y$. The two vertical side integrals have total modulus at most $2YK(1+R)^{-3}$, since $|\pm R+i\sigma v|\ge R$ for $0\le v\le Y$. The orientations give the difference of the two left-to-right horizontal integrals up to the vertical terms in either half-plane. Let $R\to\infty$ first. Each horizontal integrand is bounded by an integrable multiple of $(1+|x|)^{-3}$ and the sides tend to zero. We obtain
$$
 \int_{\mathbb R} f(x)\Psi(x)\,dx
   =\int_{\mathbb R} F(x+i\sigma Y)\Psi(x+i\sigma Y)\,dx .
$$
The right-hand side has modulus at most $K e^{-2\pi(b-B)Y}\int_{\mathbb R}(1+|x|)^{-3}\,dx$. Let $Y\to\infty$ to obtain zero. The same estimates shift upward for the right exterior and downward for the left exterior.

To relate this equality to the $L^2$ class, let $f_R=\mathbf 1_{[-R,R]} f$ and $g_R=\mathcal F^{-1}f_R$. The functions $f_R$ belong to $L^1\cap L^2$, and $g_R\to g$ in $L^2$ by unitarity. The inverse integral for $f_R$ is a representative of $g_R$. Fubini, justified by $\|f_R\|_1\|\varphi\|_1<\infty$, gives
$$
 \int_{\mathbb R}g_R(t)\overline{\varphi(t)}\,dt
 =\int_{\mathbb R} f_R(x)\Psi(x)\,dx .
$$
The left side converges by Cauchy–Schwarz to the pairing with $g$. The right side converges to the real-axis integral, since $\Psi$ on the real line belongs to $L^2$ by the test estimate and $f_R\to f$ in $L^2$. Thus $g$ pairs to zero against every smooth compactly supported test on each exterior half-line.

Such tests are dense in the $L^2$ space of each open half-line. Indeed, choose smooth cutoffs with compact support in the half-line, between zero and one, eventually equal to one on each compact subset. For a given $L^2$ class on the half-line, extend by zero and multiply by these cutoffs. The products converge in $L^2$ by dominated convergence. For any fixed cutoff, global smooth compactly supported $L^2$ approximants to the extended class, multiplied by that cutoff, approximate its product in $L^2$. Density and the vanishing pairings therefore give zero on each half-line in $L^2$. This proves support in $[-A,A]$ exactly. Each compact test has a positive distance from the band, even though the density argument covers the entire open exterior.

Apply the forward construction to this $g$. The resulting entire function agrees with $f$ almost everywhere on the real axis by integral compatibility. Since it and $F$ are continuous there, the equality holds everywhere on the real axis, and the identity theorem extends it to $\mathbb C$. Every representation has real restriction $\mathcal Fg$ as a class, so injectivity gives uniqueness of $g$. The forward bounds and norm identity now hold for the original $F$. $\square$

## Remarks on bandwidth and use

**Smallest band and endpoints.** The infimum of the radial type exponents of a nonzero transform with compactly supported $g$ equals $2\pi$ times the essential supremum of $|t|$ on $\{t:g(t)\ne0\}$. Indeed the forward bound works at this essential radius, and a smaller type would give a smaller closed band by the converse. A shifted interval can have a shorter window length, as in the asymmetric example. In general, if $g$ is supported in $[a,b]$, the forward pointwise bound has the factor $e^{2\pi b y}$ for $y\ge0$ and $e^{2\pi a y}$ for $y\le0$. Translating $t$ by the midpoint reduces such a window to a centered one and introduces the phase calculated above.

The values of an $L^2$ representative at the two endpoints are immaterial. Including or omitting those points makes the same $L^2$ support condition. A zero-width window has measure zero and supports only the zero $L^2$ class. On the entire-function side, if the type is at most zero and the real restriction lies in $L^2$, apply the theorem with $A=1/n$ for each positive integer $n$. The same inverse class is supported in the intersection $\{0\}$, since a countable union of null sets is null, and hence $F=0$. A constant function of value one has type zero and fails the real-axis $L^2$ condition. More generally, $e^{-2\pi izt_0}$ has constant modulus one along the real axis. A single spectral point in that sense lies outside the present $L^2$ theorem. Conversely, $e^{-z^2}$ has square-integrable real restriction and grows as $e^{y^2}$ on the imaginary axis, so its inverse has no finite band.

**Convolution of two bands.** The existing Young inequality gives a useful operation on the frequency side. If $g$ and $h$ are $L^2$ classes supported in $[-A,A]$ and $[-D,D]$ with $D>0$, then both are in $L^1$ and $\|g*h\|_2\le\|g\|_1\|h\|_2$. Choose representatives zero off the given bands. The convolution is supported in $[-A-D,A+D]$ because $t=u+v$ on its integrand. For fixed complex $z$, Fubini is justified by the bound $e^{2\pi(A+D)|\operatorname{Im}z|}\|g\|_1\|h\|_1$ on the integral of the modulus after the substitution $t=u+v$. The entire transform of $g*h$ is therefore the product of the two entire transforms. The convolution bound supplies the $L^2$ class of the new window. The contour proof of support uses the Plancherel inverse directly. [Young’s convolution inequality](14-young-convolution.md#youngs-inequality) · [Chapter 14, §14.4.2.7](14-masullos-trace-formula-route.md#fourier-convolution-and-the-reflected-mellin-multiplier)

**The fixed archive at P5.** [Lean, read] <code>Deduction.gm</code> composes a Riesz sum with the real exponential. The <code>PoleData</code> growth field controls it on $u\ge0$ by $Ce^{2u}$, an estimate on the *input*. The transform field is an integral on $u>0$ converging for $\operatorname{Re}s>2$, followed by specified holomorphy and local pole data. The entire-function input of <code>poleData_abstract</code> is a given entire function with nonzero value at $1$, used to extract local logarithmic poles. The family producer <code>poleData</code> supplies the package that <code>lemmaL</code> passes to <code>landau_window</code>. Neither the package nor this consumer asks for a finite band or a square-integrable real trace of an entire Fourier transform. The classical theorem is background for comparing how these transforms use growth. [Chapter 3 §3.3.3](03-landau-window-criterion.md#333-abstract-laplace-pole-packages-poledata) · [Fixed declaration paths](../sources/SOURCES.md#ch03-paley-wiener-sources)

**The fixed archive at the real-line Fourier supply.** [Lean, read] <code>fourAe</code> identifies the Plancherel class with the integral transform for integrable representatives. It is used by <code>fourConv</code> for the reflected convolution symbol, and by <code>planch</code> to estimate the norm of an exponentially tilted compactly supported vector via a vertical line of that symbol. The forward entireness mechanism also occurs in <code>ConvDense.lean</code> for a compactly supported continuous operator kernel, where the determinant of its symbol is used for almost-everywhere invertibility. Those calls use a kernel with support already given. In another part of the archive, the name <code>paley_wiener_decay</code> refers to decay and an integral identity for a cut-off wave transform of smooth tests. The source ledger records its separate consumer. The compact-support converse above is classical exposition. [Chapter 14 Fourier supply](14-masullos-trace-formula-route.md#mellinplancherel-on-the-positive-multiplicative-group) · [Fixed declaration paths](../sources/SOURCES.md#ch03-paley-wiener-sources)

**Masullo’s Hardy–Sobolev theorem.** [Paper; Masullo pp. 414–416] In a positive-width case of Chapter 9, Proposition 9.2.2.4 treats holomorphy in the interior of a vertical strip, Sobolev traces at finite boundary lines, and the Mellin isomorphism at even degree $s$. Theorem 9.2.2.6, *Paley–Wiener Theorem for Hardy–Sobolev Spaces – III*, uses a base interval $I$ and even Sobolev degree $s$ on $\mathbb R_{>0}$. Its exact sequence identifies the Mellin image of the subspace cut to $[1/a,1]$ with a specified entire-extension subspace of the strip Hardy–Sobolev space. The multiplier cut is in the positive multiplicative variable and corresponds to $[-\log a,0]$ in its logarithm. The theorem also describes the Mellin images of the one-sided cut and quotient. This comparison uses Masullo’s own topology, weights and trace hypotheses. The real-line proof here addresses global entire growth and a single $L^2$ trace. [Masullo, pp. 414–416](https://math216.wordpress.com/wp-content/uploads/2026/11/the-music-of-the-primes.pdf#page=414)
