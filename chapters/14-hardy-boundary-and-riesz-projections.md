# Hardy boundary values and Riesz projections on the upper half-plane

[Expository] The theorem and its proofs in this companion are classical.

## Motivation

An $L^p$ function on the line has a harmonic extension given by the Poisson integral. To obtain a holomorphic extension, its real and imaginary parts must also satisfy the Cauchy–Riemann equations. The Hilbert transform gives the corresponding relation on the boundary. The Riesz projections extract the two parts of the data that extend holomorphically to opposite half-planes.

There are two questions. Given data on the line, which part does the Cauchy integral extend to the upper half-plane? Given a holomorphic function with bounded horizontal $L^p$ norms, do both its boundary values and the reconstruction formula follow from that bound? We will answer the second question by moving a Cauchy contour from an interior horizontal line toward the boundary.

## Example 1. A pair of rational boundary values

Let $a>0$. The [Hilbert transform companion](14-hilbert-transform.md#smooth-test) computes the Poisson kernel pair
$$
 p_a(x)=\frac{a}{\pi(x^2+a^2)},\qquad
 q_a(x)=\frac{x}{\pi(x^2+a^2)},\qquad Hp_a=q_a .
$$
These kernels belong to every $L^p$ with $1<p<\infty$. Combining the two fractions gives
$$
 \frac{p_a(x)+i q_a(x)}2=-\frac{1}{2\pi i(x+ia)},\qquad
 \frac{p_a(x)-i q_a(x)}2=\frac{1}{2\pi i(x-ia)} .
$$
The poles lie at $-ia$ and $ia$, respectively. The first fraction has the upper-half-plane extension $G_a(z)=-1/(2\pi i(z+ia))$. At height $y>0$, the change of variables $x=(a+y)u$ gives
$$
 \|G_a(\cdot+iy)\|_p^p
   =\frac{(a+y)^{1-p}}{(2\pi)^p}
      \int_{\mathbb R}(1+u^2)^{-p/2}\,du .
$$
The integral is finite by comparison to $|u|^{-p}$ at infinity. The supremum over $y>0$ is the boundary $L^p$ norm raised to the $p$-th power, obtained as $y\downarrow0$. The other fraction has the conjugate extension $z\mapsto \overline{G_a(\bar z)}$ on the lower half-plane with the same bounds at depth $y$. For $p=2$, the integral is $\pi$, giving $\|G_a(\cdot+iy)\|_2^2=1/(4\pi(a+y))$.

The same fractions can be recovered by an ordinary Cauchy integral. In
$$
 \frac{1}{2\pi i}\int_{\mathbb R}\frac{a\,dt}{\pi(t^2+a^2)(t-z)}
$$
the integrand is $O(|t|^{-3})$ on large semicircles. If $\operatorname{Im}z>0$, close the contour clockwise below the line so the only enclosed pole is $-ia$. Its residue is $-1/(2\pi i(-ia-z))$, and the clockwise sign gives $-1/(2\pi i(z+ia))$. If $\operatorname{Im}z<0$, close it counterclockwise above the line. The residue at $ia$ gives $1/(2\pi i(ia-z))=-1/(2\pi i(z-ia))$. The lower Cauchy value is therefore the negative of the lower holomorphic extension computed above.

## Definitions and inherited results

Write $\mathbb C_+=\{x+iy:y>0\}$, $\mathbb C_-=\{x+iy:y<0\}$ and fix $1<p<\infty$. Put $p'=p/(p-1)$. All norms and integrals on the line use Lebesgue measure, and boundary data are complex $L^p$ classes. Our Fourier convention is
$$
 \widehat f(\xi)=\int_{\mathbb R} f(x)e^{-2\pi i x\xi}\,dx
$$
with the positive inverse phase. The same transform pair occurs in the [real-line $L^2$ Paley–Wiener companion](REAL_LINE_L2_PALEY_WIENER_TEXTBOOK_EN.md#definitions-and-theorem). We use the transform convention and ordinary Plancherel compatibility.

The previously constructed Hilbert operator $H$ is bounded on $L^p$ and agrees with the $L^2$ operator on $L^p\cap L^2$. Its $L^2$ multiplier is $-i\operatorname{sgn}\xi$, with the value at zero irrelevant to the $L^2$ identity. For finite exponents including $p=1$, the corresponding class agrees almost everywhere with the principal value of
$$
 \frac1\pi\int_{|t|>\epsilon}\frac{f(x-t)}t\,dt
 \quad\text{as }\epsilon\downarrow0 .
$$
Here the limit is over all positive radii. The weak $L^1$ estimate and the Poisson pair above, including $\widehat{p_y}(\xi)=e^{-2\pi y|\xi|}$ on $L^2$, are inherited. [Hilbert bounds](14-hilbert-transform.md#strong-bounds) · [Full-radius principal values](14-maximal-hilbert-transform.md#the-principal-value-and-its-class) · [Poisson pair](14-hilbert-transform.md#smooth-test)

Define $P_\pm=(I\pm iH)/2$. Write $F_y(x)=F(x+iy)$. The upper-half-plane Hardy space $H^p(\mathbb C_+)$ consists of holomorphic $F$ such that
$$
 \|F\|_{H^p}=\sup_{y>0}\|F_y\|_p<\infty.
$$
A non-tangential limit at $x_0\in\mathbb R$ means a limit as $x+iy\to x_0$ with $|x-x_0|\le A y$, for every finite aperture $A>0$.

**Boundary theorem.** The operators $P_\pm$ are bounded complementary projections on $L^p(\mathbb R)$. The map taking $F\in H^p(\mathbb C_+)$ to its boundary class $f$ is a linear isometric bijection onto $P_+L^p$. The limit is non-tangential almost everywhere and satisfies $\|F_y-f\|_p\to0$. The inverse and the complementary Cauchy identity are
$$
 F(x+iy)=(p_y*f)(x),\qquad
 \frac{1}{2\pi i}\int_{\mathbb R}\frac{f(t)}{t-z}\,dt
 =\begin{cases}
 F(z), & z\in\mathbb C_+,\\
 0, & z\in\mathbb C_- .
 \end{cases}
$$
The hypothesis on $F$ is the supremum over all positive heights. The theorem requires no separate boundary continuity or decay assumption at infinity.

## Lemma 1. Projection algebra on $L^p$

On $L^2$, the multiplier gives $H^2=-I$. For $d\in L^p\cap L^2$, the common image $Hd$ lies in the intersection, so $H^2d=-d$ holds with the $L^p$ operator. The intersection is dense in $L^p$ by truncation in space and amplitude. Continuity of $H^2$ gives the identity on all of $L^p$. The real truncation kernel and the inherited a.e. limit give $H\bar f=\overline{Hf}$.

Now $P_\pm$ are bounded by $(1+\|H\|_{p\to p})/2$, and
$$
 \begin{aligned}
 P_+^2&=(I+2iH-H^2)/4=P_+,\\
 P_-^2&=(I-2iH-H^2)/4=P_-,\\
 P_+P_-&=(I+H^2)/4=0,\qquad P_-P_+=(I+H^2)/4=0,\\
 P_++P_-&=I,\qquad
 \overline{P_+f}=P_-\bar f,\qquad
 \overline{P_-f}=P_+\bar f .
 \end{aligned}
$$
The range of $P_+$ is $\ker P_-$, and the range of $P_-$ is $\ker P_+$. Both are closed. On the common $L^2$ core, $P_+$ multiplies the transform by $\mathbf1_{(0,\infty)}$ and $P_-$ by $\mathbf1_{(-\infty,0)}$, almost everywhere. For a complex class $f=u+iv$ with real $u,v$, the condition $P_+f=f$ is equivalent to $Hf=-if$, hence to $Hu=v$ and $Hv=-u$. In particular $u+iHu=2P_+u$ is in the upper range for every real $u\in L^p$.

## Lemma 2. Cauchy integrals of line data

For $f\in L^p$ and $z\notin\mathbb R$, define
$$
 Cf(z)=\frac1{2\pi i}\int_{\mathbb R}\frac{f(t)}{t-z}\,dt .
$$
For $y>0$, Hölder's inequality and scaling give absolute convergence and
$$
 |Cf(x\pm iy)|\le D_p y^{-1/p}\|f\|_p,\qquad
 D_p=\frac1{2\pi}\left(\int_{\mathbb R}(1+s^2)^{-p'/2}\,ds\right)^{1/p'} .
$$
The derivative under the integral is valid on either half-plane. On a compact subset, the denominators and their squares have reciprocal bounds by a constant on a fixed finite interval of $t$, and by a constant times $|t|^{-1}$ and $|t|^{-2}$, respectively, outside it. The bounds are in $L^{p'}$. The same domination applies to the difference quotient on a small fixed neighborhood of each $z$, so $Cf$ is holomorphic there.

Taking $u=x-t$, the upper and lower Cauchy kernels are $(p_y(u)+i q_y(u))/2$ and $-(p_y(u)-i q_y(u))/2$. We claim $q_y*f=p_y*(Hf)$ pointwise for every $f\in L^p$. For $d\in L^1\cap L^2\cap L^p$, the convolution of $d$ with the $L^2$ kernel $q_y$ has Plancherel transform $\widehat{q_y}\widehat d$. The standard $L^1$-kernel convolution identity on $L^2$ follows from Fubini on $L^1\cap L^2$ and the $L^1$-$L^2$ Young bound by density. Apply it also to $p_y*(Hd)$. The two transforms agree because $H p_y=q_y$. Thus the convolutions agree a.e. They are continuous since translation of either kernel is continuous in $L^{p'}$. This gives pointwise equality. Approximate now in $L^p$ by bounded functions of bounded support. Hölder's inequality and boundedness of $H$ give uniform convergence of the two convolutions in $x$ for each fixed $y$. Accordingly,
$$
 Cf(x+iy)=(p_y*P_+ f)(x),\qquad
 Cf(x-iy)=-(p_y*P_- f)(x).
$$

## Lemma 3. Poisson boundary convergence

For $g\in L^p$, $p_y*g\to g$ in $L^p$ as $y\downarrow0$, and non-tangentially at every Lebesgue point of a locally integrable representative of $g$.

**Norm convergence.** The kernels have integral one by the arctangent primitive. Positivity and Young's inequality give $\|p_y*g\|_p\le\|g\|_p$. Minkowski's integral inequality gives
$$
 \|p_y*g-g\|_p
 \le \int_{\mathbb R}p_y(t)\,\|g(\cdot-t)-g\|_p\,dt.
$$
Translation continuity follows from density of continuous compactly supported functions in $L^p$. For $|t|<\delta$ the translation norm is arbitrarily small when $\delta$ is small. The remaining contribution is bounded by $2\|g\|_p\int_{|t|\ge\delta}p_y(t)\,dt$, which tends to zero for fixed $\delta>0$ because $p_y(t)=y^{-1}p_1(t/y)$.

**Pointwise convergence.** Fix $x_0$ at which the centered averages of $b(s)=|g(x_0+s)-g(x_0)|$ tend to zero. Such points form a full-measure set by [Lebesgue differentiation](03-landau-window-criterion.md#almost-everywhere-differentiation-of-an-interval-integral). In the cone $|x-x_0|\le A y$ we have
$$
 p_y(x-x_0-s)\le C_A\frac{y}{y^2+s^2},
$$
since $s^2\le2(s-(x-x_0))^2+2A^2y^2$. Fix $\eta>0$ and choose $\delta>0$ such that $\int_{|s|\le r} b(s)\,ds\le 2\eta r$ for $0<r\le\delta$. For $0<y<\delta$, the interval $|s|\le y$ contributes at most $2C_A\eta$. On $2^{k-1}y<|s|\le 2^k y$ with $k\ge1$, restricted to $|s|\le\delta$, the contribution is at most $8C_A\eta\,2^{-k}$. This uses the average bound at radius $\min(2^k y,\delta)$, including the last partial annulus. Summing gives a bound independent of $y$ that tends to zero with $\eta$. The far part is at most
$$
 C_Ay\int_{|s|>\delta}\frac{|g(x_0+s)|+|g(x_0)|}{s^2}\,ds,
$$
which tends to zero by Hölder and integrability of the constant term against $s^{-2}$ there. Since $p_y$ has mass one, these estimates bound $|(p_y*g)(x)-g(x_0)|$. The same set of Lebesgue points works for every aperture.

## Proof of the boundary theorem

**Extension from the range.** If $f=P_+ f$, Lemma 2 gives $F=Cf=p_y*f$ on $\mathbb C_+$ and $Cf=0$ below the line. The integral gives holomorphy independently of any frequency characterization. The Poisson norm bound and Lemma 3 give $F\in H^p$, the two boundary limits and $\|F\|_{H^p}=\|f\|_p$. More generally $Cf$ has upper and lower limits $P_+f$ and $-P_-f$ for arbitrary $f\in L^p$, with the lower approach defined by reflection. The upper boundary value minus the lower one is $f$. Their sum is $iHf$. The holomorphic functions on $\mathbb C_-$ with bounded horizontal $L^p$ norms correspond to $P_-L^p$ by conjugating the upper theorem.

**Interior horizontal lines.** Let $F\in H^p(\mathbb C_+)$ and $M=\|F\|_{H^p}$. For $v>0$, apply the disk area mean-value identity to $F$ on the disk of radius $v/2$ about $u+iv$, and then use Hölder for the disk average. The area identity follows by integrating the circle mean-value formula in the radius. Integrating $|F|^p$ first along the horizontal slices of the disk gives at most $vM^p$. Thus
$$
 |F(u+iv)|^p\le \frac{4}{\pi v}M^p .
$$
Fix $s>0$ and $z\in\mathbb C$ with $\operatorname{Im}z\ne s$. Integrate $F(w)/(w-z)$ counterclockwise over $[-R,R]+i[s,T]$ with $T>\max(s,\operatorname{Im}z)$. For $z$ above the line at $s$, the result divided by $2\pi i$ is $F(z)$ when $R>|\operatorname{Re}z|$. For $z$ below the line at $s$, it is zero by Cauchy's theorem. With $s,T$ fixed, each vertical integral has modulus at most
$$
 \frac{(T-s)(4/(\pi s))^{1/p}M}{R-|\operatorname{Re}z|},
$$
so we may let $R\to\infty$. Both horizontal integrals converge absolutely by Hölder. The upper line integral, regardless of orientation, has modulus at most $2\pi D_p M(T-\operatorname{Im}z)^{-1/p}$, which tends to zero as $T\to\infty$. The bottom edge is oriented left to right. We have proved
$$
 \frac1{2\pi i}\int_{\mathbb R}\frac{F_s(t)}{t+is-z}\,dt
 =\begin{cases}
 F(z), & \operatorname{Im}z>s,\\
 0, & \operatorname{Im}z<s .
 \end{cases}
$$

**Passage to the boundary.** Since $1<p<\infty$, the bounded sequence $F_{1/n}$ in the reflexive space $L^p$ has a weakly convergent subsequence $F_{s_j}\rightharpoonup f$. For each fixed $z\notin\mathbb R$, the kernels $t\mapsto (t+is_j-z)^{-1}$ converge to $(t-z)^{-1}$ in $L^{p'}$. Indeed, for large $j$, $s_j<|\operatorname{Im}z|/2$, and the reciprocals are bounded by $((t-\operatorname{Re}z)^2+|\operatorname{Im}z|^2/4)^{-1/2}$. The pairing error from this replacement is bounded by $M$ times the $L^{p'}$ error. Weak convergence applies to the limiting pairing, using the conjugate kernel if the duality pairing is written with conjugation. It follows that $Cf(z)=F(z)$ above and $Cf(z)=0$ below the line. Below the line Lemma 2 gives $p_y*P_- f=0$ for every $y>0$, and Lemma 3 gives $P_-f=0$ in $L^p$. Hence $P_+f=f$.

The extension part now gives the non-tangential limit, convergence of the full family of slices in $L^p$, and the norm equality. Uniqueness of the $L^p$ limit proves uniqueness of the boundary class and removes the initial choice of weak subsequence. The two construction maps are linear and inverse. In particular $H^p(\mathbb C_+)$ is complete, since $P_+L^p$ is closed in $L^p$.

**Behavior at infinity.** Lemma 2 gives $\sup_x|F(x+iy)|\le D_p y^{-1/p}\|f\|_p$. In fact $F(z)\to0$ as $|z|\to\infty$ in each region $\operatorname{Im}z\ge\delta>0$. For compactly supported data the denominator tends uniformly to infinity on the support as $|z|\to\infty$. For general data approximate in $L^p$ and use Lemma 2 uniformly in that region. Also $\|F_y\|_p\to0$ as $y\to\infty$. For data in $L^1\cap L^p$, Young gives $\|p_y*g\|_p\le \|g\|_1 y^{1/p-1}\|p_1\|_p$. Approximation and the Poisson contraction give the claim for $f$. The proof of the theorem only used the interior bound and the horizontal $L^p$ bound to pass to the infinite contour.

## Example 2. Separating two frequency windows

Put
$$
 u_\pm(x)=\int_1^2 e^{\pm 2\pi i x\xi}\,d\xi
 =\frac{e^{\pm4\pi ix}-e^{\pm2\pi ix}}{\pm2\pi i x}\quad(x\ne0),
 \qquad u_\pm(0)=1 .
$$
Each is bounded by $\min(1,1/(\pi|x|))$ away from zero. Thus both lie in every $L^p$ under consideration and in $L^2$. Inverse Plancherel on the integrable indicators gives $\widehat{u_+}=\mathbf 1_{[1,2]}$ and $\widehat{u_-}=\mathbf 1_{[-2,-1]}$ a.e. In particular $Hu_+=-i u_+$ and $Hu_-=i u_-$. For the real data $h=u_++u_-$, the projections give $P_+h=u_+$ and $P_-h=u_-$. Complex conjugation interchanges the two outputs.

At height $y>0$, the Poisson multiplier on the positive window is $e^{-2\pi y\xi}$. Inverting the integrable product and using continuity of both sides gives the upper extension
$$
 (p_y*u_+)(x)=\int_1^2 e^{2\pi i (x+iy)\xi}\,d\xi
     =\frac{e^{4\pi iz}-e^{2\pi iz}}{2\pi i z},\qquad z=x+iy .
$$
For the negative window the corresponding lower extension, at $z=x-iy$, is $(e^{-4\pi iz}-e^{-2\pi iz})/(-2\pi i z)$. The Cauchy integral of $h$ equals the upper expression above and the negative of the lower expression below. For example, at $z=iy$ the upper value is $(e^{-2\pi y}-e^{-4\pi y})/(2\pi y)$, positive and tending to $1$ as $y\downarrow0$. This checks both the Fourier sign and the decay direction. The upper extension selects the positive window of the real function $h$.

## Notes on the exponent range and the strip setting

**The endpoints.** For real $g=\mathbf 1_{[0,1]}$, the published interval calculation gives $Hg(x)=\pi^{-1}\log|x/(x-1)|$ a.e. The right tail is at least $1/(\pi x)$ for $x>1$, and the logarithmic divergence as $x\to1$ gives unbounded essential supremum. Since $|P_\pm g|\ge |Hg|/2$ for this real input, neither formula extends as a bounded operator on $L^1$ or $L^\infty$ that agrees on the common $L^2$ core. The inherited weak estimate and the triangle inequality for level sets give a weak $L^1$ bound for the formula at $1$. [Interval computation and weak endpoint](14-hilbert-transform.md#interval-example)

**Boundary integrability alone.** The holomorphic function $B(z)=e^{-iz}/(z+i)$ has continuous boundary data in every $L^p$ with $p>1$. At height $y>0$, the same scaling as in Example 1 gives
$$
 \|B(\cdot+iy)\|_p=e^y(1+y)^{1/p-1}
       \left(\int_{\mathbb R}(1+u^2)^{-p/2}\,du\right)^{1/p}.
$$
This grows without bound. Thus even continuous $L^p$ boundary data together with holomorphy leave out a hypothesis of the inverse theorem. The function is uniformly $L^p$ on each bounded range of positive heights, which also illustrates why truncating the height range changes the assertion.

**Masullo's vertical strips.** Masullo's $W_I^{s,2}(G)$ uses a prescribed real-part interval $I$ in the Mellin parameter, a weighted quadratic norm and Sobolev order. For a positive-width interval, Proposition 9.2.2.4 treats holomorphy in the strip interior and Sobolev traces at its finite boundary lines, with a Mellin isomorphism at even degree. Theorem 9.2.2.6 concerns a nonempty closed interval, an even Sobolev degree, and multiplicative cutoffs, including the band $[1/a,1]$. Here the domain is the scalar additive line with an unweighted $L^p$ norm, one finite boundary, and a supremum over all heights. Under rotation a bounded-width strip still has two finite boundary lines. Its Fourier–Mellin weights and Sobolev trace requirements are additional data. The half-plane theorem leaves the book's strip and trace-formula questions at their existing status. [Masullo, pp. 403–416](https://math216.wordpress.com/wp-content/uploads/2026/11/the-music-of-the-primes.pdf#page=403) · [Chapter 14 strip setup](14-masullos-trace-formula-route.md#hardy-sobolev-strip-setup) · [Open strip questions](14-masullos-trace-formula-route.md#ch14-strip-gap)

**Formal source comparison.** In A2, the scattering convolution starts with continuous compactly supported operator-valued kernels acting by $u(x+t)$ in $L^2$. Its Fourier multiplier is the reflected kernel's Fourier transform. A separate A2 spectral-measure argument factors a representation through a commutative C*-algebra of continuous functions and represents vector functionals by finite measures. The fixed Mathlib analytic Poisson formulas concern circles and disks. The proof above concerns Cauchy integrals of $L^p$ data on the entire line. [Source and declaration ledger](../sources/SOURCES.md#ch14-hardy-projection-sources)

The [Hardy kernel companion](14-hardy-reproducing-kernel.md) takes the positive-frequency representation at $p=2$ as its starting point and derives sharp interior evaluation and least-norm interpolation at finitely many nodes. [Expository]
