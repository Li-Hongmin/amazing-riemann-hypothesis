# Whittaker–Shannon sampling and aliasing

This Chapter 3 companion proves the classical sampling theorem for the entire representatives of bandlimited $L^2$ functions. [Expository]

## Motivation

The real-line Paley–Wiener theorem gives an entire representative whenever an $L^2$ spectrum is confined to a finite interval. How many values on a real lattice determine that representative? At the critical spacing the lattice values are the Fourier coefficients of the spectrum on its band, up to a fixed normalization. A coarser lattice can identify two different frequency bands because the phase on that lattice repeats. [The real-line Paley–Wiener theorem](REAL_LINE_L2_PALEY_WIENER_TEXTBOOK_EN.md)

## Two examples to keep in view

Fix $B>0$. With the negative sign in the synthesis integral, a unit-height rectangular spectrum on $[-B,B]$ yields $2B\operatorname{sinc}(2Bz)$. At the lattice points $n/(2B)$ it has just one nonzero sample. The triangular spectrum of height one on the same band yields $B\operatorname{sinc}^2(Bz)$. Its samples vanish at the nonzero even lattice indices and form a nonzero tail on the odd indices. We will compute both reconstructions and their norms. Here $\operatorname{sinc}(w)=\sin(\pi w)/(\pi w)$, with the removable value $\operatorname{sinc}(0)=1$.

## Definitions and point evaluation

Write $I=[-B,B]$ and $T=1/(2B)$. All real-line and band integrals use Lebesgue measure. Use the same Fourier operators as the Paley–Wiener companion. For integrable input they are
$$
 \mathcal Fg(x)=\int_{\mathbb R}g(t)e^{-2\pi ixt}\,dt,
 \qquad
 \mathcal F^{-1}f(t)=\int_{\mathbb R}f(x)e^{2\pi ixt}\,dx.
$$
In $L^2$ these are inverse unitary operators, and integral transforms of $L^1\cap L^2$ inputs represent the corresponding classes. We call $g=\mathcal F^{-1}f$ the spectrum of the real-axis class $f$ in this convention. Using $\mathcal Ff$ instead reflects the spectrum, which preserves the symmetric band. [Chapter 14, real-line Plancherel](14-masullos-trace-formula-route.md#mellinplancherel-on-the-positive-multiplicative-group)

For $g\in L^2(I)$, use extension by zero to regard it as a real-line spectrum. Define
$$
 F_g(z)=\int_I g(t)e^{-2\pi izt}\,dt,\qquad PW_B=\{F_g:g\in L^2(I)\}.
$$
The published Paley–Wiener theorem gives the entire extension. The integral is determined by the class of $g$ and Plancherel gives $\|F_g\|_{PW_B}=\|F_g|_{\mathbb R}\|_2=\|g\|_{L^2(I)}$. If two continuous functions agree almost everywhere on the real line, they agree everywhere there, since a nonzero difference persists on an open interval. For entire functions the identity theorem then gives equality on $\mathbb C$. In particular every sample is a value of this canonical representative. Changing an arbitrary real $L^2$ representative at each lattice point leaves its class unchanged and can change the entire list of its assigned values.

Use the inner product $\langle u,v\rangle=\int_I u(t)\overline{v(t)}\,dt$, linear in the first entry. For $z=x+iy$, let $k_z(t)=e^{2\pi i\overline zt}$. Then $F_g(z)=\langle g,k_z\rangle$ and
$$
 \|k_z\|_2^2=D_B(y),\qquad
 D_B(y)=\int_{-B}^B e^{4\pi yt}\,dt
 =\begin{cases}
 \dfrac{\sinh(4\pi By)}{2\pi y}, & y\ne 0,\\
 2B,&y=0.
 \end{cases}
$$
Thus $|F_g(z)|\le\sqrt{D_B(y)}\|F_g\|_{PW_B}$. The evaluation norm is exactly $\sqrt{D_B(y)}$, by taking $g=k_z/\|k_z\|_2$. We have $T D_B(0)=1$ and $\sqrt{T D_B(y)}\le e^{2\pi B|y|}$ by bounding the exponential on $I$.

## Lemma: the normalized frequency basis

The functions $u_n(t)=\sqrt{T}\,e^{2\pi inTt}$, $n\in\mathbb Z$, are an orthonormal basis of $L^2(I)$.

**Proof.** The inner product is $T\int_I e^{2\pi i(n-m)Tt}\,dt$. For $m=n$ it is $T(2B)=1$. For $m\ne n$ the exponential has the same value at the two endpoints, so its integral is zero. For completeness, identify $[-B,B)$ with a fundamental interval of the circle of length $2B$. Endpoints are negligible and every measurable function on the interval determines an almost-everywhere class on the circle. Pullback of probability Haar measure is $T\,dt$, so restriction to the interval followed by multiplication by $\sqrt T$ is a unitary map onto $L^2(I,dt)$. It takes the complete family of circle characters to $u_n$. The circle density theorem supplies completeness. [Chapter 14, Fourier completeness on the circle](14-masullos-trace-formula-route.md#14421-fourier-completeness-on-the-circle-and-pointwise-reconstruction)

## The critical sampling theorem

The map $U_B:PW_B\to\ell^2(\mathbb Z)$ given by $(U_B F)_n=\sqrt T\,F(nT)$ is a complex linear isometric isomorphism. In particular the unweighted sample sequence $a_n=F(nT)$ satisfies
$$
 \|F\|_{PW_B}^2=T\sum_{n\in\mathbb Z}|a_n|^2,
 \qquad
 F(z)=\sum_{n\in\mathbb Z}a_n\operatorname{sinc}(z/T-n).
$$
Every $a\in\ell^2(\mathbb Z)$ is the unweighted sample sequence of a unique $F\in PW_B$.

**Proof of the isomorphism and reconstruction.** For $F=F_g$, the coefficient of $u_n$ is $\langle g,u_n\rangle=\sqrt T\,a_n$. For any finite $E\subset\mathbb Z$, let $g_E=\sum_{n\in E}\sqrt T\,a_nu_n$. This is the orthogonal projection of $g$ onto the span indexed by $E$. The Pythagorean identity and density of finite linear combinations imply $g_E\to g$ in $L^2(I)$ as $E$ ranges over the finite sets ordered by inclusion. Indeed, after $E$ contains the indices of a chosen approximating polynomial, the projection error is at most the polynomial's error. Taking the limit of $\|g_E\|_2^2=\sum_{n\in E}T|a_n|^2$ proves the norm identity. Conversely, given $b\in\ell^2(\mathbb Z)$, the finite sums of $b_nu_n$ are Cauchy by orthonormality and converge to a spectrum with coefficients $b_n$. The sample sequence of its representative is $a_n=b_n/\sqrt T$. The norm identity gives injectivity.

Integration on the band gives $F_{u_n}(z)=T^{-1/2}\operatorname{sinc}(z/T-n)$, including its value at $z=nT$. In fact, $T\int_I e^{-2\pi i(z-nT)t}\,dt$ equals the displayed sinc by the exponential antiderivative and equals one at the removable point. Therefore $F_{g_E}$ is the reconstruction sum over $E$. Plancherel and the orthogonality identity give the exact squared real-line error
$$
 \|F-F_{g_E}\|_{PW_B}^2=T\sum_{n\notin E}|a_n|^2 .
$$
In particular the usual symmetric truncations use $E=\{-N,\ldots,N\}$. The argument also gives convergence along any increasing exhaustion of $\mathbb Z$ by finite sets. At a lattice point $mT$, the translates are cardinal: $\operatorname{sinc}(m-n)$ is one for $m=n$ and zero otherwise. This checks the interpolation normalization directly.

**Proof of uniform convergence.** For a finite set $E$, apply the evaluation bound to $g-g_E$. The error at $x+iy$ is at most $\sqrt{T D_B(y)}(\sum_{n\notin E}|a_n|^2)^{1/2}$. This gives uniform convergence on $\mathbb R$ with constant one and on any compact $K\subset\mathbb C$ with constant $e^{2\pi B Y}$ for $Y=\max_{z\in K}|\operatorname{Im}z|$. The same estimate holds on the full strip $|\operatorname{Im}z|\le Y$.

There is also a uniform bound for the tail of the sum of absolute values. Since $\langle u_n,k_z\rangle=F_{u_n}(z)$, basis Parseval for $k_z$ gives
$$
 \sum_{n\in\mathbb Z}|\operatorname{sinc}(z/T-n)|^2=T D_B(y).
$$
For every finite $J\subset\mathbb Z\setminus E$, Cauchy–Schwarz now gives
$$
 \sum_{n\in J}|a_n\operatorname{sinc}(z/T-n)|
 \le \sqrt{T D_B(y)}\left(\sum_{n\notin E}|a_n|^2\right)^{1/2}.
$$
Taking the supremum over such $J$ proves the claimed uniform absolute-tail estimate on each strip. All enumeration orders give the same sum there. The estimate controls the supremum of the absolute tail *after summing*. The sum of individual real-axis suprema is $\sum_n|a_n|$, which can diverge. For example, the isomorphism permits $a_n=(1+|n|)^{-1}$.

## The rectangular and triangular spectra

**Rectangle.** For $g_{\rm r}=\mathbf 1_I$, the integral equals $\sin(2\pi Bz)/(\pi z)=2B\operatorname{sinc}(2Bz)$ with value $2B$ at zero. Its samples are $a_0=2B$ and $a_n=0$ for $n\ne0$. The reconstruction thus consists of $2B$ times the central sinc. Direct integration of $|g_{\rm r}|^2$ gives $\|F_{g_{\rm r}}\|_{PW_B}^2=2B$. The sample squared norm is $4B^2$, and $T(4B^2)=2B$.

**Triangle.** Put $q=\mathbf 1_{[-B/2,B/2]}$. The overlap length of $[-B/2,B/2]$ and $[t-B/2,t+B/2]$ is $(B-|t|)_+$. Thus $g_{\rm t}(t)=(1-|t|/B)_+=(q*q)(t)/B$, where $v_+=\max(v,0)$ and $(q*q)(t)=\int q(u)q(t-u)\,du$. Fubini applies to the resulting double integral since both variables are confined to a bounded rectangle and the exponential is bounded there for fixed $z$. The integral is therefore
$$
 F_{g_{\rm t}}(z)=\frac1B\left(\int_{-B/2}^{B/2}e^{-2\pi izt}\,dt\right)^2
                 =B\operatorname{sinc}^2(Bz).
$$
Its sample at zero is $B$. For $n\ne0$ the sample is $B\operatorname{sinc}^2(n/2)$, hence zero for even $n$ and $4B/(\pi^2 n^2)$ for odd $n$. The reconstruction is the identity
$$
 B\operatorname{sinc}^2(Bz)
 =B\operatorname{sinc}(2Bz)
 +\frac{4B}{\pi^2}\sum_{\substack{n\in\mathbb Z\\ n\ {\rm odd}}}
        \frac{\operatorname{sinc}(2Bz-n)}{n^2}.
$$
The spectral norm is independent of the sampling calculation:
$$
 \|F_{g_{\rm t}}\|_{PW_B}^2
 =2\int_0^B(1-t/B)^2\,dt=\frac{2B}{3}.
$$
The unweighted sample squared norm is $4B^2/3$ by sample Parseval. Equivalently, the displayed sample values and this norm give $\sum_{n\in\mathbb Z,\ n\ {\rm odd}}n^{-4}=\pi^4/48$. The norm of the signal itself is $\sqrt{2B/3}$, compared with $\sqrt{2B}$ for the rectangle.

## Changing the spacing

### What the lattice measures

Let $h>0$ be the spacing and $s=1/h$ the sampling frequency. On the half-open fundamental interval $J=[-s/2,s/2)$ define
$$
 p_s(t)=\sum_{j\in\mathbb Z}g(t+js).
$$
Use a representative of $g$ extended by zero outside $I$. Only finitely many indices can meet $I$ as $t$ ranges over $J$, since $|j|s\le B+s/2$ for any such index. Each summand is square integrable on $J$, so $p_s$ determines an $L^2(J)$ class independent of the chosen representative. Decomposing the synthesis integral into the translates $J+js$ and using $e^{-2\pi i nhjs}=1$ gives
$$
 F_g(nh)=\int_J p_s(t)e^{-2\pi inht}\,dt .
$$
The samples are therefore the coefficients of the folded spectrum in the normalized frequency basis, divided by $\sqrt h$. In particular $h\sum_n|F_g(nh)|^2=\int_J|p_s(t)|^2\,dt$, and two spectra give the same samples exactly when their folded spectra agree almost everywhere. At $s=2B$ the band is already one fundamental interval up to its endpoints. Coincidence of the two endpoint phases has no effect on an $L^2$ spectrum.

### Strict undersampling gives a nonzero kernel

Suppose $s<2B$, equivalently $h>T$. Set $\delta=\frac12\min(s,2B-s)>0$ and take $A=[-s/2-\delta/2,-s/2+\delta/2]$. The intervals $A$ and $A+s$ have length $\delta$, are disjoint because $\delta<s$, and lie strictly inside $[-B,B]$ because $s+\delta<2B$. Define the actual $L^2$ spectrum $g=\mathbf 1_A-\mathbf 1_{A+s}$. Its squared norm is $2\delta>0$, so its representative $F_g$ is nonzero by Plancherel. Translation of the second integral gives
$$
 F_g(z)=(1-e^{-2\pi isz})\int_A e^{-2\pi izt}\,dt.
$$
At $z=nh$ the prefactor is zero for every $n\in\mathbb Z$. Thus distinct functions in the same $PW_B$ can have identical samples at every lattice point. The construction needs the strict gap $2B-s>0$. Critical-spacing injectivity follows from the coefficient isomorphism above.

### Oversampling and the band projection

Suppose $s>2B$, equivalently $h<T$. Put $C=s/2$, so $h$ is critical for $PW_C$. Use the critical isomorphism $U_C G=(\sqrt h\,G(nh))_n$. Under $U_C$, the smaller space $PW_B$ corresponds to a closed proper subspace of $\ell^2(\mathbb Z)$, since the spectra in $L^2([-C,C])$ belonging to it vanish almost everywhere outside $I$. The samples still determine $F$ uniquely and satisfy $h\sum_n|F(nh)|^2=\|F\|_{PW_B}^2$. Their redundancy means that the sequence must belong to this subspace.

To see the constraint directly, start with any sequence $a\in\ell^2(\mathbb Z)$. Its unique interpolant in $PW_C$ is $G=U_C^{-1}(\sqrt h\,a)$. If $g_C$ is its spectrum, the orthogonal projection onto $PW_B$ is $P_B G=F_{\mathbf 1_I g_C}$, since the discarded spectrum is orthogonal to every spectrum supported in $I$. The sequence of projected samples is the orthogonal projection of $a$ onto the unweighted sample image, because $U_C$ is unitary and $\sqrt h$ is a common scalar. The interpolation in $PW_B$ exists exactly when this projection fixes $a$. For instance the sequence with $a_0=1$ and all other entries zero has $PW_C$ spectrum $h\,\mathbf 1_{[-C,C]}$, which has positive squared norm outside $I$.

For the corresponding reconstruction, apply $P_B$ to the critical sinc series in $PW_C$. The $n$th cardinal sinc in that series has spectrum $h\,\mathbf 1_{[-C,C]}(t)e^{2\pi inht}$. Its projection is $2Bh\,\operatorname{sinc}(2B(z-nh))$. Hence
$$
 (P_B G)(z)=2Bh\sum_{n\in\mathbb Z}a_n\operatorname{sinc}(2B(z-nh)).
$$
Finite sums converge in the band norm by boundedness of $P_B$ and uniformly on the real line and compact complex sets by the evaluation estimate. For valid data $P_B G=G=F$. Each projected kernel generally contributes at several lattice points, so its role is to reconstruct valid data through the band projection.

## Remarks on the book and sources

At the critical spacing the sampling coordinates are exactly the coordinates of the band spectrum in a complete orthonormal basis. A coarser spacing measures the sum of translated spectral pieces, and a finer spacing embeds the band isometrically into a proper sequence subspace after rescaling.

This is a classical companion to the [Chapter 3 Landau-window discussion](03-landau-window-criterion.md). P5 uses a half-plane Laplace representation, real-input growth and local poles. The sampling theorem has the separate hypothesis of compact $L^2$ frequency support. It adds no implication to P5, changes no RH status and gives no new conclusion about zeta or $L$-function zeros.

The cited A2 Fourier bodies concern almost-everywhere compatibility, a convolution multiplier and a weighted norm bound. The pinned Mathlib circle series supplies a separate comparison for the Hilbert basis step. The sampling, error, aliasing and oversampling results above are classical proofs in the book. [Sources and declaration map](../sources/SOURCES.md#ch03-bandlimited-sampling-sources)

With strict bandwidth slack, a smooth frequency window gives a rapidly decaying reconstruction kernel and explicit local truncation and noise bounds. [Expository] [Smooth-window oversampling: rapid truncation and noise stability](SMOOTH_WINDOW_OVERSAMPLING_TEXTBOOK_EN.md)
