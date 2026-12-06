# Schwartz seminorms and the Fourier transform

*Chapter 17 companion. Living draft.*

## Motivation

The shifted lattice Poisson theorem needs decay of a sampling window and of its **actual Fourier integral**. For a Schwartz window there is a stronger fact behind those two bounds. The transform controls all derivatives at all polynomial weights, and the control is continuous as the input window varies. Differentiation at a frequency inserts a spatial moment. Multiplication by a frequency coordinate transfers a derivative to the input. Together these operations determine which input seminorms control any chosen output seminorm. [Poisson summation on a shifted lattice](17-shifted-lattice-poisson.md#shifted-poisson-theorem)

## First examples

On the line, multiply a translated and modulated Gaussian by a linear polynomial in the displaced coordinate. In frequency, the displaced coordinate becomes a derivative of the centered profile, the modulation sets the frequency centre and the translation contributes a phase. Differentiating the result requires differentiating both the profile and the phase.

In the plane, the real exponent $(2x_1+x_2)^2+(2x_2)^2$ couples the two spatial coordinates. A shear and dilation separate the exponent, while the inverse transpose acts on frequency. The mixed derivative of the transform at zero measures the cross moment of the tilted Gaussian. Both examples are calculated below using the scalar transform established in Chapter 1. [Gaussian transform, Chapter 1 §1.2.2.7](01-statement-and-fidelity.md#1227-from-poisson-summation-to-theta-inversion)

## Definitions

Let $V$ be a finite-dimensional real inner product space with Euclidean volume. Choose orthonormal coordinates and identify $V$ with $\mathbb R^d$. We use the forward transform
$$
\widehat f(\xi)=\int_{\mathbb R^d} f(x)e^{-2\pi i x\cdot\xi}\,dx .
$$
For a multi-index $\alpha\in\mathbb N^d$, set $|\alpha|=\sum_j\alpha_j$, $x^\alpha=\prod_j x_j^{\alpha_j}$ and $\partial^\alpha=\prod_j\partial_j^{\alpha_j}$. Comparisons of multi-indices are componentwise. A smooth complex-valued function is Schwartz if the following quantities are finite for every nonnegative integer $m$ and every $\beta\in\mathbb N^d$.
$$
p_{m,\beta}(f)=\sup_x(1+\|x\|)^m|\partial^\beta f(x)|.
$$
The topology has neighbourhoods of zero given by finitely many strict seminorm bounds. Mathlib uses radial weights and the operator norm of the real iterated Fréchet derivative, with derivative of order zero interpreted as the value. Its seminorms are
$$
s_{k,n}(f)=\sup_x\|x\|^k\|D^n f(x)\| .
$$
Evaluating $D^n f$ on coordinate unit vectors gives every derivative of order $n$. Conversely, expanding on $n$ vectors of norm at most one bounds the norm by $d^n$ times the largest absolute coordinate derivative of order $n$, for $d\ge1$. The binomial formula gives
$$
p_{m,\beta}(f)\le\sum_{j=0}^m\binom mj s_{j,|\beta|}(f),
\qquad
s_{k,n}(f)\le d^n\max_{|\beta|=n}p_{k,\beta}(f).
$$
Thus the two families give the same space and topology. Every $|x^\alpha|$ is bounded by $(1+\|x\|)^{|\alpha|}$. In dimension zero the space is a point of mass one. The transform is the identity, and positive-order derivatives and positive radial weights give zero seminorms. We work in positive dimension below. [Pinned definitions and seminorms](../sources/SOURCES.md#ch17-schwartz-fourier-sources)

## Lemma 1. Integrable moments and frequency derivatives

Fix an integer $M>d$ and put $J_M=\int_{\mathbb R^d}(1+\|x\|)^{-M}\,dx$. The unit ball has finite volume. The shell $2^j\le\|x\|<2^{j+1}$ contributes at most a constant times $2^{j(d-M)}$ for $j\ge0$, so $J_M<\infty$. For every nonnegative integer $r$ and every $\gamma$,
$$
\int_{\mathbb R^d}\|x\|^r|\partial^\gamma f(x)|\,dx
\le J_M p_{M+r,\gamma}(f).
$$
Indeed the integrand is bounded by the indicated seminorm times the integrable weight. Leibniz's rule, and the bound on monomials, show that every $x^\beta f$ and each derivative of it is Schwartz and integrable.

For every multi-index $\beta$,
$$
\partial_\xi^\beta\widehat f(\xi)=(-2\pi i)^{|\beta|}\widehat{x^\beta f}(\xi),
\qquad
\sup_\xi|\partial_\xi^\beta\widehat f(\xi)|
\le(2\pi)^{|\beta|}J_M p_{M+|\beta|,0}(f).
$$

**Proof.** At order zero the integral is the definition. Suppose the formula holds at order $\beta$. The difference quotient of the phase in direction $e_j$ is bounded by $2\pi|x_j|$ because $|e^{it}-1|\le|t|$ for real $t$. The quotient of the integrand is therefore dominated by $(2\pi)^{|\beta|+1}\|x\|^{|\beta|+1}|f(x)|$, which is integrable. Dominated convergence inserts $-2\pi i x_j$ and proves the next derivative. Each resulting integral is continuous in $\xi$ by the integrable majorant of order $|\beta|$. The modulus-one kernel and the moment bound give the uniform estimate. $\square$

## Lemma 2. Integration by parts and frequency weights

For every Schwartz $g$ and every $\alpha$,
$$
\widehat{\partial_x^\alpha g}(\xi)=(2\pi i)^{|\alpha|}\xi^\alpha\widehat g(\xi).
$$

**Proof.** For one coordinate $x_j=t$, fix the other coordinates $x'$, and integrate on $-R\le t\le R$. The endpoint term is the difference of $g(x',t)e^{-2\pi i x\cdot\xi}$ at the two endpoints. Its modulus is at most $2p_{1,0}(g)/(1+R)$. Both $g$ and $\partial_j g$ are absolutely integrable on this line by the bound of weight $M$, since $\|x\|\ge|t|$ and $M>1$. Thus the endpoints vanish and both line integrals converge. The derivative of the kernel is $-2\pi i\xi_j$ times the kernel, so the integration by parts produces $+2\pi i\xi_j$. Fubini applies to the full-space integrals by Lemma 1. Iterating on the Schwartz derivatives of $g$ proves the formula. $\square$

Combining the two lemmas gives
$$
\xi^\alpha\partial_\xi^\beta\widehat f(\xi)
=\frac{(-2\pi i)^{|\beta|}}{(2\pi i)^{|\alpha|}}
 \widehat{\partial_x^\alpha(x^\beta f)}(\xi).
$$
The order on the right matters. Some spatial derivatives can fall on the coordinate factors.

## Theorem. Continuous linearity on Schwartz space

The Fourier integral defines a continuous complex-linear map $\mathcal S(V)\to\mathcal S(V)$. For all $\alpha,\beta$ and integers $M>d$,
$$
\sup_\xi|\xi^\alpha\partial_\xi^\beta\widehat f(\xi)|
\le J_M(2\pi)^{|\beta|-|\alpha|}
\sum_{\substack{\delta\le\alpha\\\delta\le\beta}}
 \binom{\alpha}{\delta}\frac{\beta!}{(\beta-\delta)!}
 p_{M+|\beta|-|\delta|,\,\alpha-\delta}(f).
$$

**Proof.** In the mixed identity, expand
$$
\partial^\alpha(x^\beta f)=
\sum_{\substack{\delta\le\alpha\\\delta\le\beta}}
 \binom{\alpha}{\delta}\frac{\beta!}{(\beta-\delta)!}
 x^{\beta-\delta}\partial^{\alpha-\delta} f .
$$
Here $\beta!=\prod_j\beta_j!$ and the multi-index binomial is the product of the coordinate binomials. Apply the $L^1$ Fourier bound to the sum and Lemma 1 to each term. For the radial output weight, $\|\xi\|\le\sum_j|\xi_j|$ gives
$$
(1+\|\xi\|)^m\le
\sum_{|\alpha|\le m}\frac{m!}{(m-|\alpha|)!\,\alpha!}\,|\xi^\alpha|.
$$
Consequently, with a constant $C_{d,M,m,\beta}$ independent of $f$,
$$
p_{m,\beta}(\widehat f)\le
C_{d,M,m,\beta}\max_{\substack{0\le r\le M+|\beta|\\|\gamma|\le m}}
p_{r,\gamma}(f).
$$
Lemma 1 gives smoothness and this estimate gives Schwartz membership. Complex linearity follows from the absolute integrals. For finitely many output seminorms with assigned positive tolerances, take the union of their finite sets of input seminorms. Making all the latter smaller than a common positive bound ensures all the output tolerances. Thus the map is continuous at zero and, by linearity, everywhere. The equivalent radial family gives continuity for the Mathlib topology. $\square$

**Absolute integrals of the output derivatives.** For any integer $R>d$, apply the moment estimate of Lemma 1 to $\widehat f$, which is now known to be Schwartz. The theorem bounds the seminorm on the right by a finite collection from the original input. In particular, for all $r\ge0$ integral and every $\beta$,
$$
\int_V\|\xi\|^r|\partial^\beta_\xi\widehat f(\xi)|\,d\xi
\le J_R p_{R+r,\beta}(\widehat f)
\le J_R C_{d,M,R+r,\beta}
\max_{\substack{0\le j\le M+|\beta|\\|\gamma|\le R+r}}
p_{j,\gamma}(f).
$$
At $r=0$ this gives an $L^1$ estimate for each transform derivative, in addition to the uniform bound in Lemma 1.

### The estimate in the pinned implementation

The source treats all $n$ frequency derivatives as a continuous $n$-linear map. In direction slots $h_1,\ldots,h_n$ the integrand multiplier at $x$ is $(-2\pi i)^n\prod_j\langle x,h_j\rangle$. Multiplying by $f(x)$ gives a map with norm at most $(2\pi)^n\|x\|^n|f(x)|$. Spatial differentiation distributes among the linear factors and $f$. The estimate uses the falling factorial of $n$ for derivatives of the linear factors and the bilinear product rule for the remaining factor. After integration by parts, it bounds the frequency seminorm by a constant times the finite sum of
$$
\int_V\|x\|^j\|D^\ell f(x)\|\,dx
\qquad(0\le j\le n,\quad 0\le\ell\le k).
$$
The radial estimate puts the frequency $\xi$ itself in the repeated spatial direction slots, so $\langle\xi,\xi\rangle=\|\xi\|^2$. The proof cancels a factor $\|\xi\|^k$ when positive, with separate cases for $k=0$ and $\xi=0$. The pair $(k,n)$ has frequency weight $k$ and output derivative order $n$.

For $L=\mathrm{volume}.\mathrm{integrablePower}$ and $J_L=\int_V(1+\|x\|)^{-L}\,dx$, the input integrals are bounded by
$$
2^L J_L\big(s_{0,\ell}(f)+s_{j+L,\ell}(f)\big).
$$
For $\|x\|\le1$, use $s_{0,\ell}$ and $(1+\|x\|)/2\le1$. For $\|x\|\ge1$, use $s_{j+L,\ell}$ and $\|x\|\ge(1+\|x\|)/2$. Finite-dimensional Haar measure permits the witness $d+1$ for integrability, and the implementation uses the chosen witness $L$. Thus every input pair lies in the rectangle $0\le j'\le n+L$, $0\le\ell\le k$. The constructor <code>SchwartzMap.mkLM</code> uses smoothness and these bounds to package the same function. <code>SchwartzMap.mkCLM</code> turns the pointwise estimates into seminorm bounds and applies the continuity criterion. The instance's <code>fourier</code> field is this map at scalar field $\mathbb C$. Its underlying function is the Fourier integral, so <code>SchwartzMap.fourier_coe</code> is proved by <code>rfl</code>. [Pinned production and direct suppliers](../sources/SOURCES.md#ch17-schwartz-fourier-sources)

## Corollary. The exact cocompact bounds

For each real $b$, both $f$ and $\widehat f$ are $O(\|x\|^{-b})$ along the cocompact filter. Choose an integer $N\ge\max(0,b)$. For $\|x\|\ge1$, and for either $g=f$ or $g=\widehat f$,
$$
|g(x)|\le s_{N,0}(g)\|x\|^{-N}\le s_{N,0}(g)\|x\|^{-b}.
$$
The closed unit ball is compact and the maximum of the two seminorms gives a common constant on its complement. In dimension zero the whole space is compact, so the eventual bound is vacuous. This applies to either sign of $b$.

The archive's <code>Formalism.H.SchwartzDecay</code> quantifies over every Schwartz $f$ and every real $b$, and uses the transform of the **coerced function**. Its proof <code>schwartz_decay_gaussian</code> applies <code>isBigO_cocompact_rpow</code> at $-b$ to $f$ and to its Schwartz Fourier image, then rewrites the second bound with <code>fourier_coe</code>. In the existing Poisson specialization, the pair is taken at $b=d+1$ for the same $f$. [Pinned archive call and statement](../sources/SOURCES.md#ch17-schwartz-fourier-sources) · [Shifted lattice Poisson proof](17-shifted-lattice-poisson.md#shifted-poisson-theorem)

## Hand calculation 1. A translated and modulated Gaussian with a linear factor

Set $a=1/4$, $b=1/2$, $t=x-a$, and
$$
f(x)=(1+2t)e^{-4\pi t^2}e^{2\pi i b x}.
$$
Every spatial derivative is a polynomial in $t$ times the same Gaussian and phase. Since any power times $e^{-4\pi t^2}$ is bounded and $x=t+a$, every Schwartz seminorm is finite.

Put $\eta=\xi-b$. The change $x=t+a$ has Jacobian one and gives
$$
\widehat f(\xi)=e^{-2\pi i a\eta}\int_{\mathbb R}(1+2t)e^{-4\pi t^2}e^{-2\pi i t\eta}\,dt.
$$
In the centered integral with polynomial factor one, $s=2t$ contributes $dt=ds/2$. The unit-scale Gaussian identity gives $G(\eta)=\frac12e^{-\pi\eta^2/4}$. Since $G'(\eta)=-\pi\eta G(\eta)/2$, the transform of $t e^{-4\pi t^2}$ is $G'(\eta)/(-2\pi i)=-i\eta G(\eta)/4$. Therefore
$$
\widehat f(\xi)=\frac12e^{-\pi i\eta/2}(1-i\eta/2)e^{-\pi\eta^2/4}.
$$
In particular $\widehat f(b)=1/2$ and
$$
\widehat f'(\xi)=\frac12e^{-\pi i\eta/2}e^{-\pi\eta^2/4}
\left[\left(-\frac{\pi i}{2}-\frac{\pi\eta}{2}\right)(1-i\eta/2)-\frac i2\right],
\qquad
\widehat f'(b)=-\frac{i(\pi+1)}4 .
$$
The moment calculation checks the latter value. Odd terms integrate to zero in $(t+a)(1+2t)e^{-4\pi t^2}$. The even terms give $aG(0)+2/(16\pi)=1/8+1/(8\pi)$, since integration of $(t e^{-4\pi t^2})'$ gives $\int t^2e^{-4\pi t^2}\,dt=G(0)/(8\pi)$. Multiplication by $-2\pi i$ gives the derivative above. At $\xi=1$ the phase is $e^{-\pi i/4}$ and the polynomial is $1-i/4$, so a sign change would be visible. Repeated differentiation again leaves polynomials times the Gaussian and phase. [Inherited scalar Gaussian transform](01-statement-and-fidelity.md#1227-from-poisson-summation-to-theta-inversion)

## Hand calculation 2. A non-diagonal positive definite Gaussian

Let
$$
B=\begin{pmatrix}2&1\\0&2\end{pmatrix},\qquad
A=B^{\mathsf T}B=\begin{pmatrix}4&2\\2&5\end{pmatrix},
\qquad f(x)=e^{-\pi x^{\mathsf T} A x}.
$$
Invertibility gives $x^{\mathsf T}Ax=\|Bx\|^2\ge c\|x\|^2$ for some $c>0$. All input derivatives are polynomials times $f$, so $f$ is Schwartz. Set $y=Bx$, so $dx=dy/4$. At $\xi=(u,v)$,
$$
x\cdot\xi=y\cdot B^{-\mathsf T}\xi,\qquad
B^{-\mathsf T}\xi=(u/2,v/2-u/4).
$$
The integral separates by absolute integrability. Applying the unit-scale scalar formula twice gives
$$
H(u,v)=\widehat f(u,v)=
\frac14\exp\!\left[-\pi\left(\frac{5u^2}{16}-\frac{uv}{4}+\frac{v^2}{4}\right)\right].
$$
The real quadratic form is $\xi^{\mathsf T}A^{-1}\xi$, with
$$
A^{-1}=\frac1{16}\begin{pmatrix}5&-2\\-2&4\end{pmatrix}.
$$
The prefactor is $(\det A)^{-1/2}=1/4$, which is also $H(0,0)$. Put $w=A^{-1}\xi$. Then $\partial_u H=-2\pi w_1 H$, $\partial_v H=-2\pi w_2 H$, and
$$
\partial_u\partial_v H
=\big(4\pi^2w_1w_2-2\pi(A^{-1})_{12}\big)H .
$$
At zero this is $\pi/16$. For the original cross moment, $x_1x_2=(y_1/2-y_2/4)(y_2/2)=y_1y_2/4-y_2^2/8$. The first term integrates to zero by oddness. Since $\int e^{-\pi t^2}\,dt=1$, integration of $(t e^{-\pi t^2})'$ gives second moment $1/(2\pi)$. Including $dx=dy/4$ gives $\int x_1x_2 f(x)\,dx=-1/(64\pi)$. Multiplication by $(-2\pi i)^2=-4\pi^2$ gives $\pi/16$. At $(u,v)=(1,1)$ the exponent is $-5\pi/16$, which tests the signed cross term. The exponent is the negative of a positive definite real quadratic form, so every polynomial times any derivative still decays. [Inherited scalar Gaussian transform](01-statement-and-fidelity.md#1227-from-poisson-summation-to-theta-inversion)

## What continuous integrability supplies

For continuous $f\in L^1$, the Fourier integral is bounded by $\|f\|_1$ and is continuous by dominated convergence. Two cases identify the additional premises used by the Schwartz proof.

**All absolute moments, with a corner.** Take $g(x)=e^{-|x|}$. All its absolute moments are finite. Splitting the integral at zero gives
$$
\widehat g(\xi)=\frac1{1+2\pi i\xi}+\frac1{1-2\pi i\xi}
=\frac2{1+4\pi^2\xi^2}.
$$
The input has unequal one-sided derivatives at zero. The transform is smooth, as the moment argument predicts, but for $|\xi|\ge1$ its positive value is at least $2|\xi|^{-2}/(1+4\pi^2)$. The weight of order three is unbounded. The repeated spatial differentiation in Lemma 2 requires the missing regularity.

**Smooth input, with a divergent first absolute moment.** Take $g(x)=1/(1+x^2)$. It is smooth and integrable, but the integral of $|x|/(1+x^2)$ diverges. Its transform is real and even by parity. For $0<h\le1/4$,
$$
\widehat g(0)-\widehat g(h)
=\int_{\mathbb R}\frac{1-\cos(2\pi h x)}{1+x^2}\,dx
\ge\int_{1/(4h)}^{1/(2h)}\frac{dx}{1+x^2}
\ge\frac{h}{1+4h^2}.
$$
The cosine is nonpositive on that interval, and the last inequality uses its length and its largest denominator. A differentiable even transform would have derivative zero at zero, whereas this bound keeps the positive-side difference quotient away from zero. The first differentiation step has failed.

## Notes on scope

The forward mapping theorem above uses ordinary absolutely convergent integrals throughout. The companion on fundamental domains supplies the covolume normalization, and the existing Poisson and Gaussian chapters supply the formulas used here. Fourier inversion and the archive's Main claims retain their recorded scope. Tao's Definition 32 and Exercise 38 give a classical reference for the Schwartz topology and continuity of the Euclidean transform. [Source register](../sources/SOURCES.md#ch17-schwartz-fourier-sources) · [Fundamental domains and covolume integration](17-fundamental-domains-and-covolume-integration.md) · [Tao, Notes 2](https://terrytao.wordpress.com/2009/04/06/the-fourier-transform/#ft0)
