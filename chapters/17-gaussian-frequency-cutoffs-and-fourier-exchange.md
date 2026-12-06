# Gaussian frequency cutoffs and Fourier exchange

*Chapter 17 companion. Living draft.*

## Motivation

Suppose both a function and its Fourier transform have integrable norm. The inverse-phase integral of the transform then converges absolutely. But expanding the transform inside that integral produces a double integrand whose norm is constant in the frequency variable. In positive dimension, even a rapidly decaying nonzero input cannot make that double integral absolutely convergent. A Gaussian cutoff gives the frequency variable finite mass. For each fixed cutoff we can exchange the two integrals, and its Fourier transform tells us exactly what the same operation does in space.

For orientation, on the line the cutoff $\exp(-\pi \xi^2)$ has Fourier transform $\exp(-\pi x^2)$ in the convention of this chapter. If we want a value at $v$, the positive phase translates the spatial Gaussian to $v$. The average involves $f$ near $v$ even when $f$ has values in a complex Banach space.

## Definitions and the cutoff identity

Let $V$ be a finite-dimensional real inner-product space of dimension $d$. Use its Borel volume, which is Lebesgue measure in any orthonormal coordinates. Let $E$ be a complex Banach space. Write $f\in L^1(V;E)$ to mean that $f$ is almost everywhere strongly measurable and $\int_V\|f(w)\|\,dw<\infty$. We start with a specified representative because continuity at $v$ will be a pointwise hypothesis. All $E$-valued integrals below are Bochner integrals.

With $\chi(s)=\exp(2\pi i s)$ for real $s$, set
$$
\widehat f(\xi)=\int_V\chi(-\langle w,\xi\rangle)f(w)\,dw,\qquad
\mathcal F^{-}h(v)=\int_V\chi(\langle v,\xi\rangle)h(\xi)\,d\xi
$$
for integrable inputs. The sign in $\mathcal F^{-}h(v)=\widehat h(-v)$ comes from reflecting the evaluation point in the forward integral. Scalar multiplication on $E$ is denoted by juxtaposition.

For $c>0$ and $v\in V$, define the cutoff, the phased cutoff and the spatial kernel by
$$
m_c(\xi)=\exp(-\|\xi\|^2/c),\qquad
g_{c,v}(\xi)=m_c(\xi)\chi(\langle v,\xi\rangle),\qquad
K_c(z)=(\pi c)^{d/2}\exp(-\pi^2c\|z\|^2).
$$

**Theorem. [Expository]** If $f\in L^1(V;E)$, then for every $v\in V$ and every $c>0$ both integrals are absolutely convergent and
$$
\int_V m_c(\xi)\chi(\langle v,\xi\rangle)\widehat f(\xi)\,d\xi
  =\int_V K_c(v-w)f(w)\,dw .
\tag{1}
$$
If also $\widehat f\in L^1(V;E)$, the common value tends to $\mathcal F^{-}\widehat f(v)$ as $c\to+\infty$, for every $v\in V$.

### Lemma 1. Exchange with a scalar integrable factor

For $g\in L^1(V;\mathbb C)$ and $f\in L^1(V;E)$,
$$
\int_V g(\xi)\widehat f(\xi)\,d\xi
 =\int_V \widehat g(w)f(w)\,dw .
\tag{2}
$$

**Proof.** Multiplying by a continuous phase of modulus one preserves almost-everywhere strong measurability and preserves the norm pointwise. Thus the defining integral for $\widehat f(\xi)$ exists at every $\xi$, and $\|\widehat f(\xi)\|\le \|f\|_1$. If $\xi_j\to\xi$, the difference of the two phased integrands tends to zero pointwise and has norm at most $2\|f(w)\|$. Dominated convergence gives continuity of $\widehat f$. The same argument for the scalar $g$ gives continuity of $\widehat g$ and the bound $|\widehat g(w)|\le\|g\|_1$. The outer integrands of (2) are therefore strongly measurable almost everywhere and integrable in norm.

Consider
$$
H(\xi,w)=g(\xi)\chi(-\langle w,\xi\rangle)f(w).
$$
The scalar phase is jointly continuous. Pull back almost everywhere strongly measurable representatives of $g$ and $f$ by their coordinate projections. The exceptional sets remain null for product volume by sigma-finiteness. Continuous multiplication then gives joint almost-everywhere strong measurability. By the modulus-one identity and scalar Tonelli,
$$
\int_{V\times V}\|H(\xi,w)\|\,d(\xi,w)
 =\int_{V\times V}|g(\xi)|\,\|f(w)\|\,d(\xi,w)
 =\|g\|_1\|f\|_1 .
$$
For fixed $\xi$, the continuous linear map $u\mapsto g(\xi)u$ passes inside the $w$ integral defining $\widehat f(\xi)$. Bochner–Fubini exchanges the $w$ and $\xi$ integrals. For fixed $w$, the continuous linear map $a\mapsto af(w)$ passes outside the $\xi$ integral. The scalar integral that remains uses $\chi(-\langle w,\xi\rangle)=\chi(-\langle \xi,w\rangle)$, hence equals $\widehat g(w)$. In symbols this reads
$$
\int_V g(\xi)\widehat f(\xi)\,d\xi
 =\int_V\!\int_V H(\xi,w)\,dw\,d\xi
 =\int_V\!\int_V H(\xi,w)\,d\xi\,dw
 =\int_V\widehat g(w)f(w)\,dw .
$$
Both transforms in (2) use the negative phase. The exchange transposes the pairing and is bilinear. $\square$

The [Bochner Fubini companion](17-bochner-fubini-from-l1.md#theorem-bochner-fubini) proves the section and $L^1$ assertions used in this exchange, and gives the continuous-linear-map rule for the two fixed slots.

### Lemma 2. Removing the Gaussian multiplier

If $h\in L^1(V;E)$, then $\int_V m_c(\xi)h(\xi)\,d\xi\to\int_V h(\xi)\,d\xi$ as $c\to+\infty$.

**Proof.** The multiplier is continuous in $\xi$, tends to $1$ for each $\xi$, and satisfies $0<m_c(\xi)\le 1$ for $c>0$. The integrands are strongly measurable almost everywhere, with the same integrable majorant $\|h(\xi)\|$ for every positive $c$. Bochner dominated convergence applies along every sequence of parameters tending to $+\infty$. If the real-parameter limit failed, there would be an $\varepsilon>0$ and parameters $c_n>n$ whose integrals stay at distance at least $\varepsilon$ from the proposed limit. This proves the stated limit. In the formal filter proof the bound is only needed eventually. There the damping lemma includes the event $c\ge 0$, with Lean's inverse of zero equal to zero. The Bochner argument here uses a complete target; the formal integral is defined to be zero for an incomplete target. The exchange and Gaussian evaluation use the stricter eventual event $c>0$. $\square$

### Proof of the theorem

For fixed $c>0$, the function $g_{c,v}$ has norm $m_c$ and scalar integral of its norm $(\pi c)^{d/2}$. Lemma 1 applies using just $f\in L^1$ and $g_{c,v}\in L^1$. In particular the fixed cutoff integral is bounded in norm by $(\pi c)^{d/2}\|f\|_1$. After the exchange its scalar factor is
$$
\widehat g_{c,v}(w)
 =\int_V \exp\!\left(-\|\xi\|^2/c+2\pi i\langle v-w,\xi\rangle\right)d\xi
 =(\pi c)^{d/2}\exp\!\left(-\pi^2 c\|v-w\|^2\right).
$$
The last equality is the existing Gaussian Fourier formula with quadratic coefficient $b=c^{-1}>0$. In the formula, $\pi/b=\pi c$ and $(2\pi i)^2/(4b)=-\pi^2c$. The positive base makes the complex power in the pinned formula the ordinary positive real power. This proves (1). [Scalar Gaussian background](01-statement-and-fidelity.md#1227-from-poisson-summation-to-theta-inversion) · [Pinned Gaussian formula](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Gaussian/FourierTransform.lean#L339-L350)

Now take $h(\xi)=\chi(\langle v,\xi\rangle)\widehat f(\xi)$. The second hypothesis gives $h\in L^1$, with $\|h(\xi)\|=\|\widehat f(\xi)\|$. Lemma 2 identifies the limit. The bound used in the exchange grows with $c$ when $d>0$, whereas this second bound on the integrand is independent of $c$. The frequency proof uses no continuity of $f$ at $v$. In dimension zero the volume of the single point is one, all phases and both kernels are one, and (1) and its limit equal $f(0)$. $\square$

## Worked example 1. A translated, modulated planar Gaussian

Use the orthonormal vectors $p=(1,1)/\sqrt 2$ and $q=(1,-1)/\sqrt 2$ and put
$$
A=\begin{pmatrix}2&-1\\-1&2\end{pmatrix},\qquad a=p+2q,\qquad b=2p-q .
$$
The matrix has eigenvalues $1,3$ on $p,q$ respectively and determinant $3$. Set
$$
f(w)=\exp\!\left(-\pi(w-a)^T A(w-a)+2\pi i\langle b,w-a\rangle\right).
$$
Translation $w=a+z$ takes the negative Fourier phase to the outside factor $\exp(-2\pi i\langle a,\xi\rangle)$ and replaces the frequency in the integral by $\xi-b$. In the orthonormal eigenbasis the scalar transform is a product of the two known one-dimensional transforms. Thus
$$
\widehat f(\xi)=3^{-1/2}e^{-2\pi i\langle a,\xi\rangle}
       \exp\!\left(-\pi(\xi-b)^T A^{-1}(\xi-b)\right).
$$
Both norms are integrable Gaussians. Write $t=1/(\pi c)>0$, so the two sides of (1) use the factors $\exp(-\pi t\|\xi\|^2)$ and $t^{-1}\exp(-\pi\|v-w\|^2/t)$ respectively. Set $y=v-a$. In each eigendirection with eigenvalue $\lambda$, use $s$ for the frequency coordinate and $z$ for the coordinate of $w-a$. Here $y_0,b_0$ are the coordinates of $y,b$ on that direction.

**Frequency calculation.** The net phase is $\exp(2\pi i y_0s)$. With $D=1+t\lambda$, complete the real quadratic:
$$
t s^2+(s-b_0)^2/\lambda
 = (D/\lambda)(s-b_0/D)^2+t b_0^2/D .
$$
Translating by $b_0/D$ gives the phase $\exp(2\pi i b_0 y_0/D)$. Applying the known one-dimensional transform at frequency $-y_0$ gives
$$
\lambda^{-1/2}\int_{\mathbb R}e^{-\pi(t s^2+(s-b_0)^2/\lambda)+2\pi i y_0s}\,ds
  =D^{-1/2}\exp\!\left(-\pi(\lambda y_0^2+t b_0^2)/D+2\pi i b_0 y_0/D\right).
\tag{3}
$$

**Space calculation.** Here the real quadratic is
$$
(y_0-z)^2/t+\lambda z^2
 =(D/t)(z-y_0/D)^2+\lambda y_0^2/D.
$$
In $t^{-1/2}\int_{\mathbb R}\exp(-\pi((y_0-z)^2/t+\lambda z^2)+2\pi i b_0 z)\,dz$ the shift gives the same phase. The remaining transform at frequency $-b_0$ gives $\sqrt{t/D}\exp(-\pi t b_0^2/D)$, which cancels the $t^{-1/2}$ and yields (3). Take the product for $p,q$. The factorization uses absolute integrability of the separated Gaussian integrands.

For example take $c=1/\pi$ and $v=a+p+q$. The $p$ factor has $D=2$, real exponent $-5\pi/2$ and phase $\exp(2\pi i)=1$. The $q$ factor has $D=4$, real exponent $-\pi$ and phase $\exp(-\pi i/2)=-i$. Both paths give $-i\exp(-7\pi/2)/\sqrt 8$. A forward evaluation of the damped transform at $v$ would use $y=-v-a$ in the frequency calculation. Reflecting the forward evaluation to $-v$ gives the $y=v-a$ used here. As $t\downarrow0$, (3) tends to $\exp(-\pi\lambda y_0^2+2\pi i b_0 y_0)$ in each direction, reproducing $f(v)$.

## Worked example 2. A two-component Banach-valued function

Take $E=\mathbb C^2$ with $\|(u_1,u_2)\|=|u_1|+|u_2|$ and let
$$
F(x)=\left(e^{-\pi(x-1)^2},\ e^{-2\pi(x+1)^2+2\pi i(x+1)}\right).
$$
Integration commutes with each continuous coordinate projection. In the first component substitute $x=1+z$ and use the scalar Gaussian at frequency $\xi$. In the second substitute $x=-1+z$, so the shifted frequency is $\xi-1$ and the outside translation has the opposite sign. This gives
$$
\widehat F(\xi)=
\left(e^{-2\pi i\xi}e^{-\pi\xi^2},\
      2^{-1/2}e^{2\pi i\xi}e^{-\pi(\xi-1)^2/2}\right).
$$
The integrable norm of each vector function is the sum of its two Gaussian moduli.

Evaluate (1) at $v=1$ with $c=1/\pi$. The inverse phase cancels the first coordinate's translation phase, leaving $\int_{\mathbb R}e^{-2\pi\xi^2}\,d\xi=1/\sqrt 2$. In the second coordinate the phases multiply to $\exp(4\pi i\xi)$. We have
$$
\xi^2+(\xi-1)^2/2=\tfrac32(\xi-1/3)^2+1/3 .
$$
Shifting the integration variable leaves phase $\exp(4\pi i/3)$, and the scalar transform with quadratic coefficient $3/2$ in units of $\pi$ and frequency $-2$ gives $\sqrt{2/3}\exp(-8\pi/3)$. Together with $2^{-1/2}\exp(-\pi/3)$ this gives $\exp(-3\pi+4\pi i/3)/\sqrt3$.

On the spatial side $K_c(1-x)=e^{-\pi(1-x)^2}$. Multiplying by the first component gives $e^{-2\pi(x-1)^2}$, again of integral $1/\sqrt 2$. In the second component let $z=x+1$. Then $(2-z)^2+2z^2=3(z-2/3)^2+8/3$. Translating gives $\exp(4\pi i/3)$, and the remaining scalar transform at frequency $-1$ gives $3^{-1/2}\exp(-\pi/3)$. Both orders therefore give
$$
\left(1/\sqrt2,\ \exp(-3\pi+4\pi i/3)/\sqrt3\right).
$$
As a reflection check, the forward integral of the damped transform at $v=1$ would have net phase $\exp(-4\pi i\xi)$ in the first component and phase one in the second. Its first coordinate would be $\exp(-2\pi)/\sqrt2$. The inverse evaluation instead uses the reflected forward argument $-1$. For general $t=1/(\pi c)$ at $v=1$, (3) with $(\lambda,b_0,y_0)=(1,0,0),(2,1,2)$ gives the two coordinates. Their limit is $(1,e^{-8\pi})=F(1)$, with convergence in the sum norm.

## Removing the Fourier integrability hypothesis

Let $f=\mathbf{1}_{[-1/2,1/2]}$ on $\mathbb R$. Its norm is integrable, and the forward integral gives $\widehat f(\xi)=\sin(\pi\xi)/(\pi\xi)$ off zero and $\widehat f(0)=1$. On each $[n+1/6,n+5/6]$ for integer $n\ge 1$, the sine has absolute value at least $1/2$. The integral of $|\widehat f|$ over that interval is at least $1/(3\pi(n+1))$. Hence $\widehat f$ has infinite $L^1$ norm. At every evaluation point the norm of the uncut inverse-phase integrand is exactly $|\widehat f|$. Any common integrable majorant for the cut integrands along $c=n\to\infty$ would dominate $|\widehat f|$ almost everywhere by pointwise passage to the limit on a countable intersection of full-measure sets. The fixed-$c$ identity still holds. The existing spatial limit applies at continuity points, for instance at $v=0$. This example locates the failure in the absolute frequency-side dominated-convergence argument and leaves other inversion interpretations open.

## Reading the formal proof and returning to inversion

[Lean, read] In the pinned proof, `Real.tendsto_integral_cexp_sq_smul` invokes dominated convergence along a countably generated filter. It supplies pointwise convergence via $c^{-1}\to0$, eventual almost-everywhere strong measurability via continuous scalar multiplication, and the eventual majorant $\|h\|$. Its statement asks for a complex normed target. The full exchange in `Real.tendsto_integral_gaussian_smul` takes place with a complete target. In its step A, the inverse phase is represented by the forward-integrability equivalence for the negative inner-product pairing. Step B moves the transform from $f$ to $g_{c,v}$: the actual call uses the scalar-side-first lemma in reverse, with integrable phased Gaussian and `hf`. The final eventual equality uses the modulated Gaussian formula. [Pinned limits](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Fourier/Inversion.lean#L48-L107)

[Lean, read] `VectorFourier.integral_fourierIntegral_smul_eq_flip` specializes the bilinear theorem to scalar multiplication. The bilinear proof moves continuous linear maps through the inner integrals on each side, between which `integral_fourierIntegral_swap` uses product Bochner–Fubini. Its joint majorant is the bilinear operator norm times the product of the two input norms. It pulls back the measurable factors, inserts the continuous modulus-one phase and uses the operator norm bound. The general swap assumes sigma-finite measures and a second-countable topology on at least one domain, available here on both. The underlying `integral_integral_swap` identifies the two iterated integrals via the product integral. The `integral_prod` proof starts with finite-measure indicators and extends by addition, closedness in $L^1$ and almost-everywhere congruence. [Fourier exchange bodies](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Fourier/FourierTransform.lean#L175-L247) · [Bochner Fubini](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Integral/Prod.lean#L439-L484)

The published Chapter 15 limit for the right side of (1) gives $f(v)$ whenever $f$ is continuous at the chosen $v$. The existing `MeasureTheory.Integrable.fourierInv_fourier_eq` uses uniqueness of limits for these very two limits. Chapter 3 §3.7 gives the local-field comparison, where the finite pairing and Haar volumes provide the corresponding sign and normalization checks. Chapter 17's Schwartz seminorm proof supplies integrability of a Schwartz function and its forward transform, and its shifted lattice chapter uses Fourier coefficients for Poisson summation. [Chapter 15, §15.4.3.9](15-two-proofs-side-by-side.md#ch15-concentrating-kernels) · [Pinned inversion call](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Fourier/Inversion.lean#L165-L169) · [Chapter 3, §3.7](03-landau-window-criterion.md#local-fourier-plancherel) · [Chapter 17, Schwartz Fourier seminorms](17-schwartz-fourier-seminorms.md) · [Chapter 17, shifted lattice Poisson](17-shifted-lattice-poisson.md)

Tao's *245C, Notes 2* uses the same negative $2\pi i$ convention and gives the classical scalar Schwartz route through the exchange, the Gaussian transform and convergence of Gaussian smoothing. The source register records the direct Lean suppliers, inherited inputs and open verification scope for this Banach-valued reading. [Tao, Exercises 40–42](https://terrytao.wordpress.com/2009/04/06/the-fourier-transform/#ft1) · [Source register](../sources/SOURCES.md#ch17-gaussian-frequency-cutoff-sources)
