# Young's convolution inequality on the real line

[Expository] All integrals in this companion use Lebesgue measure on the additive group $\mathbb R$. Convolution averages translates. Integrable kernels give the $L^2$ operator used in [§14.4.2.7](14-masullos-trace-formula-route.md#fourier-convolution-and-the-reflected-mellin-multiplier). When both inputs have intermediate integrability, a different output exponent is available. Its reciprocal is the part of $1/p+1/q$ left after one integration.

## Two interval calculations

**Example 1 (a triangle).** For $f=g=\mathbf 1_{[0,1]}$, the integrand at $x$ is the indicator of $[0,1]\cap[x-1,x]$. Its length is $x$ on $[0,1]$, $2-x$ on $[1,2]$, and zero elsewhere. Thus $\|f*g\|_s^s=2\int_0^1 t^s\,dt=2/(s+1)$ for $1\le s<\infty$, and $\|f*g\|_\infty=1$. The peak is an essential supremum because the function is continuous and approaches its peak on intervals of positive length. At $(p,q,r)=(4/3,4/3,2)$, the norm is $\sqrt{2/3}$ against the bound $1$. At $(2,2,\infty)$, both sides equal $1$.

**Example 2 (a trapezoid).** Let $0<a<b$, $f=\mathbf 1_{[0,a]}$ and $g=\mathbf 1_{[0,b]}$. The same intersection test now uses $[0,a]\cap[x-b,x]$. The output is zero off $[0,a+b]$, rises as $x$ on $[0,a]$, is $a$ on $[a,b]$, and falls as $a+b-x$ on $[b,a+b]$. For $1\le s<\infty$ and for the supremum endpoint this gives
$$
 \|f*g\|_s^s=2\int_0^a t^s\,dt+(b-a)a^s
 =\frac{2a^{s+1}}{s+1}+(b-a)a^s,
 \qquad \|f*g\|_\infty=a.
$$
In particular the area is $ab$. With $a=2$ and $b=5$, the $L^2$ norm is $\sqrt{52/3}$. Young's $(1,2,2)$ bound is $2\sqrt5$. If $a$ is held fixed and $b$ grows, the $L^s$ norm divided by $ab^{1/s}$ has $s$-th power $1-a(s-1)/(b(s+1))$. This proves sharpness of the bound $1$ on the full $(1,s,s)$ edge for finite $s$. The plateau gives equality at $(1,\infty,\infty)$.

## Definition and representative lemma

For complex-valued measurable functions $f,g$, put
$$
 H(x)=\int_{\mathbb R}|f(y)|\,|g(x-y)|\,dy.
$$
This nonnegative integral allows $+\infty$. Where $H(x)<\infty$, define $(f*g)(x)=\int_{\mathbb R} f(y)g(x-y)\,dy$. Use zero on the complement to write one representative. Here $L^s$ consists of classes modulo equality almost everywhere, with the usual integral norm for finite $s$ and the essential supremum for $s=\infty$. We set $1/\infty=0$.

**Lemma.** The function $H$ and the zero-filled convolution are measurable. Changing representatives preserves $H$ and each absolutely convergent section integral at every fixed $x$.

**Proof.** Choose finite Borel representatives first. The two input maps $(x,y)\mapsto y$ and $(x,y)\mapsto x-y$ are continuous, so the product is jointly measurable. Tonelli makes $H$ measurable. For each real and imaginary part of the integrand, Tonelli gives measurable extended integrals of the positive and negative parts. On $\{H<\infty\}$ they are all finite, so subtraction and the zero convention give a measurable function. For other Lebesgue representatives, let $N_f,N_g$ be their respective null sets of disagreement with the Borel versions. At any fixed $x$ the change in the integrand is confined to $N_f\cup(x-N_g)$, which is null by translation and reflection invariance. This proves the two invariances and transfers measurability from the Borel calculation. The same substitution $y\mapsto x-y$ gives commutativity. This section argument uses real-line measure preservation. The earlier [Bochner representative lemma](14-masullos-trace-formula-route.md#bochner-production-of-convolution-and-its-representatives) addresses an integral of vectors already in $L^2$.

## Young's inequality

**Theorem.** Let $1\le p,q,r\le\infty$ and
$$
 \frac1p+\frac1q=1+\frac1r.
$$
For $f\in L^p$ and $g\in L^q$, the integral defining $H$ is finite almost everywhere. The class of $f*g$ is bilinear in the two input classes, and
$$
 \|f*g\|_r\le\|H\|_r\le\|f\|_p\|g\|_q.
$$
For $r=\infty$ the section integrals are absolutely convergent at every $x$.

**Proof.** If either norm is zero, choose the zero representative in that slot. The representative lemma gives $H=0$ at every $x$, and the conclusion follows. Work henceforth with positive finite input norms.

*Finite output exponent.* The relation forces $p,q\le r<\infty$. Set
$$
 \alpha=1/r,\qquad \beta=1/p-1/r,\qquad \gamma=1/q-1/r.
$$
These nonnegative weights sum to one. Define
$$
 J(x)=\int_{\mathbb R}|f(y)|^p|g(x-y)|^q\,dy .
$$
By Tonelli and translation in $x$ at fixed $y$,
$$
 \int_{\mathbb R}J(x)\,dx=\|f\|_p^p\|g\|_q^q.
$$
In particular $J(x)<\infty$ almost everywhere. For such an $x$, factor the absolute integrand of $H(x)$ as
$$
 \bigl(|f(y)|^p|g(x-y)|^q\bigr)^\alpha
 \bigl(|f(y)|^p\bigr)^\beta
 \bigl(|g(x-y)|^q\bigr)^\gamma .
$$
Omit any zero-weight factor. The positive powers of the two moduli sum to $1$ in each slot, so the identity also holds at their zeros. Hölder with reciprocal weights as exponents gives
$$
 H(x)\le J(x)^{1/r}\|f\|_p^{p\beta}\|g\|_q^{q\gamma}.
$$
For three positive weights this follows by applying two-factor Hölder first to the $\alpha$ factor and the product of the other two, then to the latter product with weights $\beta/(1-\alpha)$ and $\gamma/(1-\alpha)$. With two positive weights use Hölder once. One positive weight means direct integration, as at $(1,1,1)$. The estimate proves absolute convergence where $J$ is finite. Raise it to $r$ and integrate. Since $p\beta r+p=r$ and $q\gamma r+q=r$, the resulting bound is $\|H\|_r^r\le\|f\|_p^r\|g\|_q^r$. In the case $(1,q,q)$ the same calculation only uses integration against $|f(y)|\,dy$ and translation invariance. Integral Minkowski gives the familiar equivalent route $\|H\|_q\le\int |f(y)|\|g(\cdot-y)\|_q\,dy$.

*Infinite output exponent.* Here $1/p+1/q=1$. For $1<p,q<\infty$, ordinary Hölder at fixed $x$ bounds $H(x)$ by $\|f\|_p\|g\|_q$ because $y\mapsto x-y$ preserves measure. For $(p,q)=(1,\infty)$, $|g(x-y)|\le\|g\|_\infty$ for almost every $y$ at each fixed $x$, so integration gives $H(x)\le\|f\|_1\|g\|_\infty$. Interchange the slots for $(\infty,1)$. These cases exhaust the infinite endpoint. Equal-length intervals give equality at all conjugate endpoints, including $(1,\infty)$. The constant $1$ is thus best as a single constant over the stated range.

In either case, the integral triangle inequality gives $|f*g|\le H$ wherever the section converges. To verify additivity, intersect the full-measure convergence sets of the two summands and their sum. Linearity of the integral gives equality on that intersection. The scalar laws follow in the same way. The representative lemma therefore gives a bounded bilinear map of classes.

## Extension from a dense class

For $1\le s<\infty$ take bounded Borel simple functions supported in bounded intervals. Truncating a representative to $[-n,n]\cap\{|f|\le n\}$ converges in $L^s$ by dominated convergence for the error to the power $s$. On each bounded interval a bounded function can be quantized into finitely many values with arbitrarily small uniform error, which controls the $L^s$ error by interval length to the power $1/s$. For $s=\infty$, take bounded Borel simple functions on the entire line. An essentially bounded class has a Borel representative bounded everywhere after modifying a null set, and the same finite quantization converges uniformly. Compactly supported functions cannot play this role in $L^\infty$ since the constant function $1$ has distance at least $1$ from each of them.

For an admissible triple, at least one input core has bounded support. The core convolutions are ordinary absolutely convergent integrals at every $x$. If $f_n$ and $g_n$ are core approximants, bilinearity and the estimate give
$$
 \|f_n*g_n-f_m*g_m\|_r
 \le \|f_n-f_m\|_p\|g_n\|_q+\|f_m\|_p\|g_n-g_m\|_q.
$$
The approximants have bounded norms, so completeness of $L^r$, including $L^\infty$, gives a limit. Applying the same estimate to different sequences gives the same limit and proves uniqueness of the continuous extension. Applying the estimate with the input classes $f,g$ themselves gives convergence to the class of the section integral. In particular no choice of pointwise limits of the approximants is required.

## What the hypotheses buy

**An exceptional point within the theorem.** Set $f(y)=y^{-2/3}\mathbf 1_{(0,1)}(y)$, with $f=0$ outside $(0,1)$, and $g(y)=f(-y)$. Both are in $L^{4/3}$ since $\int_0^1 y^{-8/9}\,dy=9$. At $x=0$, $H(0)=\int_0^1 y^{-4/3}\,dy=\infty$. At each fixed $x\ne0$, the singularities at $y=0$ and $y=x$ are separated. In a neighborhood of either, the other factor is bounded by a constant depending on $x$, and the singularity of order $2/3$ is integrable. Off those neighborhoods the integrand is bounded and supported in $[0,1]$. This example has an $L^2$ convolution class but the defining section fails at zero.

**Failure below the reciprocal range.** Take $f(y)=(1+y)^{-2/5}$ for $y\ge0$ and zero for $y<0$, and $g(y)=f(-y)$. Both are in $L^3$ with cubed norm $\int_0^\infty(1+y)^{-6/5}\,dy=5$. For every fixed $x$ and $y\ge\max(1,2|x|)$ we have $y-x\ge0$ and $1+y-x\le(3/2)(1+y)$. Thus $f(y)g(x-y)\ge(3/2)^{-2/5}(1+y)^{-4/5}$ on this tail and the convolution integral diverges at every $x$. Here $1/p+1/q=2/3$ and no $r$ in the theorem is available.

## Return to Chapter 14

The [Hilbert transform companion](14-hilbert-transform.md#truncations) uses Young’s inequality for finite annular kernels and Plancherel to pass to the singular limit.

At $(1,2,2)$ the scalar estimate is precisely the bound for the fixed kernel in [§14.4.2.7](14-masullos-trace-formula-route.md#fourier-convolution-and-the-reflected-mellin-multiplier). For a scalar kernel $\kappa$, use $f(y)=\kappa(-y)$ to get $\int\kappa(t)g(x+t)\,dt$ with the same $L^1$ norm. In the finite-dimensional operator-valued version, the absolute integrand is bounded by the scalar convolution of $y\mapsto\|\kappa(-y)\|$ and $z\mapsto\|g(z)\|$. With the existing Bochner measurability argument this gives the same norm estimate. The class integral and multiplier assertion are supplied by [§§14.4.2.7–8](14-masullos-trace-formula-route.md#bochner-production-of-convolution-and-its-representatives), and the kernel-vector representation of the finite cut by [§14.4.2.9](14-masullos-trace-formula-route.md#14429-kernel-vectors-and-truncated-convolution).

The estimate supplies only the operator bound. For instance, convolution by $\mathbf 1_{[0,1]}$ on $L^2$ sends unit boxes translated by $3n$ to translates of the first example's triangle. These outputs have disjoint supports and all have $L^2$ norm $\sqrt{2/3}$, so their pairwise distances are $\sqrt{4/3}$. The operator is bounded and fails compactness, hence fails trace class. Trace conclusions for cuts require their own hypotheses. Trace class for Masullo's positive-width strip and independence from the strip parameter remain [Open].

Convolving two compact frequency windows gives a new window contained in their interval sum. The $(1,2,2)$ bound supplies its $L^2$ class, and the entire transforms multiply. [The real-line L² Paley–Wiener theorem](REAL_LINE_L2_PALEY_WIENER_TEXTBOOK_EN.md#remarks-on-bandwidth-and-use)

**Source note.** Folland gives the $L^1$ and conjugate endpoint estimates and the general inequality in Propositions 8.7–8.9, pp. 240–241. Exercise 6 on p. 246 gives the direct weighted Hölder route. The proof here uses the weighted form of Hölder and nonnegative product integration. Pinned Mathlib supplies those ingredients and the $L^1\times L^1$ convolution construction. A2's compactly supported $L^2$ construction enters at the call sites above. The general three-exponent argument is the book's [Expository] derivation. [Source and declaration ledger](../sources/SOURCES.md#chapter-14-youngs-convolution-inequality)
