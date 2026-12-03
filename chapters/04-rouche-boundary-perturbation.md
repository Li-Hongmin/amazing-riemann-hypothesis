# Rouché’s theorem and zero counts under boundary perturbations

## Motivation

A zero can split into several zeros when the function changes. Which count survives? For a holomorphic function on a disk, the boundary image records the **total multiplicity** of the interior zeros as its winding about the origin. If the moving boundary image stays away from the origin, its winding stays fixed.

The [principal argument](04-principal-argument-slit-plane.md) and [local inverse and phase calculation](04-inverse-trigonometric-derivatives-and-endpoints.md) give local coordinates for this motion. For a whole circuit we will join local logarithm increments along the parametrizing interval. The endpoints of the resulting continuous phase can differ by a multiple of $2\pi$ even when the endpoints of the curve agree. The zero orders are the ones used in [the TailBox expansion](04-auxiliary-prime-pairs-and-host-fields.md#488-local-zeros-and-the-logarithmic-derivative-in-tailbox). The boundary condition has the same role as the clearance condition in [the rectangle identity](04-auxiliary-prime-pairs-and-host-fields.md#4108-the-local-expansion-and-the-rectangle-identity-ex_local-and-ex_rect_fchi).

## Worked examples

### Two radii for the same quintic

**[Expository]** Write $P(z)=z^5+3z+1$. On $|z|=1/2$, compare $P$ with $f(z)=3z$. There
$$
|P(z)-f(z)|\le(1/2)^5+1=\frac{33}{32}<\frac{48}{32}=|f(z)|.
$$
The comparison function has only the simple zero $0$, so Rouché’s theorem gives one zero of $P$ in $|z|<1/2$, counted with multiplicity. That zero is simple because the total is one. On $|z|=2$, take the comparison function $F(z)=z^5$. Now
$$
|P(z)-F(z)|\le 3\cdot2+1=7<32=|F(z)|.
$$
The comparison function has one zero of order five, giving total multiplicity five in $|z|<2$. Both circle images avoid zero by the strict bounds. Subtracting the counts gives four zeros with multiplicities in $1/2<|z|<2$. The two reference loops are $3e^{is}/2$ and $32e^{5is}$, with phase increments $2\pi$ and $10\pi$. The radius-$2$ comparison appears in Jeremy Orloff’s Example 11.7. [MIT 18.04, Topic 11, p. 6](../sources/SOURCES.md#ch04-rouche-sources)

### A triple zero splits inside a translated disk

**[Expository]** Put $x=z-1$, $f(z)=x^3$, $g(z)=x^3-x/4$ and use $|x|=1$. We have $|g-f|=1/4<1=|f|$. The straight-line family is
$$
f_t(z)=x(x^2-t/4).
$$
At $t=0$ the only zero is $x=0$ of order three. For $0<t\le1$ the three roots $x=0$, $x=\sqrt t/2$ and $x=-\sqrt t/2$ are distinct and satisfy $|x|\le1/2$. The derivative $3x^2-t/4$ is $-t/4$ at zero and $t/2$ at either of the other two roots, so each is simple. At $t=1$ the locations are $z=1/2,1,3/2$. The total is three throughout, while the number of distinct locations changes from one to three. On the circle $|f_t|\ge 1-t/4\ge 3/4$, giving boundary clearance throughout the split.

## Definitions

Fix $c\in\mathbb C$ and $R>0$. Let $D=\{z:|z-c|<R\}$, let $\overline D$ be its closure, and parametrize $C=\partial D$ counterclockwise by $\gamma(s)=c+Re^{is}$, $0\le s\le 2\pi$. We use
$$
\int_C H(z)\,dz=\int_0^{2\pi}H(\gamma(s))\gamma'(s)\,ds.
$$
At a zero $a$ of a holomorphic function $h$ with a nonzero germ, the **order** $m_a$ is the first index with a nonzero Taylor coefficient. Equivalently, $h(z)=(z-a)^{m_a}u_a(z)$ near $a$, with $u_a$ holomorphic and $u_a(a)\ne0$. Indeed, one may factor out the lowest power from the convergent Taylor series, and a factor nonzero at $a$ gives precisely that first nonzero coefficient. The **zero count** is $N_D(h)=\sum_{a\in D,\ h(a)=0} m_a$ whenever the sum is finite. An empty sum is zero and an empty product is one.

For a continuously differentiable loop $u:[0,2\pi]\to\mathbb C\setminus\{0\}$ with $u(0)=u(2\pi)$, put
$$
W(u)=\frac{1}{2\pi i}\int_0^{2\pi}\frac{u'(s)}{u(s)}\,ds.
$$
The integral follows the given parametrization, including repeated circuits.

## Lemma and proof

### Winding is an integer and varies continuously in a smooth family

**Lemma. [Expository]** $W(u)$ is the net change of a continuous phase of $u$ on $[0,2\pi]$, divided by $2\pi$. If $u_t$ is a family of such loops for $t\in[0,1]$ and $u_t(s)$ and $\partial_s u_t(s)$ are jointly continuous in $(t,s)$, then $W(u_t)$ is constant.

**Proof.** Let $b=\min_s|u(s)|>0$. By uniform continuity, choose a partition $0=s_0<s_1<\cdots<s_k=2\pi$ fine enough that $|u(s)-u(s_j)|<b/2$ on $[s_j,s_{j+1}]$. The ratio $u(s)/u(s_j)$ then lies in $|w-1|<1/2$, inside the right half-plane. Take $L(0)=\log|u(0)|+i\operatorname{Arg}u(0)$, using the principal argument only at the initial point, and on successive subintervals put
$$
L(s)=L(s_j)+\operatorname{Log}\!\left(\frac{u(s)}{u(s_j)}\right).
$$
Since $\operatorname{Log}(1)=0$, the increments join continuously and $e^{L(s)}=u(s)$. The [established strict derivative of the principal logarithm](04-principal-complex-power-differentiation.md#lemma-and-supply-theorem) is $1/w$ at every ratio used here. The chain rule gives $L'(s)=u'(s)/u(s)$ on each open subinterval, with one-sided derivatives at the partition points. Integrating on each piece and adding gives $L(2\pi)-L(0)=2\pi i W(u)$.

The real part of $L$ is $\log |u|$, and $\operatorname{Im}L$ is a continuous phase. Since $u(2\pi)=u(0)$, the exponential of the increment is $1$, so the increment is $2\pi i n$ for some $n\in\mathbb Z$. Any two continuous phases differ by a constant in $2\pi\mathbb Z$, because their difference is continuous and takes values in that discrete set. In particular, for $u(s)=e^{is}$ the lifted phase $s$ changes by $2\pi$, and a continuous single-valued real phase on the image circle would require equal endpoint values. The lift lives on the interval.

For a family, the quotient $\partial_s u_t(s)/u_t(s)$ is continuous on the compact parameter rectangle. When $t$ varies slightly, its change tends uniformly to zero in $s$. The integral change, after division by $2\pi i$, has modulus at most the supremum of that change. Thus $W(u_t)$ is a continuous integer-valued function on the connected interval $[0,1]$, hence constant. $\square$

### The argument principle on a disk

**Lemma. [Expository]** Let $h$ be holomorphic on an open neighborhood of $\overline D$ and satisfy $h\ne0$ on $C$. Then its zeros in $D$ form a finite set, have finite positive order, and
$$
N_D(h)=\frac{1}{2\pi i}\int_C\frac{h'(z)}{h(z)}\,dz=W(h\circ\gamma).
$$

**Proof.** The neighborhood contains a slightly larger disk about $c$. Indeed the compact closed disk has positive distance to the complement of the neighborhood when the complement is nonempty. The larger disk is connected, and $h$ is nonzero at each point of $C$. By the [identity theorem](04-auxiliary-prime-pairs-and-host-fields.md#p13-analytic-identity), no zero there can have a zero germ. At each interior zero its Taylor factor $u_a$ is nonzero on a sufficiently small neighborhood by continuity, so that zero is isolated. The zero set in $\overline D$ is closed there by continuity and thus compact. An infinite set of distinct zeros in it would have an accumulation point in the set. That point would be an interior zero by the boundary assumption, contradicting isolation.

Let $Z$ be the finite set of zeros and put $Q(z)=\prod_{a\in Z}(z-a)^{m_a}$. Define $v=h/Q$ off $Z$. At $a\in Z$, write $Q=(z-a)^{m_a}Q_a$ with $Q_a(a)\ne0$. In a neighborhood of $a$, the quotient agrees off $a$ with the holomorphic $u_a/Q_a$. Use its value at $a$ to extend $v$ there. Thus $h=Qv$ on a neighborhood of $\overline D$, and $v$ is nonzero on $\overline D$, both at the filled points and away from them.

Differentiate the product and divide on $C$, where $h$ and all the factors are nonzero:
$$
\frac{h'(z)}{h(z)}=\sum_{a\in Z}\frac{m_a}{z-a}+\frac{v'(z)}{v(z)}.
$$
By openness and compactness again, $v'/v$ is holomorphic on a slightly larger disk. There its Taylor series about $c$ converges uniformly on $C$. Each Taylor monomial $(z-c)^n$, $n\ge0$, contributes $i R^{n+1}\int_0^{2\pi}e^{i(n+1)s}\,ds=0$, so the remainder has integral zero. For $a\in Z$, put $q=(a-c)/R$, so $|q|<1$. Then
$$
\frac{\gamma'(s)}{\gamma(s)-a}
=\frac{i}{1-qe^{-is}}
=i\sum_{n=0}^{\infty}q^ne^{-ins}.
$$
This geometric series converges uniformly on the interval. The constant term integrates to $2\pi i$ and all other terms integrate to zero. Hence the normalized integral for each $m_a/(z-a)$ is exactly $m_a$. Finally the real-parameter chain rule gives $(h\circ\gamma)'(s)=h'(\gamma(s))\gamma'(s)$, identifying the normalized integral with $W(h\circ\gamma)$. $\square$

### Rouché’s theorem

**Theorem. [Expository]** Let $f$ and $g$ be holomorphic on a neighborhood of $\overline D$. If $|g(z)-f(z)|<|f(z)|$ for every $z\in C$, then $N_D(f)=N_D(g)$.

**Proof.** For $t\in[0,1]$, set $f_t=f+t(g-f)$ on the common neighborhood. The continuous positive function $|f|-|g-f|$ on $C$ has minimum $\delta>0$. For all $t$ and all $z\in C$,
$$
|f_t(z)|\ge |f(z)|-t|g(z)-f(z)|\ge\delta.
$$
The loops $u_t=f_t\circ\gamma$ are closed and nonzero. Both $u_t(s)$ and
$$
\partial_s u_t(s)=\bigl(f'(\gamma(s))+t(g'-f')(\gamma(s))\bigr)\gamma'(s)
$$
are jointly continuous. The winding lemma gives $W(u_0)=W(u_1)$. Every $f_t$ is holomorphic on the common neighborhood and is nonzero on $C$, so the disk argument principle applies to each $f_t$ and gives $N_D(f_t)=W(u_t)$. In particular $f_0=f$ and $f_1=g$ have equal zero counts. $\square$

## Notes on the hypotheses

For the centred family obtained by varying the value of one holomorphic map, the [local ramification companion](HOLOMORPHIC_SCALAR_RAMIFICATION_NORMAL_FORM_TEXTBOOK_EN.md) describes a neighborhood pair where every nearby noncentral fibre has exactly as many distinct points as the central zero has multiplicity.

**A boundary zero interrupts the count. [Expository]** On the unit disk take $h_r(z)=z-r$ for $r\in[1/2,3/2]$. Its only zero is the simple zero $r$. The counts are one for $r<1$ and zero for $r\ge1$ in the open disk. At $r=1$ the contour passes through the zero at $z=1$. The boundary loop hits the origin, and the logarithmic derivative $1/(z-1)$ has a pole on the contour. Both endpoint functions have nonzero boundary values, yet the path joining them loses the winding invariant at $r=1$. A comparison with a boundary zero of $f$ cannot satisfy the strict inequality at that point because its right side is zero.

**The weak inequality may fail at the endpoint. [Expository]** Take $f(z)=z$ and $g(z)=z-1$ on the unit disk. Then $|g-f|=|f|=1$ on $C$. The straight-line family $f_t(z)=z-t$ has one simple interior zero for $0\le t<1$. At $t=1$ the zero lies on $C$, and the open-disk count drops from one to zero. More generally, under the weak inequality, separate nonvanishing of both endpoints on $C$ is sufficient. For $t<1$ we have $|f_t(z)|\ge (1-t)|f(z)|>0$, and for $t=1$ we use $g(z)\ne0$. Compactness then gives uniform clearance on the full cylinder and the same proof applies.

**Interior holomorphy matters. [Expository]** On the unit disk take $f(z)=1$ and $g(z)=1+1/(4z)$. Then $|g-f|=1/4<1$ on the circle, but $g$ has a simple zero at $-1/4$ and a simple pole at $0$. Its boundary loop lies in $|w-1|=1/4$, where one logarithm branch gives winding zero. If one assumes holomorphy only in the open disk and permits arbitrary boundary values, assigning $g=1$ on the circle and $g(z)=z$ inside also passes the comparison with $f=1$ and changes the count.

## Return to the zero and contour arguments

**[Lean, read]** In A2 the local zero factorization used by TailBox supports estimates for a logarithmic derivative. The explicit formula instead applies `ex_rect_logDeriv` to the entire pole-removed function `exLF χ` with $k_y(w)=y^w/(w(w-1))$. It chooses a zero-free rectangle boundary, combines the zero orders with the values $k_y(\rho)$, and accounts separately for the kernel pole at $1$. Its boundary clearance comes from coordinate gaps. The chapter’s proof of the rectangle identity shows where each condition is spent. [TailBox](04-auxiliary-prime-pairs-and-host-fields.md#488-local-zeros-and-the-logarithmic-derivative-in-tailbox) · [Explicit formula](04-auxiliary-prime-pairs-and-host-fields.md#4108-the-local-expansion-and-the-rectangle-identity-ex_local-and-ex_rect_fchi)

**[Lean, read]** A2 also has a weighted circle argument principle, `CircleArgumentPrinciple.proof`. It builds a multiset by repeating each interior zero according to its analytic order. For a holomorphic weight $\phi$ the normalized integral of $\phi h'/h$ equals the sum of $\phi$ over that multiset. The constant weight $1$ recovers the zero count. Its actual consumers include the Weierstrass preparation proof, where monomial weights recover power sums of the roots in a holomorphic family. The weighted circle proof uses Cauchy’s formula on each linear factor. [Source register](../sources/SOURCES.md#ch04-rouche-sources)

**[Paper]** The argument principle and Rouché’s theorem are presented in Jeremy Orloff’s MIT 18.04 notes, Topic 11, §§11.2.2–11.2.3, pp. 3–6. The theorem is named for Eugène Rouché. **[Expository]** The winding argument here concerns the straight-line family of two holomorphic functions and gives a disk model for how boundary clearance preserves a count. The A2 contour calls above concern their stated functions and weights. At the fixed Mathlib revision the source search located analytic orders, isolated zeros and circle integrals. The Rouché proof here is classical prose. [Literature, pinned declarations and verification scope](../sources/SOURCES.md#ch04-rouche-sources)
