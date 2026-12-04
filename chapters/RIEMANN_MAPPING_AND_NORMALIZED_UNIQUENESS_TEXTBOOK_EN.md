# The Riemann mapping theorem and normalized uniqueness

## Motivation

On a round disk, an affine change of coordinates gives a map onto the unit disk. On a general simply connected plane domain, even an unbounded one, we can find such a map by maximizing the derivative at one chosen point. First build an injective holomorphic map into the disk. Then use Montel to obtain a map attaining the largest possible derivative. If its image misses a point, taking a square root after moving the omitted point to zero produces a larger derivative.

This is a classical companion to [Montel and Hurwitz](SCALAR_HOLOMORPHIC_MONTEL_NORMAL_FAMILIES_TEXTBOOK_EN.md) and [Vitali convergence](HOLOMORPHIC_VITALI_CONVERGENCE_TEXTBOOK_EN.md). It uses the same local limit tools as Chapter 4. The P13 arithmetic arguments use those tools on specified Abel sums, as described in the final section. Riemann mapping supplies no new P13 arithmetic input.

## Two worked examples [Expository]

### The upper half-plane

Let $\mathbb H=\{z:\Im z>0\}$ and fix $a=x+iy\in\mathbb H$, so $y>0$. The quantity
$$
C_a(z)=\frac{z-a}{z-\overline a}
$$
has modulus less than one on $\mathbb H$. In fact, for $z=u+iv$ with $v>0$,
$$
|z-\overline a|^2-|z-a|^2=(v+y)^2-(v-y)^2=4vy>0.
$$
Its derivative is $C_a'(z)=(a-\overline a)/(z-\overline a)^2$, so $C_a'(a)=1/(2iy)$. Multiplication by $i$ gives
$$
F_a(z)=i\frac{z-a}{z-\overline a},\qquad F_a(a)=0,\qquad F_a'(a)=\frac1{2y}.
$$
For $w\in\mathbb D$ put $t=-iw$. The equation $C_a(z)=t$ is $(1-t)z=a-t\overline a$. Its solution lies in $\mathbb H$ because
$$
z=x+iy\frac{1+t}{1-t},\qquad
\Im z=y\Re\frac{1+t}{1-t}=y\frac{1-|t|^2}{|1-t|^2}>0.
$$
The denominators are nonzero on the stated domains. Solving the equation gives both inverse identities and the holomorphic inverse
$$
F_a^{-1}(w)=\frac{a+iw\overline a}{1+iw}.
$$
For instance $a=i$ gives $F_i(z)=i(z-i)/(z+i)$ and $F_i^{-1}(w)=i(1-iw)/(1+iw)$, with derivative $1/2$ at the base point. The upper half-plane is convex, hence simply connected.

### The plane slit along the nonpositive real axis

Let $\Omega=\mathbb C\setminus(-\infty,0]$ and fix $a\in\Omega$. With the principal argument $-\pi<\arg z<\pi$, put
$$
s(z)=\exp\bigl(\tfrac12\operatorname{Log}z\bigr),\qquad
b=s(a),\qquad \lambda=\frac{b}{|b|}.
$$
The [principal branch](04-principal-complex-power-differentiation.md) is holomorphic on $\Omega$. Writing $z=\rho e^{i\theta}$ there gives $s(z)=\sqrt{\rho}\,e^{i\theta/2}$, so $\Re s(z)>0$. Conversely, if $\Re u>0$, then $-{\pi}/{2}<\arg u<{\pi}/{2}$, so $u^2\in\Omega$ and $s(u^2)=u$. Also $s(z)^2=z$. Thus squaring is the holomorphic inverse of $s$ onto the right half-plane, and this homeomorphism shows that $\Omega$ is simply connected.

For $\Re u>0$ use the coordinate $T_b(u)=(u-b)/(u+\overline b)$. It maps into $\mathbb D$ since
$$
|u+\overline b|^2-|u-b|^2=4\Re u\,\Re b>0.
$$
Its derivative at $b$ is $1/(2\Re b)$, by the quotient rule, and $s'(a)=1/(2b)$ by differentiation of $s(z)^2=z$. The normalized composition is
$$
F_a(z)=\lambda\frac{s(z)-b}{s(z)+\overline b},\qquad
F_a(a)=0,\qquad F_a'(a)=\frac{1}{4|b|\Re b}>0.
$$
To invert it, take $t=\overline\lambda w$ for $w\in\mathbb D$ and solve $T_b(u)=t$. If $b=p+iq$ with $p>0$ then
$$
u=\frac{b+t\overline b}{1-t}=iq+p\frac{1+t}{1-t},\qquad
\Re u=p\frac{1-|t|^2}{|1-t|^2}>0.
$$
Therefore $u^2$ lies in the slit domain and the formula
$$
F_a^{-1}(w)=\left(\frac{b+\overline\lambda w\,\overline b}{1-\overline\lambda w}\right)^2
$$
is holomorphic on the disk. Substitution uses $s(u^2)=u$ in one direction and $s(z)^2=z$ in the other. At $a=1$ these formulas give $(\sqrt z-1)/(\sqrt z+1)$ and $\bigl((1+w)/(1-w)\bigr)^2$, with derivative $1/4$ at $1$.

## Definitions

A plane domain is a nonempty connected open set in $\mathbb C$. It is **proper** if it is different from $\mathbb C$, and **simply connected** if every loop in it contracts in the domain. A plane domain is path connected by local path connectedness. A **univalent** map is an injective holomorphic map. A **biholomorphic** map is a holomorphic bijection whose inverse is holomorphic. We use $\mathbb D=\{w:|w|<1\}$ and write $B(a,r)$ for an open Euclidean disk.

For $c\in\mathbb D$ use the [disk automorphism](DISK_SCHWARZ_PICK_CONTRACTION_AND_RIGIDITY_TEXTBOOK_EN.md#disk-coordinates-and-pseudohyperbolic-distance)
$$
\phi_c(w)=\frac{w-c}{1-\overline c w},\qquad \phi_c^{-1}=\phi_{-c}.
$$
It sends $c$ to zero. The quotient rule gives
$$
\phi_c'(w)=\frac{1-|c|^2}{(1-\overline c w)^2},\qquad
\phi_c'(0)=1-|c|^2,\qquad \phi_c'(c)=\frac{1}{1-|c|^2}.
$$
Normalization at a chosen $z_0\in\Omega$ means $f(z_0)=0$ and $f'(z_0)$ is a positive real number.

## Lemmas

### Global logarithm and square root [Expository]

If $\Omega$ is a simply connected plane domain and $u:\Omega\to\mathbb C$ is holomorphic and zero-free, there is a holomorphic $L$ on $\Omega$ with $e^L=u$ and a holomorphic $s$ on $\Omega$ with $s^2=u$. In particular both conclusions apply on unbounded domains. [Classical branch and fixed covering-map declarations](../sources/SOURCES.md#ch04-riemann-mapping-sources)

**Proof.** The exponential is a covering $\mathbb C\to\mathbb C\setminus\{0\}$. Indeed, near each $w_0\ne0$ a disk $|w-w_0|<|w_0|$ has a holomorphic logarithm by the [disk logarithm lemma](03-landau-window-criterion.md#a-normalized-holomorphic-logarithm-on-a-zero-free-disk), after adding any logarithm of $w_0$ to the normalized one. The sheets over this disk are the images of that logarithm translated by $2\pi i k$ for $k\in\mathbb Z$. They are disjoint, open by the local inverse theorem, and exhaust the inverse image because the exponential has period group $2\pi i\mathbb Z$.

Choose a lift of $u(z_0)$ at one base point. The covering-space lifting theorem for a simply connected, locally path connected source gives a continuous lift $L$ on $\Omega$. In this application one can lift $u$ along a path to $z$ and take the endpoint. Endpoint-fixed homotopies make this value independent of the path, and an evenly covered neighborhood gives continuity by choosing the sheet through the lifted endpoint. Near any $z$ continuity keeps $L$ in one such sheet, so $L$ there is a local holomorphic logarithm composed with $u$. Thus $L$ is holomorphic everywhere. Now $s=e^{L/2}$ has square $u$. $\square$

### A locally uniform limit of univalent maps [Expository]

Let $U$ be a plane domain. If univalent maps $f_n:U\to\mathbb C$ converge locally uniformly to $f$, then $f$ is holomorphic and is either constant or univalent. [Classical corollary and source](../sources/SOURCES.md#ch04-riemann-mapping-sources)

**Proof.** The [holomorphic limit theorem](04-auxiliary-prime-pairs-and-host-fields.md#p13-derivative-limit) gives holomorphy. Assume $f$ is nonconstant and that $f(a)=f(b)$ for distinct $a,b\in U$. Choose a disk $V$ about $a$ lying in $U$ and missing $b$. On $V$, each $h_n(z)=f_n(z)-f_n(b)$ is zero-free by injectivity. On a compact subset $K$ of $V$,
$$
\sup_{z\in K}|h_n(z)-(f(z)-f(b))|
\le \sup_{z\in K}|f_n(z)-f(z)|+|f_n(b)-f(b)|\longrightarrow0.
$$
The limit vanishes at $a$. [Hurwitz’s zero-free limit theorem](SCALAR_HOLOMORPHIC_MONTEL_NORMAL_FAMILIES_TEXTBOOK_EN.md#hurwitzs-zero-free-limit-theorem) forces it to vanish on $V$. The [identity theorem](04-auxiliary-prime-pairs-and-host-fields.md#p13-analytic-identity) then gives $f\equiv f(b)$ on the connected domain $U$, a contradiction. $\square$

We also use the [local ramification normal form](HOLOMORPHIC_SCALAR_RAMIFICATION_NORMAL_FORM_TEXTBOOK_EN.md#consequences-and-scope-expository). It implies that a univalent map on a plane domain has nonzero derivative throughout, because a zero derivative gives local multiplicity at least two. Its image is open by the complex inverse function theorem. The local holomorphic inverses agree on overlaps by injectivity, so the inverse on the entire image is holomorphic.

## The Riemann mapping theorem [Paper]

Let $\Omega$ be a nonempty simply connected proper plane domain, and let $z_0\in\Omega$. There exists a unique biholomorphic map $f:\Omega\to\mathbb D$ such that $f(z_0)=0$ and $f'(z_0)>0$. [Classical statements and proofs](../sources/SOURCES.md#ch04-riemann-mapping-sources)

**Proof. [Expository]**

### 1. Start with an injective bounded map

Choose $a\in\mathbb C\setminus\Omega$. The first lemma supplies a holomorphic $s$ with $s(z)^2=z-a$. This function never vanishes and is injective, since equality of its values implies equality of their squares and hence of their arguments. Differentiation gives $s'(z)=1/(2s(z))$, so $s(\Omega)$ is open by the local inverse theorem.

The open sets $s(\Omega)$ and $-s(\Omega)$ are disjoint. Indeed $s(u)=-s(v)$ implies $u=v$ upon squaring and then $s(u)=0$, which is impossible. Choose $\xi\in-s(\Omega)$ and $R>0$ with $B(\xi,R)\subset-s(\Omega)$. For $0<\varepsilon<R$, the function
$$
k(z)=\frac{\varepsilon}{s(z)-\xi}
$$
is holomorphic, injective and satisfies $|k(z)|\le\varepsilon/R<1$. Its derivative at $z_0$ is $-\varepsilon s'(z_0)/(s(z_0)-\xi)^2\ne0$. The map $v=\phi_{k(z_0)}\circ k$ still has nonzero derivative there. Multiplying by $\overline{v'(z_0)}/|v'(z_0)|$ makes that derivative positive. Thus the family
$$
\mathcal F=\{g:\Omega\to\mathbb D\mid
g\text{ is univalent},\ g(z_0)=0,\ g'(z_0)>0\}
$$
is nonempty.

### 2. Attain the supremum

Choose $r>0$ with $\overline{B(z_0,r)}\subset\Omega$. The Cauchy derivative estimate gives $g'(z_0)=|g'(z_0)|\le 1/r$ for every $g\in\mathcal F$. Hence
$$
M=\sup\{g'(z_0):g\in\mathcal F\}
$$
satisfies $0<M\le1/r$. Choose $g_n\in\mathcal F$ with $M-1/n<g_n'(z_0)\le M$ for each $n\ge1$. The bound $|g_n|\le1$ holds on every compact set. [Montel’s theorem](SCALAR_HOLOMORPHIC_MONTEL_NORMAL_FAMILIES_TEXTBOOK_EN.md#montels-theorem-and-the-common-subsequence) gives a subsequence $g_{n_j}$ converging locally uniformly to a holomorphic $f$.

Pointwise convergence gives $f(z_0)=0$ and $|f|\le1$. On the circle $|w-z_0|=r$, the first-order Cauchy estimate gives
$$
|g_{n_j}'(z_0)-f'(z_0)|
\le\frac1r\max_{|w-z_0|=r}|g_{n_j}(w)-f(w)|\longrightarrow0.
$$
Thus $f'(z_0)=M>0$, which rules out a constant limit. The maximum modulus principle gives $|f(z)|<1$ throughout $\Omega$. The univalent limit lemma gives injectivity, so $f$ belongs to $\mathcal F$ and attains $M$.

### 3. An omitted point would improve the derivative

Suppose $c\in\mathbb D\setminus f(\Omega)$. Since $f(z_0)=0$, we have $0<|c|<1$. Put $u=\phi_c\circ f$. It is univalent, takes values in the disk, and is zero-free because $\phi_c$ has its only zero at $c$. The global branch lemma gives a holomorphic $s$ with $s^2=u$. Then $|s|^2=|u|<1$. The map $s$ is injective because $s$ takes equal values only where $u$ takes equal values.

Write $b=s(z_0)$ and $t=|c|$. We have $b^2=\phi_c(0)=-c$ and therefore $|b|=\sqrt t>0$. Put $h=\phi_b\circ s$. It is univalent into $\mathbb D$ and satisfies $h(z_0)=0$. Differentiate the square relation at $z_0$, then apply the chain rule to $h$:
$$
2b\,s'(z_0)=(1-t^2)f'(z_0),\qquad
h'(z_0)=\frac{s'(z_0)}{1-|b|^2}.
$$
Taking absolute values and using $|b|^2=t$ gives
$$
|h'(z_0)|=\frac{1-t^2}{2\sqrt t(1-t)}M
=\frac{1+t}{2\sqrt t}M.
$$
The factor exceeds one because $1+t-2\sqrt t=(1-\sqrt t)^2>0$ for $0<t<1$. In particular $h'(z_0)\ne0$. Set $\widetilde h=\overline{h'(z_0)}h/|h'(z_0)|$. Rotation preserves injectivity and the image bound, so $\widetilde h\in\mathcal F$, while $\widetilde h'(z_0)=|h'(z_0)|>M$. This contradicts the definition of $M$. Therefore $f(\Omega)=\mathbb D$, and the local inverses give the holomorphic global inverse.

### 4. Uniqueness with the prescribed normalization

Suppose $f,g:\Omega\to\mathbb D$ are biholomorphic and both normalized at $z_0$. Then $A=g\circ f^{-1}$ is a disk automorphism fixing zero. The [Schwarz lemma](DISK_SCHWARZ_PICK_CONTRACTION_AND_RIGIDITY_TEXTBOOK_EN.md#the-schwarz-lemma-at-zero) applied to $A$ and $A^{-1}$ gives $|A'(0)|\le1$ and $|1/A'(0)|\le1$. The equality case gives $A(w)=\lambda w$ with $|\lambda|=1$. Since $A'(0)=g'(z_0)/f'(z_0)>0$, we have $\lambda=1$. Thus $g=f$. $\square$

## Remarks

**Why the domain assumptions matter.** On $\mathbb C$ any holomorphic map into $\mathbb D$ is bounded and entire, hence constant by Liouville’s theorem. For $0<r<R<\infty$, the annulus $\{r<|z|<R\}$ contains the loop $\gamma(t)=\rho e^{2\pi it}$ with $r<\rho<R$ and $0\le t\le1$. Its winding number about zero is one, whereas a constant loop has winding number zero. Homotopy invariance in the punctured plane rules out a contraction inside the annulus. A biholomorphism to the disk would transport the straight-line contraction of the image loop back to the annulus. The branch obstruction is also concrete: a continuous square root of $z$ on the annulus would make $s(\gamma(t))e^{-\pi it}/\sqrt{\rho}$ a continuous map into $\{-1,1\}$ and hence constant, giving opposite values of $s$ at the same endpoint. [Classical and pinned Liouville sources](../sources/SOURCES.md#ch04-riemann-mapping-sources)

**What extremality specifies.** The normalization fixes the phase of the derivative. Its magnitude is determined by the domain and the base point, as the two examples show. The proof constructs a holomorphic inverse on the open image and requires no regularity of the boundary of $\Omega$.

**Jordan boundaries.** When the target is a bounded Jordan domain, the [boundary companion](CARATHEODORY_JORDAN_BOUNDARY_TEXTBOOK_EN.md) extends the inverse of this normalized map to a homeomorphism of closures.

**Neighboring convergence tools.** The extremal sequence is chosen by its derivative norm, and a single Montel subsequence suffices. The [Vitali companion](HOLOMORPHIC_VITALI_CONVERGENCE_TEXTBOOK_EN.md) addresses convergence of an entire sequence when its pointwise values on an interior accumulation set have already been specified. The [Runge companion](RUNGE_POLYNOMIAL_APPROXIMATION_TEXTBOOK_EN.md) concerns polynomial approximation and its use in the Chapter 17 counterexample to pointwise differentiation.

## The local limit in the actual P13 arguments

**[Lean, read]** The alternating and nonprincipal-character branches fix their coefficients and the target Abel sum $G$ on $\Re s>0$. At $s_0$ in this half-plane both bound the $n$th Abel term for $n\ge1$ by $B(|s_0|+1)n^{-1-\Re s_0/2}$ on a neighborhood where $\Re s>\Re s_0/2$. The alternating proof uses $B(s_0,1)$ for its radial cutoff and the character proof uses $B(0,|s_0|+1)$. The summable-majorant theorem passes from finite-subset sums to holomorphy of that $G$ through the locally uniform limit theorem. The identity theorem then propagates agreement from a germ at $2$. The ordered Abel tail controls the finite sums in the two detectors at their original cutoffs, and the near-one derivative bound uses the Cauchy estimate on a circle. [Archive paths, pinned declarations and reading limits](../sources/SOURCES.md#ch04-riemann-mapping-sources)

The Riemann-mapping proof uses Cauchy at the chosen base point to pass a derivative through a Montel subsequence. The fixed P13 sums obtain their local convergence from a specified summable majorant. The global branch construction, the supremum over injective maps and the omitted-point comparison belong to the classical theorem proved here. [Chapter 4, locally uniform derivative limit](04-auxiliary-prime-pairs-and-host-fields.md#p13-derivative-limit) · [Chapter 4, analytic identity](04-auxiliary-prime-pairs-and-host-fields.md#p13-analytic-identity)
