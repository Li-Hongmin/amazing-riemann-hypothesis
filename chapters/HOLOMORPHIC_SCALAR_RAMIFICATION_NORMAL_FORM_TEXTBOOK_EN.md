# The local ramification normal form of a holomorphic function

## Motivation

[Rouché’s theorem](04-rouche-boundary-perturbation.md) preserves the total multiplicity of zeros under a small boundary perturbation. For an isolated zero of $f(z)-f(a)$ of order $m$, this gives a weighted count of $m$ as the target value moves slightly. How many distinct preimages appear, and how do they vary with the target? We will put the map into a local coordinate in which it is a power. The [Chapter 4 zero expansions](04-auxiliary-prime-pairs-and-host-fields.md#488-local-zeros-and-the-logarithmic-derivative-in-tailbox) supply the factorization viewpoint. The [locally uniform limit section](04-auxiliary-prime-pairs-and-host-fields.md#p13-derivative-limit) and the [Montel and Hurwitz companion](SCALAR_HOLOMORPHIC_MONTEL_NORMAL_FAMILIES_TEXTBOOK_EN.md) study holomorphy and zeros under passage to a limit.

## Two worked examples [Expository]

### The cubic power

For $f(z)=z^3$ at $a=0$, the first nonzero term is $z^3$ and the coordinate is $\phi(z)=z$. For any $r>0$, the source disk $|z|<r$ maps onto $|w|<r^3$. If $w=\rho e^{i\theta}$ with $0<\rho<r^3$, its three preimages are
$$
\rho^{1/3}e^{i\theta/3},\qquad
\rho^{1/3}e^{i(\theta+2\pi)/3},\qquad
\rho^{1/3}e^{i(\theta+4\pi)/3}.
$$
All have modulus $\rho^{1/3}<r$ and their arguments differ modulo $2\pi$. Each is simple since $3z^2\ne0$ there. The central fibre consists of the single point $0$ of multiplicity three.

At $a=1$, write $z=1+h$. Then $f(1+h)-f(1)=h(3+3h+h^2)$, so the multiplicity there is one. The [local inverse input](12-galois-representations-and-local-langlands.md#strict-inverse-chart-for-etale-local-sections) applies with derivative $3$ and gives local injectivity at $1$. On the whole plane the fibre of $1$ contains all three cube roots of unity.

### A double zero with a varying unit

Let $f(z)=z^2(1+z)$ and $a=0$. On $|z|<1$ the quantity $1+z$ has positive real part. The [holomorphic logarithm on the slit plane](04-principal-complex-power-differentiation.md) gives
$$
v(z)=\exp\bigl(\tfrac12\operatorname{Log}(1+z)\bigr),\qquad
v(z)^2=1+z,\qquad v(0)=1.
$$
Differentiating $v^2=1+z$ at $0$ gives $v'(0)=1/2$. Thus $\phi(z)=zv(z)$ satisfies $\phi(z)^2=f(z)$ and $\phi'(0)=1$. Choose $r>0$ small enough that $|t|<r$ lies in the image of one inverse chart. In the inverse image of this disk inside the chart, the two preimages of $0<|w|<r^2$ are $\phi^{-1}(s)$ and $\phi^{-1}(-s)$ for either square root $s$ of $w$. Since $\phi(z)=z+\tfrac12z^2+O(z^3)$, substitution into this series forces $\phi^{-1}(t)=t-\tfrac12t^2+O(t^3)$. The two preimages have expansions $\pm s-\tfrac12s^2+O(s^3)$.

For a direct fibre calculation, take $w=9/512=f(1/8)$. Factoring the shifted polynomial and solving the remaining quadratic gives the three roots below.
$$
f(z)-\frac{9}{512}
=\left(z-\frac18\right)\left(z^2+\frac98z+\frac9{64}\right),
\qquad z=\frac18,\ \frac{-9+3\sqrt5}{16},\ \frac{-9-3\sqrt5}{16}.
$$
The first two roots lie in $|z|<1/4$ since $5<3\sqrt5<9$. The third lies outside since $9+3\sqrt5>4$. This concrete disk gives a uniform count. On $|z|=1/4$, $|z^2(1+z)|\ge 3/64$. Rouché gives two zeros counted with multiplicity throughout $|w|<3/64$. For $w\ne0$ those two zeros are simple because $f'(z)=z(2+3z)$ has no zero in $0<|z|<1/4$.

At the other point over $0$, put $z=-1+h$. Then $f(-1+h)=h(1-2h+h^2)$, so the multiplicity there is one and $f$ is locally injective at $-1$. The equality $f(-1)=f(0)=0$ exhibits the failure of global injectivity. The inverse chart at $-1$ also gives an extra preimage near $-1$ for all sufficiently small nonzero $w$.

## Definitions and inputs

Let $\Omega\subseteq\mathbb C$ be open, $a\in\Omega$, and $f:\Omega\to\mathbb C$ holomorphic. Write $B(b,r)=\{z:\lvert z-b\rvert<r\}$ for the open disk. Its germ at $a$ is nonconstant if every neighborhood of $a$ in $\Omega$ contains some $z$ with $f(z)\ne f(a)$. For such a germ, the **multiplicity** $m$ of $f$ at $a$ is the order of the zero of $g(z)=f(z)-f(a)$ at $a$. Equivalently, $m$ is the index of the first nonzero coefficient of the Taylor expansion of $g$ at $a$. The constant coefficient of $g$ is zero, so $m\ge1$.

The existing finite-order factorization gives $g(z)=(z-a)^m u(z)$ on a disk about $a$, with $u$ holomorphic and $u(a)\ne0$. A **holomorphic unit** on an open set is a holomorphic function with no zeros there. Its reciprocal is holomorphic. By continuity we can shrink the factorization disk so that $u$ is a unit on it. [Analytic uniqueness and isolated zeros](04-auxiliary-prime-pairs-and-host-fields.md#p13-analytic-identity) · [Pinned order and factorization](../sources/SOURCES.md#ch04-scalar-ramification-sources)

A biholomorphism is a holomorphic bijection with holomorphic inverse. The local inverse input says that a scalar holomorphic map $H$ with $H'(a)\ne0$ restricts to a biholomorphism between open neighborhoods of $a$ and $H(a)$, with inverse derivative $1/H'(a)$ at $H(a)$. It is the scalar specialization of the existing strict-derivative and analytic-inverse construction, with linear derivative $h\mapsto H'(a)h$. [Local inverse construction](12-galois-representations-and-local-langlands.md#strict-inverse-chart-for-etale-local-sections) · [Analytic inverse series](12-galois-representations-and-local-langlands.md#a-positive-radius-for-the-inverse-series)

An **$m$-sheeted covering** is a surjective map for which every target point has an open neighborhood whose full preimage is a disjoint union of $m$ open sets, each mapped homeomorphically onto that neighborhood. In the holomorphic covering below the restrictions are biholomorphisms.

## Lemma. Taking a root of a holomorphic unit [Expository]

Suppose $u(a)\ne0$ and $u$ is holomorphic near $a$. For each integer $m\ge1$ and each $c\in\mathbb C$ with $c^m=u(a)$, there is a holomorphic unit $v$ on a disk about $a$ with $v(a)=c$ and $v^m=u$.

**Proof.** Choose a disk $D$ about $a$ inside the domain of $u$ on which $|u(z)-u(a)|<|u(a)|/2$. The [normalized disk logarithm](03-landau-window-criterion.md#a-normalized-holomorphic-logarithm-on-a-zero-free-disk) supplies a holomorphic $L$ on $D$ with $L(a)=0$ and $u(z)=u(a)\exp L(z)$. If $\exp\ell_0=u(a)$, then $\ell_0+L$ is a holomorphic logarithm of $u$ on $D$. To realize the chosen root $c$, set $v(z)=c\exp(L(z)/m)$. Then $v(a)=c$ and $v(z)^m=c^m\exp L(z)=u(z)$ throughout $D$. The exponential is nonvanishing and $c\ne0$. $\square$

## Theorem. The local power map and its fibres [Expository]

Suppose the germ of $f$ at $a$ is nonconstant, with multiplicity $m$. There are an open neighborhood $U\subseteq\Omega$ of $a$, a radius $r>0$, and a biholomorphism $\phi:U\to B(0,r)$ such that $\phi(a)=0$, $\phi'(a)\ne0$, and
$$
f(z)-f(a)=\phi(z)^m\qquad(z\in U).
$$
With $V=B(f(a),r^m)$, we have $f(U)=V$. The fibre in $U$ over $f(a)$ consists of $a$, with multiplicity $m$. Every $w\in V\setminus\{f(a)\}$ has exactly $m$ distinct preimages in $U$, all simple. The restriction $U\setminus\{a\}\to V\setminus\{f(a)\}$ is an $m$-sheeted covering.

**Proof.** Apply the lemma to the unit in $f(z)-f(a)=(z-a)^m u(z)$, shrinking the disk of factorization if needed. Define $\phi(z)=(z-a)v(z)$ there. Multiplication gives $f(z)-f(a)=\phi(z)^m$ and the product rule gives $\phi'(a)=v(a)\ne0$. The local inverse input supplies a biholomorphism $\phi:U_0\to W_0$ with $a\in U_0$ and $0\in W_0$, where $U_0$ lies in the disk on which the identity holds. Choose $B(0,r)\subseteq W_0$ and set
$$
U=(\phi|_{U_0})^{-1}\bigl(B(0,r)\bigr),\qquad V=B(f(a),r^m).
$$
Here the preimage is taken inside the single chart $U_0$. The restricted coordinate has exactly the disk as its image. We can take the original factorization disk inside any prescribed open neighborhood of $a$.

In coordinates the target equation is $t^m=w-f(a)$ with $t=\phi(z)$. For $w=f(a)$ it has the unique solution $t=0$, corresponding to $a$. For $w\in V\setminus\{f(a)\}$, write $w-f(a)=\rho e^{i\theta}$ with $\rho>0$. All its roots are
$$
t_k=\rho^{1/m}e^{i(\theta+2\pi k)/m},\qquad k=0,\ldots,m-1.
$$
They are distinct and all satisfy $|t_k|=\rho^{1/m}<r$. Each gives one preimage through the same inverse coordinate, and every preimage in $U$ arises this way. The chain rule for $\phi^{-1}\circ\phi$ gives $\phi'(z)\ne0$ throughout $U$. At each noncentral preimage the derivative $m\phi(z)^{m-1}\phi'(z)$ is nonzero, so the corresponding zero of $f-w$ is simple.

For the covering assertion, fix $w_0\in V\setminus\{f(a)\}$. Apply the root lemma to $w\mapsto w-f(a)$ on a disk $E$ about $w_0$ contained in the punctured target. If $b(w)$ is the resulting root on $E$, the inverse sections are $w\mapsto\phi^{-1}(\zeta^k b(w))$, for $0\le k<m$ and $\zeta=e^{2\pi i/m}$. Their images are disjoint because the sections have different values over each $w$ and $f$ recovers $w$ on each image. Each section has nonzero derivative by differentiating its composition with $f$, which is the identity on $E$. The local inverse input makes each section image open, point by point. The fibre count shows their union is the full preimage in the punctured source. Each restriction of $f$ has the indicated holomorphic inverse on $E$. $\square$

## Consequences and scope [Expository]

**Open mapping.** If $\Omega$ is connected and $f$ is nonconstant on $\Omega$, its germ is nonconstant at every point. Otherwise the [identity theorem](04-auxiliary-prime-pairs-and-host-fields.md#p13-analytic-identity) applied to $f-f(a)$ propagates a constant germ to the whole domain. Now take any open $O\subseteq\Omega$ and any $w\in f(O)$. Pick $a\in O$ with $f(a)=w$ and choose the theorem’s source $U$ inside $O$. Then $f(U)$ is a disk centered at $w$ contained in $f(O)$, so $f(O)$ is open.

**Local injectivity.** At a point with nonconstant germ, $f$ is injective on some neighborhood of $a$ exactly when $m=1$. For $m=1$, we have $f=f(a)+\phi$ on $U$. For $m>1$, every proposed neighborhood of injectivity contains a smaller source from the theorem and thus contains distinct preimages of each sufficiently close noncentral value for that source. Equivalently the condition is $f'(a)\ne0$, since the Taylor coefficient in degree one is $f'(a)$. The condition concerns one source neighborhood, as the examples show.

**Constant germs and disconnected domains.** When $f$ is constant near $a$, $f-f(a)$ has order $\infty$. A sufficiently small neighborhood maps to a singleton and the central fibre is the whole neighborhood. For a general open $\Omega$, $f$ is open exactly when it is nonconstant on each connected component. Components are open because every point lies in a small connected disk in $\Omega$. The open mapping proof applies on each component. Conversely a constant component is an open subset with singleton image. For example, the function taking distinct constant values on two disjoint disks is nonconstant on their union and fails to be open.

**Reading the count.** The number $m$ is the order of the centred equation at the single point $a$ and the degree of the covering over the punctured target for this choice of local source. At the centre, it is a weighted count of one point. For other values in $V$ it is an ordinary count of $m$ points. [Rouché’s theorem](04-rouche-boundary-perturbation.md) · [Classical normal form and open mapping, Rainer, Theorem 1.7 and Theorem 1.8](https://www.mat.univie.ac.at/~armin/lect/Riemann_surfaces.pdf#page=9)

**Archive connection.** The P13 producer <code>Formalism.ZeroFreeDirichlet.exists_localZeroExpansion_of_bound</code> uses <code>Formalism.ZF.zeroFactorization</code> on nested disks. Its finite set indexes the original zeros on the smaller closed disk, and its multiplicity function is their analytic order. The producer isolates a single factor to relate order to the derivative, bounds the sum of orders, and estimates the logarithmic derivative after subtracting the polar terms. The normalized logarithm used above is available in the same supply chain. The coordinate and covering arguments here are classical textbook deductions from the factorization, logarithm and inverse inputs. [Declarations and reading scope](../sources/SOURCES.md#ch04-scalar-ramification-sources)
