# Hadamard’s three-circles theorem

## Why measure the radius on a logarithmic scale?

A disk estimate often gives a bound on an outer circle, while another calculation controls the same function on a smaller concentric circle. What can we say on an intermediate circle? The maximum modulus principle on an annulus gives the larger of the two bounds throughout. Hadamard’s theorem uses both bounds. Its midpoint is the geometric mean of the two radii, and the bound there is the geometric mean of the two boundary bounds.

This is the radial version of the interpolation used in the [vertical-strip companion](04-vertical-strip-phragmen-lindelof.md). On a strip the interpolation parameter is linear in the real part. Taking the exponential turns each vertical line into a circle, so that real part becomes the logarithm of the radius. The [finite-matrix Riesz–Thorin companion](FINITE_MATRIX_RIESZ_THORIN_INTERPOLATION_TEXTBOOK_EN.md) uses the same strip inequality on a different holomorphic function, obtained from a matrix and two test vectors.

## Example 1. A Laurent monomial attains the bound

Let $f(z)=2z^{-2}$ on a neighborhood of $1\le |z|\le4$. On $|z|=r$ every point has modulus $|f(z)|=2/r^2$. Thus the maxima at radii $1,2,4$ are $2,1/2,1/8$. The middle radius is $\sqrt{1\cdot4}=2$, so the interpolated bound is
$$
\sqrt{2\cdot(1/8)}=\frac12.
$$
More generally, for this function $\log M(e^x)=\log 2-2x$. The resulting straight line gives equality at every intermediate radius. The negative exponent is allowed because the annulus omits the origin.

## Example 2. A constant plus a monomial gives a strict bound

Let $f(z)=1+z^2$. The triangle inequality gives $|1+z^2|\le 1+r^2$ on $|z|=r$, and the positive real point $z=r$ attains the bound. Hence $M(r)=1+r^2$. At radii $1,2,4$ the maxima are $2,5,17$. The geometric interpolation gives
$$
M(2)=5<\sqrt{2\cdot17}=\sqrt{34},
$$
since $25<34$. In fact,
$$
\frac{d^2}{dx^2}\log M(e^x)=\frac{4e^{2x}}{(1+e^{2x})^2}>0.
$$
The inequality is strict for all strictly intermediate log-radii. Also, $f(i)=f(-i)=0$ even though $M(1)=2$. Circle maxima and individual zeros can coexist on the same circle.

## Definitions and statement

For $0<R_-<R_+<\infty$, write $A=\{z\in\mathbb C:R_-\le |z|\le R_+\}$. Let $f$ be scalar-valued and holomorphic on an open neighborhood of $A$. Work on the connected component of that neighborhood containing $A$. For $R_-\le r\le R_+$, define
$$
M(r)=\max_{|z|=r}|f(z)|.
$$
This maximum exists by continuity on a compact circle. If $M(r)=0$ for any such $r$, every point of that circle is a zero. The circle has accumulation points in the neighborhood, so the identity theorem gives $f\equiv0$ on the component. Thus in the nonzero case $M(r)>0$ at every radius, even when $f$ has zeros.

**Hadamard’s three-circles theorem [Expository].** If $R_-\le r_1<r<r_2\le R_+$ and
$$
\theta=\frac{\log(r/r_1)}{\log(r_2/r_1)},\qquad
r=r_1^{1-\theta}r_2^\theta,
$$
then
$$
M(r)\le M(r_1)^{1-\theta}M(r_2)^\theta.
$$
For $f\equiv0$ the inequality reads $0\le0$ since both exponents are positive. For $f\not\equiv0$, the real-valued function $x\mapsto\log M(e^x)$ is convex on $[\log R_-,\log R_+]$. The displayed inequality is its chord inequality written in multiplicative form. [Historical record and the modern annulus formulation](../sources/SOURCES.md#ch04-three-circles-sources)

## Lemma. The strip over a closed annulus

Set $a=\log r_1$, $b=\log r_2$. The exponential sends the closed strip $a\le\Re w\le b$ onto the closed annulus $r_1\le|z|\le r_2$. Its restriction to the open strip is a universal covering of the open annulus. The vertical line $\Re w=x$ maps onto the circle of radius $e^x$.

**Proof.** For $w=x+iy$ one has $e^w=e^x e^{iy}$. Varying $y$ traverses the circle, and any two points of a fiber differ by $2\pi i k$ for some $k\in\mathbb Z$. A small disk about a nonzero point of the open annulus admits a local inverse of the exponential, since its derivative never vanishes. Shrink the disk so this inverse has imaginary width less than $2\pi$. All other inverses above that disk are its translates by $2\pi i k$, which give disjoint sheets. The open strip is convex and simply connected, so this covering is universal. In particular $F(w)=f(e^w)$ is holomorphic on the open strip and continuous on the closed strip. Its modulus is bounded there by the finite maximum of $|f|$ on the compact subannulus, and the supremum on $\Re w=x$ is exactly $M(e^x)$. [Tice, Theorem 3.15](https://www.math.cmu.edu/~iantice/notes/complex_notes.pdf#page=42)

## Proof of the inequality and the equality case

Suppose $f\not\equiv0$ and put
$$
\alpha=\frac{\log M(r_2)-\log M(r_1)}{b-a},\qquad
L(w)=\log M(r_1)+\alpha(w-a),\qquad H(w)=e^{-L(w)}F(w).
$$
The two logarithms are real logarithms of positive numbers. The modulus $|e^{-L(w)}|$ equals $e^{-\Re L(w)}$ and is bounded by $1/\min(M(r_1),M(r_2))$ on the closed strip. Hence $H$ is bounded and meets the regularity hypotheses of the bounded equal-boundary strip theorem. On $\Re w=a$ its modulus is at most $M(r_1)/M(r_1)=1$. On $\Re w=b$ it is at most $M(r_2)/M(r_2)=1$. Apply the [bounded-strip corollary](04-vertical-strip-phragmen-lindelof.md#the-equal-boundary-theorem) to obtain $|H|\le1$ everywhere on the closed strip. For $\Re w=x$ this gives
$$
|F(w)|\le e^{\Re L(w)}
=M(r_1)^{1-(x-a)/(b-a)}M(r_2)^{(x-a)/(b-a)}.
$$
Take the maximum over the circle using the covering lemma. At $x=\log r$, the exponent $(x-a)/(b-a)$ is exactly $\theta$. The pair $r_1,r_2$ was arbitrary, and taking real logarithms gives the convexity claim, with the endpoint equalities supplied by the definition of the chord.

**Rigidity.** For $f\not\equiv0$, equality at one radius $r_1<r<r_2$ holds exactly when $f(z)=c z^k$ on the annulus, with $c\ne0$ and $k\in\mathbb Z$. Indeed, if $M(r)$ equals the interpolated bound, compactness gives a point $z_\ast$ with $|z_\ast|=r$ attaining it. Lift it to $w_\ast$ in the open strip. Then $|H(w_\ast)|=1$ is a maximum in the interior, so the scalar maximum modulus principle gives $H\equiv\gamma$ there for some $|\gamma|=1$. Consequently
$$
F(w)=c e^{\alpha w},\qquad c=\gamma M(r_1)e^{-\alpha a}\ne0.
$$
The function $F$ is $2\pi i$-periodic. Canceling the nonzero $F(w)$ in $F(w+2\pi i)=F(w)$ gives $e^{2\pi i\alpha}=1$. Since $\alpha$ is real, $\alpha=k\in\mathbb Z$. This makes $F(w)=c(e^w)^k$, so the identity descends to $r_1<|z|<r_2$. By the identity theorem it holds on the connected component of the neighborhood with $0$ removed that contains the annulus. Conversely, a nonzero Laurent monomial gives $M(r)=|c|r^k$, so equality holds for every triple there. For $f\equiv0$ the multiplicative estimate is also an equality, and the logarithmic convexity and nonzero monomial claims apply only to the nonzero case.

The rigidity uses equality for the two *actual* endpoint maxima and a strictly intermediate radius. If upper bounds $B_j\ge M(r_j)$ are used, then contact with $B_1^{1-\theta}B_2^\theta$ in the nonzero case forces both endpoints to be sharp, by strict monotonicity in each positive argument. Attainment of a circle’s own maximum alone gives no rigidity. Example 2 attains its circle maximum at every positive real radius and still has strict interpolation.

## Remarks on logarithms and disks

**Why pass to the covering?** The [normalized disk logarithm](03-landau-window-criterion.md#a-normalized-holomorphic-logarithm-on-a-zero-free-disk) applies to a zero-free function on a disk. Zeros rule out a holomorphic logarithm where they occur. Even a zero-free function on an annulus, such as $z$, may lack a global logarithm. Integrating its logarithmic derivative $1/z$ once around a circle gives $2\pi i$, whereas a derivative of a single-valued holomorphic function has integral zero. Likewise a real noninteger exponent $\alpha$ gives a factor $e^{2\pi i\alpha}\ne1$ after one turn. The covering proof uses the explicitly given function $e^{-L(w)}$ on the strip. Its modulus depends only on $x=\Re w$, so the inequality descends for any real $\alpha$. The nonzero equality case is where the normalized function is forced to be constant and the slope must be integral. The powers in the equality classification are exactly the integer powers used in Laurent expansions and in the [principal-parts companion](COMPLEX_PLANE_PRESCRIBED_PRINCIPAL_PARTS_TEXTBOOK_EN.md).

**Specialization to a disk.** If the origin is a removable singularity of a function holomorphic throughout a punctured disk, extend the function there. For holomorphy on a neighborhood of a closed disk $\{|z|\le R\}$, apply the theorem to every triple $0<r_1<r<r_2\le R$. For each $r>0$ the circle maximum equals the maximum on the closed disk of radius $r$, by the maximum modulus principle. Thus $M(r)$ is nondecreasing, and continuity at the center gives $\lim_{r\downarrow0}M(r)=|f(0)|$. The logarithmic radius coordinate still uses $r>0$. In the rigidity statement a nonzero Laurent monomial on the annulus extends across $0$ only for $k\ge0$. Translating the function gives these facts on disks with other centers, with monomials $c(z-z_0)^k$ in the rigidity statement.

## Transporting the growth budget in Chapter 4

Let $f$ be holomorphic on a neighborhood of the closed disk of radius $R$ about $z_0$ and suppose $f(z_0)\ne0$. For two radii $0<r_1<r_2\le R$, suppose independent estimates on the same function give
$$
\max_{|z-z_0|=r_j}|f(z)|\le B_j |f(z_0)|,\qquad j=1,2.
$$
The disk maximum principle gives $B_j\ge1$. Applying the theorem to $w\mapsto f(z_0+w)$, then using the disk maximum principle again, gives
$$
\begin{aligned}
|f(z)|&\le B(r)|f(z_0)|\qquad (|z-z_0|\le r),\\
B(r)&=B_1^{1-\theta}B_2^\theta,\qquad
\log B(r)=(1-\theta)\log B_1+\theta\log B_2.
\end{aligned}
$$
For example, the already chosen evaluation radius $1/15$ in the [explicit-formula local expansion](04-auxiliary-prime-pairs-and-host-fields.md#4108-the-local-expansion-and-the-rectangle-identity-ex_local-and-ex_rect_fchi) lies geometrically halfway between $1/90$ and its outer radius $2/5$, since $(1/90)(2/5)=1/225$. If bounds at those two endpoints are available for the same pole-removed function with the same center, the bound for that function on the disk of radius $1/15$ has the geometric-mean multiplier. The original local expansion uses the budget on the disk of radius $2/5$ to count zeros up to $2/15$ and estimate the logarithmic derivative up to $1/15$. Applying the disk lemma with a smaller outer radius would also change those two output radii. A single outer budget already bounds the smaller disks by maximum modulus. The interpolation gains something when a sharper independent inner estimate is available. [Chapter 4, local Landau expansion](04-auxiliary-prime-pairs-and-host-fields.md#488-local-zeros-and-the-logarithmic-derivative-in-tailbox)

**The formal supply.** [Lean, read] A2’s local expansion uses the maximum modulus principle on the zero-removed factor and calls the normalized disk logarithm and Borel–Carathéodory route for its regular remainder. Its budget comes from a polynomial-growth upper bound and a center lower bound. In the separate completed Hecke value estimate, the A2 wrapper applies Mathlib’s equal-boundary strip theorem on $-1/2\le\Re s\le3/2$, with growth parameters $c=B=0$ and both boundary bounds taken as the same $AFZ$. The actual evaluation is at $s=1$. Mathlib also has a bounded three-lines declaration with separate positive boundary constants as a special case of its interface. The targeted source search at the pinned revision found the general frontier and strip declarations. The covering argument, three-circles inequality and rigidity are [Expository]. They transport supplied analytic bounds between concentric radii and contribute no new arithmetic estimate to the RH argument. [Pinned declarations and exact reading scope](../sources/SOURCES.md#ch04-three-circles-sources)
