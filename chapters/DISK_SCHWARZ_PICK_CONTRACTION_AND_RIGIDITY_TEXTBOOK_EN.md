# Schwarz–Pick contraction and rigidity on the disk

The Schwarz lemma compares a holomorphic disk map fixing zero with the identity in the radial direction. To compare two arbitrary points, move one of them to zero and move its image to zero in the target. This changes the scale on both disks. The resulting two-point bound is expressed in pseudohyperbolic distance, and its derivative version records the change of scale at a single point.

The proof uses the Taylor expansion from the Cauchy formula and both forms of the maximum modulus principle. Chapter 1 uses the same division by a vanishing linear factor in its removable-point argument. [Chapter 3, from complex differentiability to a power series](03-landau-window-criterion.md#from-complex-differentiability-to-a-power-series) · [Chapter 1, removing the Gamma factor at zero and at one](01-statement-and-fidelity.md#1222-removing-the-gamma-factor-at-zero-and-at-one) · [Morera companion](MORERA_LOCAL_PRIMITIVES_AND_COUNTABLE_EXCEPTION_SUPPLY_TEXTBOOK_EN.md)

## Two maps to keep in view

The map $S(z)=z^2$ sends $1/2$ to $1/4$ and fixes $0$. It also identifies $1/2$ with $-1/2$. We expect a strict bound even for two different nonzero points with different images.

The map $T(z)=(z-1/2)/(1-z/2)$ sends $1/2$ to $0$ and $0$ to $-1/2$. At $z=1/2$ the quotient rule gives $T'(1/2)=(3/4)/(3/4)^2=4/3$. Any universal contraction theorem for these maps has to account for this local Euclidean expansion.

## Disk coordinates and pseudohyperbolic distance

Write $\mathbb D=\{z\in\mathbb C:|z|<1\}$. A disk automorphism is a holomorphic bijection $\mathbb D\to\mathbb D$ with holomorphic inverse. For $a\in\mathbb D$ put
$$
\phi_a(z)=\frac{z-a}{1-\overline a z},
\qquad
\psi_a(u)=\frac{u+a}{1+\overline a u}.
$$
Both denominators are nonzero on the disk since $|a||z|<1$ and $|a||u|<1$. Expansion gives
$$
|1-\overline a z|^2-|z-a|^2
=1-2\Re(\overline a z)+|a|^2|z|^2
 -( |z|^2-2\Re(\overline a z)+|a|^2 )
=(1-|a|^2)(1-|z|^2).
$$
Thus $\phi_a$ maps the disk into itself. The same holds for $\psi_a=\phi_{-a}$. Solving $u(1-\overline a z)=z-a$ gives $z=(u+a)/(1+\overline a u)$. Conversely this value of $z$ satisfies the same equation, and the two nonzero denominators justify both substitutions. Hence $\phi_a^{-1}=\psi_a$. In particular $\phi_a(a)=0$ and $\psi_a(0)=a$. The quotient rule yields
$$
\phi_a'(z)=\frac{1-|a|^2}{(1-\overline a z)^2},
\qquad
\phi_a'(a)=\frac{1}{1-|a|^2},
\qquad
\psi_a'(0)=1-|a|^2.
$$

For $z,w\in\mathbb D$ define the pseudohyperbolic distance by
$$
\rho(z,w)=|\phi_w(z)|=\frac{|z-w|}{|1-\overline w z|}.
$$
Its range is $[0,1)$, it is symmetric by conjugating the denominator, and it is zero exactly when $z=w$. The formula, including the fact that it defines a metric, is classical. [A. F. Beardon and D. Minda, §§2–3, Theorem 2.2 and the discussion on pp. 13–15](https://www.math.stonybrook.edu/~bishop/classes/math401.F09/Beardon-Minda.pdf#page=5)

## The Schwarz lemma at zero

**Lemma.** Suppose $F$ is holomorphic on $\mathbb D$, $|F|\le1$ there and $F(0)=0$. Then $|F(u)|\le|u|$ and $|F'(0)|\le1$. Equality at any nonzero $u\in\mathbb D$ in the first bound, or equality in the second bound, implies $F(u)=\lambda u$ throughout $\mathbb D$ for one constant $\lambda$ with $|\lambda|=1$.

**Proof.** Define $H(u)=F(u)/u$ off zero and $H(0)=F'(0)$. The Taylor expansion $F(u)=F'(0)u+\sum_{n\ge2}c_nu^n$ near zero gives a convergent power series for $H$ there. For any $u\in\mathbb D$ and $|u|<r<1$, on $|v|=r$ we have $|H(v)|\le1/r$. The closed disk of radius $r$ lies in the domain of holomorphy, so the boundary form of maximum modulus gives $|H(u)|\le1/r$. Let $r$ increase to $1$ to get $|H(u)|\le1$ at every $u$, including zero. If either stated equality holds, $|H|$ attains its maximum $1$ at an interior point. The strong maximum modulus principle on the connected disk makes $H$ constant, with modulus $1$. Multiplying by $u$ gives the claimed map. Conversely every such rotation attains both bounds. $\square$

## Schwarz–Pick and its equality cases

**Theorem.** Let $f:\mathbb D\to\mathbb D$ be holomorphic. For all $z,w\in\mathbb D$,
$$
\rho(f(z),f(w))\le\rho(z,w),
\qquad
(1-|z|^2)|f'(z)|\le 1-|f(z)|^2.
$$
Equality for one pair $z\ne w$ in the first bound, or at one point in the second, forces $f$ to be a disk automorphism. Each disk automorphism gives equality for all pairs and at all points. [Paper] [Beardon and Minda, Theorems 3.1–3.2, pp. 17–18](https://www.math.stonybrook.edu/~bishop/classes/math401.F09/Beardon-Minda.pdf#page=9)

**Proof.** Fix $w\in\mathbb D$, set $b=f(w)$, and use the same normalized function for both bounds:
$$
F(u)=\phi_b\bigl(f(\psi_w(u))\bigr).
$$
The disk and inverse identities give a holomorphic self-map with $F(0)=0$. Evaluating at $u=\phi_w(z)$ in the Schwarz lemma gives
$$
\rho(f(z),f(w))=|F(\phi_w(z))|\le|\phi_w(z)|=\rho(z,w).
$$
The chain rule gives
$$
F'(0)=\phi_b'(b)f'(w)\psi_w'(0)
      =\frac{(1-|w|^2)f'(w)}{1-|b|^2}.
$$
Apply $|F'(0)|\le1$ and multiply by the positive denominator. The choice of $w$ was arbitrary.

For equality at a distinct pair, $\phi_w(z)\ne0$. For derivative equality at $w$, the chain rule gives $|F'(0)|=1$. In either case the Schwarz lemma gives $F(u)=\lambda u$ for every $u\in\mathbb D$, with $|\lambda|=1$. Undoing the normalization yields the single map
$$
 f=\psi_b\circ R_\lambda\circ\phi_w,
 \qquad R_\lambda(u)=\lambda u.
$$
Each factor is an automorphism, with inverse $\phi_b$, $R_{\overline\lambda}$ or $\psi_w$, respectively. Thus the conclusion holds on the whole disk.

For the converse, if $f$ is an automorphism, apply the two-point inequality to $f^{-1}$ at $f(z),f(w)$. It gives the reverse inequality. Apply the derivative bound for $f^{-1}$ at $b=f(w)$ and use $(f^{-1})'(b)f'(w)=1$. Multiplying by $|f'(w)|>0$ gives $1-|b|^2\le (1-|w|^2)|f'(w)|$, the reverse derivative bound. This proves both equivalences. $\square$

**The automorphism family.** For an automorphism $f$, let $a=f^{-1}(0)$. Using the equality argument at $w=a$ gives $f=R_\lambda\circ\phi_a$. Conversely each $R_\lambda\circ\phi_a$ is an automorphism. The zero determines $a$ uniquely and the derivative there determines $\lambda$, since $f'(a)=\lambda/(1-|a|^2)$.

## Worked equality and strictness

**Rotations of the disk coordinate.** Let $T(z)=\lambda\phi_a(z)$ with $|\lambda|=1$. Put $D_v=1-\overline a v$ for $v=z,w$. Subtract the fractions and expand their conjugate product:
$$
\begin{aligned}
T(z)-T(w)
&=\lambda\frac{(z-a)D_w-(w-a)D_z}{D_zD_w}
 =\lambda\frac{(1-|a|^2)(z-w)}{D_zD_w},\\
1-\overline{T(w)}T(z)
&=\frac{\overline{D_w}D_z-(\overline w-\overline a)(z-a)}
        {\overline{D_w}D_z}
 =\frac{(1-|a|^2)(1-\overline w z)}{\overline{D_w}D_z}.
\end{aligned}
$$
The quotient is $\lambda(\overline{D_w}/D_w)(z-w)/(1-\overline w z)$. Both prefactors have modulus $1$, so $\rho(T(z),T(w))=\rho(z,w)$. The derivative and the disk identity give
$$
(1-|z|^2)|T'(z)|
 =\frac{(1-|z|^2)(1-|a|^2)}{|D_z|^2}
 =\frac{|D_z|^2-|z-a|^2}{|D_z|^2}
 =1-|T(z)|^2.
$$
For example, $a=1/2$ and $\lambda=i$ give $T(0)=-i/2$, $T(1/2)=0$ and $T'(0)=3i/4$. Both distances for the pair $(0,1/2)$ are $1/2$. The derivative bound at $0$ has both sides equal to $3/4$.

**Squaring at zero and away from zero.** Let $S(z)=z^2$, so $S'(z)=2z$. For the pair $(0,1/2)$ and the derivative at $1/2$,
$$
\begin{aligned}
\rho(S(0),S(1/2))&=1/4<1/2=\rho(0,1/2),\\
(1-|1/2|^2)|S'(1/2)|&=(3/4)\cdot1=3/4<15/16=1-|S(1/2)|^2.
\end{aligned}
$$
For the pair $(1/2,1/3)$ both denominators change. At $1/3$ the derivative is $2/3$:
$$
\begin{aligned}
\rho(1/2,1/3)&=\frac{1/2-1/3}{1-(1/2)(1/3)}=1/5,\\
\rho(S(1/2),S(1/3))&=\frac{1/4-1/9}{1-(1/4)(1/9)}=1/7<1/5,\\
(1-|1/3|^2)|S'(1/3)|&=(8/9)(2/3)=16/27<80/81=1-|S(1/3)|^2.
\end{aligned}
$$
In fact the derivative gap for $r=|z|<1$ is $(1-r^2)(1-r)^2>0$, by factoring $1-r^4-2r(1-r^2)$.

## Where the hypotheses enter

**Interior values and constants.** For $f\equiv c$ with $|c|<1$, the image distance and the derivative are zero. The first bound is strict for distinct points and the second is strict everywhere. Equality on the diagonal $z=w$ holds for every self-map and carries no rigidity. If the codomain is enlarged to the closed disk and $|f(w)|=1$ at an interior point, the strong maximum modulus principle forces a constant of modulus one. For this constant the weighted derivative inequality reads $0=0$, while the pseudohyperbolic expression at the two identical image values has denominator zero. The open target excludes this degeneracy.

**Interior test points.** The limit $r\uparrow1$ in the Schwarz lemma uses circles inside the open disk. No boundary extension is required. If one input lies on the circle and the other is distinct in the closed disk, the distance formula, where the denominator is nonzero, gives $1$ by the disk identity. At equal boundary points the formula is undefined. Even for a map extending holomorphically across the circle, derivative equality in the weighted formula can be vacuous there. For $S(z)=z^2$ at $z=1$, both weights vanish and the formula reads $0=0$.

**Holomorphy.** The smooth disk map $z\mapsto 2z/(1+|z|^2)$ sends each radius $0<r<1$ to $2r/(1+r^2)$, which is larger than $r$ and smaller than $1$ because $(1-r)^2>0$. It violates contraction from the origin. Conjugation preserves the two-point formula by taking complex conjugates, yet its difference quotient depends on the direction and it is outside the holomorphic rigidity theorem.

**One automorphism acts on both points.** The equality calculation uses the same $T$ on $z$ and $w$. Separate automorphisms could send both points to zero, even when they are distinct. In the proof, $\phi_w$ is a change of coordinates on the entire source and $\phi_b$ on the entire target. They can differ because $w$ and $b$ can differ. A single equality determines one global map after undoing these changes of coordinates.

**Euclidean distances can increase.** For the introductory map $T=\phi_{1/2}$ the points $1/2$ and $3/4$ have Euclidean distance $1/4$. Their images are $0$ and $(1/4)/(5/8)=2/5$, with larger Euclidean distance. Their original pseudohyperbolic distance is also $2/5$, exactly the image distance.

## The connection to the local zero estimate

**[Lean, read]** In Chapter 4 the zero-free factor after removal of local zeros is estimated by `Formalism.ZF.logDerivBoundOnBall`. It takes a normalized logarithm, invokes the pinned `Complex.borelCaratheodory_zero`, and then uses a Cauchy derivative bound. The Borel–Carathéodory proof calls `Complex.schwarz_applied`, whose distance input is `Complex.dist_le_div_mul_dist_of_mapsTo_ball`, the basic fixed-center Schwarz inequality. [Chapter 4, §4.8.8](04-auxiliary-prime-pairs-and-host-fields.md#488-local-zeros-and-the-logarithmic-derivative-in-tailbox) · [Pinned Mathlib, BorelCaratheodory.lean:63–92](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Complex/BorelCaratheodory.lean#L63-L92)

**[Expository]** The two-point theorem and the automorphism calculation here are a classical companion to that fixed-center step. The pinned Mathlib also gives an equality theorem for the filled divided difference in the fixed-center setting. The source record gives the declaration-level comparison and the scope of the source search. [Source record](../sources/SOURCES.md#chapter-1-schwarzpick-contraction-and-rigidity)
