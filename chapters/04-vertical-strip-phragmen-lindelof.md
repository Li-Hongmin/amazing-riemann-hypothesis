# Phragmén–Lindelöf on a vertical strip

## Why the horizontal edges need a bound

Suppose $f$ is holomorphic between two vertical lines and its modulus is at most $C$ on both lines. The maximum-modulus principle applies to a finite rectangle cut out of the strip. Two sides already have the desired bound. The top and bottom can carry arbitrarily large values as the rectangle grows. A growth hypothesis lets us multiply $f$ by an entire function that suppresses those two sides. At a fixed point of the strip we can then let the multiplier tend to one.

## Example 1. Equality in the three-lines bound

Take $f(z)=e^{\lambda z}$ with $\lambda$ real. On $x=\Re z$ the modulus is $e^{\lambda x}$. If $M_a=e^{\lambda a}$, $M_b=e^{\lambda b}$ and $\theta=(x-a)/(b-a)$, then
$$
M_a^{1-\theta}M_b^\theta
=e^{\lambda((1-\theta)a+\theta b)}
=e^{\lambda x}
=\lvert f(x+iy)\rvert.
$$
The equality holds at every height. For example, on $0\le x\le 2$, take $\lambda=\log 2$. The boundary bounds are $1$ and $4$. At $x=1/2$, the weight is $1/4$ and the bound is $4^{1/4}=\sqrt 2$, the exact modulus. The function is bounded on this closed strip by $4$. With a nonreal $\lambda$, the factor $e^{-y\Im\lambda}$ makes the modulus unbounded on each full boundary line.

## The growth condition

Let $a<b$, let $W=b-a$ and let $m=(a+b)/2$. Write $S=\{z:a<\Re z<b\}$ and $\overline S=\{z:a\le\Re z\le b\}$. Assume $f$ is continuous on $\overline S$ and holomorphic on $S$. These are the two parts of Mathlib's `DiffContOnCl` hypothesis. Values and derivatives outside the closed strip play no role.

The general growth hypothesis asks for real $c<\pi/W$, real $B$, and constants $A>0$ and $T\ge 0$ such that
$$
\lVert f(x+iy)\rVert\le A\exp\bigl(B\exp(c\lvert y\rvert)\bigr)
\quad(a<x<b,\ \lvert y\rvert\ge T).
\tag{1}
$$
Here $f$ may be scalar-valued or take values in a complex normed space. The same $A$ and $T$ work for every interior real part and for both ends. This is the eventual big-O hypothesis in `PhragmenLindelof.vertical_strip`. The two boundary lines have their own hypotheses. The declaration takes weak inequalities on the evaluation point. When the strip has zero width, those inequalities place the point on a boundary line. When the endpoints are reversed, no evaluation point meets them. [Lean, read] [Pinned vertical-strip statement and rotation](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Complex/PhragmenLindelof.lean#L264-L292)

## The finite rectangle and the multiplier

**Finite rectangle lemma.** Let $Q$ be a closed finite rectangle with positive side lengths. If $h$ is continuous on $Q$ and holomorphic inside, and $\lVert h\rVert\le C$ on its boundary, then $\lVert h\rVert\le C$ on $Q$. For scalar $h$, compactness gives a maximum of $\lvert h\rvert$. The interior maximum-modulus principle forces $h$ to be constant if the maximum occurs in the interior. In either case the boundary has the maximum value. For a complex normed target, fix a point $z_0$ with $h(z_0)\ne 0$. Hahn–Banach extends the functional sending $h(z_0)$ to $\lVert h(z_0)\rVert$ on its complex span to a functional of norm one. Apply the scalar result to its composition with $h$. This gives the asserted bound at $z_0$, and the zero values already satisfy it. Mathlib calls its bounded-domain frontier lemma on the open rectangle. [Pinned maximum-modulus interface](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Complex/AbsMax.lean#L397-L418)

**Multiplier lemma.** Choose $\max(c,0)<d<\pi/W$ and put $q=\cos(dW/2)>0$. For $\varepsilon<0$ set
$$
u(z)=id(z-m),\qquad
G_\varepsilon(z)=\exp\bigl(\varepsilon(e^{u(z)}+e^{-u(z)})\bigr).
$$
Writing $z=x+iy$ gives $u(z)=-dy+id(x-m)$ and
$$
\Re(e^{u(z)}+e^{-u(z)})
=\cos(d(x-m))(e^{dy}+e^{-dy})
\ge q e^{d\lvert y\rvert}
\quad(z\in\overline S).
$$
Indeed, $\lvert d(x-m)\rvert\le dW/2<\pi/2$. The cosine is even and decreases on $[0,\pi/2]$. One of $e^{dy},e^{-dy}$ equals $e^{d\lvert y\rvert}$. Multiplication by the negative $\varepsilon$ reverses the inequality, so
$$
\lvert G_\varepsilon(z)\rvert\le
\exp\bigl(\varepsilon q e^{d\lvert y\rvert}\bigr)\le 1.
\tag{2}
$$
The multiplier is entire and tends to $1$ at each fixed $z$ as $\varepsilon\to 0^-$.

This is the multiplier in the pinned proof. Mathlib first puts $w=iz$ and works with $w\mapsto f(-iw)$. The horizontal strip in $w$ is centered at imaginary part $m$, with half-width $W/2$. Its affine argument $d(w-mi)$ becomes $id(z-m)$, and $\lvert\Re w\rvert=\lvert\Im z\rvert$. The horizontal proof uses $dW/2<\pi/2$ to obtain $q>0$. The strict threshold in (1) leaves room for such a $d$ with $d>c$. [Lean, read] [Pinned horizontal proof](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Complex/PhragmenLindelof.lean#L113-L220)

## The equal-boundary theorem

**Theorem.** Under (1) and the continuity and holomorphy conditions above, if $\lVert f(a+iy)\rVert\le C$ and $\lVert f(b+iy)\rVert\le C$ for every real $y$, then $\lVert f(z)\rVert\le C$ throughout $\overline S$.

**Proof.** The boundary bounds imply $C\ge 0$. First take $C>0$. Fix an interior point $z_0$ and $\varepsilon<0$. For $R\ge T$, on $y=\pm R$ with $a<x<b$, (1) and (2) give
$$
\begin{aligned}
\lVert G_\varepsilon(x+iy)f(x+iy)\rVert
&\le \exp\bigl(\log A+B e^{cR}+\varepsilon q e^{dR}\bigr),\\
\log A+B e^{cR}+\varepsilon q e^{dR}
&=\log A+e^{dR}\bigl(\varepsilon q+B e^{-(d-c)R}\bigr).
\end{aligned}
$$
For a normed target the product is scalar multiplication. Since $d-c>0$, the parenthesis tends to $\varepsilon q<0$. Since $d>0$, the exponent tends to $-\infty$. This gives a uniform bound by $C$ on both open horizontal edges for every sufficiently large $R$. Choose one such $R$ with $R>\lvert\Im z_0\rvert$ and $R>0$.

On the two vertical edges, including all four corners, the original boundary bound and (2) give the same bound $C$. The product is continuous on the closed rectangle and holomorphic on its interior. The finite rectangle lemma gives $\lVert G_\varepsilon(z_0)f(z_0)\rVert\le C$. Now let $\varepsilon\to 0^-$ at the fixed point. The choice of $R$ can depend on $\varepsilon$. The limit gives $\lVert f(z_0)\rVert\le C$. For $C=0$, the positive-constant proof applies with every positive bound, which yields zero at every point. The conclusion on the two lines is given. [Lean, read] [Pinned edge, decay and limit steps](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Complex/PhragmenLindelof.lean#L118-L220)

**Bounded-strip corollary.** A single finite bound $C'$ on the entire closed strip supplies (1) with $c=B=0$ and $A=\max(1,C')$. The conclusion improves that preliminary bound to the common boundary constant $C$. A bounded function is one way to meet (1). For example, a bound by $K e^{k\lvert y\rvert}$ with $K>0$ and $k\ge0$ also meets (1): for any $0<c<\pi/W$, use $c\lvert y\rvert\le e^{c\lvert y\rvert}$ and take $A=K$, $B=k/c$.

## Two different boundary bounds

**Hadamard's three-lines inequality.** Keep (1), closed-strip continuity and open-strip holomorphy. Let the boundary upper bounds be $M_a>0$ and $M_b>0$. Define the entire affine function
$$
L(z)=\log M_a+\frac{z-a}{W}(\log M_b-\log M_a).
$$
For $z=x+iy$, $\Re L(z)=(1-\theta)\log M_a+\theta\log M_b$ with $\theta=(x-a)/W$. The function $e^{-L(z)}f(z)$ has norm at most one on both boundary lines. The factor $\lvert e^{-L(z)}\rvert$ is bounded by $1/\min(M_a,M_b)$ on the closed strip, so it preserves (1) with $A$ replaced by $A/\min(M_a,M_b)$. Applying the equal-boundary theorem and putting back $e^{\Re L(z)}$ gives
$$
\lVert f(x+iy)\rVert\le M_a^{1-\theta}M_b^\theta
\quad(a\le x\le b).
$$
The logarithms used here are ordinary real logarithms of positive constants. This derivation and Example 1 are [Expository]. The pin also contains a bounded-strip three-lines proof. Its normalized unit-strip lemma calls `vertical_strip`. [Pinned Hadamard.lean:211–231](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Complex/Hadamard.lean#L211-L231)

The [Finite-matrix Riesz–Thorin interpolation companion](FINITE_MATRIX_RIESZ_THORIN_INTERPOLATION_TEXTBOOK_EN.md) applies this bounded-strip inequality to a scalar pairing of a matrix with two analytic test vectors. It gives the full finite-dimensional operator estimate and the sharp normalized discrete Fourier bound.

The [three-circles companion](HADAMARD_THREE_CIRCLES_LOG_CONVEXITY_TEXTBOOK_EN.md) applies the bounded-strip estimate to the pullback of a holomorphic function on a compact annulus by the exponential covering.

## Example 2. Scale the strip used in A2

A2 uses $a=-1/2$ and $b=3/2$. The map $z=-1/2+2\zeta$ sends $0\le\Re\zeta\le1$ to this closed strip, and $\lvert\Im z\rvert=2\lvert\Im\zeta\rvert$. Thus a growth rate $c=\pi/8$ in $z$ becomes $2c=\pi/4$ in $\zeta$, below the unit-strip threshold $\pi$. The point $z=1$ maps to $\zeta=3/4$. The centered multiplier with $d=\pi/4$ in $z$ has argument
$$
i\frac{\pi}{4}(z-1/2)=i\frac{\pi}{2}(\zeta-1/2).
$$
It has $q=\cos(\pi/4)=1/\sqrt 2$ in both coordinates. With $\varepsilon=-1$ and $z=1$, its modulus is $\exp(-2\cos(\pi/8))$. On either horizontal edge at height $R$ in $z$ it is bounded by $\exp(-e^{\pi R/4}/\sqrt 2)$. Against (1) with $c=\pi/8$, the exponent for the product is at most $\log A+B e^{\pi R/8}-e^{\pi R/4}/\sqrt 2$. Dividing by $e^{\pi R/4}$ gives the limit $-1/\sqrt 2$. This is a hand calculation of the damping on the actual strip geometry. The A2 wrapper itself uses $c=B=0$. [Expository]

## What fails when a hypothesis is deleted

Put $k=\pi/W$ and $F(z)=\exp(\sin(k(z-a)))$. For $z=x+iy$,
$$
\log\lvert F(x+iy)\rvert=\sin(k(x-a))\cosh(ky).
$$
On $x=a$ and $x=b$, the sine factor vanishes and the modulus is exactly $1$ at every height. On $x=m$, the sine factor is $1$. At either height $\pm R$, the maximum over the whole cross-section is therefore
$$
\sup_{a\le x\le b}\lvert F(x\pm iR)\rvert
=\exp(\cosh(kR))
=\exp\bigl(\tfrac12 e^{kR}+\tfrac12 e^{-kR}\bigr).
$$
The logarithm divided by $e^{kR}$ tends to $1/2$. The example satisfies (1) with the endpoint rate $c=k$, for instance with $B=1/2$, $A=e^{1/2}$, $T=0$. For any $c<k$ and any fixed $A>0,B\in\mathbb R$, the logarithm of the proposed bound divided by $e^{kR}$ tends to zero. Thus this entire function disproves the boundary conclusion both when the growth hypothesis is deleted and when the strict rate bound is weakened to $c\le\pi/W$ with unrestricted $B$. The example establishes sharpness for this family of uniform growth hypotheses.

A bound at just one end also leaves room for failure. The entire function $\exp(\exp(-ik(z-m)))$ has log modulus $e^{ky}\cos(k(x-m))$. It has modulus one on both lines and is bounded by $e$ for $y\le0$, but its modulus on the midline tends to infinity as $y\to+\infty$. The reflection in height gives the other case.

Continuity on the closed strip matters even for a bounded function: assign the value $2$ everywhere in $S$ and $1$ on its two boundary lines. Open-strip holomorphy and the growth and boundary bounds hold, while the interior bound fails. To see the role of holomorphy, the continuous bounded function $1+\sin(k(\Re z-a))$ has the same boundary bounds and takes value $2$ on the midline. Its real partial derivative is nonzero at interior points away from the midline and its imaginary part is identically zero, violating the Cauchy–Riemann equations there. [Expository]

## Where the archive uses the theorem

In A2, `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormCompletedHeckeLCMOneLePhragmenLindelof.lean:50–60` defines `GlobalTheory.HeckeLOneBound.pl_strip`. The call at line 54 passes `hf.diffContOnCl` from an entire scalar function. Lines 55–60 set $c=B=0$, use $a<b$ to get $0<\pi/(b-a)$ and pass the pre-existing whole-strip bound as big-O of the constant function $1$. The boundary inequalities enter as two further arguments. [Lean, read]

The caller `GlobalTheory.HeckeLOneBound.norm_heckeL_one_le` supplies these arguments on the actual function $\Lambda_c$.

| Input to the strip step | Source in the caller |
| --- | --- |
| Entire function | At line 115, the argument `hB : CompletedLBoundedInStrips` returns $\Lambda_c$, its `IsCompletedL` witness `hΛc` and its `BoundedInStrips` witness `hbc`. The first field `hΛc.1` is complex differentiability everywhere. |
| Preliminary whole-strip bound | Line 157 specializes `hbc` to $[-1/2,3/2]$ in real part. The other completed witness, for the inverse character with negated infinity type, is taken at line 116 and its strip bound is discarded. |
| Right line | Lines 130–136 get $FZ$ from the completed Euler-product identity, the archimedean norm comparison and the named zeta majorant. Lines 152–155 enlarge this to $AFZ$ using $A\ge1$. Here $F$ is the norm of the archimedean factor at $3/2$, $Z$ is the prescribed zeta norm power and $A$ is the discriminant–conductor integer of line 107. |
| Left line | Lines 137–151 use the inverse-character right-line estimate and the supplied absolute functional equation at $1-s$. On $\Re s=-1/2$ the reflected real part is $3/2$ and $\Re(1/2-s)=1$, giving the factor $A$. |
| Point and conclusion | Lines 158–159 apply `pl_strip` at $1$ to get $\lVert\Lambda_c(1)\rVert\le AFZ$. Lines 161–179 then use the completed-value identity, Gamma nonvanishing and the separate archimedean factor ratio to pass to $\Lambda(1)$. |

The right-line comparison consumes the [Chapter 2 Gamma modulus estimate](02-functional-equations-and-primitive-characters.md#2323-eulers-integral-for-gamma-convergence-at-both-ends-and-what-gamma_eq_integral-actually-proves). This is the call to `PI.EF.norm_Gamma_le` at line 47 of the A2 file. The A2 producer `GlobalTheory.HeckeStrip.completedLBoundedInStrips` assembles a finite sum of completed partial series at lines 31–53 of `CompletedHeckeLBoundedInVerticalStrips.lean`. Each partial-series supplier gives its own strip bound. The sum uses the modulus of the positive-base factor $B_j^s$ and the upper real part $b$. The outer `GlobalTheory.SqTop.square_top_term_joined_estimates` obtains this producer through `GlobalTheory.T.completedHeckeL_bounded_in_vertical_strips` and passes its witness to the permuted-weight bound. That route reaches the call above in the $s=1$ branch of `GlobalTheory.SqTop.lBound_of`. The partial-series theorem remains a named input here. The absolute functional equation and the zeta majorant also retain their named-input status. The actual call uses the single boundary constant $AFZ$. [Lean, read] [Declaration and evidence register](../sources/SOURCES.md#ch04-vertical-strip-sources)

## Classical sources and the comparison with Masullo

Phragmén and Lindelöf's original article appeared in *Acta Mathematica* **31** (1908), pp. 381–406. Titchmarsh's *The Theory of Functions*, 2nd ed. (Oxford, 1939), Chapter V, §5.65, pp. 180–181, is the strip reference cited by Masullo. [Paper] [Original article record](https://doi.org/10.1007/BF02415450) · [Titchmarsh, pp. 180–181](https://personal.math.ubc.ca/~gor/ModularForms/titchmarsh.pdf#page=188)

In Alessandro Maria Masullo's 940-page November 2026 draft *The Music of the Primes*, Appendix B.1 starts on p. 588. Lemma B.1.1.1 (pp. 589–590) assumes a meromorphic function on a half-plane, finitely many simple poles, and a polynomial bound as the absolute height tends to infinity, stated uniformly in the half-plane. Its argument cancels the poles by a finite polynomial and uses Titchmarsh to interpolate polynomial-growth exponents on fixed strips. Lemma B.1.1.2 (p. 590) quotes Iwaniec–Kowalski, *Analytic Number Theory* (AMS, 2004), Lemma 5.2, p. 97, for the finite Hecke function's polynomial bound on each fixed strip. Proposition B.1.1.3 (p. 591) states the convexity exponent $[F:\mathbb Q](1-\sigma)/2+\varepsilon$ on $0\le\sigma\le1$. The comparison concerns these printed conditions and the cited classical route. The A2 source edge is the particular Mathlib call above. [Paper] [Masullo, Appendix B.1](https://math216.wordpress.com/wp-content/uploads/2026/11/the-music-of-the-primes.pdf#page=588) · [AMS book record](https://doi.org/10.1090/coll/053)

Local R3 [Lean, read] covers the pinned strip proof bodies and the A2 source edges listed in the register. Independent mathematical review, Lean kernel replay of this slice, compiled declaration-level reachability from `Main` and scholarly peer review are individually [Open] here. [Declaration and evidence register](../sources/SOURCES.md#ch04-vertical-strip-sources)
