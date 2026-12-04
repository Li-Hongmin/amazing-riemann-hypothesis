# Poisson boundary values and Harnack’s inequality on a disk

## Motivation

The Cauchy circle formula recovers a holomorphic function from its boundary data. At the center its real part is the ordinary average of the real boundary data. To recover the real part at a different point, give more weight to the portion of the circle nearest that point. The Poisson kernel gives the exact weight. Its mass is one, and its largest and smallest values bound how much a nonnegative harmonic function can vary inside the disk.

For a zero-free holomorphic function the local logarithm turns the log modulus into a harmonic function. The same averaging and comparison can then be applied to it and to the difference between it and a constant upper bound. [Cauchy circle formulas and local analytic background](03-landau-window-criterion.md#from-complex-differentiability-to-a-power-series)

## Two hand calculations [Expository]

**A single Fourier mode.** Prescribe $g(e^{i\theta})=1+\cos 2\theta$. The real part of $1+z^2$ is harmonic and gives these values on the circle. Its extension is
$$
u(re^{i\phi})=1+r^2\cos 2\phi .
$$
For the integral calculation, use the expansion $P_r(t)=1+2\sum_{n\ge1}r^n\cos nt$ proved below. The change of variable $t=\theta-\phi$ makes the data $1+\cos 2\phi\cos 2t-\sin 2\phi\sin 2t$. Against the even kernel the sine term integrates to zero. In the cosine term only $n=2$ survives, and the mean of $\cos^2 2t$ is $1/2$. The coefficient of $\cos 2\phi$ is therefore $2r^2/2=r^2$. In particular $u(0)=1$ and the uniform radial error is exactly $1-r^2$. The extremes on $|z|=r$ are $1-r^2$ and $1+r^2$. For $0<r<1$,
$$
\frac{1-r}{1+r}<1-r^2\le 1+r^2<\frac{1+r}{1-r}.
$$
For the first strict comparison, the ratio is $(1+r)^2>1$. For the last, the difference is $r(2-r+r^2)/(1-r)>0$. The boundary data vanish at $i$ and $-i$ and all the interior values are positive.

**An exterior pole and sharp constants.** For real $a>1$ set
$$
u_a(z)=\Re\frac{a+z}{a-z}=\frac{a^2-|z|^2}{|a-z|^2}.
$$
Multiplication by $a-\bar z$ gives the formula since the cross term $a(z-\bar z)$ is purely imaginary. The pole lies outside the closed disk, so $u_a$ is harmonic on a neighborhood of it and positive on the closed disk. Its boundary data are $P_{1/a}(\theta)$, and $u_a(0)=1$. In the Poisson integral each cosine coefficient $2a^{-n}$ of these data is multiplied by $r^n$ by the preceding orthogonality calculation. The extension equals $P_{r/a}(\phi)$, the quotient displayed above. The smallest denominator occurs at $z=r$ and the largest at $z=-r$, so
$$
u_a(-r)=\frac{a-r}{a+r},\qquad u_a(r)=\frac{a+r}{a-r}.
$$
At fixed $0<r<1$ the first decreases to $(1-r)/(1+r)$ and the second increases to $(1+r)/(1-r)$ as $a\downarrow1$. Both constants are sharp even for strictly positive continuous boundary data. At $a=1$ the same formula defines a positive harmonic function on the open disk and attains both bounds at the indicated points. It diverges on the radius approaching $1$.

## Definitions and harmonic conjugates

Write $\mathbb D=\{z:|z|<1\}$, $\mathbb T=\partial\mathbb D$, and $dm(\theta)=d\theta/(2\pi)$ over any interval of length $2\pi$. Let $D(c,R)=\{z:|z-c|<R\}$ for $R>0$. A real function $u$ is **harmonic** if it is $C^2$ on its open domain and $u_{xx}+u_{yy}=0$. For $g\in C(\mathbb T,\mathbb R)$ the disk Dirichlet problem asks for $U\in C(\overline{\mathbb D},\mathbb R)$, harmonic on $\mathbb D$, with $U=g$ on $\mathbb T$.

**Lemma 1 (real parts and center means).** A holomorphic real part is harmonic. Every real harmonic function on a disk is the real part of a holomorphic function there. If $\overline D(c,s)$ lies in the open harmonicity domain and $s>0$, then
$$
u(c)=\int_0^{2\pi}u(c+se^{i\theta})\,dm(\theta).
$$

*Proof.* The Cauchy–Riemann equations and equality of mixed derivatives give the first direction locally. For the converse the form $-u_y\,dx+u_x\,dy$ is closed, since its exterior derivative is $(u_{xx}+u_{yy})\,dx\wedge dy$. On a disk the closed-form primitive theorem makes the integral path independent, since the disk is simply connected. The primitive $v$ satisfies $v_x=-u_y$ and $v_y=u_x$, so $u+iv$ is holomorphic. The conjugate is unique up to a real constant because both its partial derivatives are prescribed on a connected disk. Simple connectivity is used to obtain a single primitive across the disk. For the mean formula, compactness puts the closed disk inside a slightly larger concentric disk in the domain. Apply Cauchy's formula there on the circle of radius $s$. Parametrization cancels the contour differential against the center denominator, leaving the ordinary angular average. Take real parts. [Mathlib correspondence](../sources/SOURCES.md#ch03-disk-poisson-sources)

## The kernel and boundary values

**Lemma 2 (Poisson kernel).** For $0\le r<1$ set
$$
P_r(t)=\frac{1-r^2}{1-2r\cos t+r^2}.
$$
It is positive, has mass one against $dm$, and satisfies
$$
\frac{1-r}{1+r}\le P_r(t)\le\frac{1+r}{1-r}.
$$

*Proof.* For $z=re^{i\phi}$ and $\zeta=e^{i\theta}$ set $t=\theta-\phi$. The real part of $(\zeta+z)/(\zeta-z)$ is $(1-r^2)/|\zeta-z|^2$. The mixed terms in $(\zeta+z)(\bar\zeta-\bar z)$ have zero real part, and $|\zeta-z|^2=1-2r\cos t+r^2$. The denominator lies between $(1-r)^2$ and $(1+r)^2$. Division gives positivity and both bounds, with upper equality at $t=0$ and lower equality at $t=\pi$ modulo $2\pi$. At $r=0$ the kernel is identically one. With $q=z/\zeta$, the geometric series gives
$$
\frac{1+q}{1-q}=1+2\sum_{n\ge1}q^n,\qquad
P_r(t)=1+2\sum_{n\ge1}r^n\cos nt .
$$
At each fixed $r<1$ convergence is uniform and absolute in $t$. Each nonconstant term integrates to zero over a period, so the mass is one. The Fourier proof is [Expository]. [Formal kernel and mass identities](../sources/SOURCES.md#ch03-disk-poisson-sources)

**Theorem 3 (continuous boundary data).** For $g\in C(\mathbb T,\mathbb R)$ the Poisson integral
$$
U(re^{i\phi})=\int_0^{2\pi}P_r(\theta-\phi)g(e^{i\theta})\,dm(\theta)
$$
is harmonic on $\mathbb D$, extends continuously to $\overline{\mathbb D}$ with boundary values $g$, and satisfies $U(re^{i\phi})\to g(e^{i\phi})$ uniformly in $\phi$ as $r\uparrow1$.

*Proof.* Put $\widehat g(n)=\int_0^{2\pi}e^{-in\theta}g(e^{i\theta})\,dm(\theta)$. On each $|z|\le b<1$ the geometric series for the complex kernel converges uniformly and absolutely for all $\theta$, so
$$
\int_0^{2\pi}\frac{e^{i\theta}+z}{e^{i\theta}-z}\,g(e^{i\theta})\,dm(\theta)
=\widehat g(0)+2\sum_{n\ge1}\widehat g(n)z^n .
$$
The coefficients satisfy $|\widehat g(n)|\le\|g\|_\infty$, so the right side is a holomorphic power series on $\mathbb D$. Because $g$ is real, its real part equals $U$. This proves harmonicity.

For the boundary limit, subtract $g(e^{i\phi})$ under the integral using mass one. Given $\varepsilon>0$, uniform continuity gives $0<\delta<\pi$ such that $|g(e^{i(\phi+t)})-g(e^{i\phi})|<\varepsilon/2$ for $|t|<\delta$, for all $\phi$. Integrate over $-\pi\le t\le\pi$. Positivity and mass one bound the absolute contribution from $|t|<\delta$ by $\varepsilon/2$. For $\delta\le |t|\le\pi$ and $r\ge1/2$,
$$
P_r(t)=\frac{1-r^2}{(1-r)^2+2r(1-\cos t)}
\le\frac{1-r^2}{1-\cos\delta}.
$$
The remaining contribution is bounded by $2\|g\|_\infty(1-r^2)/(1-\cos\delta)$, independently of $\phi$. This tends to zero. If $z\to\zeta\in\mathbb T$ from inside, then $|z|\to1$ and $z/|z|\to\zeta$. The uniform estimate makes $U(z)-g(z/|z|)$ tend to zero, and continuity of $g$ gives $g(z/|z|)\to g(\zeta)$. This proves continuity on the closed disk. The uniform estimate and power series proof are [Expository]. The archive proves harmonicity and the boundary limit from within the disk at each boundary point. [Archive and Mathlib declarations](../sources/SOURCES.md#ch03-disk-poisson-sources)

**Lemma 4 (maximum principle and uniqueness) [Expository].** If $v$ is harmonic on $\mathbb D$ and continuous on $\overline{\mathbb D}$, its maximum and minimum on the closed disk are attained on $\mathbb T$. Consequently Theorem 3 solves the Dirichlet problem uniquely.

*Proof.* Compactness gives a maximum $M$. If an interior point $p$ attains $M$, the center mean in Lemma 1 at $p$ forces $v=M$ on every sufficiently small circle centered there. The continuous function $M-v$ is nonnegative with mean zero on each such circle, so it vanishes everywhere on the circle. These circles and $p$ fill a neighborhood of $p$. The set of interior maximizers is therefore open and closed in the disk. If nonempty it is the entire disk by connectedness, and continuity carries $M$ to the boundary. Apply the same reasoning to $-v$ for the minimum. For two solutions their difference is harmonic and continuous on the closed disk with zero boundary values. Applying the principle to both signs bounds the difference above and below by zero. [Classical reference and formal comparisons](../sources/SOURCES.md#ch03-disk-poisson-sources)

Every harmonic $u$ continuous on $\overline{\mathbb D}$ thus has the Poisson representation with $g=u|_{\mathbb T}$. The pinned Mathlib declaration for this representation [Lean, read] uses harmonic conjugates on smaller disks and passage to the boundary radius. The archive's existence construction starts with arbitrary continuous circle data. Translation and scaling give the formula on $D(c,R)$, with data at $c+Re^{i\theta}$ and normalized radius $|z-c|/R$. [Exact hypotheses and proof bodies](../sources/SOURCES.md#ch03-disk-poisson-sources)

## Harnack’s inequality [Expository]

**Theorem 5.** Let $u\ge0$ be harmonic on $\mathbb D$. For $0\le r<1$ and $z=re^{i\phi}$,
$$
\frac{1-r}{1+r}\,u(0)\le u(z)\le\frac{1+r}{1-r}\,u(0).
$$

*Proof.* Fix $r<s<1$. Apply the representation on radius $s$, where $u$ is harmonic on a neighborhood of the closed disk. The kernel has parameter $r/s$ and multiplies the nonnegative boundary values $u(se^{i\theta})$. Their normalized mean is $u(0)$. The bounds for the kernel give
$$
\frac{s-r}{s+r}\,u(0)\le u(re^{i\phi})\le\frac{s+r}{s-r}\,u(0).
$$
Let $s\uparrow1$ in these two numerical factors. The boundary data on the varying radii need no limit.

At $r=0$ both inequalities are equalities. If $u(0)=0$ the upper bound gives $u\equiv0$. Otherwise the lower bound implies $u>0$ everywhere inside. If $0<r<1$ and $u$ extends continuously to the closed disk with $u(0)>0$, both bounds are strict. Its boundary data are nonnegative and positive on some open arc, and each kernel extreme occurs at a single angle. Integrating gives the strict inequalities. Example 2 gives actual equality for positive functions on the open disk and limiting sharpness in the continuous closed-disk class. The constants are finite and positive for $r<1$.

**Two-point version.** For $w,z\in\mathbb D$ put
$$
\psi_w(z)=\frac{z-w}{1-\bar w z},\qquad d=|\psi_w(z)|.
$$
The identity $|1-\bar w z|^2-|z-w|^2=(1-|w|^2)(1-|z|^2)>0$ gives $d<1$. The inverse is $\psi_w^{-1}(\xi)=(\xi+w)/(1+\bar w\xi)$, which maps the disk into itself by the same calculation with $-w$. The function $u\circ\psi_w^{-1}$ is nonnegative harmonic, since it is the real part of the composition of a holomorphic representative of $u$ with $\psi_w^{-1}$. Apply Theorem 5 at $0$ and $\psi_w(z)$ to get
$$
\frac{1-d}{1+d}\,u(w)\le u(z)\le\frac{1+d}{1-d}\,u(w).
$$
For $u>0$ these are bounds on the ratio $u(z)/u(w)$. For $z=w$ both factors are one. For distinct points the constants are sharp by composing and rotating the limiting function in Example 2 so that $\psi_w(z)$ lies on the extremizing radius. On a disk $D(c,R)$ use $w'=(w-c)/R$ and $z'=(z-c)/R$ in the formula for $d$. [Classical comparison and formal kernel bounds](../sources/SOURCES.md#ch03-disk-poisson-sources)

## Notes on local logarithms and the archive

**From a logarithm to harmonic control.** If $f$ is holomorphic and zero-free on $D(c,R)$, the earlier normalized logarithm $h$ satisfies $f(z)=f(c)e^{h(z)}$. Taking moduli gives $\log|f(z)|=\log|f(c)|+\Re h(z)$, a harmonic function. Its mean on any closed concentric subdisk is $\log|f(c)|$, and its values inside the subdisk are the Poisson integral of its log modulus on the circle. If $|f|\le M$ on the open disk for a constant $M>0$, the nonnegative harmonic function $\log M-\log|f|$ satisfies Theorem 5 and its two-point version after rescaling. For example, if the normalized logarithm has $\Re h\le K$ for $K>0$, apply Theorem 5 to $K-\Re h$, whose center value is $K$. At $r=|z-c|/R$ this reads
$$
-\frac{2r}{1-r}K\le \Re h(z)\le \frac{2r}{1+r}K.
$$
This bounds the log modulus relative to its center value. When zeros occur, the [disk Jensen companion](DISK_JENSEN_FORMULA_AND_ZERO_COUNT_TEXTBOOK_EN.md) accounts for multiplicities under its stated boundary hypotheses. [Normalized disk logarithm](03-landau-window-criterion.md#a-normalized-holomorphic-logarithm-on-a-zero-free-disk)

**What the formal proofs supply.** In P5 the local logarithmic derivative supplies the punctured quotient $m/(s-\rho)+h_0(s)$ with $h_0$ analytic. The abstract pole-data theorem uses this expression and a divided slope to construct the weighted principal part and its analytic remainder. The character and family theorems then build and combine the Laplace data consumed by the Landau-window criterion. The normalized logarithm in the separate local estimates supplies the harmonic interpretation above. Their derivative bounds use Borel–Carathéodory and Cauchy. [Chapter 17, §17.4.12](17-behrends-sphere-lemma-and-host-geometry.md#17412-producing-the-finite-local-zero-formula) · [Chapter 4, §4.8.8](04-auxiliary-prime-pairs-and-host-fields.md#488-local-zeros-and-the-logarithmic-derivative-in-tailbox)

The archive's Poisson extension is used in submean arguments, and its kernel integral is also used in punctured-disk representations under additional hypotheses. Chapter 14's Fourier Poisson summation relates lattice and dual-lattice sums. The disk formula here recovers an interior harmonic value from a boundary circle. This reading supplies local analytic background for P5. Claims about nonvanishing of actual arithmetic traces and RH retain the hypotheses and status of their original chapters. [Source record](../sources/SOURCES.md#ch03-disk-poisson-sources)

On a bounded Jordan domain, the closed-disk solution transfers through the boundary homeomorphism. Its boundary average becomes integration against an intrinsic probability measure at each interior point. [Dirichlet problem and harmonic measure](JORDAN_DIRICHLET_AND_HARMONIC_MEASURE_TEXTBOOK_EN.md)
