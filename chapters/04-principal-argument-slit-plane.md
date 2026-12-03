# Continuity of the principal argument on the slit plane

## Motivation

To form the principal logarithm of a nonzero complex number, we need its modulus and a real angle for its direction. The modulus is already continuous. The angle requires a choice of representative, and the representatives just above and below the negative real axis approach different endpoints. This matters when differentiating the principal power near a positive real base. The base can move in the complex plane even though the final formulas for de-smoothing and the Dirichlet partial sum are used on real intervals. We construct the precise angle used by the existing power and prove its continuity at every point where that argument is needed. [Principal complex power](04-principal-complex-power-differentiation.md)

The sequel, [Inverse trigonometric derivatives and square-root endpoints](04-inverse-trigonometric-derivatives-and-endpoints.md), uses these same half-plane formulas to differentiate the real phase across the imaginary axis.

## Worked examples

**A horizontal line across the imaginary axis.** Take $z(t)=t+i$ for real $t$. Its modulus is $r(t)=\sqrt{1+t^2}$ and its unit direction has coordinates $(t/r(t),1/r(t))$. The direction is in the upper semicircle, where the angle with cosine $t/r(t)$ is unique in $(0,\pi)$. Its sine there is $\sqrt{1-t^2/r(t)^2}=1/r(t)$, so
$$
\operatorname{Arg}(t+i)=\arccos\frac{t}{\sqrt{1+t^2}}
=\frac{\pi}{2}-\arctan t.
$$
For the second equality, $u=\arctan t$ lies in $(-\pi/2,\pi/2)$, has $\sin u=t/\sqrt{1+t^2}$ and $\cos u=1/\sqrt{1+t^2}$. Thus $\pi/2-u$ gives exactly the two direction coordinates. The angles at $t=-\sqrt{3},0,\sqrt{3}$ are $5\pi/6,\pi/2,\pi/6$, respectively. Both sides tend to $\pi/2$ at $t=0$. In the piecewise arcsine formula below the left side uses $\pi-\arcsin(1/r(t))$ and the right side uses $\arcsin(1/r(t))$. At the crossing their limits are both $\pi/2$, and the single upper-half-plane formula is valid throughout. Every point has imaginary part $1$, so the path crosses from the second quadrant into the first without touching the cut.

**A vertical crossing at any negative real point.** For $a>0$ and $h>0$ put $r_h=\sqrt{a^2+h^2}$ and $\beta_h=\arctan(h/a)$. Then $\cos\beta_h=a/r_h$ and $\sin\beta_h=h/r_h$. The two unit directions of $-a\pm ih$ are $(-a/r_h,\pm h/r_h)$, so the representatives in $(-\pi,\pi]$ are
$$
\operatorname{Arg}(-a+ih)=\pi-\beta_h,\qquad
\operatorname{Arg}(-a-ih)=-\pi+\beta_h,\qquad
\operatorname{Arg}(-a)=\pi .
$$
For example, at $h=a$ the angles are $3\pi/4$ and $-3\pi/4$. For arbitrary $h>0$ their difference, upper value minus lower, is exactly $2\pi-2\arctan(h/a)$. As $h$ decreases to zero the difference tends to $2\pi$. In the same order the logarithm values are $\log r_h+i(\pi-\beta_h)$ and $\log r_h+i(-\pi+\beta_h)$. Their difference tends to $2\pi i$, and the value at $-a$ is the upper limit $\log a+i\pi$.

## Definitions

Write $z=x+iy$ and $r=|z|=\sqrt{x^2+y^2}$. For $z\ne0$ the direction $(x/r,y/r)$ lies on the unit circle. Let $A$ be the inverse of sine on $[-\pi/2,\pi/2]$, extended to the real line by clipping its input to $[-1,1]$. Let $B(u)=\pi/2-A(u)$, the corresponding arccosine. Sine is continuous and strictly increasing on the indicated interval, by the mean-value theorem and the positivity of cosine in its interior. Its endpoint values are $-1$ and $1$. The inverse is continuous by compactness of the interval and the Hausdorff property of the range. Clipping is continuous, being $\max(-1,\min(1,u))$, so the extensions $A$ and $B$ are continuous. On $[-1,1]$, $B$ has values in $[0,\pi]$ and is the inverse of cosine on that interval, by $\cos(\pi/2-v)=\sin v$. This gives the real inverse-function inputs used in the pinned proof. [Pinned real inverse trigonometric functions](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Trigonometric/Inverse.lean#L30-L98)

For $z\ne0$ set $u=y/r$ and define
$$
\operatorname{Arg}z=
\begin{cases}
 A(u), & x\ge0,\\
 A(-u)+\pi, & x<0, y\ge0,\\
 A(-u)-\pi, & x<0, y<0 .
\end{cases}
$$
Set $\operatorname{Arg}0=0$. This is Mathlib's total `Complex.arg`: when $z=0$ its first branch uses the totalized quotient $0/0=0$. Write $\Omega=\{x+iy:x>0\text{ or }y\ne0\}$ for the open complement of the closed nonpositive real axis. [Pinned argument definition](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Complex/Arg.lean#L27-L32) · [Source register](../sources/SOURCES.md#ch04-principal-argument-sources)

## Lemma and proof

**Lemma (the representative and its local formulas). [Lean, read]** The image of the total function is $(-\pi,\pi]$. At every nonzero $z$, its value is the unique angle in this interval with $\cos(\operatorname{Arg}z)=x/r$ and $\sin(\operatorname{Arg}z)=y/r$. For all $z$,
$$
\operatorname{Arg}z<\pi\quad\Longleftrightarrow\quad x\ge0\text{ or }y\ne0.
$$
On the open right, upper and lower half-planes the same function has the respective formulas $A(y/r)$, $B(x/r)$ and $-B(x/r)$.

**Proof.** For $z\ne0$, $|u|\le1$. If $x\ge0$, the first branch lies in $[-\pi/2,\pi/2]$, has sine $u$ and has cosine $\sqrt{1-u^2}=x/r$. This includes either nonzero imaginary half-axis. If $x<0$, then $|u|<1$. The angle $A(-u)$ has sine $-u$ and cosine $\sqrt{1-u^2}=-x/r$. Adding or subtracting $\pi$ reverses both signs and gives the required pair. For $y\ge0$ this angle after the shift lies in $(\pi/2,\pi]$, with equality at $\pi$ exactly when $y=0$. For $y<0$ the angle after the shift lies in $(-\pi,-\pi/2)$. Thus the displayed range bound holds in every case, including zero by convention.

Two real angles with the same sine and cosine differ by an integer multiple of $2\pi$. This follows by taking cosine of their difference and using $\cos s=1$ exactly at $s\in 2\pi\mathbb Z$. Any two numbers in $(-\pi,\pi]$ have distance strictly less than $2\pi$, so they coincide if their unit directions agree. For each $\theta\in(-\pi,\pi]$, applying this uniqueness to $\cos\theta+i\sin\theta$ returns $\theta$. This proves the image assertion. The branch ranges give $\operatorname{Arg}z=\pi$ exactly for $x<0$ and $y=0$, hence the strict inequality equivalence. In particular $\operatorname{Arg}t=0$ for real $t\ge0$ and $\operatorname{Arg}t=\pi$ for real $t<0$. The strict inequality alone admits $z=0$. The slit plane is given by that inequality together with $z\ne0$. [Pinned polar and range identities](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Complex/Arg.lean#L34-L159) · [Upper-endpoint criterion](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Complex/Arg.lean#L223-L264)

The formula for $x>0$ is the first branch. For $y>0$, the angle is in $(0,\pi)$ by the branch bounds and the sign of its sine. Inverting its cosine on $[0,\pi]$ gives $B(x/r)$. For $y<0$, the negative of the angle belongs to $(0,\pi)$ and has the same cosine, so inversion gives $\operatorname{Arg}z=-B(x/r)$. These last two formulas each hold across the imaginary axis. They supply the two neighbourhood equalities in the actual continuity proof. [Pinned half-plane identities](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Complex/Arg.lean#L287-L308)

**Theorem (continuity and the cut). [Lean, read]** The total principal argument is continuous at $z_0$ exactly when $z_0\in\Omega$. At every $-a<0$, its limit within the closed upper half-plane is $\pi$, and its limit within the open lower half-plane is $-\pi$.

**Proof.** Fix $z_0=x_0+iy_0\in\Omega$. The coordinate changes satisfy $|x-x_0|,|y-y_0|\le |z-z_0|$, and the reverse triangle inequality gives $||z|-|z_0||\le |z-z_0|$. Choose the neighbourhood radius smaller than $|z_0|/2$. If $x_0>0$, also take it smaller than $x_0/2$, so the right-half-plane identity holds throughout the neighbourhood. The quotient $y/|z|$ is continuous there and the composition with $A$ is continuous at $z_0$. This includes every $x_0>0$ with $y_0=0$. If $x_0\le0$, membership in $\Omega$ gives $y_0\ne0$. Take the radius also smaller than $|y_0|/2$ to keep the sign of the imaginary coordinate. The quotient $x/|z|$ is continuous, so composing with $B$ or $-B$ proves continuity there. This proves the pinned `continuousAt_arg` by eventual equality in a neighbourhood, and restriction gives continuity on $\Omega$. [Pinned neighbourhood and continuity proofs](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Complex/Arg.lean#L552-L597)

Fix $a>0$. In the disk of radius $a/2$ about $-a$ the real coordinate is negative and the modulus is at least $a/2$. As $z\to-a$, $-y/|z|\to0$. For $y\ge0$ the formula $A(-y/|z|)+\pi$ gives limit $\pi$, including approaches along the negative real axis itself. For $y<0$ the formula $A(-y/|z|)-\pi$ gives limit $-\pi$. These statements hold for every approach from the indicated side. Taking $z=-a-i/n$ shows discontinuity at $-a$, whose assigned value is $\pi$. This is the branch argument used in the two one-sided limit declarations. [Pinned one-sided proofs](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Complex/Arg.lean#L599-L636)

At zero the two sequences $1/n$ and $i/n$ are both in $\Omega$ and have constant angles $0$ and $\pi/2$. Consequently even the restriction to $\Omega$ has no limit at zero, and no assigned real value at zero would make it continuous there. In fact every $\theta\in(-\pi,\pi)$ occurs along a fixed ray in $\Omega$ tending to zero. The two endpoints occur as limiting angles along $n^{-1}e^{i(\pi-1/n)}$ and $n^{-1}e^{i(-\pi+1/n)}$. The range bound excludes any other finite limit. Thus the set of limiting angles at zero, through $\Omega$, is $[-\pi,\pi]$.

## Return to the principal logarithm and the original consumers

At $z_0\in\Omega$ the radius is positive. By continuity of the norm and of the real logarithm on $(0,\infty)$, $\log|z|$ is continuous at $z_0$. The theorem supplies the continuity of $\operatorname{Arg}z$ at the same point. Real inclusion and multiplication by $i$ are continuous, hence the sum $\log|z|+i\operatorname{Arg}z$ is continuous there. This is the very function `Complex.log` in `Log.lean:30–31`. In `continuousAt_clog`, line 252 uses the nonzero hypothesis for the radial term and line 255 calls `continuousAt_arg` for the angular term. The strict argument bounds put the logarithm of $z_0$ in the open strip $-\pi<\operatorname{Im}w<\pi$, as used in `expOpenPartialHomeomorph.map_target'`. The inverse's continuity field uses `continuousOn_id.clog`, downstream of that same continuity theorem. [Pinned logarithm continuity](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Complex/Log.lean#L248-L255) · [Pinned inverse data](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Complex/Log.lean#L291-L313)

The existing power section identifies Chapter 3's normalized disk logarithm for $g(z)=z$ with the increment of this same principal logarithm about $z_0$. Its value at the disk centre is zero, so the principal value at the centre provides the additive constant. Chapter 14 supplies the scalar instance of the exponential and its strict derivative used there. The inverse identities, the strict derivative of this inverse and the power rule are supplied by that section. In the pin the strict inverse derivative uses the same `expOpenPartialHomeomorph`. [Chapter 3 disk logarithm](03-landau-window-criterion.md#a-normalized-holomorphic-logarithm-on-a-zero-free-disk) · [Chapter 14 exponential](14-masullos-trace-formula-route.md#differentiating-the-banach-exponential) · [Existing inverse and power proofs](04-principal-complex-power-differentiation.md#lemma-and-supply-theorem)

The original archive spends the resulting power rule at positive real bases, where $\operatorname{Arg}t=0$ and $\operatorname{Log}t=\log t$. The continuity just proved is at those bases in the ambient complex plane. The restriction to real intervals occurs at the call sites below. [Source register](../sources/SOURCES.md#ch04-principal-argument-sources)

| Original call | Where the same logarithm enters |
|---|---|
| `sharp_cpow_sub_one`, `PNTSharpA.lean:9–24` | At each $x\in[1,t]$ the proof embeds $x>0$ in $\Omega$. The fixed exponent is $\rho$ and the real-line restriction has coefficient $\rho x^{\rho-1}$. The existing segment estimate uses that coefficient. |
| `differenced_kernel_bound`, `PNTSharpA.lean:26–60` | At each $x\in[1,1+\delta]$ the same positive-real embedding is used with exponent $\rho-1$. The power and reciprocal terms give the existing coefficient $(x^\rho-1)/x^2$ for the same differenced kernel. |
| `LFunctionPartialSum.cpow_sub_eq_integral`, `LFunctionEqGOfOneLt.lean:11–32` | At each $t\in[x,x+1]$ with $x>0$ the call at line 19 takes exponent $-s$. The call at lines 23–25 takes $-s-1$ and uses differentiability to obtain continuity of the integrand after multiplying by $-s$. The FTC gives the same endpoint difference $x^{-s}-(x+1)^{-s}=s\int_x^{x+1}t^{-s-1}\,dt$. |

## Remarks

**A closed circle has no continuous real argument.** Suppose that on the entire circle of radius $a>0$ there were a continuous real function $f$ with $e^{if(z)}=z/a$. On $0\le t\le2\pi$ consider $g(t)=f(ae^{it})-t$. This is continuous and takes values in $2\pi\mathbb Z$. By connectedness it is constant. It follows that $f(ae^{2\pi i})-f(a)=2\pi$, whereas the two arguments of $f$ are the same point. A real angle along the parametrized interval can increase continuously by $2\pi$. A function on the circle must agree at the identified endpoints. This obstruction applies to any proposed real representative, even one without a prescribed range.

**Conventions and scope.** Jeremy Orloff's MIT notes give the range $(-\pi,\pi]$ and the jump across the cut in §§1.12.3–1.12.4, p. 20, and define the principal logarithm on pp. 20–21. R. Roy and F. W. J. Olver give the slit-plane convention and the two boundary values in DLMF §4.2(i), equations (4.2.5) and (4.2.7). Mathlib's total function assigns the upper-side value on the negative real axis and zero at the origin. Here [Lean, read] records author-level local proof-body reading. Fixed kernel replay, compiled declaration reachability from `Main`, independent review of this section and scholarly peer review are [Open]. [Orloff](https://ocw.mit.edu/courses/18-04-complex-variables-with-applications-spring-2018/resources/mit18_04s18_topic1/) · [DLMF §4.2(i)](https://dlmf.nist.gov/4.2#i) · [Declaration and attribution register](../sources/SOURCES.md#ch04-principal-argument-sources)
