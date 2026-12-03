# Inverse trigonometric derivatives and square-root endpoints

## Motivation

In the right half-plane the principal argument is the arcsine of the normalized vertical coordinate. That coordinate reaches $1$ and $-1$ on the imaginary axis, where the real arcsine has an infinite inward slope. The upper and lower half-plane formulas use the arccosine of the horizontal coordinate instead. At the same imaginary-axis points that input is zero. We will quantify the endpoint singularity, then differentiate the very same argument by choosing a formula whose input stays in the open inverse interval. [Continuity and local formulas for the principal argument](04-principal-argument-slit-plane.md)

## Worked examples

**Two inverse values and slopes. [Expository]** At $u=1/2$, the selected sine and cosine inverses give $\arcsin u=\pi/6$ and $\arccos u=\pi/3$. The sine slope at $\pi/6$ is $\sqrt{3}/2$, so its reciprocal is $2/\sqrt{3}$. The cosine slope at $\pi/3$ is $-\sqrt{3}/2$, giving $-2/\sqrt{3}$. At $u=2$ the pinned arcsine is $\pi/2$ throughout a neighborhood and the arccosine is $0$. Both derivatives there are zero.

**A circular path through the upper seam. [Expository]** Let $z(t)=\sin t+i\cos t$ for $-\pi/2<t<\pi/2$. It has modulus $1$ and positive imaginary part. Since $\pi/2-t\in(0,\pi)$ and its cosine is $\sin t$, the upper formula gives $\operatorname{Arg}z(t)=\pi/2-t$ and the angular velocity is $-1$, including at $z(0)=i$. From $t=-\pi/6$ to $t=\pi/6$ the angle goes from $2\pi/3$ to $\pi/3$, a change of $-\pi/3$. Meanwhile $1-\operatorname{Im}z(t)=2\sin^2(t/2)$. The principal arcsine of that imaginary coordinate is $\pi/2-|t|$, since the latter angle lies in the sine inverse interval and has sine $\cos t$. The normalized coordinate has derivative zero at $0$ and its composition with arcsine has a corner there. The defining argument uses $\pi-\arcsin(\cos t)$ for $t<0$ and $\arcsin(\cos t)$ for $t\ge0$. These two pieces give the same linear angle as the single upper formula.

**A parabola through both seams. [Expository]** Put $w(t)=(1+it)^2=1-t^2+2it$ for real $t$. The only real point on this parametrized path is $w(0)=1$, so the path lies in the slit plane. The unit direction of $1+it$ has angle $\arctan t\in(-\pi/2,\pi/2)$. Squaring doubles the angle and $2\arctan t\in(-\pi,\pi)$, so $\operatorname{Arg}w(t)=2\arctan t$. The coordinate formula below gives numerator $(1-t^2)2-(2t)(-2t)=2(1+t^2)$ and denominator $(1-t^2)^2+4t^2=(1+t^2)^2$. The velocity is therefore $2/(1+t^2)$. It equals $1$ at each of $t=-1,1$, where the points are $-2i$ and $2i$. Between $t=-\sqrt{3}$ and $t=\sqrt{3}$ the phase goes from $-2\pi/3$ to $2\pi/3$, with net change $4\pi/3$ on this path.

## Definitions and inherited inputs

Write $A(u)=\arcsin u$ and $B(u)=\arccos u=\pi/2-A(u)$ for the two real functions at the pinned Mathlib revision. We use the previous section's clipped definition, its inverse identities on the closed intervals, and continuity of both functions. In particular $A$ has range $[-\pi/2,\pi/2]$, $B$ has range $[0,\pi]$, and the exterior values are the values at the nearest endpoint. The open sine chart in the pin restricts the same $A$ to the inverse of sine from $(-\pi/2,\pi/2)$ onto $(-1,1)$. [Existing inverse and continuity proof](04-principal-argument-slit-plane.md#definitions) · [Pinned open sine chart](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Trigonometric/Inverse.lean#L397-L411)

A derivative at $u$ is the finite limit of the signed quotient $(F(v)-F(u))/(v-u)$ as $v$ tends to $u$ through distinct points. A strict derivative is the common limit with both quotient inputs free to tend to $u$. A one-sided derivative uses the same signed quotient with $v$ restricted to the indicated side. An endpoint Hölder estimate of order $\alpha>0$ means $|F(v)-F(u)|\le C|v-u|^\alpha$ for all $v$ sufficiently close to the endpoint $u$.

## Lemma and proof

**Lemma (genuine derivatives away from the endpoints). [Lean, read]** For $-1<u<1$ the selected functions have strict real derivatives
$$
A'(u)=\frac{1}{\sqrt{1-u^2}},\qquad
B'(u)=-\frac{1}{\sqrt{1-u^2}}.
$$
At $u<-1$ or $u>1$ they have strict real derivative zero.

**Proof.** In the open interval set $a=A(u)$. The inverse gives $\sin a=u$ with $-\pi/2<a<\pi/2$. Hence $\cos a>0$, and $\sin^2 a+\cos^2 a=1$ identifies $\cos a$ with the positive square root $\sqrt{1-u^2}$. Take distinct $v,w$ sufficiently near $u$ inside $(-1,1)$. Their images under $A$ are distinct by $\sin(A(v))=v$ and $\sin(A(w))=w$, and both images tend to $a$ by the inherited continuity. Apply the mean-value theorem to sine between $A(v)$ and $A(w)$ to get
$$
\frac{v-w}{A(v)-A(w)}=\cos \xi
$$
with $\xi$ between the two angles. Then $\xi\to a$, so the reciprocal converges to $1/\cos a$. Subtraction from $\pi/2$ gives the strict derivative of $B$. In either exterior open interval a small neighborhood lies entirely on the same side of the nearest endpoint. Clipping makes the two-point difference identically zero there.

The pin's interior branch of `deriv_arcsin_aux` takes the same open sine chart. It proves $\sqrt{1-u^2}>0$, rewrites it with `cos_arcsin` and invokes the strict inverse-derivative theorem with the ordinary smoothness input used for the separate `ContDiffAt` result. The exterior branches use eventual equality with constants and Mathlib's real square root is zero for nonpositive inputs. Together with its convention $1/0=0$ this yields the same coefficient expression for every $u\ne\pm1$. The `HasDerivAt` wrappers give genuine derivatives on that entire set. [Pinned square root](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Real/Sqrt.lean#L109-L142) · [Pinned arcsine derivative](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Trigonometric/InverseDeriv.lean#L28-L59) · [Pinned arccosine derivative](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Trigonometric/InverseDeriv.lean#L122-L128)

**Theorem (four endpoint gaps and their optimal order). [Expository]** For $0<h<2$ put $\theta(h)=B(1-h)$. Then
$$
\begin{aligned}
\pi/2-A(1-h)&=\theta(h), & B(1-h)-B(1)&=\theta(h),\\
A(-1+h)+\pi/2&=\theta(h), & \pi-B(-1+h)&=\theta(h).
\end{aligned}
$$
Every gap is asymptotic to $\sqrt{2h}$ as $h\downarrow0$. At each endpoint the two functions have optimal Hölder order $1/2$, including for the clipped extension.

**Proof.** The cosine inverses at $1-h$ and $-1+h$ are in $(0,\pi)$. The equation $\cos(\pi-\theta)=-\cos\theta$ gives $B(-1+h)=\pi-\theta(h)$ by the inherited inverse identity. Now use $A=\pi/2-B$ for both arcsine gaps. At the upper endpoint the half-angle identity gives
$$
h=1-\cos\theta(h)=2\sin^2\bigl(\theta(h)/2\bigr),\qquad
\frac{\theta(h)}{\sqrt{2h}}=
\frac{\theta(h)/2}{\sin(\theta(h)/2)}.
$$
Here $\theta(h)\in(0,\pi)$ selects the positive square root, and inherited continuity gives $\theta(h)\to0$. Since sine has derivative $1$ at zero, the ratio tends to $1$. An exact identity behind the limit is $\theta(h)=2A(\sqrt{h/2})$, obtained by applying the sine inverse on the interval containing $\theta(h)/2$. For instance, at $h=1-\sqrt{3}/2$ the four gaps all equal $\pi/6$ and $\sqrt{h/2}=\sin(\pi/12)$.

At either endpoint every outward gap of the clipped function is zero. The limit gives an upper bound by a constant times $\sqrt h$ inward. For any $\alpha>1/2$, the inward ratio of the gap to $h^\alpha$ is asymptotic to $\sqrt{2}\,h^{1/2-\alpha}$ and tends to $+\infty$. Thus larger orders fail even for estimates against the endpoint alone.

There is also a two-point bound, valid on the entire clipped real line. For $-1\le v\le u\le1$ set $\beta=B(v)$, $\gamma=B(u)$ and $d=\beta-\gamma\ge0$. The midpoint angle $m=(\beta+\gamma)/2$ lies between $d/2$ and $\pi-d/2$, so $\sin m\ge\sin(d/2)$. The cosine difference identity then yields
$$
u-v=2\sin m\sin(d/2)\ge 2\sin^2(d/2)\ge 2d^2/\pi^2.
$$
The last step uses $\sin s\ge 2s/\pi$ on $[0,\pi/2]$, by concavity of sine there. Consequently $|B(u)-B(v)|\le(\pi/\sqrt{2})|u-v|^{1/2}$. The increments of $A$ have the same magnitude. Clipping is $1$-Lipschitz, since each of the two operations of taking the minimum or maximum with a fixed number is $1$-Lipschitz. This extends the estimate to any real pair. The pair $(-1,1)$ attains equality, so the global constant is sharp. At $u=1-h$ and $u=-1+h$ with $0<h<2$, the interior derivative denominator is exactly $\sqrt{2h-h^2}$. The interior derivatives therefore diverge like $1/\sqrt{2h}$ for $A$ and $-1/\sqrt{2h}$ for $B$. The endpoint exponent describes the singularity even though on any compact subinterval of $(-1,1)$ the derivative bound gives a Lipschitz estimate.

## Notes on the endpoints and totalized derivatives

At $1$ the inward quotient uses denominator $-h$. For $A$ its numerator is $-\theta(h)$ and for $B$ it is $\theta(h)$. At $-1$ the denominator is $h$ and the numerators are $\theta(h)$ and $-\theta(h)$, respectively. Since $\theta(h)/h\sim\sqrt{2}/\sqrt h$, the complete one-sided behavior is
$$
\begin{array}{c|rr|rr}
 &A\text{ from left}&A\text{ from right}&B\text{ from left}&B\text{ from right}\\ \hline
u=-1&0&+\infty&0&-\infty\\
u=1&+\infty&0&-\infty&0
\end{array}
$$
The infinities describe divergence of difference quotients. In particular there is no finite derivative at either endpoint, even when restricted to the closed inverse interval. Both functions do have derivative zero on the outward side. Mathlib proves the inward obstruction for $A$ at $-1$ by composing a hypothetical within-derivative with sine. The composition locally equals the identity on the inward half-line, but the derivative of sine at $-\pi/2$ is zero. Uniqueness of the within-derivative on that half-line forces the contradiction $0=1$. Reflection transports the obstruction to $1$, and constant subtraction transports both to $B$. Thus each endpoint exclusion in the pinned two-sided derivative statements is necessary. [Pinned one-sided classification](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Trigonometric/InverseDeriv.lean#L61-L103) · [Pinned arccosine classification](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Trigonometric/InverseDeriv.lean#L134-L155)

Mathlib's `deriv` is a total function. Its zero at $u=2$ is a genuine derivative of a locally constant function. Its zero at $u=1$ is the value specified when differentiability fails. The all-real equality `Real.deriv_arcsin` explicitly uses that default at the endpoints, where $1/\sqrt{1-u^2}=1/0=0$ in Lean. The `Real.deriv_arccos` equality follows by constant subtraction. A chain-rule application needs a derivative hypothesis such as `HasDerivAt`, and the endpoint values of `deriv` supply no such hypothesis. [Pinned default rule](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Calculus/Deriv/Basic.lean#L245-L256)

## The real differential of the same principal argument

Write $z=x+iy$ and $r=\sqrt{x^2+y^2}$. The existing neighborhood identities give $A(y/r)$ on $x>0$, $B(x/r)$ on $y>0$ and $-B(x/r)$ on $y<0$. They cover $\Omega=\mathbb C\setminus(-\infty,0]$. The radius is positive there. For a vector $(p,q)$ in the real plane, let $r_1=|(x+p)+i(y+q)|$. Then $r_1-r=(2xp+2yq+p^2+q^2)/(r_1+r)$. As the increment tends to zero the denominator tends to $2r>0$, so the linear part is $dr=(xp+yq)/r$. The two quotient differentials are
$$
d(y/r)=\frac{x(xq-yp)}{r^3},\qquad d(x/r)=-\frac{y(xq-yp)}{r^3}.
$$
On $x>0$ the denominator in $A'(y/r)$ is $\sqrt{1-(y/r)^2}=x/r$. Multiplication gives $(xq-yp)/r^2$. On $y>0$ the denominator in $B'(x/r)$ is $y/r$ and $B'$ is negative, giving the same result. On $y<0$ the denominator is $-y/r$ and the minus sign in $-B$ makes its derivative positive. This again gives $(xq-yp)/r^2$. Each formula is differentiated in an open neighborhood of the point where it is used, so this proves real differentiability of $\operatorname{Arg}$ on all of $\Omega$, with
$$
D\operatorname{Arg}_{x+iy}(p,q)=\frac{xq-yp}{x^2+y^2}
=\operatorname{Im}\!\left(\frac{p+iq}{x+iy}\right).
$$
Along any differentiable path in $\Omega$, take $(p,q)=(x',y')$ for its angular velocity. In particular at $x=0$ and $y\ne0$ the real differential is $-p/y$. The arcsine argument $y/r=\pm1$ there hits its endpoint and the coordinate differential $d(y/r)$ vanishes. The signed arccosine formula stays valid throughout a neighborhood, with $x/r=0$ at the seam and derivative supplied by the lemma. The circular example shows why multiplying the zero coordinate differential by the formal endpoint value of `deriv` gives an incorrect horizontal slope.

Removing the slit-plane restriction has genuine consequences. At negative real points the lower limit of the principal argument is $-\pi$ and its assigned value is $\pi$. At zero, the positive real and positive imaginary rays have distinct limiting arguments. By the preceding section's continuity theorem neither type of point can have a real differential. [Pinned local formulas](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Complex/Arg.lean#L552-L597) · [Established cut and origin limits](04-principal-argument-slit-plane.md#lemma-and-proof)

## Return to the original logarithm and power calls

The real differential just obtained agrees with the imaginary part of the established complex derivative $1/z$ of the same $\operatorname{Log}$. The pinned `continuousAt_clog` uses `continuousAt_arg` at the same slit-plane point. The inverse chart for the exponential uses the resulting log continuity and then `Complex.hasStrictDerivAt_log` inverts the strict exponential derivative. The power rule uses that strict log derivative. This is the existing proof route. The real phase calculation here is an additional deduction from the same Arg formulas. [Original logarithm handoff](04-principal-argument-slit-plane.md#return-to-the-principal-logarithm-and-the-original-consumers) · [Strict log and power proofs](04-principal-complex-power-differentiation.md#lemma-and-supply-theorem)

The original A2 consumers start with positive real bases, so the right half-plane chart has $y/r=0$ at the base. Along a real increment its angular differential is zero. The original de-smoothing calls vary the base with fixed exponents $\rho$ and $\rho-1$. The Dirichlet integral uses $-s$ for the differentiated power and $-s-1$ for continuity of the integrand. Its separate tail estimate uses the same real-base derivative inside `K1`. The zeta growth integral uses the positive-interval primitive with exponents $-s-1$ and $-s$ for the integrand, with its own $s=1$ split in the latter case. The endpoint behavior in this section belongs to the inverse trigonometric coordinate. These A2 calls spend the established complex power or interval integral, and their positive real intervals and coefficients are recorded in the source register. [Original power consumers](04-principal-complex-power-differentiation.md#consumer-corollary) · [Declaration and attribution register](../sources/SOURCES.md#ch04-inverse-trigonometric-sources)

**References and scope.** The real restrictions of the principal derivative formulas appear in R. Roy and F. W. J. Olver, NIST Handbook (2010), §4.24(ii), p. 121, equations (4.24.7) and (4.24.8), also available in DLMF. The endpoint proof here uses elementary half-angle identities and the sine derivative at zero. [Lean, read] records local reading of the pinned derivative bodies and their direct uses. [Expository] covers the square-root and Hölder proofs, the real-plane differential and the worked calculations. The prior continuity, log and power results carry their existing review scope. [DLMF §4.24(ii)](https://dlmf.nist.gov/4.24#ii) · [Source and verification register](../sources/SOURCES.md#ch04-inverse-trigonometric-sources)
