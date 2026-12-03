# Higher-order Schwarz estimates for Banach-valued maps

**§12.4.4 · Derivative and remainder bounds for the local section**

## Motivation

A complex differentiable map on a ball has a first-order approximation at its center. For the local section, the approximation has to work uniformly as the base point varies. A bound on the original function provides an operator-norm bound for its derivative. After subtracting that derivative, the defining little-o of Fréchet differentiability improves to a quadratic estimate on the whole ball. These are the two estimates used by the SCV route to analyticity. [Polydisc companion section and the original SCV call](12-polydisc-cauchy-analyticity.md)

## Two worked examples

**A vector monomial attaining the cubic estimate.** Give $\mathbb C^2$ the Euclidean norm and put $v=(3,4)$. On $B(0,2)\subset\mathbb C$ take $P(w)=v(w/2)^3$. Then $P(0)=0$, $\|v\|=5$, and
$$
\frac{\|P(w)\|}{|w|^2}=\frac{5|w|}{8}\longrightarrow0.
$$
The image lies in the closed ball of radius $5$. The functional $\lambda(a,b)=(3a+4b)/5$ has norm one by Cauchy–Schwarz and equality at $v/5$. It sends $P(w)$ to $5(w/2)^3$. Dividing by $w^3$ produces the constant $5/8$, so on each inner circle of radius $s$ the maximum modulus bound is exactly $5/8$. The final estimate is an equality at every interior point. At $w=1+i$ the vector is $((-3+3i)/4, -1+i)$, of norm $5\sqrt{2}/4=5(|1+i|/2)^3$. This calculation also shows why the guaranteed exponent is three when the little-o denominator has exponent two.

**A first derivative with a nonzero quadratic error.** Give both copies of $\mathbb C^2$ the maximum norm. Take $f(x,y)=(1+x,xy+y^2)$ on $B(0,2)$. The first component has modulus below $3$ and the second below $8$. Along $x=y\uparrow2$ on the real axis the second approaches $8$, so $M=8$ is the supremum bound. Expansion at $(x,y)$ gives
$$
Df(x,y)(u,v)=(u,yu+(x+2y)v),\qquad
f(x+u,y+v)-f(x,y)-Df(x,y)(u,v)=(0,uv+v^2).
$$
The linear map is bounded and the remainder has norm at most $2\|(u,v)\|^2$, verifying the derivative by its defining limit. At the origin the derivative has norm $1$, the destination centered at $f(0)$ may have radius $2M=16$, and the derivative estimate gives $1\le16/2=8$. At $h=(1/2,1/2)$, the actual remainder is $(0,1/2)$. The bound with the original radius is $4\cdot8\cdot(\|h\|/2)^2=2$. For direction $(1,1)$ the difference quotient at any $a\in B(0,1)$ differs from $Df(a)(1,1)$ by $(0,2t)$ for $0<|t|<1$. Here $B(a,1)\subset B(0,2)$. The estimate on these very balls gives the uniform bound $32|t|$ for that difference, with exact norm $2|t|$. The directional differentiability call returns a neighborhood $B(0,1/2)$.

## Definitions and classical inputs

Let $E,V$ be complex normed spaces. Write $B(c,R)=\{w:\|w-c\|<R\}$ and $\overline B(a,M)=\{v:\|v-a\|\le M\}$. Holomorphic on an open ball here means complex Fréchet differentiable at each point. The derivative $Df(c)$ is a bounded complex-linear map satisfying
$$
f(c+h)-f(c)-Df(c)h=o(\|h\|).
$$
For a centered difference $u(w)=f(w)-f(c)$, the notation $u(w)=o(\|w-c\|^n)$ means that for every $\varepsilon>0$ there is $\eta>0$ such that $\|u(w)\|\le\varepsilon\|w-c\|^n$ whenever $\|w-c\|<\eta$. One can restrict to $w\ne c$ in checking the inequality because the difference is zero at $c$. We use $a^0=1$ also at $a=0$.

We use the scalar Cauchy expansion on an interior circle and the scalar maximum modulus bound by the boundary circle of a closed disk. Chapter 3 supplies the Cauchy expansion from complex differentiability. In Chapter 17's local zero formula, a holomorphic quotient obtained by removing prescribed zero factors is likewise bounded on a circle and then on the disk by maximum modulus. Here there is one center and one prescribed order. [Chapter 3, Cauchy expansion](03-landau-window-criterion.md#from-complex-differentiability-to-a-power-series) · [Chapter 17, local zero formula, Lemma 1 and Theorem 1](17-behrends-sphere-lemma-and-host-geometry.md#17412-producing-the-finite-local-zero-formula)

## The scalar quotient and the full-ball estimate

**Lemma (scalar division at the center).** Let $H$ be holomorphic on $|t|<S$, where $S>0$, with $H(t)-H(0)=o(|t|^n)$ for an integer $n\ge0$. Then the quotient $(H(t)-H(0))/t^{n+1}$ extends holomorphically to the disk.

**Proof.** Apply the Cauchy expansion on a circle strictly inside the disk. The constant coefficient of $H-H(0)$ is zero. If a first nonzero coefficient $a_k$ occurred at a degree $1\le k\le n$, the quotient by $t^k$ would tend to $a_k$, by convergence of the power series. The little-o inequality gives a limit of zero for its modulus, because $|t|^{n-k}$ is bounded near zero. Thus the coefficients through degree $n$ vanish. The shifted power series extends the quotient near zero and agrees there off zero with the given holomorphic quotient. Together they give the extension everywhere on the disk. In the pinned scalar proof the quotient is extended using the removable-singularity theorem in its $o(|t|^{-1})$ form. Indeed $t$ times the quotient tends to zero. Multiplying by $t$ first and using the Cauchy formula across a continuous puncture gives a holomorphic function vanishing at zero. Its difference quotient supplies the required extension. [Ahlfors, *Complex Analysis*, 3rd ed., pp. 124–127](https://www.matem.unam.mx/~hector/%5BLars_Ahlfors%5D_Complex_Analysis_%28Third_Edition%29.pdf#page=140) · [Pinned removable-singularity production](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Complex/RemovableSingularity.lean#L34-L96)

**Theorem (centered Schwarz estimate). [Lean, read]** Let $R,M\in\mathbb R$, $c\in E$, and $n\ge0$ be an integer. Suppose $f$ is holomorphic on $B(c,R)$ and maps this ball into $\overline B(f(c),M)$. Suppose also that $f(w)-f(c)=o(\|w-c\|^n)$ as $w\to c$. For every $z\in B(c,R)$,
$$
\|f(z)-f(c)\|\le M\left(\frac{\|z-c\|}{R}\right)^{n+1}.
$$

**Proof.** Membership of $z$ implies $R>0$, and the image bound implies $M\ge0$. The case $f(z)=f(c)$ follows from nonnegativity. Otherwise set $d=\|z-c\|>0$ and $a=f(z)-f(c)\ne0$. On the complex span of $a$, the functional $\alpha a\mapsto\alpha\|a\|$ has norm one. Complex Hahn–Banach extends it to a continuous complex-linear $\lambda:V\to\mathbb C$ with $\|\lambda\|=1$ and $\lambda(a)=\|a\|$. This choice can depend on $z$.

Set $S=R/d>1$, and define $H(t)=\lambda(f(c+t(z-c)))$. The affine line lies in the original ball for $|t|<S$, since its distance from $c$ is $|t|d$. The chain rule makes $H$ holomorphic there. The scalar difference $H(t)-H(0)$ has modulus at most $M$. The norm-one bound sends the original little-o inequality to $|H(t)-H(0)|\le\varepsilon d^n|t|^n$ near zero for every $\varepsilon>0$. The lemma therefore gives the holomorphic quotient $Q(t)=(H(t)-H(0))/t^{n+1}$ with its extended value at zero.

For every $1<s<S$, the whole closed disk of radius $s$ lies in the line domain and $|Q(t)|\le M/s^{n+1}$ on its circle. The maximum modulus bound gives $|Q(1)|\le M/s^{n+1}$. Let $s$ increase to $S$ through smaller radii. Continuity of $s\mapsto M/s^{n+1}$ at the positive number $S$ gives
$$
\|a\|=|H(1)-H(0)|=|Q(1)|\le M/S^{n+1}=M(d/R)^{n+1}.
$$
The limit concerns the numerical bound. The original map need only be defined and differentiable on the open ball. $\square$ [Pinned scalar and normed-space proofs](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Complex/Schwarz.lean#L64-L183)

**Orders and endpoints.** For prescribed order $m\ge1$, set $n=m-1$. Vanishing of the centered Taylor terms of degrees below $m$ supplies this little-o whenever a norm-convergent Taylor expansion is available with a summable norm majorant on a smaller ball. In fact, if $f(c+h)-f(c)=\sum_{k\ge m} A_k(h,\ldots,h)$ with $\sum_{k\ge m}\|A_k\|\rho^k<\infty$ for some $\rho>0$, then for $\|h\|\le\rho$ the norm of the sum is at most $\|h\|^m\rho^{-m}\sum_{k\ge m}\|A_k\|\rho^k$. The ratio to $\|h\|^{m-1}$ tends to zero. In one variable the scalar Cauchy expansion gives the relevant coefficient criterion directly. For the SCV remainder at $m=2$, the definition of the first derivative supplies the little-o without an assumed Taylor series. Mathematical order $m=0$ gives just the original bound $M$. The source index $n=0$ instead gives the first-power Schwarz estimate, with its little-o supplied by continuity at $c$. For $R\le0$ the open ball is empty. The derivative bound below has the explicit hypothesis $R>0$. For $M=0$ the map is constant on the ball. If the codomain ball is open with the same center and positive radius, the closed-ball inequality follows by inclusion.

**Corollary (derivative at the center). [Lean, read]** Under the theorem's mapping and differentiability assumptions, with $R>0$, one has $\|Df(c)\|\le M/R$. In the $n=0$ estimate put $z=c+tv$ for any fixed $v\in E$ and sufficiently small nonzero $t\in\mathbb C$. Divide by $|t|$ and pass to the derivative to get $\|Df(c)v\|\le (M/R)\|v\|$. The operator norm gives the result. The pinned derivative wrapper uses the general local centered Lipschitz-to-derivative inequality. Neither complex normed space needs completeness for these estimates. The Cauchy and removability step in the scalar quotient uses the complete field $\mathbb C$. Any finite-dimensional compactness in the circle argument belongs to the scalar disk. [Pinned first-power and derivative wrappers](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Complex/Schwarz.lean#L185-L209)

## The two SCV estimates and their consumers

**Absolute bound to derivative bound. [Lean, read]** In the archive hypotheses, $\|f(w)\|\le M$ on $B(c,r)$ with $r>0$. The center belongs to the ball, so $\|f(w)-f(c)\|\le2M$. The corollary at radius $r$ gives $\|Df(c)\|\le2M/r$ (`norm_fderiv_le_of_ball`, lines 13–19).

**Absolute bound to quadratic remainder. [Lean, read]** For the same $f,c,r,M$, put $g(w)=f(w)-Df(c)(w-c)$. Then $g(c)=f(c)$ and $g$ is holomorphic on the same ball. Also $g(w)-g(c)=o(\|w-c\|)$ by the first derivative. The derivative bound gives $\|Df(c)(w-c)\|\le (2M/r)r=2M$ there, so $\|g(w)-g(c)\|\le4M$. Apply the theorem to $g$ with source index $n=1$ and target radius $4M$. It gives, for every $z\in B(c,r)$,
$$
\|f(z)-f(c)-Df(c)(z-c)\|\le4M\left(\frac{\|z-c\|}{r}\right)^2 .
$$
This is `norm_sub_sub_fderiv_le_of_ball` at lines 21–48. The $4M$ is the sum of the centered difference allowance $2M$ and the linear term allowance $2M$.

**Uniform estimates on the original smaller balls.** In `tendstoUniformlyOn_fderiv_ball` (lines 50–91), the family $F_i$ converges uniformly on $B(c,2r)$ along a proper filter and is eventually holomorphic there. For $r>0$ and each $x\in B(c,r)$, the inclusion $B(x,r)\subset B(c,2r)$ follows from the triangle inequality. With $M=\varepsilon r/4$ for the difference $F_i-F_j$, the first estimate makes the derivative difference at most $2(\varepsilon r/4)/r=\varepsilon/2$. Completeness of $V$ makes the continuous-linear-map space $E\to V$ complete for the operator norm, providing the pointwise limits of this uniformly Cauchy family. The uniform limit and pointwise function values then enter the existing Fréchet derivative-limit theorem on $B(c,r)$. For $r\le0$ both balls in the assertion are empty. [Chapter 4, Theorem 4.10.33 and its local Fréchet argument](04-auxiliary-prime-pairs-and-host-fields.md#p13-derivative-limit)

For `differentiableOn_fderiv_apply` (lines 101–144), the original bounded neighborhood is $B(c,R)$ inside the open set, and $r=R/4$. Fix $v\in E$ and take $x\in B(c,2r)$ with $0<|t|$ and $\|tv\|<2r$. Both $B(x,2r)\subset B(c,R)$ and $x+tv\in B(x,2r)$ hold. The quadratic estimate centered at $x$, with radius $2r$, gives
$$
\left\|t^{-1}\big(f(x+tv)-f(x)\big)-Df(x)v\right\|
\le 4M\left(\frac{\|v\|}{2r}\right)^2 |t|.
$$
The two translates are holomorphic in $x$ on $B(c,2r)$. The bound gives uniform convergence there as $t\to0$ through nonzero complex numbers. The previous ball theorem yields holomorphy of the directional derivative on $B(c,r)$ and hence at the original center. This uses the same target completeness as the ball theorem. Neither ball argument uses finite-dimensionality of $E$.

**Iterating the derivative estimate.** At lines 153–164, the finite-dimensional hypothesis on $E$ enters through `contDiffOn_succ_of_fderiv_apply`. Finitely many basis evaluations determine an operator $E\to V$, and the coordinate reconstruction is continuous in operator norm. This promotes smoothness of the fixed-direction evaluations to smoothness of the derivative as an operator-valued function. On the open set the within derivative agrees with the ordinary derivative. Line 168 uses the result at order $n+1$ to obtain holomorphy of the $n$th iterated derivative. Target completeness has already been used for the directional derivative step. [Pinned finite-dimensional promotion](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Calculus/ContDiff/FiniteDimension.lean#L37-L79)

At lines 172–192 let $\delta>0$ and bound $f$ by $M$ on $\overline B(x,(n+1)\delta)$ inside the original open domain. For $y\in B(x,\delta)$,
$$
\overline B(y,n\delta)\subset\overline B(x,(n+1)\delta).
$$
The induction bound $M(2/\delta)^n$ thus holds for $D^nf(y)$ throughout $B(x,\delta)$. The first SCV estimate applied to this map gives an additional $2/\delta$. The canonical currying isometry identifies the norm of its derivative with $\|D^{n+1}f(x)\|$. At order zero the bound is just $\|f(x)\|\le M$. At lines 194–215, for positive order $n$ on $\overline B(c,R)$ with $R>0$, take $\delta=R/n$. The exponential series gives $n^n/n!\le e^n$, so the bound is $n!\,M(2e/R)^n$. Order zero again uses the value at the center. These last inequalities use the holomorphy already obtained. Their norm algebra introduces no additional completeness or finite-dimensionality. The same estimates are then available to the archive's Taylor construction used by the original SCV call. [Polydisc companion, scope of the SCV call](12-polydisc-cauchy-analyticity.md#remarks-on-the-hypotheses-and-the-sources)

**The original coefficient evaluation.** In `ExistsHolomorphicSections.lean:93–102`, take the original open parameter set $B$, the center $q_1$ of the given point $q=(q_1,q_2)$, and the scalar function $b\mapsto\phi_b(a)$ for the chosen coefficient $a$. The Schwarz estimates above feed the SCV construction at this center. The call at line 100 uses the same differentiability hypothesis for this coefficient and the same neighborhood $B$ of $q_1$. The resulting analytic germ is pulled back by the first projection and combined with the original free coordinates $q_2$. The existing local-section construction uses this evaluation in its inverse and quotient steps. [Local-section construction](12-galois-representations-and-local-langlands.md#holomorphic-local-sections-of-étale-families)

## Remarks on hypotheses and provenance

**Deleting the vanishing hypothesis.** On $B(0,1)$ let $f(z)=zv$ with $\|v\|=1$. It obeys the mapping bound with $M=1$, and $f(0)=0$. For any $m\ge2$, the putative estimate at $z=1/2$ would say $1/2\le2^{-m}$. Even a big-O bound of degree $m-1$ alone is insufficient: $z^{m-1}v$ lies in the same target ball and has that big-O exactly, yet at $1/2$ its norm is $2^{-(m-1)}$.

**Using the wrong radius.** With $f(z)=z^2v$ and $\|v\|=1$, the hypotheses hold on $B(0,1)$ with $M=1$ and $n=1$. Inserting $R=2$ into the estimate at $z=1/2$ gives $1/4\le1/16$. The correct bound is $1/4$. Open-ball data also give no control on separately prescribed boundary values. For example, the map that is zero for $|z|<1$ and equals $2v$ for $|z|\ge1$ satisfies the open-disk hypotheses with $M=1$ and every $n$, yet the estimate fails at $z=1$. Likewise a smaller output ball for uniform derivative convergence matters. The sequence $z^j/j$ converges uniformly to zero on the open unit disk, while its derivatives $z^{j-1}$ have supremum norm one there. Each strictly smaller concentric disk gives uniform convergence of the derivatives.

**Classical and formal sources.** [Paper] Lars V. Ahlfors gives the scalar Taylor and zero-factor arguments on pp. 124–127, the maximum principle on pp. 133–135 and the classical Schwarz lemma with the inner-radius limit and radius rescaling on p. 135 of *Complex Analysis*, 3rd ed. Yury Kudryashov authored the pinned Mathlib Schwarz and removable-singularity files. Kudryashov and Heather Macbeth authored the normed-space Hahn–Banach file. The A2 SCV consumers come from Levent Alpöge with Claude. [Ahlfors, p. 135](https://www.matem.unam.mx/~hector/%5BLars_Ahlfors%5D_Complex_Analysis_%28Third_Edition%29.pdf#page=151) · [Declaration map and fixed versions](../sources/SOURCES.md#ch12-higher-order-schwarz-sources)

[Lean, read] marks author-level local proof-body reading. The worked examples and the analytic presentation are the book's work. [Open] records local kernel replay, reachability from compiled `Main`, independent mathematical review and peer review for this section. [Source and status record](../sources/SOURCES.md#ch12-higher-order-schwarz-sources)
