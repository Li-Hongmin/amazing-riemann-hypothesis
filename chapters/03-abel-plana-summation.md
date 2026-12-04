# Abel–Plana summation from residues

## Motivation

The endpoint in a sum over the nonnegative integers behaves differently from the interior integers. When a contour bends around the endpoint, it sweeps through only half as much angle as it does around an interior sample. Abel–Plana summation makes this half weight explicit and expresses the remaining correction as an integral along the imaginary axis. The starting point is the oriented integration used in [Chapter 3, §3.4.1](03-landau-window-criterion.md#weighted-circle-integrals-and-the-rectangle-theorem).

## A first example

For $f(z)=e^{-az}$ with real $a>0$, the samples form a geometric series and the real integral is $1/a$. The formula predicts that the difference after allowing half the first sample is
$$
\frac{1}{1-e^{-a}}-\frac12-\frac1a
=2\int_0^\infty \frac{\sin(at)}{e^{2\pi t}-1}\,dt.
$$
The sine comes from the difference between the two imaginary-axis values. It cancels the zero of the denominator at the origin. We will evaluate this integral independently after the proof.

## Definitions and theorem

Write $H=\{z\in\mathbb C:\operatorname{Re}z\ge 0\}$. Suppose $f$ is holomorphic on an open set containing $H$. In particular both imaginary-axis traces come from the same holomorphic function at the origin and $f'$ is continuous on each bounded segment of that axis. The neighbourhood may have width varying along the imaginary axis. Assume there exist $C>0$, $\delta>0$ and $0\le c<2\pi$ such that
$$
|f(x+iy)|\le C e^{-\delta x+c|y|}
qquad(x\ge 0, y\in\mathbb R).
$$
These bounds hold for the exponential example with $C=1$, $\delta=a$ and $c=0$.

**Theorem (Abel–Plana under an exponential bound).** **[Expository]** Under these assumptions the sample series and both integrals converge absolutely, and
$$
\sum_{n=0}^{\infty}f(n)=\frac{f(0)}2+\int_0^\infty f(x)\,dx
+i\int_0^\infty\frac{f(it)-f(-it)}{e^{2\pi t}-1}\,dt.
$$

## Lemma. Kernels and their arc contributions

Use $K_+(z)=(e^{-2\pi iz}-1)^{-1}$ in the upper half-plane and $K_-(z)=(e^{2\pi iz}-1)^{-1}$ in the lower half-plane. At each integer $n$ the coefficient of $(z-n)^{-1}$ in $fK_+$ is $-f(n)/(2\pi i)$, and that in $fK_-$ is $f(n)/(2\pi i)$. Also $K_+(x)+K_-(x)=-1$ for real $x\notin\mathbb Z$.

**Proof.** The first-order coefficient of $e^{\mp 2\pi iz}-1$ at $n$ is $\mp 2\pi i$. Dividing its Taylor expansion gives $fK_{\pm}=r_{\pm}/(z-n)+h_{\pm}(z)$ locally, where $r_{\pm}=\mp f(n)/(2\pi i)$ and $h_{\pm}$ is holomorphic there. This includes a removable pole when $f(n)=0$. For the real-axis identity, put $u=e^{2\pi ix}$ and add $u/(1-u)$ to $1/(u-1)$.

On the arc $z=n+\eta e^{i\theta}$ from angle $\alpha$ to $\beta$, the pole term integrates to $i(\beta-\alpha)r_{\pm}$. The integral of $h_{\pm}$ has modulus at most $\eta|\beta-\alpha|\sup|h_{\pm}|$, with the supremum on a fixed small closed disk around $n$. Thus the pole term gives the arc limit, with its sign determined by the traversal. $\square$

## Proof of the theorem

### The finite contours and the half weight

Fix an integer $N\ge 0$, put $R=N+\tfrac12$, and take a height $T\ge 1$. Start with the two counterclockwise rectangles with $0\le \operatorname{Re}z\le R$ and imaginary parts in $[0,T]$ and $[-T,0]$, respectively. Remove the disks of a common radius $0<\eta<1/4$ about $0,1,\ldots,N$ from each rectangle. The radius may be further reduced to where all the local expansions of the lemma hold. Let $E_{\eta}=[\eta,R]\setminus\bigcup_{n=1}^{N}(n-\eta,n+\eta)$. The remaining straight real parts of the contours run along $E_{\eta}$ from left to right above and from right to left below.

At $n\ge 1$ the upper contour follows the arc from angle $\pi$ to $0$ and the lower one follows the arc from $0$ to $-\pi$. At the origin the upper arc runs from $i\eta$ to $\eta$, with angles $\pi/2$ to $0$, and the lower arc runs from $\eta$ to $-i\eta$, with angles $0$ to $-\pi/2$. The retained region lies to the left along each arc.

Each integral of $fK_{\pm}$ on its indented contour is zero by Cauchy's theorem. In terms of the rectangle theorem, subtract the finitely many pole terms $r_{\pm}/(z-n)$ first. The resulting function is holomorphic near the whole rectangle, so its rectangle integral vanishes. Its integrals on the replaced boundary pieces agree with those on the arcs by a local primitive in each disk, using the same endpoints. Each subtracted reciprocal has a logarithmic primitive on a plane cut vertically from $n$ away from the retained half-rectangle. The cut misses the indented contour, whose integral of the reciprocal is therefore also zero.

Subtract the lower contour equation from the upper one. On $E_{\eta}$ the kernels add because the straight real paths have opposite orientations. The result there is $-\int_{E_{\eta}}f(x)\,dx$. At a positive integer the arc limits in the upper and lower equations are $f(n)/2$ and $-f(n)/2$. At zero they are $f(0)/4$ and $-f(0)/4$. The subtraction gives a full interior weight and a half endpoint weight. All arc errors tend to zero by the lemma because $N$ is fixed. The straight real pieces omit total length at most $(2N+1)\eta$, so their integral tends to $-\int_0^R f(x)\,dx$ with error at most $C(2N+1)\eta$.

On the left edges both paths are downward. The upper straight portion is parameterized by $z=it$ with $t$ decreasing from $T$ to $\eta$, and the lower one by $z=-it$ with $t$ increasing from $\eta$ to $T$. In both cases the kernel is $1/(e^{2\pi t}-1)$. After subtraction the contribution is
$$
-i\int_\eta^T\frac{f(it)-f(-it)}{e^{2\pi t}-1}\,dt.
$$
Put $M=\max_{|s|\le 1}|f'(is)|$. Integration along the segment between $-it$ and $it$ bounds the numerator by $2Mt$ for $0<t\le 1$. Since $e^{2\pi t}-1\ge 2\pi t$, the contribution omitted on $(0,\eta)$ has modulus at most $M\eta/\pi$. In fact the quotient tends to $i f'(0)/\pi$. The numerator must be combined before taking $eta\downarrow 0$ since the separate left integrals can diverge there.

Write $V_{R,T}$ for the signed difference of the two right-edge integrals and $B_{R,T}$ for the signed difference of the top and bottom outer integrals, using their counterclockwise orientations in the two rectangles. After the small-radius limit the identity is
$$
0=\frac{f(0)}2+\sum_{n=1}^{N} f(n)-\int_0^R f(x)\,dx
-i\int_0^T\frac{f(it)-f(-it)}{e^{2\pi t}-1}\,dt+V_{R,T}+B_{R,T}.
$$

### Estimates at infinity

Let $\kappa=2\pi-c>0$ and $D=1-e^{-2\pi}>0$. On the upper outer horizontal edge $z=x+iT$, the reverse triangle inequality bounds $|e^{-2\pi iz}-1|$ from below by $e^{2\pi T}-1$. The same bound holds for $|e^{2\pi iz}-1|$ on $z=x-iT$. Consequently
$$
|B_{R,T}| \le \frac{2C}{D} e^{-\kappa T}\int_0^R e^{-\delta x}\,dx
\le \frac{2C}{D\delta}e^{-\kappa T}.
$$

At $z=R\pm it$, $t\ge 0$, the appropriate exponential is $-e^{2\pi t}$ because $R$ is a half-integer. The denominator has modulus $e^{2\pi t}+1$, even at $t=0$. The two right-edge integrands are bounded in modulus by $Ce^{-\delta R}e^{-\kappa t}$, so
$$
|V_{R,T}|\le \frac{2C}{\kappa}e^{-\delta R}.
$$
Each right-edge integral converges as $T\to\infty$ by the same estimate, with the sum of absolute tails bounded by $(2C/\kappa)e^{-\delta R-\kappa T}$. For the left correction, when $t\ge 1$ its integrand without the factor $i$ has modulus at most $(2C/D)e^{-\kappa t}$. Its absolute tail from $T$ is bounded by $(2C/(D\kappa))e^{-\kappa T}$. Together with the estimate at zero this gives absolute convergence of the combined correction.

Now let $T\to\infty$ at fixed $R$ and then let $R=N+\tfrac12\to\infty$. The right-edge limit vanishes in the second step by its uniform bound. The real-axis absolute tail from $R$ is at most $(C/\delta)e^{-\delta R}$. The sample absolute tail from $N+1$ is at most $Ce^{-\delta(N+1)}/(1-e^{-\delta})$. The finite identity therefore gives $\tfrac12 f(0)+\sum_{n\ge 1}f(n)$ equal to the real integral plus the imaginary correction. Adding $\tfrac12 f(0)$ yields the stated formula. $\square$

## Examples and boundary of the hypothesis

**The exponential and its exact correction.** Expand $(e^{2\pi t}-1)^{-1}=\sum_{m\ge 1}e^{-2\pi mt}$ for $t>0$. The partial sums multiplied by $2\sin(at)$ are dominated in modulus by $2\min(at,1)/(e^{2\pi t}-1)$. This is bounded by $a/\pi$ near zero and has an exponential tail. Dominated convergence and the elementary integral of $e^{-2\pi mt}\sin(at)$ give
$$
2\int_0^\infty\frac{\sin(at)}{e^{2\pi t}-1}\,dt
=2\sum_{m=1}^\infty\frac{a}{(2\pi m)^2+a^2}
=\frac12\coth\!\left(\frac a2\right)-\frac1a.
$$
The last equality is the partial-fraction expansion of the hyperbolic cotangent at $a/2$. The series is absolutely convergent by comparison with $\sum m^{-2}$. The real integral is $1/a$. Adding it and $f(0)/2=1/2$ recovers $(1+\coth(a/2))/2=1/(1-e^{-a})$, the geometric sum. [NIST DLMF, (4.36.3)](https://dlmf.nist.gov/4.36#E3)

**A polynomial times an exponential.** Take $f(z)=z e^{-az}$ with $a>0$. On $H$,
$$
|f(x+iy)|\le(x+|y|)e^{-ax}
\le \left(\frac{2}{ae}+\frac{1}{\pi e}\right)e^{-ax/2+\pi|y|}.
$$
Here $s e^{-\lambda s}\le 1/(e\lambda)$ for $s\ge 0$. The function is entire and satisfies the theorem with $\delta=a/2$ and $c=\pi$. Now the endpoint term is zero, the real integral is $1/a^2$ by integration by parts, and $f(it)-f(-it)=2it\cos(at)$. With $q=e^{-a}$, the differentiated geometric series gives $\sum_{n\ge 0}nq^n=q/(1-q)^2$. Thus the correction is
$$
-2\int_0^\infty\frac{t\cos(at)}{e^{2\pi t}-1}\,dt
=\frac{e^{-a}}{(1-e^{-a})^2}-\frac1{a^2}.
$$
This also follows by taking the negative $a$-derivative of the first correction. Difference quotients are dominated by $2t/(e^{2\pi t}-1)$, bounded at zero and integrable at infinity.

**Why real-axis integrability is insufficient.** Fix $a>0$ and set $f_b(z)=e^{-(a+ib)z}$ for $0\le b\le 2\pi$. Every member is entire, with $|f_b(x)|=e^{-ax}$ for real $x\ge 0$. The upper imaginary trace has modulus $e^{bt}$ and the lower one has modulus $e^{-bt}$. For $b<2\pi$ the theorem applies with $c=b$, and the decay rate in its tail estimate is $2\pi-b$. At $b=2\pi$ the quotient in the correction equals $e^{-iat}$ plus an error bounded for $t\ge 1$ by $2e^{-2\pi t}/D$. Indeed, its numerator is $e^{2\pi t-iat}-e^{-2\pi t+iat}$. The absolute value of the quotient tends to one, and the integrals of $e^{-iat}$ over $[L,L+\pi/a]$ have modulus $2/a$ for every $L$. The integrable error contributes a term tending to zero on those intervals. The correction thus fails the Cauchy criterion even for improper convergence. Real-axis integrability and convergent samples alone leave the imaginary-axis integral uncontrolled.

## Remarks

The classical formula bears the names of Abel and Plana. The exponential bound here gives a directly verifiable margin in the vertical direction and a summable real majorant. The proof uses an open neighbourhood of the closed half-plane to justify the local holomorphic expansions on the boundary and the derivative estimate at zero. [Saharian, §2, (2.16)](https://arxiv.org/abs/0708.1187v1) · [NIST DLMF, §2.10(i)](https://dlmf.nist.gov/2.10#E2)

The pinned archive supplies related tools through the [Chapter 3 Cauchy and residue discussion](03-landau-window-criterion.md#weighted-circle-integrals-and-the-rectangle-theorem). In the formal rectangle residue result the poles are strictly inside the rectangle. Here we compute the boundary arc limits explicitly. The Abel–Plana identity and its estimates in this section are classical exposition. The P4/P5 argument uses its own Laplace-pole and window hypotheses. [Sources and actual formal consumers](../sources/SOURCES.md#chapter-3-abelplana-summation)
