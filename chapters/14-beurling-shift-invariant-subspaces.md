# Beurling’s theorem for the Hardy shift

[Expository] This companion proves the classical theorem for scalar $H^2$ of the unit disk.

## Motivation

Multiplying a power series by $z$ shifts its coefficients one place to the right. If $M$ is a closed space of functions preserved by this shift, which vectors must be supplied before shifting can generate the rest? The answer starts with $M\ominus zM$, the part of $M$ perpendicular to all vectors that have already been shifted within $M$. We will show that this space is a single line and that a unit vector on it multiplies $H^2$ isometrically onto $M$.

The earlier Hardy companions use positive frequencies to reconstruct functions and use a Hilbert pairing to represent point evaluation. On the circle the frequencies are integers and the shift raises the index by one. Here we use every Fourier coefficient of a boundary product to identify the generator. [Hardy boundary values and Riesz projections](14-hardy-boundary-and-riesz-projections.md) · [Hardy reproducing kernel](14-hardy-reproducing-kernel.md)

## Example 1. Vanishing to order $m$ at zero

In the power-series model, the coefficient vectors of $1,z,z^2,\ldots$ are orthonormal. For an integer $m\ge0$, multiplication by $z^m$ identifies $H^2$ isometrically with the closed subspace of series whose first $m$ coefficients vanish. The subspace is preserved by multiplication by $z$. For $f(z)=\sum_{n\ge0}a_nz^n$, the orthogonal split is
$$
 f(z)=\sum_{n=0}^{m-1}a_nz^n+z^m\sum_{j\ge0}a_{m+j}z^j,\qquad
 \|f\|_2^2=\sum_{n=0}^{m-1}|a_n|^2+\sum_{j\ge0}|a_{m+j}|^2.
$$
The two series use disjoint coefficient indices, and testing against each $z^n$ for $n\ge m$ shows that the orthogonal complement is exactly $\operatorname{span}\{1,z,\ldots,z^{m-1}\}$. Its dimension is $m$, including the empty span when $m=0$. The squared distance from $f$ to $z^mH^2$ is the first sum. With $m=2$ and $f=2-i z+3z^2$, the projection onto $z^2H^2$ is $3z^2$ and the squared distance is $5$. Since $z(z^mH^2)=z^{m+1}H^2$, the missing line inside $z^mH^2$ is $\mathbb C z^m$.

## Definitions and statement

Write $\mathbb D=\{z:|z|<1\}$, $\mathbb T=\{\zeta:|\zeta|=1\}$ and use probability measure $dm(e^{it})=dt/(2\pi)$. For $h\in L^1(\mathbb T,m)$ use
$$
 \widehat h(n)=\int_{\mathbb T}h(\zeta)\overline{\zeta}^{\,n}\,dm(\zeta),\qquad n\in\mathbb Z.
$$
The space $H^2$ consists of the power series $f(z)=\sum_{n\ge0}a_nz^n$ with $\sum_{n\ge0}|a_n|^2<\infty$. Its norm is the square root of this sum, and its inner product is linear in the first slot. Write $f_r(\zeta)=f(r\zeta)$ and $f^{\mathrm b}$ for its boundary function, constructed below. Write $H^\infty$ for the bounded holomorphic functions on $\mathbb D$. An **inner function** is a member $\theta$ of $H^\infty$ with $|\theta^{\mathrm b}|=1$ almost everywhere. This definition includes the unimodular constants.

The unilateral shift $S$ is given by $(Sf)(z)=zf(z)$. A subspace $M$ is **$S$-invariant** if $SM\subset M$. For a closed invariant subspace write $W=M\ominus SM=M\cap(SM)^\perp$, called its wandering subspace. We write $K_\theta=H^2\ominus\theta H^2$.

**Beurling’s theorem.** For every nonzero closed complex linear subspace $M\subset H^2$ with $SM\subset M$, there is an inner function $\theta$ such that $M=\theta H^2$. Each unit vector in $M\ominus SM$ is such a $\theta$, and all such inner generators differ by a constant of modulus one. Conversely, each inner function generates a nonzero closed $S$-invariant subspace by multiplication.

## Lemma 1. The boundary model and Fourier uniqueness in $L^1$

For $|z|\le r<1$, Cauchy–Schwarz bounds the power series in absolute value by $\|f\|_2(1-r^2)^{-1/2}$, with the same bound using the coefficient tail for the remainder. Thus it converges locally uniformly to a holomorphic function, and evaluation at $a\in\mathbb D$ has bound $(1-|a|^2)^{-1/2}$. Completeness follows from that of $\ell^2$. Explicitly, the coordinates of a Cauchy sequence converge. Passing to the coordinate limits in each finite sum of squared differences and then taking the supremum of those sums gives convergence in $\ell^2$ and square summability of the limit.

The functions $\zeta^n$ are orthonormal. The partial sums $\sum_{n=0}^N a_n\zeta^n$ are Cauchy in $L^2$, so they define $f^{\mathrm b}$ there. Its coefficients are $a_n$ for $n\ge0$ and zero otherwise, by continuity of the individual pairings. Conversely, a function in $L^2$ with vanishing negative coefficients agrees with the limit formed from its nonnegative coefficients, by the circle Parseval identity and completeness. We also have
$$
 \langle f,g\rangle=\int_{\mathbb T} f^{\mathrm b}\overline{g^{\mathrm b}}\,dm,\qquad
 \|f_r\|_{L^2}^2=\sum_{n\ge0}|a_n|^2r^{2n},\qquad
 \|f_r-f^{\mathrm b}\|_{L^2}^2=\sum_{n\ge0}|a_n|^2(1-r^n)^2.
$$
The last sum tends to zero by dominated convergence. For any holomorphic function, the middle identity applies first at each fixed radius by uniform convergence of its Taylor series there. Taking the supremum in $r$ by monotone convergence gives the coefficient norm, possibly infinite. In particular a uniform radial $L^2$ bound gives membership in $H^2$. The finite-quotient calculation in Chapter 3 uses the same orthogonality principle with its Haar factors. Here Parseval uses angle $t$ and period $2\pi$. [Chapter 3 finite quotient Parseval](03-landau-window-criterion.md#finite-quotient-lemma-expository) · [Circle completeness and Parseval](14-masullos-trace-formula-route.md#14421-fourier-completeness-on-the-circle-and-pointwise-reconstruction) · [Disk Hardy norm](14-finite-nevanlinna-pick-interpolation.md#the-disk-hardy-norm)

The products we will use need only be integrable. For $u,v\in L^2$, $u\bar v$ is an $L^1$ class with $\|u\bar v\|_1\le\|u\|_2\|v\|_2$ by Cauchy–Schwarz. Changing either representative on a null set preserves the product class. To see why its Fourier coefficients suffice, put
$$
 P_r(e^{it})=\frac{1-r^2}{|1-re^{it}|^2}=\sum_{n\in\mathbb Z}r^{|n|}e^{int}
 \qquad (0\le r<1).
$$
The last equality comes from adding two geometric series and subtracting their common constant. The series converges uniformly at fixed $r$, and the kernel is positive with integral one. Define
$$
 (P_r*h)(e^{it})=\int_{-\pi}^{\pi}P_r(e^{is})h(e^{i(t-s)})\,\frac{ds}{2\pi}.
$$
For $h\in L^1$, changing variables in the integral and integrating the uniformly convergent kernel series gives $P_r*h=\sum_n r^{|n|}\widehat h(n)e^{int}$. Each side is defined at every $t$ by absolute integrability.

For fixed $0<\delta<\pi$ the kernel tends uniformly to zero on $\delta\le |s|\le\pi$. The estimate
$$
 \|P_r*h-h\|_1
 \le \int_{-\pi}^{\pi}P_r(e^{is})\|h(e^{i(\cdot-s)})-h(e^{i\cdot})\|_1\,\frac{ds}{2\pi}
$$
follows from mass one and Tonelli. The translation difference tends to zero as $s\to0$. Indeed, continuous functions are dense in $L^1$ on the circle by simple-function approximation and regularity of $m$, using continuous cutoffs between compact subsets and open supersets. Continuous functions have uniformly small translations and translation preserves the $L^1$ error of approximation. Split the displayed estimate at $\delta$, and bound the translation difference on the far part by $2\|h\|_1$. This proves convergence in $L^1$ as $r\uparrow1$. Hence if all the Fourier coefficients of $h$ vanish, then $h=0$ almost everywhere. Applied to $h-c$, the same argument identifies a function whose only possibly nonzero coefficient is $\widehat h(0)=c$ with the constant $c$. [Chapter 3 disk Poisson kernel](DISK_POISSON_BOUNDARY_VALUES_AND_HARNACK_TEXTBOOK_EN.md#the-kernel-and-boundary-values)

The very same kernel series gives $f_r=P_r*f^{\mathrm b}$, since its negative coefficients vanish. We record why this formula supplies radial values almost everywhere. For $r\ge1/2$, $\epsilon=1-r$ and $|s|\le\pi$,
$$
 P_r(e^{is})\le C\frac{\epsilon}{\epsilon^2+s^2}
$$
with an absolute $C$, using $|1-re^{is}|^2=(1-r)^2+2r(1-\cos s)$ and $1-\cos s\ge2s^2/\pi^2$. At a Lebesgue point $t$ of an integrable circle function $h$, choose $0<\delta<\pi$ with
$\int_{|s|\le b}|h(e^{i(t-s)})-h(e^{it})|\,ds\le\eta b$ for $0<b\le\delta$. The part $|s|\le\epsilon$ in the Poisson integral of the difference is bounded by a constant times $\eta$. On $2^{j-1}\epsilon<|s|\le2^j\epsilon$ within $|s|\le\delta$, the bound is a constant times $\eta 2^{-j}$, using the average up to $\min(2^j\epsilon,\delta)$. The outer part $|s|>\delta$ tends to zero by uniform kernel decay and integrability of the difference. By summing and letting $\eta\downarrow0$, $P_r*h(e^{it})\to h(e^{it})$. The circle differentiation statement follows by applying the interval one to a periodic representative locally. Taking $h=f^{\mathrm b}$ proves that this class gives the full radial limit almost everywhere. In particular $(Sf)^{\mathrm b}(\zeta)=\zeta f^{\mathrm b}(\zeta)$, as is also clear from the coefficient shift. [Lebesgue differentiation](03-landau-window-criterion.md#almost-everywhere-differentiation-of-an-interval-integral)

## Lemma 2. From the boundary to an isometric multiplier

If $u\in H^2$ and $|u^{\mathrm b}|\le C$ almost everywhere, the positive probability kernel gives $|u(r\zeta)|\le C$ at every interior point, including the center by the constant term. If $\phi\in H^\infty$ and $g\in H^2$, the radial norm formula gives
$$
 \sup_{0<r<1}\|(\phi g)_r\|_{L^2}\le \|\phi\|_\infty\|g\|_2.
$$
Thus $\phi g\in H^2$. Taking $g=1$ includes $\phi$ in $H^2$ as well. Where the radial limits of these three functions hold, taking the limit of the product gives $(\phi g)^{\mathrm b}=\phi^{\mathrm b}g^{\mathrm b}$. For an inner $\theta$ this proves $\|\theta g\|_2=\|g\|_2$ using the boundary norm. Completeness gives closed range, $\theta$ itself belongs to the range, and the identity $S(\theta g)=\theta Sg$ gives invariance. Polynomials are dense by truncation, so $\theta H^2$ is the closed span of $z^j\theta$ for $j\ge0$. The bounded-multiplier estimate uses the same radial Hardy norm as the Pick companion. [Disk multiplier interface](14-finite-nevanlinna-pick-interpolation.md#1-multiplication-and-the-kernel-quadratic-form)

## Proof of Beurling’s theorem

**The wandering subspace exists.** The operator $S$ is an isometry by its coefficient action. If $Sf_j$ converges with $f_j\in M$, then $f_j$ is Cauchy and converges in $M$, so the limit lies in $SM$. Thus $SM$ is closed. For any closed subspace $L$ of a Hilbert space, the nearest point to $x$ in $L$ gives the orthogonal split. To see existence, choose $v_j\in L$ with $\|x-v_j\|\to d=\inf_{v\in L}\|x-v\|$. The parallelogram law and the midpoint in $L$ give
$$
 \|v_j-v_k\|^2\le 2\|x-v_j\|^2+2\|x-v_k\|^2-4d^2.
$$
Thus $v_j\to v\in L$ and $v$ minimizes the distance. Minimizing $\|x-v-tw\|^2$ at $t=0$ for each $w\in L$ and real $t$ shows $\operatorname{Re}\langle x-v,w\rangle=0$. Testing $iw$ makes the imaginary part zero too. Uniqueness follows since the difference of two candidates would lie in $L\cap L^\perp$. Apply this to $L=SM$ and $x\in M$. The residual is still in $M$, so $M=W\oplus SM$.

For every $n\ge0$, $S^nH^2=z^nH^2$ comprises exactly the series with their first $n$ coefficients zero. Therefore $\bigcap_{n\ge0}S^nH^2=\{0\}$. If $W=\{0\}$, then $M=SM=S^nM$ for every $n$, which puts $M$ inside this zero intersection. The hypothesis $M\ne\{0\}$ now gives a unit vector $\theta\in W$.

**Its boundary modulus is one.** For $n\ge1$, $S^n\theta\in SM$, and consequently
$$
 \widehat{\,|\theta^{\mathrm b}|^2\,}(n)=\langle\theta,S^n\theta\rangle=0,\qquad
 \widehat{\,|\theta^{\mathrm b}|^2\,}(-n)=\langle S^n\theta,\theta\rangle=0.
$$
The coefficient at zero is $\|\theta\|_2^2=1$. Lemma 1 applies to this $L^1$ function, so $|\theta^{\mathrm b}|^2=1$ a.e. By Lemma 2, $\theta$ is bounded in the disk and is an inner multiplier.

**The wandering subspace is one-dimensional.** Take $u\in W$ with $\langle u,\theta\rangle=0$. The coefficient at zero of $u^{\mathrm b}\overline{\theta^{\mathrm b}}$ is zero. For $n\ge1$ the coefficients at $n$ and $-n$ are respectively $\langle u,S^n\theta\rangle$ and $\langle S^nu,\theta\rangle$. Both vanish by orthogonality to $SM$. Lemma 1 gives $u^{\mathrm b}\overline{\theta^{\mathrm b}}=0$ a.e., and unimodularity then gives $u^{\mathrm b}=0$ a.e. By the boundary isometry $u=0$. Subtracting $\langle v,\theta\rangle\theta$ from any $v\in W$ thus shows $W=\mathbb C\theta$.

**The shifted line exhausts $M$.** Apply $S^j$ to $M=W\oplus SM$. The isometry preserves orthogonality, so iterating gives
$$
 M=\left(\bigoplus_{j=0}^{n-1}S^jW\right)\oplus S^nM\qquad(n\ge1).
$$
In particular the $S^j\theta$ are orthonormal. For $f\in M$ put $c_j=\langle f,S^j\theta\rangle$. The finite split gives $\sum_{j<n}|c_j|^2\le\|f\|_2^2$. The partial sums of $\sum_{j\ge0}c_j S^j\theta$ are Cauchy by orthonormality and converge to some $v\in M$. For each fixed $n$, the difference between $f$ and every partial sum with at least $n$ terms is in $S^nM$: the remainder after $n$ terms belongs there, and each further shifted vector does too. This space is closed by the same isometry argument as for $SM$. Thus $f-v\in S^nM\subset S^nH^2$ for every $n$, so $f=v$. Lemma 2 identifies the closed span with $\theta H^2$. In particular $f=\theta\sum_{j\ge0}c_jz^j$ in $H^2$ and hence pointwise by bounded evaluation.

**Uniqueness.** For any inner $\psi$ with $\psi H^2=M$, multiplication by $\psi$ is an isometry onto $M$ and carries $zH^2$ onto $SM$. In $H^2$ the orthogonal complement of $zH^2$ is $\mathbb C1$. Thus $W=\mathbb C\psi$ and $\|\psi\|_2=1$. This gives $\psi=\lambda\theta$ for $|\lambda|=1$, and multiplication by such a constant leaves the range unchanged. Lemma 2 gives the converse already stated. $\square$

## Example 2. Finite Blaschke products impose exactly the stated zeros

For $a\in\mathbb D$, use $b_a(z)=(z-a)/(1-\overline a z)$, with $b_0(z)=z$. The identity
$$
 |1-\overline a z|^2-|z-a|^2=(1-|a|^2)(1-|z|^2)
$$
gives $|b_a|<1$ inside and modulus one on the circle. The denominator is nonzero on the closed disk. Thus each factor and each finite product $B=\lambda\prod_{j=1}^N b_{a_j}$ with $|\lambda|=1$ is inner. These factors differ from the normalized factors in Chapter 3 at most by unimodular constants. [Blaschke factors](DISK_BLASCHKE_ZERO_SETS_TEXTBOOK_EN.md#definitions)

Count repetitions among the $a_j$ and write $m_a$ for the multiplicity of a distinct point $a$ in the list. Then
$$
 BH^2=\{f\in H^2:f^{(k)}(a)=0\text{ for every listed }a\text{ and }0\le k<m_a\}.
$$
The forward inclusion follows from analytic multiplication. For the reverse inclusion $g=f/B$ extends across each zero, by the Taylor conditions and the fact that $B$ has exactly the indicated orders. Since $B$ is continuous on the closed disk and has modulus one on the boundary, $|B(r\zeta)|\ge1/2$ uniformly on the circle for all $r$ sufficiently close to one. Then $\|g_r\|_{L^2}\le2\|f_r\|_{L^2}\le2\|f\|_2$. Taking $r\uparrow1$ in the radial Parseval formula shows $g\in H^2$. Lemma 2 gives the exact equality $\|g\|_2=\|f\|_2$. The empty product imposes no constraint.

For one factor, the coefficient vectors give the evaluation function
$$
 k_a(z)=\sum_{n\ge0}\overline a^{\,n}z^n=\frac{1}{1-\overline a z},
 \qquad \langle f,k_a\rangle=f(a),\qquad \|k_a\|_2^2=\frac{1}{1-|a|^2}.
$$
Therefore $K_{b_a}=\mathbb C k_a$ and projection onto this line sends $f$ to $(1-|a|^2)f(a)k_a$. For two inner functions $u,v$, first split $H^2=K_u\oplus uH^2$, then transport $H^2=K_v\oplus vH^2$ by the isometry of multiplication by $u$. This proves $K_{uv}=K_u\oplus uK_v$. Putting $B_0=1$ and $B_{j-1}=\prod_{i<j}b_{a_i}$, we obtain the orthonormal basis
$$
 \left\{B_{j-1}\sqrt{1-|a_j|^2}\,k_{a_j}:1\le j\le N\right\}
$$
of $K_B$. In particular its dimension is $N$ even with repeated points. The computation uses one evaluation at a time, including when several factors share a zero.

For a concrete projection take $a=1/2$ and $B=z b_a$. The constraints are $f(0)=f(1/2)=0$, and the complement has orthonormal basis
$$
 1,\qquad e(z)=\frac{\sqrt3}{2}\frac{z}{1-z/2}.
$$
The coefficient of $z$ along $1$ is zero and $\langle z,e\rangle=\sqrt3/2$ by the first nonzero coefficient of $e$. Thus the projection of $z$ onto $K_B$ is $(3/4)z/(1-z/2)$. Subtracting it from $z$ gives
$$
 z-\frac{3z/4}{1-z/2}=-\frac12\frac{z(z-1/2)}{1-z/2}=-\frac12 B(z).
$$
The two squared norms are $3/4$ and $1/4$. The second summand vanishes at both required points. A repeated factor $b_a^2$ instead enforces $f(a)=f'(a)=0$ and has complement basis $\sqrt{1-|a|^2}k_a,\sqrt{1-|a|^2}b_ak_a$ by the same split.

## Example 3. A proper invariant subspace without any prescribed disk zero

For $t>0$, set
$$
 \sigma_t(z)=\exp\left(-t\frac{1+z}{1-z}\right).
$$
The real part of $(1+z)/(1-z)$ is $(1-|z|^2)/|1-z|^2$. Thus $0<|\sigma_t(z)|<1$ inside, while on every radius ending at $\zeta\ne1$ the limiting real part of the exponent is zero. At $1$ the radial value is zero since $\sigma_t(r)=\exp(-t(1+r)/(1-r))\to0$. These computations show that $\sigma_t$ is inner and has no zeros in the disk. It is the singular inner function of a single atom of mass $t$ at $1$, in the convention of the disk Herglotz kernel. This calculation only uses the explicit kernel at that point. [Disk kernel convention](14-disk-herglotz-representation.md#the-kernels-and-weak-tests)

The range $\sigma_t H^2$ is nonzero, closed and invariant by Lemma 2. If it contained $1$, we would have $1=\sigma_t g$ with $\|g\|_2=\|1\|_2=1$. However, evaluating at zero gives $g(0)=e^t>1$, which violates $|g(0)|\le\|g\|_2$. The range is proper. More explicitly, write $c=\sigma_t(0)=e^{-t}$ and $q=1-c\sigma_t$. For every $h\in H^2$,
$$
 \langle 1,\sigma_t h\rangle=c\overline{h(0)},\qquad
 \langle c\sigma_t,\sigma_t h\rangle=c\langle 1,h\rangle=c\overline{h(0)}.
$$
Thus $q\in K_{\sigma_t}$, and $1=c\sigma_t+q$ is an orthogonal decomposition with $\|q\|_2^2=1-e^{-2t}>0$. The range contains $\sigma_t$ itself, so no point of the disk is a common zero of all its elements. This is also a test of the $H^2$ assumption in the boundary-to-multiplier lemma. The reciprocal $1/\sigma_t$ has unimodular radial values almost everywhere but is unbounded and, by what we just proved, lies outside $H^2$.

## Reducing subspaces and scope

The adjoint of $S$ is the backward shift, as one sees by pairing coefficient sequences:
$$
 S^{\ast}f(z)=\sum_{n\ge0}a_{n+1}z^n=\frac{f(z)-f(0)}z,
$$
with the quotient continued at zero. A closed subspace reduces $S$ if it is invariant under both $S$ and $S^{\ast}$. Indeed, these two invariances give invariance of the orthogonal complement under both operators by the adjoint identity. Conversely if both a subspace and its orthogonal complement are $S$-invariant, adjointness gives invariance of the subspace under $S^{\ast}$.

Suppose $M$ reduces $S$ and contains some nonzero $f$. Pick $n$ with $a_n\ne0$. Then $(S^{\ast})^n f\in M$, and applying $I-SS^{\ast}$ keeps the result in $M$. The coefficient formulas give
$$
 (I-SS^{\ast})(S^{\ast})^n f=a_n\,1.
$$
Thus $1\in M$, and all monomials belong to $M$ by forward invariance. Their density and closedness give $M=H^2$. Both $0$ and $H^2$ reduce $S$. For $m\ge1$, the invariant space $z^mH^2$ fails the backward invariance test on $z^m$. The linear span of all polynomials is forward invariant and dense but proper, for instance it omits $(1-z/2)^{-1}$. Since an inner range is closed, this example shows why the theorem assumes closedness. The line of constants is closed and nonzero, and fails the forward invariance test on $1$.

**Historical and formal scope.** This is Arne Beurling’s disk shift theorem. Its coefficient Hilbert space and the cyclic-subspace statement appear in §§5–6 and §9, Theorem I, of his 1949 paper, on pp. 243–245 and 247–249. The proof here uses the wandering line directly and derives the multiplier from its boundary norm. The fixed-source reading covers Hilbert-space projection, completeness, Fourier separation, and the scattering and Gram consumers in the archive. Those comparisons concern the underlying Hilbert tools. The separate number-theoretic subject of Beurling generalized primes and the positive-width strip problem of Chapter 14 are outside this theorem. [Classical references and fixed-source reading](../sources/SOURCES.md#ch14-beurling-shift-sources) · [Chapter 14 strip question](14-masullos-trace-formula-route.md#ch14-strip-gap)
