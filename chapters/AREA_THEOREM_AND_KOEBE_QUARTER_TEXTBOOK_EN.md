# The area theorem and Koebe’s one-quarter theorem

## Motivation

The [normalized Riemann mapping theorem](RIEMANN_MAPPING_AND_NORMALIZED_UNIQUENESS_TEXTBOOK_EN.md) gives a conformal coordinate on a proper simply connected plane domain. Its inverse sends the unit disk onto the domain. After translating the base point to zero and scaling the derivative to one, how large a disk must the image contain?

An exterior Laurent expansion gives a way to answer this interior question. On each circle of radius greater than one, an injective map traces a simple curve. The area it encloses bounds the negative Laurent coefficients. Taking a square root before passing from the disk to the exterior makes the first of those coefficients record the quadratic Taylor coefficient. An omitted value can then be bounded using that same quadratic coefficient twice. The argument concerns classical mapping geometry. The P13 Abel estimates use their original local convergence and identity arguments. [Sources and reading scope](../sources/SOURCES.md#ch04-koebe-quarter-sources)

## Two worked examples [Expository]

### The Koebe function and its omitted ray

Write $\mathbb D=\{z:|z|<1\}$ and put $k(z)=z/(1-z)^2$. Consider the Cayley coordinate $u=(1+z)/(1-z)$. Since
$$
\Re u=\frac{1-|z|^2}{|1-z|^2}>0,
$$
the coordinate takes values in the right half-plane. Conversely, for $\Re u>0$ the inverse $z=(u-1)/(u+1)$ belongs to $\mathbb D$ because $|u+1|^2-|u-1|^2=4\Re u>0$. These formulas are inverse to one another.

Now
$$
4k(z)+1=\left(\frac{1+z}{1-z}\right)^2.
$$
Squaring the right half-plane gives exactly $\mathbb C\setminus(-\infty,0]$. Indeed the argument of $u$ lies in $(-\pi/2,\pi/2)$, and for $\xi=\rho e^{i\theta}$ with $\rho>0$ and $-\pi<\theta<\pi$, the unique root in the right half-plane is $\sqrt\rho\,e^{i\theta/2}$. This is the principal square root used in the published [slit-plane calculation](RIEMANN_MAPPING_AND_NORMALIZED_UNIQUENESS_TEXTBOOK_EN.md#the-plane-slit-along-the-nonpositive-real-axis). It gives the inverse
$$
k^{-1}(w)=\frac{\sqrt{1+4w}-1}{\sqrt{1+4w}+1}
\qquad\bigl(w\in\mathbb C\setminus(-\infty,-1/4]\bigr).
$$
Thus $k$ is univalent and
$$
k(\mathbb D)=\mathbb C\setminus(-\infty,-1/4].
$$
The geometric series gives $k(z)=z+2z^2+O(z^3)$, so the value and derivative at zero are $0$ and $1$. The nearest point of the omitted ray to zero is $-1/4$. The open disk $|w|<1/4$ is contained in the image, and every larger centered disk contains $-1/4$. This one map attains both the covering constant and the quadratic coefficient bound proved below.

### A half-plane with a larger centered disk

Put $m(z)=z/(1-z)$. In the same Cayley coordinate $m(z)=(u-1)/2$, so its image is $\Re w>-1/2$. Directly, $m^{-1}(w)=w/(1+w)$ there, and
$$
|1+w|^2-|w|^2=1+2\Re w>0.
$$
The inequality puts this inverse in $\mathbb D$, and substitution gives both inverse identities. The geometric series gives $m(z)=z+z^2+O(z^3)$. In particular $m(0)=0$, $m'(0)=1$, and its quadratic coefficient is $1$. If $|w|<1/2$, then $\Re w\ge -|w|>-1/2$, so $w$ belongs to the image. Every larger centered disk contains the omitted point $-1/2$. The largest centered open disk here has radius $1/2$.

## Definitions

A **univalent** map is holomorphic and injective on its domain. We use two classes.

- $\mathcal S$ consists of univalent functions $f:\mathbb D\to\mathbb C$ with $f(0)=0$ and $f'(0)=1$. Thus $f(z)=z+a_2z^2+a_3z^3+\cdots$.
- $\Sigma$ consists of univalent functions on $\{z:|z|>1\}$ with Laurent expansion $g(z)=z+b_0+\sum_{n\ge1}b_nz^{-n}$ there. The leading coefficient at infinity is one and $b_0$ is arbitrary.

For a closed regular curve $\gamma$ and a point $p$ off its trace, write $\operatorname{ind}(\gamma,p)$ for the winding number of the loop $\gamma-p$. We use planar Lebesgue area, denoted by $A$. For a regular simple closed curve, the Jordan curve theorem gives a bounded and an unbounded complementary component. The index is zero on the unbounded component, and either $1$ or $-1$ on the bounded component. Index $1$ means positive orientation. [Jordan and Green inputs](../sources/SOURCES.md#ch04-koebe-quarter-sources)

## Lemmas [Expository]

### The image of an exterior circle

Let $g\in\Sigma$ and $r>1$. Put $\gamma_r(t)=g(re^{it})$ for $0\le t\le2\pi$, and write $U_r$ for the bounded component of the complement of its trace. Then $\gamma_r$ is a positively oriented regular simple closed curve, and
$$
K_r=\mathbb C\setminus g(\{z:|z|>r\})=\overline{U_r}.
$$

**Proof.** Injectivity gives a simple closed curve. The [local ramification normal form](HOLOMORPHIC_SCALAR_RAMIFICATION_NORMAL_FORM_TEXTBOOK_EN.md#consequences-and-scope-expository) makes $g'$ nonzero everywhere in the exterior, since a zero derivative would give multiplicity at least two. Thus $\gamma_r'(t)=ire^{it}g'(re^{it})$ is never zero.

Take $p$ off the trace and use the inverse coordinate $\zeta=1/z$. The function
$$
H_p(\zeta)=\zeta\bigl(g(1/\zeta)-p\bigr)
=1+(b_0-p)\zeta+\sum_{n\ge1}b_n\zeta^{n+1}
$$
is holomorphic for $|\zeta|<1$, including at zero, and has no zeros on $|\zeta|=1/r$. Its zeros with $|\zeta|<1/r$ correspond exactly to the solutions $g(z)=p$ with $|z|>r$. There is at most one solution. If it exists, the derivative at its corresponding zero is $-g'(1/\zeta)/\zeta\ne0$, so it is simple.

On the positive circle $\zeta=r^{-1}e^{it}$ the factor $\zeta$ has winding $1$ about zero and $g(1/\zeta)-p=\gamma_r(-t)-p$ traverses the shifted curve in reverse, using its periodic parametrization. Additivity of winding follows by the logarithmic derivative of a product. The [disk argument principle](04-rouche-boundary-perturbation.md#the-argument-principle-on-a-disk) therefore gives
$$
1-\operatorname{ind}(\gamma_r,p)
=\begin{cases}
1 & p\in g(\{z:|z|>r\}),\\
0 & p\notin g(\{z:|z|>r\}).
\end{cases}
$$
The image of the strict exterior misses the trace by injectivity. The index formula identifies it with the unbounded component and gives index $1$ on the bounded component. This proves both assertions. $\square$

### The area integral

For a regular $C^1$ simple closed positively oriented curve $\gamma(t)=x(t)+iy(t)$, $0\le t\le 2\pi$, with bounded interior $U$,
$$
A(U)=\frac{1}{2i}\int_0^{2\pi}\overline{\gamma(t)}\,\gamma'(t)\,dt.
$$

**Proof.** In Green’s theorem use the differential form $(-y\,dx+x\,dy)/2$. Its curl is $1$, so its positive boundary integral is $A(U)$. In complex notation
$$
\overline{\gamma}\,d\gamma=\tfrac12 d|\gamma|^2+i(x\,dy-y\,dx).
$$
The exact differential integrates to zero around the closed curve, giving the formula. The trace has area zero. In fact a bound $M$ on $|\gamma'|$ puts the image of each subinterval of length $2\pi/N$ in a disk of radius $2\pi M/N$ centered at its initial image point. The total area of the covering disks tends to zero. Thus $A(\overline U)=A(U)$. $\square$

## The area theorem [Expository]

If $g\in\Sigma$ and $K=\mathbb C\setminus g(\{|z|>1\})$, then
$$
A(K)=\pi\left(1-\sum_{n=1}^\infty n|b_n|^2\right),
\qquad
\sum_{n=1}^\infty n|b_n|^2\le1.
$$
[Classical area theorem](../sources/SOURCES.md#ch04-koebe-quarter-sources)

**Proof.** Fix $r>1$ and take $1/r<\rho<1$. The power series $g(1/\zeta)-1/\zeta=b_0+\sum_{n\ge1}b_n\zeta^n$ is holomorphic on the disk after filling its value at zero. If $M_\rho$ is its maximum modulus on $|\zeta|=\rho$, the Cauchy coefficient estimate gives $|b_n|\le M_\rho\rho^{-n}$. This is the exterior Laurent expansion in the reciprocal coordinate. The circle coefficient formula and the Fourier calculation are the ones used in the book’s [Cauchy expansion](03-landau-window-criterion.md#from-complex-differentiability-to-a-power-series) and [weighted circle integrals](03-landau-window-criterion.md#weighted-circle-integrals-and-the-rectangle-theorem). On the fixed circle of radius $r$, the bounds $M_\rho(r\rho)^{-n}$ and $M_\rho n(r\rho)^{-n}$ are summable. Consequently the truncations
$$
\gamma_{r,N}(t)=r e^{it}+b_0+\sum_{n=1}^{N} b_n r^{-n}e^{-int}
$$
and their $t$-derivatives converge uniformly to $\gamma_r$ and $\gamma_r'$. For the derivative one can integrate the uniformly convergent derivative series from $0$ to $t$ and recover $\gamma_r(t)-\gamma_r(0)$.

Use the area formula on $\gamma_r$. Its integrand is the uniform limit of $\overline{\gamma_{r,N}}\gamma_{r,N}'$ by uniform convergence of both factors and their boundedness. For each finite truncation write $\gamma_{r,N}(t)=\sum_{j=-N}^1 c_j e^{ijt}$, where $c_1=r$, $c_0=b_0$ and $c_{-n}=b_n r^{-n}$. Then
$$
\begin{aligned}
\int_0^{2\pi}\overline{\gamma_{r,N}(t)}\,\gamma_{r,N}'(t)\,dt
&=\sum_{j,k=-N}^1 ik\,\overline{c_j}c_k\int_0^{2\pi} e^{i(k-j)t}\,dt\\
&=2\pi i\sum_{k=-N}^1 k|c_k|^2\\
&=2\pi i\left(r^2-\sum_{n=1}^{N}n|b_n|^2r^{-2n}\right).
\end{aligned}
$$
The mixed modes integrate to zero. The constant mode has derivative zero and the negative modes enter with a minus sign. Letting $N\to\infty$ and using $K_r=\overline{U_r}$ gives
$$
A(K_r)=\pi\left(r^2-\sum_{n\ge1}n|b_n|^2 r^{-2n}\right)\ge0.
$$
The finite truncations in this calculation are used only for their integrals. The Jordan curve and its area come from $g$.

For any fixed $N$, the nonnegative weighted sum up to $N$ is at most $r^2$. Letting $r\downarrow1$ in that finite inequality gives $\sum_{n=1}^N n|b_n|^2\le1$. Taking the supremum over $N$ proves the asserted convergent series bound. To identify the limiting area, let $r_j=1+1/j$ for $j\ge1$. The sets $K_{r_j}$ decrease to $K$, because the strict exteriors increase to $\{|z|>1\}$. The first $K_{r_1}$ is compact with finite area. Continuity of measure from above gives $A(K_{r_j})\to A(K)$. The series on these circles tends to $\sum_{n\ge1}n|b_n|^2$ by monotone convergence for nonnegative series. Also $r_j^2\to1$. This proves the area identity. Every curve used in the proof lies at a radius strictly greater than one. $\square$

## The quadratic coefficient [Expository]

For every $f\in\mathcal S$, one has $|a_2|\le2$. [Classical second-coefficient argument](../sources/SOURCES.md#ch04-koebe-quarter-sources)

**Proof.** Define $v(z)=f(z)/z$ away from zero and $v(0)=1$. It is holomorphic and zero-free on the disk, since $f(0)=0$ and injectivity prevents a second zero of $f$. The published [disk logarithm lemma](03-landau-window-criterion.md#a-normalized-holomorphic-logarithm-on-a-zero-free-disk) gives a holomorphic logarithm $L$ of $v$ with $L(0)=0$. Then $q=e^{L/2}$ is holomorphic, $q^2=v$, and $q(0)=1$. The local square-root calculation gives $2q'(0)=v'(0)=a_2$, by differentiating the square identity. [Local roots of holomorphic units](HOLOMORPHIC_SCALAR_RAMIFICATION_NORMAL_FORM_TEXTBOOK_EN.md#lemma-taking-a-root-of-a-holomorphic-unit-expository)

Set $h(z)=zq(z^2)$. This is odd and holomorphic with
$$
h(z)^2=f(z^2),\qquad h(z)=z+\tfrac12 a_2z^3+O(z^5).
$$
If $h(z)=h(w)$, squaring and using injectivity of $f$ gives $z^2=w^2$. Either $w=z$ or $w=-z$. In the second case oddness forces $h(z)=0$, so $z=0$ because $q$ is zero-free. Thus $h$ is univalent, with zero only at zero.

For $|\zeta|>1$ put $g(\zeta)=1/h(1/\zeta)$. Inversion in the argument and in the value preserves injectivity on these sets, and the denominator is nonzero. The identity
$$
g(\zeta)=\zeta\,\frac1{q(\zeta^{-2})}
=\zeta-\tfrac12 a_2\zeta^{-1}+O(\zeta^{-3})
$$
shows $g\in\Sigma$: the reciprocal of $q$ is holomorphic on the entire disk and its Taylor series gives the Laurent expansion throughout the exterior. The area theorem gives $|a_2/2|^2=|b_1|^2\le1$. This proves the bound from the first negative Laurent mode. $\square$

## Koebe’s one-quarter theorem [Expository]

For $f\in\mathcal S$, the image $f(\mathbb D)$ contains the open disk $B(0,1/4)$. The radius $1/4$ is best possible. [Classical statement and proof](../sources/SOURCES.md#ch04-koebe-quarter-sources)

**Proof.** Let $c$ be any value omitted by $f$. Then $c\ne0$, and the linear fractional map $T_c(u)=u/(1-u/c)$ is holomorphic and injective off its pole $c$. Injectivity follows by cross multiplication, which cancels the mixed term and leaves $u=v$. Thus $F=T_c\circ f$ is holomorphic and injective on $\mathbb D$. At zero, the expansion is
$$
F(z)=f(z)+\frac{f(z)^2}{c}+O(f(z)^3)
=z+(a_2+1/c)z^2+O(z^3).
$$
In particular $F\in\mathcal S$. Applying the quadratic coefficient bound to $f$ and to $F$ gives
$$
\frac1{|c|}=\bigl|(a_2+1/c)-a_2\bigr|
\le |a_2+1/c|+|a_2|\le 4.
$$
Every omitted point satisfies $|c|\ge1/4$, which proves the disk inclusion. The first worked example omits $-1/4$ and proves sharpness. In fact for $f=k$ and $c=-1/4$ the two coefficients in the inequality are $2$ and $-2$. $\square$

## Remarks

**The role of injectivity.** In the exterior it controls the winding and gives a regular Jordan boundary via local multiplicity one. In the disk it makes $f(z)/z$ zero-free and lets equality of squares in the odd transform recover the pair of candidate arguments. A nonzero derivative everywhere can coexist with failure of the covering bound. For a real $\lambda>4$ let
$$
f_\lambda(z)=\frac{e^{\lambda z}-1}{\lambda}.
$$
It is holomorphic with $f_\lambda(0)=0$, $f_\lambda'(0)=1$ and derivative $e^{\lambda z}\ne0$. The distinct points $\pi i/\lambda$ and $-\pi i/\lambda$ belong to the disk and have equal images. The value $-1/\lambda$ is omitted, with modulus less than $1/4$. Its quadratic coefficient is $\lambda/2>2$.

**The role of the two normalizations.** The zero value specifies the center and makes the division by $z$ holomorphic there. The unit derivative fixes the scale and gives the leading Laurent term $\zeta$ after oddification and inversion. In general, for a univalent $\phi:\mathbb D\to\mathbb C$, the local ramification theorem gives $\phi'(0)\ne0$. Apply the theorem to $(\phi-\phi(0))/\phi'(0)$ to obtain $B(\phi(0),|\phi'(0)|/4)\subset\phi(\mathbb D)$. Translation can move the image away from zero, as for $2+z$, and shrinking can reduce the radius even with center zero, as for $\epsilon z$ with $0<\epsilon<1/4$.

**Reading the normalized Riemann map.** If $F:\Omega\to\mathbb D$ is the published normalized map at $a$, write $d=F'(a)>0$. Its inverse has derivative $1/d$ at zero. The theorem gives $B(a,1/(4d))\subset\Omega$. Conversely, for any $B(a,R)\subset\Omega$, the map $z\mapsto F(a+Rz)$ is a disk self-map fixing zero. The [Schwarz lemma at zero](DISK_SCHWARZ_PICK_CONTRACTION_AND_RIGIDITY_TEXTBOOK_EN.md#the-schwarz-lemma-at-zero) gives $Rd\le1$. Thus $1/d$ is at most four times the distance to the complement and at least that distance. The published [Montel and Hurwitz companion](SCALAR_HOLOMORPHIC_MONTEL_NORMAL_FAMILIES_TEXTBOOK_EN.md) supplies the normal-family and zero-free limit inputs to the construction of $F$. The area estimate applies to individual univalent maps.

**Boundary values.** For a bounded Jordan image, the [boundary companion](CARATHEODORY_JORDAN_BOUNDARY_TEXTBOOK_EN.md) uses length and area to find short image crosscuts, then proves continuous and bijective boundary correspondence.

**The actual P13 consumers [Lean, read].** Each of the two declarations named `G_differentiableOn` applies the summable-majorant theorem to the terms of its specified Abel sum $G$ on $\Re s>0$. The alternating branch uses the ball about $s_0$ of radius $1$ and the character branch uses the ball about zero of radius $|s_0|+1$. Both impose $\Re s>\Re s_0/2$ and bound the terms for $n\ge1$ by $B(|s_0|+1)n^{-1-\Re s_0/2}$. The two `LFunction_eq_G` declarations propagate the equality germ at $s=2$ to the half-plane. These equalities feed the alternating tail at $2N$, the character tail at $N$ at the given modulus, and the near-one estimate followed by the Cauchy derivative bound at radius $1/(2\log(3q))$. The area inequality, quadratic coefficient bound and covering radius supply no additional input to those budgets. [Chapter 4, local derivative limit](04-auxiliary-prime-pairs-and-host-fields.md#p13-derivative-limit) · [Chapter 4, analytic identity](04-auxiliary-prime-pairs-and-host-fields.md#p13-analytic-identity) · [Pinned source map](../sources/SOURCES.md#ch04-koebe-quarter-sources)
