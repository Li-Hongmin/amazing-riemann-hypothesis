# Bernstein’s derivative inequalities for entire functions of exponential type

[Expository]

## Motivation

Differentiating a pure oscillation of angular frequency $A$ multiplies its amplitude by $A$. A sum of oscillations can exhibit cancellation on the real axis, so estimating each summand separately does not give a bound in terms of the size of the sum. Bernstein’s inequality gives the same factor $A$ for the entire function, measured in the uniform norm, and the same factor for the square-integrable bandlimited class. The proofs explain why the bound is attained in one space and approached in the other.

The [Paley–Wiener companion](REAL_LINE_L2_PALEY_WIENER_TEXTBOOK_EN.md#definitions-and-theorem) identifies the square-integrable class by frequency support. The [sampling companion](WHITTAKER_SHANNON_SAMPLING_TEXTBOOK_EN.md) treats recovery and aliasing on a lattice. Here a different identity gives a derivative at a point from values on a translated half-step lattice. [Hadamard factorization at exponential type](ENTIRE_EXPONENTIAL_TYPE_HADAMARD_FACTORIZATION_TEXTBOOK_EN.md)

## Two examples

### The centered sinc

Let $A>0$ and $t_A=A/(2\pi)$. Write $s_A(z)=\operatorname{sinc}(2t_A z)=\sin(Az)/(Az)$, with $s_A(0)=1$, using the sinc formula already established in the Paley–Wiener companion. Its real-axis supremum is one by $|\sin u|\le |u|$ and the value at zero. For $x\ne0$ the quotient rule gives
$$
s_A'(x)=\frac{Ax\cos(Ax)-\sin(Ax)}{Ax^2}.
$$
The power series $s_A(z)=1-A^2z^2/6+O(z^4)$ gives $s_A'(0)=0$ and $s_A''(0)=-A^2/3$. In particular $s_A'(\pi/A)=-A/\pi$.

In the book’s Fourier sign convention the spectrum is $g=(2t_A)^{-1}\mathbf 1_{[-t_A,t_A]}$. The derivative calculation in the proof below gives
$$
\|s_A\|_2^2=\frac{1}{2t_A},\qquad
\frac{\|s_A^{(m)}\|_2^2}{\|s_A\|_2^2}
=\frac{(2\pi)^{2m}}{2t_A}\int_{-t_A}^{t_A}t^{2m}\,dt
=\frac{A^{2m}}{2m+1}.
$$
At first order the ratio of norms is $A/\sqrt{3}$. The spectrum occupies the full interval, and the squared derivative weights it by the square of the frequency. [Centered rectangle and sinc convention](REAL_LINE_L2_PALEY_WIENER_TEXTBOOK_EN.md#two-frequency-windows)

### A modulated sinc at the upper band edge

Take $0<d<t_A$ and $c=t_A-d/2$. Put $g_d(t)=d^{-1/2}\mathbf 1_{[t_A-d,t_A]}(t)$, so $\int |g_d|^2=1$. Substituting $t=c+u$ into its Fourier integral gives the translated rectangle transform.
$$
F_d(z)=\sqrt d\,e^{-2\pi i c z}\operatorname{sinc}(dz).
$$
This entire function has $\|F_d\|_\infty=\sqrt d$, attained at zero, because the modulation has modulus one on the real axis. Its first derivative there is $F_d'(0)=-2\pi i c\sqrt d$, since $\operatorname{sinc}'(0)=0$. Consequently $|F_d'(0)|/\|F_d\|_\infty=A-\pi d$.

For the energy norm, Plancherel gives $\|F_d\|_2=1$. The derivative norm is the average of the squared multiplier on this interval.
$$
\begin{aligned}
\|F_d^{(m)}\|_2^2
&=\frac{(2\pi)^{2m}}{d}\int_{t_A-d}^{t_A} t^{2m}\,dt\\
&=\frac{(2\pi)^{2m}}{(2m+1)d}
 \bigl(t_A^{2m+1}-(t_A-d)^{2m+1}\bigr).
\end{aligned}
$$
For $m=1$ this equals $(2\pi)^2(t_A^2-t_A d+d^2/3)=(2\pi)^2(c^2+d^2/12)$. For every $m\ge1$ the average is bounded below by $(2\pi)^{2m}(t_A-d)^{2m}$ and above by $A^{2m}$. Thus the norm ratio tends to $A^m$ as $d\downarrow0$. Each member of the family is square-integrable and has unit norm.

## Definitions and theorem

An entire function $F$ has **exponential type at most $A$**, where $A\ge0$, if for each $\epsilon>0$ some finite $C_\epsilon>0$ satisfies
$$
|F(z)|\le C_\epsilon e^{(A+\epsilon)|z|}\qquad(z\in\mathbb C).
$$
Let $B_A^\infty$ be the entire functions of this type whose real restrictions are bounded. Write $\|F\|_\infty=\sup_{x\in\mathbb R}|F(x)|$. Let $PW_A^2$ be the entire functions of this type whose real restrictions belong to $L^2(\mathbb R,dx)$, and put $\|F\|_2=\|F|_{\mathbb R}\|_{L^2}$. We use the entire representatives, which are unique because two continuous real traces that agree almost everywhere agree everywhere, and the identity theorem then applies.

The subscript $A$ in both classes is in **angular frequency units**. In the existing convention, $F(x)=\mathcal Fg(x)$ uses $e^{-2\pi ixt}$, so here $PW_A^2$ is the sampling companion’s $PW_{t_A}$ with $t_A=A/(2\pi)$. Its band is $[-t_A,t_A]$ and the spectrum $g$ is the Plancherel inverse with positive sign. [Paley–Wiener normalization](REAL_LINE_L2_PALEY_WIENER_TEXTBOOK_EN.md#definitions-and-theorem) · [Sampling normalization](WHITTAKER_SHANNON_SAMPLING_TEXTBOOK_EN.md)

**Bernstein’s theorem.** For every integer $m\ge1$, differentiation preserves both classes and satisfies
$$
\|F^{(m)}\|_\infty\le A^m\|F\|_\infty\quad(F\in B_A^\infty),
\qquad
\|F^{(m)}\|_2\le A^m\|F\|_2\quad(F\in PW_A^2).
$$
Here $F^{(m)}$ denotes the complex derivative of order $m$. On the real axis it is also the ordinary derivative of order $m$ of the restriction, by differentiating along real increments at each order. If $A>0$, the factor $A^m$ is optimal in both inequalities. If $A=0$, $B_0^\infty$ consists of constants and $PW_0^2=\{0\}$.

## Lemmas

### From radial type to a sharp vertical bound

If $F\in B_A^\infty$ and $M=\|F\|_\infty$, then
$$
 |F(x+iy)|\le M e^{A|y|}
 \qquad(x,y\in\mathbb R).
$$

**Proof.** If $M=0$, the identity theorem gives $F=0$. Otherwise fix $\beta>A$ and choose $\alpha$ strictly between $A$ and $\beta$. The type hypothesis gives $|F(z)|\le C e^{\alpha|z|}$. In the closed upper half-plane put $H(z)=e^{i\beta z}F(z)$. On the real axis $|H|\le M$, and on the positive imaginary axis $|H(iy)|\le C e^{-(\beta-\alpha)y}\le C$. Everywhere in the closed upper half-plane, $|H(z)|\le C e^{\alpha|z|}$.

To see why $H$ is bounded throughout, consider either upper quadrant with central angle $\theta_0$ equal to $\pi/4$ or $3\pi/4$. For $1<p<2$ use the branch of $(e^{-i\theta_0}z)^p$ whose argument is $p(\arg z-\theta_0)$, extending it continuously by zero at the vertex. Its real part is at least $b|z|^p$, where $b=\cos(p\pi/4)>0$. For $\eta>0$ multiply $H$ by $\exp(-\eta(e^{-i\theta_0}z)^p)$. The modulus on the bounding rays is at most $K=\max(M,C)$, and on the circular arc of radius $R$ it is at most $C e^{\alpha R-\eta bR^p}$. This is at most $K$ for all sufficiently large $R$. The maximum modulus principle on the quadrant cut by the circle gives the bound $K$ at every fixed interior point. The multiplier is holomorphic in the interior and continuous on the whole boundary, including the vertex. Letting $\eta\downarrow0$ gives $|H|\le K$ in both quadrants and hence throughout the closed upper half-plane.

To recover the boundary constant, fix $\delta>0$. The function $H(z)/(1-i\delta z)$ is holomorphic on the upper half-plane and continuous up to the real axis. Its modulus on the real axis is at most $M$. On the upper semicircle $|z|=R$, we have $|1-i\delta z|^2=1+2\delta\operatorname{Im}z+\delta^2 R^2$, so its modulus there is at most $K/(\delta R)$. Take arbitrarily large $R$ with $K/(\delta R)\le M$ and apply the maximum modulus principle. Let $\delta\downarrow0$ to get $|H(z)|\le M$. Thus $|F(x+iy)|\le M e^{\beta y}$ for $y\ge0$. Apply the same argument to $F(-z)$ for $y\le0$. The bound on both sides holds for every $\beta>A$, so taking $\beta\downarrow A$ at each fixed $z$ gives the stated estimate. At $A=0$ this also proves by Liouville’s theorem that $F$ is constant. $\square$

### The Riesz–Boas differentiation formula

Let $A>0$ and $u_k=(k+\tfrac12)\pi/A$ for $k\in\mathbb Z$. For $F\in B_A^\infty$ and real $x$,
$$
 F'(x)=\sum_{k\in\mathbb Z}\frac{(-1)^k}{A u_k^2}F(x+u_k),
 \qquad
 \sum_{k\in\mathbb Z}\frac{1}{A u_k^2}=A.
$$

**Proof.** Fix $x$ and write $G(z)=F(x+z)$. The vertical bound applies with the same $M$ to $G$. For a positive integer $N$ set $R=N\pi/A$ and integrate
$$
 Q(z)=\frac{G(z)}{z^2\cos(Az)}
$$
counterclockwise on the square with vertices $\pm R\pm iR$. The identity $|\cos(a+ib)|^2=\cos^2 a+\sinh^2 b$ shows that the only zeros of $\cos(Az)$ are the real nodes $u_k$. On a vertical side, $|\cos(Az)|=\cosh(A\operatorname{Im}z)\ge e^{A|\operatorname{Im}z|}/2$. On a horizontal side, $|\cos(Az)|\ge \sinh(AR)\ge e^{AR}/4$, since $AR\ge\pi$. Hence $|Q(z)|\le4M/R^2$ everywhere on the square boundary. The length $8R$ gives $|\int Q(z)\,dz|\le32M/R$, which tends to zero.

At $z=0$ the residue is $G'(0)$ because $1/\cos(Az)=1+O(z^2)$. The node $u_k$ is simple and $(\cos(Az))'|_{z=u_k}=-A(-1)^k$. Its residue is $-(-1)^k G(u_k)/(A u_k^2)$, including the value zero when the singularity is removable. Inside the square the nodes have indices $-N,\ldots,N-1$. The residue theorem yields
$$
 \frac{1}{2\pi i}\int_{\partial[-R,R]^2} Q(z)\,dz
 =G'(0)-\sum_{k=-N}^{N-1}\frac{(-1)^k}{A u_k^2}G(u_k),
$$
where the square is identified with its image in $\mathbb C$. The sum over all $k$ converges absolutely, uniformly for real $x$, by comparison with $\sum_k M/(A u_k^2)$. Sending $N$ to infinity gives the differentiation identity even for functions of type exactly $A$.

To evaluate the coefficient sum, apply this identity to $F(z)=\sin(Az)$ at $x=0$. This function belongs to $B_A^\infty$ by its exponential representation and real-axis bound. Its values at the nodes are $(-1)^k$, and $F'(0)=A$. All terms on the right therefore become positive and sum to $A$. The first-order contour is the odd-order contour at its lowest order in Butzer, Schmeisser and Stens. $\square$ [Classical references](../sources/SOURCES.md#ch03-bernstein-derivative-sources)

## Proof of Bernstein’s theorem

**Uniform norm.** Absolute values in the differentiation formula give $|F'(x)|\le M A$. To iterate, we also need $F'$ to have the original type. Cauchy’s formula on the radius-one circle around $z$ and the vertical bound give
$$
 |F'(z)|\le\max_{|w-z|=1}|F(w)|
 \le M e^{A(|\operatorname{Im}z|+1)}.
$$
This gives the radial type bound with exponent $A$, and $F'$ is entire. Thus $F'\in B_A^\infty$. Induction gives the bound and class membership for all $m\ge1$. The zero-type case follows from the vertical lemma. For $A>0$, both $e^{iAz}$ and $\sin(Az)$ have real norm one and derivative of order $m$ with real norm $A^m$. For the sine the derivative is $A^m\sin(Az+m\pi/2)$.

**Energy norm.** For $A>0$, Paley–Wiener gives
$$
 F(z)=\int_{-t_A}^{t_A}g(t)e^{-2\pi izt}\,dt,
 \qquad g\in L^2([-t_A,t_A]),\qquad \|F\|_2=\|g\|_2.
$$
Use the extension of $g$ by zero and note that $\|g\|_1\le\sqrt{2t_A}\|g\|_2$. For $|z|\le R$, the derivative of order $j$ of the integrand is bounded in modulus by $A^j e^{AR}|g(t)|$. Equivalently, the integrated exponential power series and each of its termwise derivatives converge absolutely and uniformly on compact disks, using the majorant series for $A^j e^{AR}\|g\|_1$. This permits differentiation through the integral at every finite order and gives the same band for $g_m(t)=(-2\pi it)^m g(t)$. Plancherel gives
$$
 \|F^{(m)}\|_2^2=\int_{-t_A}^{t_A}(2\pi |t|)^{2m}|g(t)|^2\,dt
 \le A^{2m}\|F\|_2^2.
$$
The representation of $F^{(m)}$ by $g_m$ places it in $PW_A^2$ and justifies the derivative norm calculations in both examples. If equality holds for $A>0$, the nonnegative integral of $(A^{2m}-(2\pi|t|)^{2m})|g(t)|^2$ is zero, so $g$ vanishes almost everywhere in the open interval. The two endpoints have measure zero, and hence $g=0$ as an $L^2$ class. The unit-norm modulated sinc family above proves the optimality of the constant. At $A=0$, the Paley–Wiener conclusion for the countable sequence of bands $[-1/n,1/n]$ forces the same inverse class to be supported in their intersection $\{0\}$, so the entire function is zero. $\square$

## Notes on scope

**The two classes.** For $A>0$, the integral representation gives $\|F\|_\infty\le\|g\|_1\le\sqrt{A/\pi}\|F\|_2$. In particular $PW_A^2=B_A^\infty\cap\{F:F|_{\mathbb R}\in L^2\}$. The inclusion is proper, as the constant function one shows for every $A\ge0$. For $A>0$ the uniform extremizers exhibited above are also outside $L^2$. The exponential has modulus one and the integral of $\sin^2(Ax)$ over each full period is $\pi/A$.

**Why both hypotheses matter.** The entire function $e^{iz^2}$ has real-axis norm one and $|(e^{ix^2})'|=2|x|$. On the ray $z=r e^{-i\pi/4}$ its modulus is $e^{r^2}$, exceeding every finite radial exponential rate. In the other direction, for $A>0$ the function $z e^{iAz}$ has type at most $A$ because $r e^{-\epsilon r}$ is bounded on $r\ge0$ for every $\epsilon>0$. Its real modulus is $|x|$ and its derivative on the real axis has modulus $\sqrt{1+A^2x^2}$. Thus a radial type bound alone does not even imply bounded derivatives. For type zero, the polynomial $z$ already has a nonzero derivative when the real-axis bound is dropped.

**Relation to Chapter 3.** The P5 archive’s growth bound applies to the Riesz-weighted input after real exponential substitution. Its positive-half-line Laplace integral and local pole package feed the Landau-window criterion. The disk Cauchy estimate there controls Taylor coefficients at a specified center. The theorem here concerns an entire function with a global type restriction and a real-line norm. It is classical background for comparing growth assumptions and for the derivative estimates in the finite-band setting. [The Laplace-pole package](03-landau-window-criterion.md#333-abstract-laplace-pole-packages-poledata) · [Classical references and fixed declaration map](../sources/SOURCES.md#ch03-bernstein-derivative-sources)
