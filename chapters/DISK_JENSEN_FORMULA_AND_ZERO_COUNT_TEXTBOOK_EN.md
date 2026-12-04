# Jensen’s formula on a disk and counting zeros with multiplicity

## Motivation

A holomorphic function with no zeros near a closed disk has a logarithmic modulus whose average on the circle equals its value at the center. Each zero of order $k$ at distance $s$, with $0<s<R$, adds $k\log(R/s)$ to the mean on the circle of radius $R$. A zero at the center must be handled first by removing its power of $z$ and using the first nonzero Taylor coefficient. The resulting identity gives the circle-mean background for the reflected-factor count in [Chapter 17, §17.4.12](17-behrends-sphere-lemma-and-host-geometry.md#17412-producing-the-finite-local-zero-formula).

## Two hand calculations [Expository]

**A polynomial with a double center zero.** Take $R=2$ and
$$
f(z)=3z^2(z-1)^3(z+4).
$$
The zeros are $0,1,-4$ of orders $2,3,1$. No zero lies on the circle. On $z=2e^{it}$ the factor $z^2$ supplies $2\log 2$ at every angle. The other factors give
$$
\begin{aligned}
\log|2e^{it}-1|&=\log 2+\log|1-\tfrac12 e^{-it}|,\\
\log|2e^{it}+4|&=\log 4+\log|1+\tfrac12 e^{it}|.
\end{aligned}
$$
Each angular logarithm is the real part of $-\sum_{n\ge1}w^n/n$ with $w=\tfrac12 e^{-it}$ or $w=-\tfrac12 e^{it}$. The series is uniformly absolutely convergent, and every term integrates to zero over a period. Including the factor $3$ and the cube at $1$, the boundary mean is
$$
\log3+2\log2+3\log2+\log4=\log384.
$$
After removing the center power, $g(z)=3(z-1)^3(z+4)$ has $g(0)=-12$. The center term is $2\log2$ and the other interior zero contributes $3\log(2/1)$. The right side of Jensen’s formula is $\log12+2\log2+3\log2=\log384$. The root $-4$ enters through $g(0)$, whose modulus includes its distance $4$. The closed inner disk of radius $1$ contains five zeros counted with multiplicity. Its three noncentral occurrences each contribute exactly $\log2$.

**An exponential times a polynomial.** Take $R=3$ and
$$
F(z)=e^{2+(1+i)z}(z+1)^2(z-2)(z-6).
$$
The orders at $-1,2,6$ are $2,1,1$. The center is nonzero and all three roots avoid the circle. At $z=3e^{it}$ the exponential contributes $2+3\cos t-3\sin t$ to $\log|F(z)|$, whose mean is $2$ since the integrals of cosine and sine vanish. On this circle the three linear terms give
$$
\begin{aligned}
\log|z+1|&=\log3+\log|1+\tfrac13 e^{-it}|,\\
\log|z-2|&=\log3+\log|1-\tfrac23 e^{-it}|,\\
\log|z-6|&=\log6+\log|1-\tfrac12 e^{it}|.
\end{aligned}
$$
The angular terms average to zero by the same uniformly absolutely convergent series. The boundary mean is $2+2\log3+\log3+\log6=2+\log162$. Since $F(0)=12e^2$ and $m=0$, the formula gives
$$
\log|F(0)|+2\log(3/1)+\log(3/2)=2+\log162 .
$$
The exponential raises both the boundary mean and the center term by $2$. The weight $2\log3$ is from the double root at $-1$, $\log(3/2)$ is from the simple root at $2$, and the modulus $6$ of the outside root enters the center term. At inner radius $1$ the count is $2$. Using the mean in the count bound below gives $2+\log(3/2)/\log3$, whose integer part is $2$.

## Definitions and hypotheses

Let $R>0$. Let $f$ be holomorphic on an open neighborhood of the closed disk $\overline D_R=\{z:|z|\le R\}$, non-identically zero on its component containing the disk, and nonzero on $|z|=R$. Compactness lets us restrict to a slightly larger open disk. The **order** $\operatorname{ord}_a(f)$ is the least Taylor index with a nonzero coefficient. Equivalently, it is the unique nonnegative integer $k$ with $f(z)=(z-a)^k u(z)$ locally for a holomorphic $u$ with $u(a)\ne0$. It is zero at a nonzero value of $f$ and positive at a zero, where it is the multiplicity.

Write $m=\operatorname{ord}_0(f)$ and $f=z^m g$. This defines $g$ by division off $0$ and by the Taylor expansion at $0$, with $g(0)=f^{(m)}(0)/m!\ne0$. At $a\ne0$, the factor $z^m$ is nonzero and hence $\operatorname{ord}_a(g)=\operatorname{ord}_a(f)$. Put $Z_R=\{a:0<|a|<R,\ f(a)=0\}$, a set of distinct points, and $k_a=\operatorname{ord}_a(f)$ for $a\in Z_R$. The circle mean is
$$
J_R(f)=\frac{1}{2\pi}\int_0^{2\pi}\log|f(Re^{it})|\,dt .
$$
The real logarithm is natural. The circle integrand is continuous under the boundary hypothesis. For $0<r<R$, let $N_f(r)=\sum_{|a|\le r,\ f(a)=0}\operatorname{ord}_a(f)$ be the count on the closed inner disk.

## Lemmas

**Finite extraction.** The identity theorem on the larger disk excludes infinite order. Infinitely many distinct zeros in the closed disk would have a limit point there by compactness, again contradicting the identity theorem. The finite stripping lemma of §17.4.12 [Lean, read] now applies to $g$ and $Z_R$ with the original orders. It gives
$$
g(z)=q(z)\prod_{a\in Z_R}(z-a)^{k_a}
$$
with $q$ holomorphic and nonzero at the extracted points. At any other point of $\overline D_R$ a zero of $q$ would be a zero of $g$. The resulting $q$ is zero-free on $\overline D_R$ and therefore on a slightly larger open disk, by openness of its nonvanishing locus and compactness. [Chapter 17, Lemma 1](17-behrends-sphere-lemma-and-host-geometry.md#17412-producing-the-finite-local-zero-formula) · [Source record](../sources/SOURCES.md#ch03-disk-jensen-sources)

**One linear factor [Expository].** For $|a|\ne R$,
$$
\frac{1}{2\pi}\int_0^{2\pi}\log|Re^{it}-a|\,dt=
\begin{cases}
\log R & (|a|<R),\\
\log |a| & (|a|>R).
\end{cases}
$$
In the first case factor $Re^{it}-a=Re^{it}(1-(a/R)e^{-it})$. In the second factor $Re^{it}-a=-a(1-(R/a)e^{it})$. In either case the remaining factor is $1-w$ with $|w|\le\rho<1$ uniformly in $t$ and with $w$ a constant times $e^{it}$ or $e^{-it}$. The series $-\sum_{n\ge1}w^n/n$ vanishes at $0$ and exponentiates to $1-w$, as follows by differentiating the series and using its value at $0$. Its real part is $\log|1-w|$. Uniform absolute convergence by comparison with $\sum_{n\ge1}\rho^n/n$ permits termwise integration, and the integral of each nonconstant Fourier mode is zero. If $a=0$, the logarithm is constant on the circle. Raising a linear factor to a positive integer power multiplies its mean by that integer.

**The mean of the zero-free logarithm [Expository].** If $q$ is holomorphic and zero-free near $\overline D_R$, take the [normalized holomorphic logarithm](03-landau-window-criterion.md#a-normalized-holomorphic-logarithm-on-a-zero-free-disk) $H$ on a slightly larger disk. Then $H(0)=0$ and $q=q(0)e^H$, so $\log|q|=\log|q(0)|+\Re H$ is harmonic. Parametrizing Cauchy’s formula at the center by $z=Re^{it}$ gives
$$
H(0)=\frac{1}{2\pi i}\int_{|z|=R}\frac{H(z)}{z}\,dz
    =\frac{1}{2\pi}\int_0^{2\pi}H(Re^{it})\,dt .
$$
Taking real parts and adding $\log|q(0)|$ gives $J_R(q)=\log|q(0)|$. The larger disk ensures that the logarithm is defined on the circle of integration.

## The disk formula and the inner count

**Jensen’s formula [Expository].** Under the stated hypotheses,
$$
J_R(f)=\log|g(0)|+m\log R+
        \sum_{a\in Z_R} k_a\log\frac{R}{|a|}.
$$

*Proof.* Every factor in $f=z^m q\prod_{a\in Z_R}(z-a)^{k_a}$ has nonzero modulus on the circle. Take logarithms of moduli and integrate the finite sum of continuous functions. The center power contributes $m\log R$, the remaining powers contribute $\sum_{a\in Z_R}k_a\log R$, and $q$ contributes $\log|q(0)|$. Since $g(0)=q(0)\prod_{a\in Z_R}(-a)^{k_a}$, we have
$$
\log|q(0)|=\log|g(0)|-\sum_{a\in Z_R}k_a\log|a| .
$$
Substitution proves the formula. An empty product is $1$ and an empty sum is $0$. $\square$

**Counting on a closed inner disk [Expository].** Let $0<r<R$ and $M_R=\max_{|z|=R}|f(z)|$. Then
$$
\begin{aligned}
m \ \le\ N_f(r)
 &\le m+\frac{J_R(f)-\log|g(0)|-m\log R}{\log(R/r)}\\
 &\le m+\frac{\log\bigl(M_R/(R^m|g(0)|)\bigr)}{\log(R/r)} .
\end{aligned}
$$
Every zero with $0<|a|\le r$ has weight at least $\log(R/r)>0$, and the weights of all other zeros in $Z_R$ are nonnegative. Thus the weighted sum is at least $(N_f(r)-m)\log(R/r)$. The last inequality uses $J_R(f)\le\log M_R$ with $M_R>0$. It also holds with any larger $M$. For $f(0)\ne0$ the bound is $\log(M_R/|f(0)|)/\log(R/r)$. A zero at $|a|=r$ is included and meets the weight bound with equality.

## The reflected factors in Chapter 17

Use unit outer radius and write $\rho$ for the radius called $R$ in <code>LogDerivZeros.main</code>. For $0<\rho<1$ its counted set is $S=\{a:|a|\le\rho,\ f(a)=0\}$. It assumes $f(0)\ne0$ and $|f|\le M$ on the closed unit disk. Write $f=v\prod_{a\in S}(z-a)^{k_a}$. The archive uses $B=v\prod_{a\in S}(1-\overline a z)^{k_a}$. On $|z|=1$ we have $1-\overline a z=z\,\overline{(z-a)}$, so $|B|=|f|$. Also $B(0)=v(0)$, and maximum modulus gives $|B(0)|\le M$. These are the steps in the archive’s count [Lean, read]. In logarithmic terms they give
$$
N_f(\rho)\log(1/\rho)\ \le\
\sum_{a\in S}k_a\log(1/|a|)
=\log|B(0)|-\log|f(0)|
\ \le\ \log(M/|f(0)|).
$$
Only the selected zeros are removed, so zeros with $\rho<|a|\le1$ can remain in $B$. A zero on the unit circle is compatible with the modulus argument. Montgomery and Vaughan use this classical Jensen-type reflected-factor argument in Lemma 6.1, pp. 168–169. [Chapter 17, Lemma 2](17-behrends-sphere-lemma-and-host-geometry.md#17412-producing-the-finite-local-zero-formula) · [Montgomery–Vaughan](https://personal.science.psu.edu/rcv4/personal/Publications/MNTI/10.0_pp_168_198_The_Prime_Number_Theorem.pdf)

When the unit circle is zero-free, each reflected factor has mean log modulus zero there and value $1$ at the center. In fact, $1-\overline a z$ is zero-free near the closed unit disk for $|a|<1$. If all interior zeros are reflected, the resulting $B$ is zero-free near the closed disk, so $J_1(f)=J_1(B)=\log|B(0)|$. Reflecting only $S$ leaves $J_1(f)-\log|B(0)|$ equal to the sum of the weights of the unselected interior zeros. Both approaches then give the same upper budget $\log(M/|f(0)|)$ for the inner weights. For the logarithmic derivative and its remainder bound, see §17.4.12. In the related one-point declaration <code>logDeriv_eq_order_div_add_analytic</code>, the same finite order is the coefficient of $1/(z-a)$ on a punctured neighborhood. In the circle mean it multiplies $\log(R/|a|)$ for $a\ne0$. [Source record](../sources/SOURCES.md#ch03-disk-jensen-sources)

## Remarks on hypotheses and sources

- **The zero function.** For $f\equiv0$ there is no first nonzero Taylor coefficient, and the classical $\log|f|$ is undefined on the circle. The fixed Mathlib <code>analyticOrderAt</code> takes the value $\top$ for a zero germ. Its natural-valued conversion at $\top$ is a default value, so a finite-order hypothesis is needed when interpreting it as a multiplicity.
- **A boundary zero.** For $f(z)=z-R$, the angle $t=0$ gives zero modulus and the continuous-integrand argument breaks there. For a nonzero holomorphic function on a neighborhood, take radii $R_j\uparrow R$ avoiding all zero moduli. Eventually they contain every strictly interior root by finiteness on the closed disk. The right sides converge to the expression with those strictly interior roots and radius $R$. Identifying the limit with a boundary integral requires integrability of the boundary logarithm away from the finitely many singular angles and convergence of the integrals, for example via $L^1$ convergence of the angular logarithms. The algebraic limit by itself gives only a limit of interior circle means.
- **Formal correspondence.** This center-split proof is classical. The fixed Mathlib <code>JensenFormula.lean</code> proves a broader meromorphic formula using a finite divisor and the trailing coefficient. For the holomorphic germ here, the trailing coefficient is $g(0)$, including when $m>0$. The same Mathlib file proves an analytic specialization with nonzero center and a counting estimate. [Classical disk formula in Kupers, §12.2](https://www.utsc.utoronto.ca/people/kupers/wp-content/uploads/sites/50/2020/12/complex-analysis-2019.pdf#page=84) · [Source record](../sources/SOURCES.md#ch03-disk-jensen-sources)

The [Hadamard factorization for entire functions of exponential type](ENTIRE_EXPONENTIAL_TYPE_HADAMARD_FACTORIZATION_TEXTBOOK_EN.md) companion applies the inner count on expanding disks to control a genus-one product and its zero-free quotient.
