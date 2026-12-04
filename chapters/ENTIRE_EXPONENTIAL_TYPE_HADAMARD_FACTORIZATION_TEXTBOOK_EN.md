# Hadamard factorization for entire functions of exponential type

## Motivation

The [canonical-product companion](COMPLEX_PLANE_CANONICAL_PRODUCTS_TEXTBOOK_EN.md) constructs an entire function with a prescribed discrete zero divisor. After fixing such a product for the divisor of an entire function $f$, the remaining factor is $e^H$ for an entire $H$. How much can a global growth bound tell us about $H$?

For a non-identically-zero entire function satisfying $|f(z)|\le A e^{B|z|}$, the answer is particularly concrete. The same elementary factor $E_1(w)=(1-w)e^w$ works at every noncentral zero, and $H(z)=az+b$. [Jensen’s formula](DISK_JENSEN_FORMULA_AND_ZERO_COUNT_TEXTBOOK_EN.md) gives a linear bound on the number of factors inside a disk. That bound also lets us find arbitrarily large circles on which the product is bounded away from zero in a quantitative sense. The product can be small there, but its negative log modulus grows more slowly than the square of the radius. This is enough to determine the degree of $H$.

For entire functions with square-integrable real restrictions, an upper bound on exponential type also controls inverse Fourier support. The proof uses the real-axis norm and a contour shift. [The real-line L² Paley–Wiener theorem](REAL_LINE_L2_PALEY_WIENER_TEXTBOOK_EN.md)

## Two hand calculations [Expository]

### A finite divisor with a double center zero

Put $\lambda=1+i$ and take
$$
f(z)=5e^{2+\lambda z}z^2(1-z/2)^2(1+z/3).
$$
Its zeros are $0,2,-3$ with orders $2,2,1$. If $r=|z|$, the polynomial part including the scalar $5$ is bounded by $5(1+r)^5\le 5e^{5r}$. Also $|e^{2+\lambda z}|\le e^{2+|\lambda|r}$, so the growth hypothesis holds with $A=5e^2$ and $B=5+\sqrt 2$.

The three noncentral factors contribute the exponential correction $e^{z/2+z/2-z/3}=e^{2z/3}$. Thus
$$
\begin{aligned}
P(z)&=E_1(z/2)^2E_1(-z/3)
     =(1-z/2)^2(1+z/3)e^{2z/3},\\
f(z)&=z^2e^{(1/3+i)z+2+\log 5}P(z).
\end{aligned}
$$
Here the slope is $a=1/3+i$ and we may take $b=2+\log 5$. The center-normalized function $f(z)/z^2$ has value $5e^2$ and logarithmic derivative $1/3+i$ at zero. Each $E_1$ factor has value $1$ and derivative zero at the center.

Off the three zeros, direct differentiation of the original expression and differentiation of the canonical factors give
$$
\begin{aligned}
\frac{f'(z)}{f(z)}
&=(1+i)+\frac{2}{z}+\frac{2}{z-2}+\frac{1}{z+3}\\
&=(1/3+i)+\frac{2}{z}
  +2\left(\frac{1}{z-2}+\frac12\right)
  +\left(\frac{1}{z+3}-\frac13\right).
\end{aligned}
$$
The plain linear factors leave the constant $1+i$. The regularized terms carry the extra $2/3$, leaving $1/3+i$ outside their sum. The multiplicities appear as the residues $2,2,1$ in both calculations.

### Sine and the cancellation between opposite zeros

Take $f(z)=\sin(\pi z)$. The exponential expression for sine gives
$$
|\sin(\pi z)|\le \tfrac12\bigl(e^{\pi\operatorname{Im} z}
                          +e^{-\pi\operatorname{Im} z}\bigr)\le e^{\pi|z|}.
$$
The equation $e^{2\pi i z}=1$ gives precisely the integer zeros. At an integer $k$, the derivative is $\pi(-1)^k$, so every order is one. The noncentral inverse-square sum is $2\sum_{n\ge1}n^{-2}<\infty$.

Apply the factorization proved below. The factors at $n$ and $-n$ satisfy
$$
E_1(z/n)E_1(-z/n)=(1-z/n)(1+z/n)=1-z^2/n^2 .
$$
Pairing is permitted by absolute summability of the normalized log tails. The result is an even product $P$ with $P(0)=1$. The quotient $\sin(\pi z)/(zP(z))$ extends across all integers and is even, so its derivative at zero is zero. Its value at zero is $\pi$. As this quotient is $e^{az+b}$, we get $a=0$ and $e^b=\pi$. In particular,
$$
\sin(\pi z)=\pi z\prod_{n=1}^{\infty}(1-z^2/n^2).
$$

On a compact subset of $\mathbb C\setminus\mathbb Z$ contained in $|z|\le T$, each paired logarithmic derivative is $2z/(z^2-n^2)$. For $n>2T$ its modulus is at most $8T/(3n^2)$. Finite partial products and their derivatives converge locally uniformly by the holomorphic limit theorem, and the limiting product is nonzero off its zeros. Passing to logarithmic derivatives therefore gives
$$
\pi\cot(\pi z)=\frac1z+
   \sum_{n=1}^{\infty}\left(\frac{1}{z-n}+\frac{1}{z+n}\right),
   \qquad z\notin\mathbb Z.
$$
The regularizing constants $+1/n$ and $-1/n$ cancel within each pair. The constant from the linear exponent is zero, and the scalar $\pi$ in the product disappears upon logarithmic differentiation. The two fractions in each summand retain their pairing. [DLMF, equations 4.22.1 and 4.22.3](https://dlmf.nist.gov/4.22)

## Definitions and hypotheses

Here **exponential type** means that $f$ is entire and there are constants $A>0$ and $B\ge0$ such that $|f(z)|\le A e^{B|z|}$ for all $z\in\mathbb C$. Throughout, $f\not\equiv0$. Let $m=\operatorname{ord}_0(f)$, with $m=0$ if $f(0)\ne0$, and let $F$ be the entire function obtained by dividing out $z^m$. Thus $F(0)=f^{(m)}(0)/m!\ne0$.

List the nonzero zeros as $(z_n)$, repeating each point according to its order. The list may be empty or finite. Compact sets contain only finitely many entries by isolation of zeros and compactness. Set
$$
n(t)=\#\{n:|z_n|\le t\},\qquad P(z)=\prod_n E_1(z/z_n).
$$
We will obtain the summability needed for the displayed product. An empty product is $1$ and an empty sum is $0$. All real logarithms are natural.

## Lemmas

### Jensen gives a linear count and two sum bounds

For $t\ge1$ choose $R\in[2t,3t]$ on whose circle $f$ has no zeros. This is possible because only finitely many moduli in the interval must be avoided. Applying the published disk formula with the center order removed gives
$$
n(t)\log 2
\le \sum_{|z_n|<R}\log(R/|z_n|)
\le \log A+BR-m\log R-\log|F(0)|.
$$
Indeed, each zero of modulus at most $t$ contributes at least $\log 2$, and the boundary mean of $\log|f|$ is at most $\log A+BR$. It follows that there is a $C\ge1$ such that $n(t)\le Ct$ for all $t\ge1$. [Disk Jensen formula and the inner count](DISK_JENSEN_FORMULA_AND_ZERO_COUNT_TEXTBOOK_EN.md#the-disk-formula-and-the-inner-count)

For $u\ge1$ and $j\ge0$, the annulus $2^j u<|z_n|\le 2^{j+1}u$ contributes at most
$$
\frac{C\,2^{j+1}u}{(2^j u)^2}=\frac{2C}{2^j u}
$$
to the inverse-square sum. Summing the geometric series gives $\sum_{|z_n|>u}|z_n|^{-2}\le 4C/u$. There are only finitely many entries of modulus at most $1$, each nonzero, so $\sum_n|z_n|^{-2}<\infty$.

On the annulus $2^j<|z_n|\le 2^{j+1}$ the sum of $|z_n|^{-1}$ is at most $2C$. For $u>1$ at most $\lceil\log_2 u\rceil$ such annuli are needed to reach $u$. Adding the finite sum of $|z_n|^{-1}$ for $|z_n|\le1$ proves that, for a constant $C_1\ge0$,
$$
\sum_{|z_n|\le u}\frac{1}{|z_n|}\le C_1(1+\log u),\qquad u\ge1.
$$

### The product has a lower bound on arbitrarily large circles

By inverse-square summability, the fixed-order case of the published canonical-product construction gives the entire product $P$. Its convergence is locally uniform, its zeros are exactly the listed zeros with their orders, and $P(0)=1$. The normalized local log of $E_1$ is
$$
\ell(w)=-\sum_{k=2}^{\infty}\frac{w^k}{k},\qquad |w|<1 .
$$
In particular $|\ell(w)|\le 2|w|^2$ for $|w|\le1/2$, by comparison with the geometric tail. We use this bound for the log modulus of the far factors. [Canonical products for discrete zeros](COMPLEX_PLANE_CANONICAL_PRODUCTS_TEXTBOOK_EN.md)

Fix $\delta=1/(16C)$. For every $T\ge1$, discard from $[T,2T]$ the closed intervals of radius $\delta$ about the moduli $|z_n|\le4T$. The length discarded is at most $2\delta n(4T)\le T/2$. Choose a radius $r\in[T,2T]$ in the remainder. Then for every $|z|=r$ and every $|z_n|\le2r$,
$$
|z-z_n|\ge\bigl|r-|z_n|\bigr|>\delta .
$$
The other zeros have modulus greater than $2r$, so the entire circle is zero-free. Taking $T=2^j$ supplies radii tending to infinity.

Fix one of these radii. For the near factors, with $|z_n|\le 2r$,
$$
\log|E_1(z/z_n)|
 = \log\frac{|z-z_n|}{|z_n|}+\operatorname{Re}(z/z_n)
 \ge -\log(2r/\delta)-\frac{r}{|z_n|}.
$$
Their sum is bounded below by $-n(2r)\log(2r/\delta)-r C_1(1+\log(2r))$, which is bounded below by $-C_2 r(1+\log r)$ for some constant $C_2$. For the far factors, $|z_n|>2r$, the log-tail series is absolutely convergent and its real part is the log modulus of their product. Using the inverse-square tail at $u=2r$ gives
$$
\sum_{|z_n|>2r}\log |E_1(z/z_n)|
   \ge -2r^2\sum_{|z_n|>2r}|z_n|^{-2}\ge -4Cr.
$$
Thus the same constant $K>0$ can be chosen for every selected circle:
$$
\log|P(z)|\ge -K r(1+\log r) \qquad (|z|=r).
$$
Both estimates allow an empty near or far group.

### From an upper bound on the real part to a Taylor estimate

Let $H$ be holomorphic on a neighborhood of $|z|\le R$ and suppose $\operatorname{Re}H\le L$ on $|z|=R$. The maximum principle for harmonic functions extends the bound throughout the disk. Set $h=H-H(0)$ and take any $M>0$ with $M\ge L-\operatorname{Re} H(0)$. Then $\operatorname{Re}h\le M$ and $h(0)=0$.

The Borel–Carathéodory estimate in this normalization follows by applying Schwarz’s lemma on $|z|<R$ to $W=h/(2M-h)$. Its denominator has real part at least $M$. The identity
$$
|2M-h|^2-|h|^2=4M\bigl(M-\operatorname{Re}h\bigr)\ge0
$$
gives $|W|\le1$. Since $W(0)=0$, Schwarz’s lemma gives $|W(z)|\le|z|/R$. Hence $h=2MW/(1+W)$ and $|h(z)|\le2M|z|/(R-|z|)$ for $|z|<R$. In particular $|h|\le2M$ on $|z|=R/2$. Cauchy’s formula for the $k$-th Taylor coefficient, with $k\ge1$, now yields
$$
\left|\frac{H^{(k)}(0)}{k!}\right|
 =\left|\frac{1}{2\pi i}\int_{|z|=R/2}\frac{h(z)}{z^{k+1}}\,dz\right|
 \le \frac{2M}{(R/2)^k}.
$$

## Proof of the factorization [Expository]

**Theorem.** Under the stated exponential bound, there exist $a,b\in\mathbb C$ such that
$$
f(z)=z^m e^{az+b}\prod_n (1-z/z_n)e^{z/z_n}
     =z^m e^{az+b}\prod_n E_1(z/z_n)
     \qquad (z\in\mathbb C).
$$
The product converges locally uniformly and is independent of the ordering of the listed zeros.

*Proof.* The summability and the assertions about the product follow from the first two lemmas and the absolute convergence of the normalized log tails. At every nonzero listed zero, $F$ and $P$ have the same order, so their local factors of that order cancel. Thus $Q=F/P$ extends to a zero-free entire function. At $0$, $Q(0)=F(0)$ since $P(0)=1$.

Use the [entire quotient and logarithm argument](COMPLEX_PLANE_CANONICAL_PRODUCTS_TEXTBOOK_EN.md) to choose a single entire $H$ with $Q=e^H$. Equivalently, one may take the entire primitive of $Q'/Q$ that vanishes at zero, then add a complex logarithm of $Q(0)$. The primitive exists by integrating the entire Taylor series term by term, and the derivative of $Qe^{-H}$ is zero. Its value at zero is $1$. Fix this $H$ for all the selected radii.

On every selected circle of radius $r\ge1$,
$$
\begin{aligned}
\operatorname{Re} H(z)&=\log|Q(z)|\\
 &=\log|f(z)|-m\log r-\log|P(z)|\\
 &\le \log A+Br+K r(1+\log r).
\end{aligned}
$$
With $L_r$ denoting the last expression, the Taylor estimate applies with $R=r$ and $M_r=1+\max(0,L_r-\operatorname{Re}H(0))$. These numbers satisfy $M_r=O(r(1+\log r))$. For each fixed $k\ge2$,
$$
\left|\frac{H^{(k)}(0)}{k!}\right|
\le \frac{2M_r}{(r/2)^k}
=O\!\left(\frac{1+\log r}{r^{k-1}}\right)\longrightarrow 0
$$
along the selected radii. Thus every Taylor coefficient of degree at least two vanishes. The Taylor series of the entire $H$ gives $H(z)=H'(0)z+H(0)$ on the plane. Substituting in $F=QP$ and multiplying by $z^m$ proves the identity. The argument applies to a finite list and to the empty list, including $P=1$ when the only possible zero is at the center. $\square$

## Remarks

**Normalization and logarithmic derivatives.** Since $P(0)=1$ and the finite partial products have derivative zero at $0$, locally uniform convergence gives $P'(0)=0$. Therefore
$$
e^b=F(0),\qquad a=F'(0)/F(0).
$$
The slope and $e^b$ are unique, and the choices of $b$ differ by integer multiples of $2\pi i$. Away from the zeros of $f$,
$$
\frac{f'(z)}{f(z)}=a+\frac{m}{z}
 +\sum_n\left(\frac{1}{z-z_n}+\frac{1}{z_n}\right)
$$
with the center term omitted if $m=0$, including at $z=0$ in that case. For $|z|\le T$ and $|z_n|>2T$, the combined term equals $z/[z_n(z-z_n)]$ and has modulus at most $2T/|z_n|^2$. Thus the series converges absolutely and locally uniformly off the zeros, and the identity follows by taking limits of the finite-product logarithmic derivatives. Keeping the correction inside each summand is essential to this convergence proof.

**Why the growth bound enters.** For $f(z)=e^{z^2}$ the zero list is empty and $m=0$. On the positive real axis $|f(r)|=e^{r^2}$, which exceeds $A e^{Br}$ for sufficiently large $r$ for every fixed $A,B$. Its logarithmic derivative is $2z$, whereas a factorization with an affine exponent and empty zero list would have constant logarithmic derivative. The unrestricted canonical-product ambiguity permits its quadratic exponent.

**Chapter 3 and P5.** [Lean, read] The archive’s <code>poleData_abstract</code> takes a given entire function with nonzero value at $1$. Its call to <code>logDeriv_local</code> extracts the local logarithmic pole from the order of a zero. The finite family producer <code>poleData</code> supplies the specified Laplace transform and its pole data to <code>lemmaL</code>. The real-variable growth field there bounds the Riesz-sum input on a ray. The complex-analytic input to <code>poleData_abstract</code> is entire differentiability together with the value condition at $1$. The factorization here is independent classical background [Expository] and supplies no additional arithmetic premise to P5. The source record also traces a separate archive use of Borel–Carathéodory on a finite disk. [Chapter 3 §3.3.3](03-landau-window-criterion.md#333-abstract-laplace-pole-packages-poledata) · [Declaration and source map](../sources/SOURCES.md#ch03-hadamard-exponential-type-sources)

**Classical sources.** Jacques Hadamard’s 1893 memoir introduces genus using Weierstrass primary factors in §1, p. 171, then bounds a product on selected circles and controls the exponent in §§29–32, pp. 204–209. Alexander Kupers’s *Complex Analysis*, §14.1.1–2, pp. 90–93, gives a modern comparison for the lower-circle estimate and the coefficient step. Here the explicit exponential-type bound gives the linear Jensen count, and Borel–Carathéodory converts the resulting one-sided real-part bound into the ordinary Cauchy estimate. [Hadamard memoir](https://www.numdam.org/item/JMPA_1893_4_9__171_0/) · [Kupers, Chapter 14](https://www.utsc.utoronto.ca/people/kupers/wp-content/uploads/sites/50/2020/12/complex-analysis-2019.pdf)
