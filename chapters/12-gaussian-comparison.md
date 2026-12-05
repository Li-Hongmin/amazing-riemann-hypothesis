# Slepian and Sudakov–Fernique for finite Gaussian vectors

**Chapter 12 · P14 probability companion · [Expository]**

## Motivation

A list of one-dimensional normal laws gives every coordinate's mean and variance. It leaves open how often the coordinates are simultaneously small. That question depends on the off-diagonal covariances and determines the distribution of the maximum. An expected maximum admits a different comparison: a centered common Gaussian added to all coordinates changes every marginal variance while leaving both the pairwise differences and the expected maximum unchanged. The two comparisons below distinguish these effects. [Finite Gaussian laws and linear projections](12-cramer-wold.md)

## Examples

Write $\phi(z)=(2\pi)^{-1/2}e^{-z^2/2}$ for the standard normal density and $\Phi(u)=\int_{-\infty}^u\phi(z)\,dz$ for its distribution function.

**1. Two coordinates with varying correlation.** Let $G,H$ be independent standard normals. For $-1\le\rho\le1$, set $X^{(\rho)}=(G,\rho G+\sqrt{1-\rho^2}\,H)$. Both coordinates have mean zero and variance one, and their covariance is $\rho$. For $-1<\rho<1$, conditioning on $G=z$ gives
$$
\mathbb P\{\max_i X_i^{(\rho)}\le u\}
=\int_{-\infty}^u \phi(z)\,
\Phi\left(\frac{u-\rho z}{\sqrt{1-\rho^2}}\right)\,dz .
$$
At $\rho=0$ the answer is $\Phi(u)^2$. At $\rho=1$ the two coordinates agree and the answer is $\Phi(u)$. At $\rho=-1$ the maximum is $|G|$, with distribution function $0$ for $u<0$ and $2\Phi(u)-1$ for $u\ge0$. At $u=0$ these three probabilities, in order of increasing correlation, are $0,1/4,1/2$.

For any real $a,b$, $\max(a,b)=(a+b+|a-b|)/2$. The difference of the two coordinates here is centered normal with variance $2(1-\rho)$. Since $\mathbb E|G|=2\int_0^\infty z\phi(z)\,dz=2\phi(0)=\sqrt{2/\pi}$, the expected maximum is $\sqrt{(1-\rho)/\pi}$ throughout the closed correlation interval.

**2. Independent and completely correlated coordinates.** For $m\ge2$, let $I=(G_1,\dots,G_m)$ have independent standard normal coordinates and let $C=(G,\dots,G)$ for a standard normal $G$. The covariance diagonals equal one. Off the diagonal, $I$ has covariance zero and $C$ has covariance one. Independence gives $\mathbb P\{\max I_i\le u\}=\Phi(u)^m<\Phi(u)=\mathbb P\{\max C_i\le u\}$ at every finite $u$. The expected maximum of $C$ is zero. The maximum of $I$ has density $m\phi(u)\Phi(u)^{m-1}$. Its expectation is finite since $|\max I_i|\le\sum_i|G_i|$. Integration by parts using $u\phi(u)=-\phi'(u)$ gives
$$
\mathbb E\max I_i
=m\int_{\mathbb R}u\phi(u)\Phi(u)^{m-1}\,du
=m(m-1)\int_{\mathbb R}\phi(u)^2\Phi(u)^{m-2}\,du>0 .
$$
The boundary product $\phi(u)\Phi(u)^{m-1}$ tends to zero at both ends. The off-diagonal squared increments are $0$ for $C$ and $2$ for $I$, so the example also illustrates the expected-maximum comparison in that direction.

**3. Dropping control of the means.** Let $G,H$ be independent standard normals, $X=(G,H)$ and $Y=(G+2,H+2)$. The covariance matrices are both the identity, and every coordinate has variance one. At threshold $0$, the proposed Slepian conclusion would require $1/4=\Phi(0)^2\le\Phi(-2)^2$, which fails since $\Phi$ is strictly increasing. Equal means coordinate by coordinate would let us subtract the same mean vector from both sides and use shifted coordinate cutoffs.

**4. Dropping equality of coordinate variances.** For the same independent pair take $X=(G,H)$ and $Y=(2G,2H)$. Both vectors are centered, with equal off-diagonal covariance zero. The diagonal entries are ordered $1<4$. Their maximum distribution functions are $\Phi(u)^2$ and $\Phi(u/2)^2$. At $u=1$, the former is strictly larger, reversing the proposed Slepian inequality. At $u=-1$, it is strictly smaller. The squared increments for distinct coordinates are $2$ and $8$, and the expected maxima are $1/\sqrt{\pi}$ and $2/\sqrt{\pi}$ by Example 1 and scaling. This pair satisfies Sudakov–Fernique.

## Definitions and statements

Let $n\ge1$. A real Gaussian vector in $\mathbb R^n$ has the law of $b+AG$, where $b\in\mathbb R^n$, $A$ is a deterministic real matrix with $n$ rows, and $G$ has independent standard normal coordinates. We allow rank deficiency, including constant coordinates. The vector has mean $b$ and covariance $AA^{\mathsf T}$, since $\mathbb E G=0$ and $\mathbb E GG^{\mathsf T}=I$. Each scalar projection has characteristic function
$$
\mathbb E e^{\mathrm i v^{\mathsf T}(b+AG)}
=\exp\left(\mathrm i v^{\mathsf T}b-\tfrac12 v^{\mathsf T} AA^{\mathsf T}v\right).
$$
This follows by multiplying the scalar normal characteristic functions. Conversely, if all scalar projections are normal, their means and variances give the same characteristic function with $b$ the mean and $AA^{\mathsf T}$ replaced by the covariance matrix. This matrix is positive semidefinite and has a real symmetric square root. The displayed formula and uniqueness of the characteristic function give the linear-image law, including in the singular case. [Joint-law uniqueness](12-cramer-wold.md)

For a centered Gaussian vector $W$, write $\Sigma^W_{ij}=\mathbb E[W_iW_j]$, $M_W=\max_{1\le i\le n} W_i$, and
$$
d_W(i,j)^2=\mathbb E(W_i-W_j)^2
=\Sigma^W_{ii}+\Sigma^W_{jj}-2\Sigma^W_{ij}.
$$
The maximum is integrable by $|M_W|\le\sum_i|W_i|$.

**Slepian.** Let $X,Y$ be centered Gaussian vectors in $\mathbb R^n$. Assume $\Sigma^X_{ii}=\Sigma^Y_{ii}$ for every $i$ and $\Sigma^X_{ij}\le\Sigma^Y_{ij}$ for $i\ne j$. Then for every common threshold $u\in\mathbb R$,
$$
\mathbb P\{M_X\le u\}\le\mathbb P\{M_Y\le u\}.
$$

**Sudakov–Fernique.** Let $X,Y$ be centered Gaussian vectors in $\mathbb R^n$. Assume $d_X(i,j)^2\le d_Y(i,j)^2$ for every $i,j$. Then
$$
\mathbb E M_X\le\mathbb E M_Y .
$$
This hypothesis allows different coordinate variances.

## Lemma 1. Gaussian integration by parts

For a centered Gaussian $W$ and a bounded continuously differentiable $g:\mathbb R^n\to\mathbb R$ with bounded first partial derivatives,
$$
\mathbb E[W_i g(W)]
=\sum_{j=1}^n\Sigma^W_{ij}\,\mathbb E[\partial_j g(W)] .
$$

**Proof.** First let $G_1$ be standard normal and $h$ be a bounded $C^1$ function with bounded derivative. On $[-R,R]$, the identity $\phi'(z)=-z\phi(z)$ gives
$$
\int_{-R}^R z h(z)\phi(z)\,dz
=-[h(z)\phi(z)]_{-R}^R+\int_{-R}^R h'(z)\phi(z)\,dz .
$$
The boundary term tends to zero by boundedness of $h$ and the decay of $\phi$. Both integrands are absolutely integrable by the normal first absolute moment and the two bounds. Thus $\mathbb E[G_1 h(G_1)]=\mathbb E h'(G_1)$.

Represent $W$ by $AG$. Fix all standard normal coordinates except $G_k$ and apply the scalar identity to $g(AG)$. Its derivative in $G_k$ is $\sum_j A_{jk}\partial_j g(AG)$, uniformly bounded. Fubini applies to this derivative and to $G_k g(AG)$ by their integrable bounds. Multiplying the resulting equality by $A_{ik}$ and summing in $k$ gives the claimed coefficient $\sum_k A_{ik}A_{jk}=\Sigma^W_{ij}$. This argument uses the law of $G$ in its original coordinates and covers singular $AA^{\mathsf T}$. $\square$

## Lemma 2. Differentiating along a covariance segment

Take independent copies of the two centered Gaussian vectors. This is possible on the product of their laws, and all comparisons concern their individual laws. For $0\le t\le1$ put
$$
Z_t=\sqrt{1-t}\,X+\sqrt t\,Y,\qquad
\Sigma^{Z_t}=(1-t)\Sigma^X+t\Sigma^Y,\qquad
D=\Sigma^Y-\Sigma^X .
$$
The independent Gaussian linear-image representations give the Gaussian law of $Z_t$. The cross moments vanish by independence and centering, giving the covariance formula. For $f\in C^2(\mathbb R^n)$ with bounded first and second partial derivatives, $F(t)=\mathbb E f(Z_t)$ is continuous on $[0,1]$ and differentiable for $0<t<1$, with
$$
F'(t)=\frac12\sum_{i,j=1}^n D_{ij}\,\mathbb E[\partial_{ij}f(Z_t)] .
$$

**Proof.** Let $B$ bound the absolute values of the first partial derivatives. The line segment from $0$ to $z$ gives $|f(z)|\le |f(0)|+B\sum_i|z_i|$. Hence $|f(Z_t)|$ has the integrable bound $|f(0)|+B\sum_i(|X_i|+|Y_i|)$ uniformly on $[0,1]$. Samplewise continuity and dominated convergence give continuity at every point, including the endpoints.

On any closed interval $[a,b]\subset(0,1)$ the samplewise chain rule gives
$$
\frac{d}{dt} f(Z_t)=
\sum_i \partial_i f(Z_t)
\left(\frac{Y_i}{2\sqrt t}-\frac{X_i}{2\sqrt{1-t}}\right).
$$
The absolute value is bounded by $B\sum_i(|Y_i|/(2\sqrt a)+|X_i|/(2\sqrt{1-b}))$. At any interior point of this interval the same bound controls all sufficiently local difference quotients by the mean-value theorem. Their pointwise limit is the chain-rule expression. Dominated convergence therefore permits the derivative inside the expectation.

For the $X_i$ term fix $Y=y$ and apply Lemma 1 to $g(x)=\partial_i f(\sqrt{1-t}\,x+\sqrt t\,y)$. This is bounded, with bounded derivatives $\sqrt{1-t}\,\partial_{ij} f$. Integrating over $y$ gives
$$
\mathbb E[X_i\partial_i f(Z_t)]
=\sqrt{1-t}\sum_j\Sigma^X_{ij}\,\mathbb E[\partial_{ij}f(Z_t)].
$$
For the $Y_i$ term fix $X=x$ and use $g(y)=\partial_i f(\sqrt{1-t}\,x+\sqrt t\,y)$ instead. This gives
$$
\mathbb E[Y_i\partial_i f(Z_t)]
=\sqrt t\sum_j\Sigma^Y_{ij}\,\mathbb E[\partial_{ij}f(Z_t)].
$$
The absolute integrability for both conditionings follows from bounded derivatives and finite first moments. Substitution cancels the square roots and yields the stated formula. A derivative of fixed sign on $(0,1)$ orders the endpoints by continuity and the mean-value theorem. $\square$

## Proof of Slepian

For a smooth cutoff, take $r(s)=e^{-1/s}$ for $s>0$ and $r(s)=0$ for $s\le0$. Its derivatives on $s>0$ are polynomials in $1/s$ times $e^{-1/s}$, by repeated differentiation. These expressions and their quotients by $s$ tend to zero as $s\downarrow0$, so the extension has derivatives of every order vanishing at $0$. Set $\eta(s)=r(s)r(1-s)$, $c=\int_0^1\eta(s)\,ds>0$, and
$$
h(s)=c^{-1}\int_s^\infty\eta(v)\,dv .
$$
Then $h$ is smooth, nonincreasing, equal to $1$ for $s\le0$ and to $0$ for $s\ge1$, with values in $[0,1]$. For $\delta>0$ and the chosen threshold $u$, put $q(x)=h((x-u)/\delta)$ and $f_{\delta,u}(x)=\prod_{k=1}^n q(x_k)$. The cutoff is constant outside its transition interval and its derivatives are bounded. The product therefore satisfies Lemma 2. For $i\ne j$,
$$
\partial_{ij}f_{\delta,u}(x)
=q'(x_i)q'(x_j)\prod_{k\notin\{i,j\}}q(x_k)\ge0 ,
$$
where an empty product equals one. The diagonal terms in Lemma 2 have coefficient zero, and all remaining coefficients are nonnegative. Thus $F$ is nondecreasing for this test.

To pass through positive definite covariances, first fix the smoothing scale $\delta$. On a product space take independent standard Gaussian vectors $G,H$, independent of $X,Y$, and let $X^\varepsilon=X+\sqrt\varepsilon\,G$ and $Y^\varepsilon=Y+\sqrt\varepsilon\,H$. For $\varepsilon>0$ their covariances are $\Sigma^X+\varepsilon I$ and $\Sigma^Y+\varepsilon I$, both positive definite because the original matrices are positive semidefinite. Their covariance difference is still $D$. Apply the smooth-function comparison just proved to these vectors. With $\delta$ fixed, remove the noise by samplewise convergence and dominated convergence, using continuity and $0\le f_{\delta,u}\le1$. This also gives the smooth comparison for singular endpoint laws. Lemma 2 already permits those laws directly.

Now send $\delta\downarrow0$. A coordinate at or below $u$ has cutoff value $1$ for every $\delta$. A coordinate strictly above $u$ has cutoff value $0$ for every sufficiently small $\delta$. Therefore $f_{\delta,u}(x)\to\mathbf 1_{\{\max_i x_i\le u\}}$ for every $x$. Bounded convergence proves Slepian at all real $u$, including atoms. Indeed, when every coordinate has positive variance, $\{M_W=u\}$ lies in the finite union of the null events $\{W_i=u\}$. Zero-variance centered coordinates can produce a boundary atom at zero. For $W=0$, the closed probability at zero is $1$, whereas $\mathbb P\{M_{W+\sqrt\varepsilon\,G}\le0\}=2^{-n}$ for each $\varepsilon>0$. This is why the noise limit is taken at the smooth test before the closed-threshold limit. $\square$

## Proof of Sudakov–Fernique

For $\beta>0$ let
$$
L_\beta(x)=\frac1\beta\log\left(\sum_{i=1}^n e^{\beta x_i}\right),\qquad
p_i(x)=\frac{e^{\beta x_i}}{\sum_{k=1}^n e^{\beta x_k}} .
$$
The $p_i$ are nonnegative and sum to $1$. Direct differentiation of the logarithm gives $\partial_i L_\beta=p_i$. Differentiating the quotient defining $p_i$ in $x_j$ gives
$$
\partial_{ij}L_\beta=\beta\bigl(\mathbf 1_{\{i=j\}}p_i-p_ip_j\bigr).
$$
The gradient and Hessian entries are bounded for each fixed $\beta$. If $m=\max_i x_i$, the exponential sum is between $e^{\beta m}$ and $n e^{\beta m}$. Consequently,
$$
0\le L_\beta(x)-\max_i x_i\le\frac{\log n}{\beta}.
$$

Apply Lemma 2. Writing $p_i=p_i(Z_t)$ and using $\sum_jp_j=1$ and symmetry of the sum, we obtain
$$
\begin{aligned}
\frac{d}{dt}\mathbb E L_\beta(Z_t)
&=\frac{\beta}{2}\mathbb E\left[\sum_i D_{ii}p_i-\sum_{i,j}D_{ij}p_ip_j\right]\\
&=\frac{\beta}{4}\mathbb E\sum_{i,j}p_ip_j(D_{ii}+D_{jj}-2D_{ij})\\
&=\frac{\beta}{4}\mathbb E\sum_{i,j}p_ip_j\bigl(d_Y(i,j)^2-d_X(i,j)^2\bigr)\ge0 .
\end{aligned}
$$
In the second line, each diagonal term has been distributed over the weights of the other index, and the two equivalent sums have been averaged. The increment hypothesis gives the sign. This yields $\mathbb E L_\beta(X)\le\mathbb E L_\beta(Y)$. The deterministic error bound sends each expectation to its expected maximum as $\beta\to\infty$. Singular covariance is allowed by Lemmas 1 and 2. With the same diagonal noise added to both covariance matrices, each squared increment for $i\ne j$ increases by $2\varepsilon$, preserving their order. The expected maxima then converge by $|M_{X^\varepsilon}-M_X|\le\sqrt\varepsilon\sum_i|G_i|$ and the identical bound using $H$ for $Y$. $\square$

## Remarks

- Under Slepian's equal-diagonal assumption, $\Sigma^X_{ij}\le\Sigma^Y_{ij}$ gives $d_Y(i,j)^2\le d_X(i,j)^2$. Sudakov–Fernique applied with the roles reversed then gives $\mathbb E M_Y\le\mathbb E M_X$, in agreement with the distribution comparison.
- Adding a centered Gaussian scalar $V$ independent of a centered Gaussian vector $W$ gives the centered Gaussian vector with coordinates $W_i+V$. Every variance increases by $\operatorname{Var}(V)$, each squared increment stays unchanged, and $M_{W+V\mathbf 1}=M_W+V$. Thus the expected maxima agree. The Hessian calculation explains why this is visible to Sudakov–Fernique.
- The published Hanson–Wright companion uses a Gaussian linear image in the analysis of a quadratic form. Here the statistic is a coordinate maximum. The Slepian name in this companion refers to the Gaussian barrier comparison. This chapter proves the finite-vector statements as classical probability background for P14. The parent chapter's arithmetic argument uses its own supplies, and neither comparison is a deep arithmetic input. [Hanson–Wright](12-hanson-wright.md) · [Chapter 12](12-galois-representations-and-local-langlands.md#gaussian-comparison-probability-companion) · [Sources and fixed-pin reading](../sources/SOURCES.md#ch12-gaussian-comparison-sources)
