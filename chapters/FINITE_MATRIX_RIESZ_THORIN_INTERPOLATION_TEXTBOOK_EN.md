# Finite-matrix Riesz–Thorin interpolation

## Why endpoint estimates interpolate

A single matrix often admits two estimates for different reasons. Each entry of a normalized Fourier matrix is small, giving an estimate from the sum norm to the maximum norm. Its columns are orthonormal, giving a different estimate in the Euclidean norm. To combine these estimates, vary an input and a dual output test together and apply Hadamard's three-lines inequality to one scalar pairing. The interpolation parameter is affine in the **reciprocals** of the norm exponents. [Chapter 4 three-lines inequality](04-vertical-strip-phragmen-lindelof.md#two-different-boundary-bounds)

## Two matrices to keep in view

**Example 1. A rank-one matrix with complex phases.** Let $u=(1,i)$ and $v=(1,-i,1,-1)$ be column vectors. Put
$$
A=u\overline v^{\,\mathsf T}
 =\begin{pmatrix}1&i&1&-1\\ i&-1&i&-i\end{pmatrix}.
$$
The sum-to-maximum norm is $1$, by the largest matrix entry and a coordinate input. The Euclidean operator norm is $\sqrt8$, by Cauchy–Schwarz with equality at $v/2$. Equal interpolation weights predict $8^{1/4}$ from $\ell^{4/3}$ to $\ell^4$. We will compute the exact norm at every pair of exponents.

**Example 2. Start with two Fourier coordinates.** The normalized transform in dimension two is
$$
D_2=\frac{1}{\sqrt2}\begin{pmatrix}1&1\\1&-1\end{pmatrix}.
$$
The largest entry modulus is $2^{-1/2}$ and the columns are orthonormal. These give endpoint norms $2^{-1/2}$ from $\ell^1$ to $\ell^\infty$ and $1$ from $\ell^2$ to itself. The input $(1,0)$ gives $(1,1)/\sqrt2$, of $\ell^4$ norm $2^{-1/4}$. This is the geometric mean of the two constants, attained on an input of $\ell^{4/3}$ norm one.

## Norms, reciprocals and duality

Use counting measure. For $x\in\mathbb C^d$ and $1\le r<\infty$, let $\|x\|_r=(\sum_{k=1}^d|x_k|^r)^{1/r}$. Let $\|x\|_\infty=\max_{1\le k\le d}|x_k|$ and set $1/\infty=0$. The conjugate exponent $r'$ is specified by $1/r'=1-1/r$, so $1'=\infty$ and $\infty'=1$. The operator norm $\|A\|_{p\to q}$ is the supremum of $\|Ax\|_q$ over $\|x\|_p\le1$.

Use the Hermitian pairing $\langle a,b\rangle=\sum_k a_k\overline{b_k}$, linear in $a$. Write $B(a,w)=\sum_k a_k w_k$ for the bilinear pairing. Thus $B(a,\overline b)=\langle a,b\rangle$ and coordinatewise conjugation is an isometry in every $\ell^r$ norm.

**Dual norm lemma.** For $d\ge1$ and $1\le r\le\infty$,
$$
\|a\|_r=\max_{\|w\|_{r'}=1}|B(a,w)|.
$$

**Proof.** Hölder gives the upper bound, with the sum-times-maximum estimate when one exponent is infinite. For $a\ne0$, write $\sigma_k=a_k/|a_k|$ on its support. If $1<r<\infty$, take $w_k=\overline{\sigma_k}(|a_k|/\|a\|_r)^{r-1}$ on the support and zero elsewhere. The identity $(r-1)r'=r$ gives $\|w\|_{r'}=1$ and the sum is $\|a\|_r$. At $r=1$ use $w_k=\overline{\sigma_k}$ on the support and zero elsewhere. At $r=\infty$ use just one nonzero coordinate $w_k=\overline{\sigma_k}$ where $|a_k|=\|a\|_\infty$. For $a=0$ every unit test gives zero. $\square$

## Analytic test vectors

**Lemma.** Let $1\le r_0,r_1\le\infty$ and $0<\theta<1$. Set
$$
a(z)=(1-z)\frac1{r_0}+z\frac1{r_1},
\qquad \frac1r=a(\theta).
$$
For every unit vector $v$ of $\ell^r$ there is an entire vector $V(z)$ with $V(\theta)=v$ and $\|V(j+it)\|_{r_j}=1$ for $j=0,1$ and all real $t$. Each coordinate has modulus at most one throughout $0\le\Re z\le1$.

**Proof.** If $r<\infty$, set $\rho_k=|v_k|^r$ and $\sigma_k=v_k/|v_k|$ on the support of $v$. The positive weights $\rho_k$ sum to one. Define
$$
V_k(z)=
\begin{cases}
\sigma_k\exp(a(z)\log\rho_k),&v_k\ne0,\\
0,&v_k=0.
\end{cases}
$$
Here $\log\rho_k$ is a fixed real number and $a(z)$ is complex affine. Each coordinate is entire and $a(\theta)=1/r$ gives $V_k(\theta)=v_k$. For $z=s+it$ on the closed strip, the modulus on the support is $\rho_k^{(1-s)/r_0+s/r_1}\le1$. This real power computes the modulus. The entire coordinate uses $z$ inside the exponential.

On the line $j+it$, if $r_j<\infty$, the $r_j$-th powers of the moduli sum to $\sum_k\rho_k=1$. If $r_j=\infty$, the modulus is one on the nonempty support and zero elsewhere. Zero coordinates use the constant zero function on every line, so there is no $0^0$ or $\log 0$ to interpret. If $r=\infty$, positivity of both interpolation weights forces $r_0=r_1=\infty$. Use $V(z)=v$, whose maximum norm is one. $\square$

## The finite-matrix theorem

**Theorem (Riesz–Thorin).** Let $A$ be a complex $m\times n$ matrix. Suppose that for $j=0,1$, the exponents $p_j,q_j$ lie in $[1,\infty]$ and finite constants $M_j\ge0$ satisfy
$$
\|Ax\|_{q_j}\le M_j\|x\|_{p_j}\quad(x\in\mathbb C^n).
$$
For $0<\theta<1$, define $p,q$ by
$$
\frac1p=\frac{1-\theta}{p_0}+\frac{\theta}{p_1},
\qquad
\frac1q=\frac{1-\theta}{q_0}+\frac{\theta}{q_1}.
$$
Then $\|Ax\|_q\le M_0^{1-\theta}M_1^\theta\|x\|_p$ for every $x$.

**Proof.** For a zero-dimensional source or target the matrix map is zero, with the zero norm on the zero space. If either $M_j=0$, the corresponding endpoint inequality gives $Ax=0$ for every $x$. The asserted bound then holds with $0^t=0$ for $t>0$. A zero matrix also satisfies the conclusion with positive supplied endpoint constants. We may take positive dimensions and positive $M_j$.

Fix $x$ with $\|x\|_p=1$ and $y$ with $\|y\|_{q'}=1$. The definition of conjugate exponent gives
$$
\frac1{q'}=1-\frac1q=\frac{1-\theta}{q_0'}+\frac{\theta}{q_1'}.
$$
Apply the test-vector lemma to $x$ with exponents $p_0,p_1$ and to $\overline y$ with exponents $q_0',q_1'$. Denote the results by $X(z),W(z)$. In particular $X(\theta)=x$ and $W(\theta)=\overline y$.

Use the scalar function
$$
F(z)=B(AX(z),W(z))=\sum_{l=1}^m\sum_{k=1}^n A_{lk}X_k(z)W_l(z).
$$
The matrix entries are constant and both moving factors are entire. The conjugation of the output test is already in the initial data $\overline y$. Conjugating a moving holomorphic test inside a Hermitian pairing would generally introduce antiholomorphic dependence.

The coordinate estimate gives the whole-strip bound
$$
 |F(z)|\le\sum_{l=1}^m\sum_{k=1}^n |A_{lk}|
 \qquad(0\le\Re z\le1).
$$
It is finite and uniform in both signs of the height. On each boundary Hölder and the corresponding operator estimate give
$$
 |F(j+it)|
 \le \|AX(j+it)\|_{q_j}\|W(j+it)\|_{q_j'}
 \le M_j.
$$
These are bounds on the same $F$. Its entireness gives closed-strip continuity and open-strip holomorphy. The whole-strip bound supplies the bounded case of the previously proved three-lines inequality, with $c=B=0$ in the growth condition there. Applying that inequality at the real point $\theta$ gives
$$
 |\langle Ax,y\rangle|=|F(\theta)|\le M_0^{1-\theta}M_1^\theta.
$$
Take the maximum over unit $y$ by the dual norm lemma and the isometry of conjugation. This bounds $\|Ax\|_q$ for unit $x$. Rescale by $\|x\|_p$ for nonzero inputs, using linearity. The zero input has zero output. $\square$

## Exact norms in the examples

**Rank one.** For the displayed matrix $Ax=u\langle x,v\rangle$. Hölder gives the upper bound $\|u\|_q\|v\|_{p'}$. The input $x=v/4^{1/p}$ has unit $\ell^p$ norm and gives $|\langle x,v\rangle|=4^{1-1/p}$. This includes $p=\infty$ with $4^0=1$. Therefore
$$
 \|A\|_{p\to q}=\|u\|_q\|v\|_{p'}=2^{1/q}4^{1/p'}.
$$
The logarithm of the exact norm is affine in $1/p$ and $1/q$. Interpolation between any two exact endpoint norms is sharp for this matrix. At $p=4/3$, $q=4$, the norm is $2^{1/4}4^{1/4}=8^{1/4}$.

**Fourier matrices.** For $N\ge1$ put $\omega=e^{2\pi i/N}$ and use coordinates $0,\ldots,N-1$. With counting measure, the unitary normalization is
$$
 (D_Nx)_k=N^{-1/2}\sum_{l=0}^{N-1}\omega^{-kl}x_l.
$$
The triangle inequality gives $\|D_N x\|_\infty\le N^{-1/2}\|x\|_1$. The coordinate vector $\delta_0$ has input norm one and output entries $N^{-1/2}$, proving sharpness. For indices $l,h$, the inner product of column $l$ with column $h$ is $N^{-1}\sum_{k=0}^{N-1}\omega^{k(h-l)}$. It is one when $l=h$. Otherwise the geometric sum vanishes because its ratio differs from one and its $N$-th power is one. Expanding the squared Euclidean norm with these column products gives $\|D_Nx\|_2^2=\sum_l|x_l|^2$. Thus the second endpoint norm is one.

For $1<p<2$ put the $\ell^1\to\ell^\infty$ estimate at $0$ and the $\ell^2\to\ell^2$ estimate at $1$. Then $1/p=1-\theta/2$ and $1/q=\theta/2=1/p'$. Interpolation and the two endpoint calculations give
$$
 \|D_Nx\|_{p'}\le N^{1/2-1/p}\|x\|_p \qquad (1\le p\le2).
$$
Every coordinate vector $\delta_l$ has $\ell^p$ norm one and Fourier output of constant modulus $N^{-1/2}$. Its $\ell^{p'}$ norm is $N^{1/p'-1/2}$, including the maximum norm at $p=1$. This gives equality throughout the interval.

## What the assumptions do

**Dropping linearity.** Consider $T:\mathbb C^2\to\mathbb C$ given by $T(x)=\min(\|x\|_1,\tfrac32\|x\|_\infty)$, with nonnegative values viewed in $\mathbb C$. It satisfies the endpoint bounds for domain exponents $1,\infty$ with $M_0=1,M_1=3/2$. Set both target exponents to $2$, giving the absolute value on $\mathbb C$. At equal weights the proposed bound would be $|T(x)|\le\sqrt{3/2}\|x\|_2$. At $x=(1,1/2)$ the squared left side is $9/4$ and the squared right side is $15/8$. This continuous map is nonlinear since $T(-x)=T(x)>0$ for nonzero $x$.

**Averaging the exponents themselves.** For the row $S=(1,1)$ with scalar output, its exact norm on $\ell^r$ is $2^{1-1/r}$ by duality, attained on constant vectors. Choose input exponents $1,3$ and equal weights. The endpoint constants are $1,2^{2/3}$ with geometric mean $2^{1/3}$. Averaging the exponents arithmetically would predict this bound at $r=2$, where the exact norm is $\sqrt2>2^{1/3}$. Averaging reciprocals gives $r=3/2$, where the exact norm is $2^{1/3}$.

## Notes on the Chapter 4 interface

In A2, `GlobalTheory.HeckeLOneBound.norm_heckeL_one_le` takes the completed witness $\Lambda_c$ and its own whole-strip bound at line 115. It specializes that bound at line 157 to $[-1/2,3/2]$ in real part and applies `GlobalTheory.HeckeLOneBound.pl_strip` at line 159 to evaluate $\Lambda_c$ at $1$, with a common bound on both lines. The wrapper calls Mathlib's `PhragmenLindelof.vertical_strip` directly at line 54, choosing the zero growth parameters. The archive uses this equal-boundary scalar call. The matrix theorem is a classical companion to the three-lines inequality. [Lean, read] [Archive call and strip proof](04-vertical-strip-phragmen-lindelof.md#where-the-archive-uses-the-theorem)

The classical result is credited to Marcel Riesz and G. Olof Thorin, with the complex-analytic proof due to Thorin. The book supplies the finite-dimensional proof and worked calculations. The Lean location of the matrix theorem in the searched versions is [Open]. [Declaration and literature register](../sources/SOURCES.md#ch04-riesz-thorin-sources)
