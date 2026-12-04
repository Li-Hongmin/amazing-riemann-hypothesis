# Finite Blaschke products, model spaces and the compressed shift

[Expository] This companion works in the scalar Hardy space of the disk. We use the reproducing-vector convention of the [Hardy kernel companion](14-hardy-reproducing-kernel.md), the disk norm and multiplier identity from [finite Nevanlinna–Pick interpolation](14-finite-nevanlinna-pick-interpolation.md), and the definition of a model space from the [Beurling companion](14-beurling-shift-invariant-subspaces.md#definitions-and-statement).

## Motivation

Multiplication by a finite Blaschke product $B$ changes the Taylor coefficients but preserves the Hardy norm. Its range consists of the functions that vanish at the zeros of $B$ to the prescribed orders. The orthogonal complement therefore measures precisely the data that survive division by $B$. Compressing multiplication by $z$ to this complement amounts to multiplying the surviving data by the local coordinate and keeping only the specified Taylor coefficients.

The half-plane [Riesz projection](14-hardy-boundary-and-riesz-projections.md) separates positive and negative frequencies. Here we use the same Hilbert-space operation at a different stage. We project *within* disk $H^2$ onto the complement of the multiplier range. The disk norm uses normalized circle measure.

## First example

Let $B(z)=z^2$ and $f(z)=2-iz+3z^2$. The decomposition $f=(2-iz)+3z^2$ is orthogonal by coefficient support. The first summand records the value and first derivative at $0$. Multiplication by $z$ turns $2-iz$ into $2z-iz^2$, whose projection is $2z$. Thus the compressed shift sends $1$ to $z$ and $z$ to $0$. The repeated zero has given two dimensions, one for each Taylor coefficient.

## Definitions

Write $\mathbb D=\{z:|z|<1\}$, $\mathbb T=\{z:|z|=1\}$ and $dm(e^{it})=dt/(2\pi)$. The coefficient Hilbert space
$$
 H^2=\left\{f(z)=\sum_{\ell\ge0}f_\ell z^\ell:\ \sum_{\ell\ge0}|f_\ell|^2<\infty\right\}
$$
is identified with $\ell^2$ by its Taylor coefficients. The series converge locally uniformly by Cauchy–Schwarz. We take $\langle f,g\rangle=\sum_{\ell\ge0} f_\ell\overline{g_\ell}$, linear in the first slot, and $\langle Tf,g\rangle=\langle f,T^*g\rangle$. For all holomorphic $f$, the squared coefficient norm, possibly infinite, is $\sup_{0<r<1}\int_{\mathbb T}|f(r\zeta)|^2\,dm(\zeta)$. Indeed, on each circle the Taylor series converges uniformly and orthogonality gives $\sum_\ell |f_\ell|^2r^{2\ell}$, which increases to the coefficient sum.

For $a\in\mathbb D$ use
$$
 b_a(z)=\frac{z-a}{1-\overline a z},
 \qquad B(z)=\eta\prod_{j=1}^n b_{a_j}(z),\qquad |\eta|=1.
$$
The list $(a_1,\ldots,a_n)$ includes repetitions. In Chapter 3 the normalization at $a\ne0$ differs by the unit phase $-|a|/a$. All results about the range are independent of the overall phase. Define $M_Bf=Bf$, $K_B=H^2\ominus BH^2=(BH^2)^\perp$ and $S=M_z$. We write $P_K$ for the orthogonal projection onto a closed subspace $K$. [Blaschke factor and normalization](DISK_BLASCHKE_ZERO_SETS_TEXTBOOK_EN.md#definitions)

## Lemma 1. Isometry, closed range and removal of one zero

Multiplication by $B$ preserves the inner product and has closed range. For $a\in\mathbb D$,
$$
 b_aH^2=\{f\in H^2:f(a)=0\},\qquad
 K_{b_a}=\mathbb C k_a,\qquad k_w(z)=\frac{1}{1-\overline w z}.
$$

**Proof.** The denominators of the factors are nonzero on the closed disk. The identity
$$
 |1-\overline a z|^2-|z-a|^2=(1-|a|^2)(1-|z|^2)
$$
gives $|B|\le1$ on the disk and $|B|=1$ on $\mathbb T$. The radial norm formula gives bounded multiplication on all of $H^2$. If $p$ and $q$ are polynomials, $Bp$ and $Bq$ are holomorphic on a larger disk. Their coefficient pairings equal their circle integrals by uniform convergence on $\mathbb T$. Hence
$$
 \langle Bp,Bq\rangle=\int_{\mathbb T}|B|^2p\overline q\,dm=\langle p,q\rangle.
$$
Taylor truncations approximate both inputs in $H^2$. Passing to the limit with bounded multiplication gives $\langle Bf,Bg\rangle=\langle f,g\rangle$. In particular, a convergent sequence $Bf_j$ makes $f_j$ Cauchy and its limit is carried to the limit of $Bf_j$. This proves closedness. The same argument gives a closed image under $M_B$ of any closed subspace of $H^2$. Each orthogonal complement is closed as the intersection of kernels of the continuous inner-product functionals. These closed subspaces are complete.

Every $b_a h$ vanishes at $a$. Conversely, if $f(a)=0$, its Taylor expansion at $a$ removes the possible pole of $h=f/b_a$. Choose $|a|<r_0<1$. For $r_0\le r<1$ and $\zeta\in\mathbb T$, we have
$$
 |1/b_a(r\zeta)|\le \frac{1+|a|}{r_0-|a|}.
$$
The resulting bound on the radial $L^2$ norms of $h$ shows $h\in H^2$ by the coefficient norm formula and monotonicity. This holds for the zero function too. For the complement, the coefficients of $k_w$ are $\overline w^{\,\ell}$, so $f(w)=\langle f,k_w\rangle$ and $\|k_w\|^2=(1-|w|^2)^{-1}$. Thus $b_aH^2=(\mathbb C k_a)^\perp$. The line is closed and taking its double orthogonal complement recovers it. $\square$

## Lemma 2. Product splitting and the orthonormal basis

For finite products $B_1,B_2$,
$$
 K_{B_1B_2}=K_{B_1}\oplus B_1K_{B_2}.
$$
For the ordered factors of $B$, put $p_0=1$, $p_j=\prod_{\ell=1}^j b_{a_\ell}$ and $s_j=\sqrt{1-|a_j|^2}$. Then $\dim K_B=n$ and the Takenaka–Malmquist orthonormal basis is
$$
 e_j(z)=p_{j-1}(z)\,\frac{s_j}{1-\overline{a_j}z},\qquad 1\le j\le n.
$$

**Proof.** Split $H^2$ orthogonally as $K_{B_1}\oplus B_1H^2$. Multiplying $H^2=K_{B_2}\oplus B_2H^2$ by the isometry $M_{B_1}$ splits the second summand as $B_1K_{B_2}\oplus B_1B_2H^2$. Each of these is closed by Lemma 1. In the resulting three-term orthogonal sum, a vector is orthogonal to the last summand precisely when its last component vanishes. This proves the product formula and closedness of the displayed orthogonal sum.

Iterate the splitting for $p_1,\ldots,p_n$. At step $j$ the added line is $p_{j-1}K_{b_{a_j}}$. Its vector $e_j$ has norm one by Lemma 1 and is orthogonal to all preceding lines. The iteration exhausts $K_B$ since multiplication of the product by $\eta$ preserves its range. The argument uses one line at each occurrence of a factor, including repeat occurrences. For $n=0$, $B=\eta$ maps $H^2$ onto itself, so $K_B=\{0\}$ with empty basis. $\square$

## Lemma 3. The projected reproducing kernel

For $w\in\mathbb D$ the evaluation vector in $K_B$ is
$$
 k_w^B(z)=\frac{1-\overline{B(w)}B(z)}{1-\overline w z}.
$$

**Proof.** The reproducing vector in a closed subspace is $P_{K_B}k_w$, since the residual is orthogonal to the subspace. The isometry satisfies $M_B^*M_B=I$. The operator $M_BM_B^*$ gives the projection onto $BH^2$ because it takes values there and
$$
 \langle f-M_BM_B^*f,M_Bg\rangle
 =\langle M_B^*f-M_B^*M_BM_B^*f,g\rangle=0.
$$
The multiplier identity from Pick follows here by testing on arbitrary $f$.
$$
 \langle f,M_B^*k_w\rangle=B(w)f(w)
 =\langle f,\overline{B(w)}k_w\rangle.
$$
The last equality puts the conjugate into the second slot. Thus $P_{K_B}k_w=(I-M_BM_B^*)k_w=k_w-\overline{B(w)}B k_w$. Evaluating this vector at $z$ gives the formula. In the orthonormal basis, expansion of $P_{K_B}k_w$ also gives $k_w^B(z)=\sum_{j=1}^n e_j(z)\overline{e_j(w)}$. Both expressions give the zero kernel for a unimodular constant. $\square$

## Lemma 4. Repeated zeros and derivative evaluation

Let $\lambda_1,\ldots,\lambda_d$ be the distinct zeros of $B$ with multiplicities $m_1,\ldots,m_d$. For $a\in\mathbb D$ and $r\ge0$ define the Taylor coefficient functional $J_{a,r}f=f^{(r)}(a)/r!$. Then
$$
 d_{a,r}(z)=\frac{z^r}{(1-\overline a z)^{r+1}},
 \qquad J_{a,r}f=\langle f,d_{a,r}\rangle .
$$
The multiplier range is exactly the joint kernel of $J_{\lambda_i,r}$ for $0\le r<m_i$. The corresponding $n$ vectors $d_{\lambda_i,r}$ form a basis of $K_B$.

**Proof.** The coefficient of $z^\ell$ in $d_{a,r}$ for $\ell\ge r$ is $\binom{\ell}{r}\overline a^{\,\ell-r}$, and all earlier coefficients vanish. For $|a|<1$ the coefficients are square summable by geometric decay after the polynomial factor. At $a=0$ the vector is $z^r$. Taylor series can be differentiated termwise on compact subdisks, so pairing yields the stated evaluation. Cauchy–Schwarz proves boundedness of each functional.

At $\lambda_i$, the product is $(z-\lambda_i)^{m_i}$ times a holomorphic unit. Its multiples therefore have all the stated Taylor coefficients zero. Conversely, the vanishing coefficients give a holomorphic quotient through each zero by Taylor expansion. Remove the factors one at a time using Lemma 1 to keep the quotient in $H^2$. Each removal reduces the order requirement at that zero by one and preserves all the others because the factor is nonzero there. The remaining constant phase is immaterial. Thus the joint null space is precisely $BH^2$, also manifestly closed. The zero function satisfies the entire argument.

Let $L$ be the span of the indicated derivative vectors. It is closed by finite dimensionality and $L^\perp=BH^2$. Thus $L=K_B$. There are $\sum_i m_i=n$ vectors, and Lemma 2 already gives dimension $n$, so the vectors are independent. At each zero, $d_{\lambda_i,0}=k_{\lambda_i}=k_{\lambda_i}^B$. The other vectors encode new evaluations. Taking the ordinary kernel repeatedly at the same point would give the same vector every time. Equivalently, $J$ formed from the indicated functionals restricts to an isomorphism from $K_B$ to $\mathbb C^n$, since its kernel on $K_B$ is zero and both dimensions are $n$. For any Taylor data, its inverse gives the unique least-norm interpolant by orthogonal decomposition with $BH^2$. $\square$

## Theorem. Compression, adjoint and spectrum

Define $A=P_{K_B}S|_{K_B}$ as an operator on $K_B$. It is a contraction since the shift is isometric and the orthogonal projection is contractive. Then $A^*=S^*|_{K_B}$, and
$$
 A^* k_w^B=\overline w\, k_w^B-\overline{B(w)}\,S^*B
 \qquad (w\in\mathbb D).
$$
At the zero $\lambda_i$ the corresponding derivative vectors satisfy
$$
 A^*d_{\lambda_i,r}=\overline{\lambda_i}\,d_{\lambda_i,r}+d_{\lambda_i,r-1},
 \qquad 0\le r<m_i,\qquad d_{\lambda_i,-1}=0.
$$
For $n>0$ the spectrum of $A$ is $\{\lambda_1,\ldots,\lambda_d\}$, and that of $A^*$ consists of their conjugates. Each eigenvalue has algebraic multiplicity $m_i$ and geometric multiplicity one in its respective operator.

**Proof.** On coefficients, $S^*f(z)=(f(z)-f(0))/z$, with the value at $0$ given by the shifted series. If $g\in K_B$ and $h\in H^2$, then $\langle Bh,S^*g\rangle=\langle B(zh),g\rangle=0$. Thus $S^*g\in K_B$. For $f,g\in K_B$ we have $\langle Af,g\rangle=\langle Sf,g\rangle=\langle f,S^*g\rangle$, which identifies the adjoint. Also $S^*B\in K_B$ since $\langle Bh,S^*B\rangle=\langle B(zh),B\rangle=\langle zh,1\rangle=0$. The difference quotient gives
$$
 S^* k_w=\overline w k_w,\qquad
 S^*(B k_w)=\overline w Bk_w+S^*B
$$
using $k_w(0)=1$. Applying this to Lemma 3 gives the formula at a general point. In particular at a zero the kernel is an eigenvector with eigenvalue $\overline w$.

For the derivative vectors, pair $S^*d_{\lambda_i,r}$ against arbitrary $f\in H^2$. The coefficient of $(z-\lambda_i)^r$ in $zf$ is $\lambda_i J_{\lambda_i,r}f+J_{\lambda_i,r-1}f$ with the second term zero for $r=0$. Moving the scalar to the second slot conjugates it. This proves the chain equation. Alternatively, in the Taylor data coordinates $J$ of Lemma 4, $A$ induces multiplication by $z$ on the data because $Sf-Af\in BH^2$.

In the ordered derivative basis, each zero gives one block for $A^*$ with diagonal $\overline{\lambda_i}$ and ones immediately above it. These blocks account for the full dimension. Subtracting that diagonal scalar from its block sends each vector to its predecessor, so the eigenspace of that block is the first line. The other blocks are invertible after that subtraction. In an orthonormal basis the matrix of $A$ is the conjugate transpose of the matrix of $A^*$, which conjugates the roots of the characteristic polynomial and preserves the corresponding ranks of the shifted matrices. This yields the multiplicities for $A$. If $n=0$, the sole endomorphism of the zero space is its identity and is invertible there, so $A-\lambda I$ is invertible for every $\lambda$ and the spectrum is empty. $\square$

### Matrix in the orthonormal basis

Use rows for output coordinates and columns for input vectors. For any ordered basis $(v_j)$ we write $G_{ij}=\langle v_j,v_i\rangle$, so $c^*Gc=\|\sum_j c_jv_j\|^2$. The Gram matrix of $(e_j)$ is $I_n$. In this basis,
$$
 [A]_{ij}=\begin{cases}
 0,&i<j,\\
 a_j,&i=j,\\
 s_j s_i\displaystyle\prod_{j<\ell<i}(-\overline{a_\ell}),&i>j.
 \end{cases}
$$
Indeed $z e_j=a_j e_j+s_j p_j$, and $p_j$ lies in $p_jH^2$, orthogonal to $e_1,\ldots,e_j$. For $i>j$ cancel the common factor $p_j$ in the inner product by isometry. The remaining pairing is $\langle1,(\prod_{j<\ell<i} b_{a_\ell})s_i k_{a_i}\rangle$. It is the conjugate of the second vector's value at $0$, yielding the product with the stated bars. The matrix of $A^*$ in this orthonormal basis is $[A]^*$.

## Worked calculations

### All zeros at the origin

For $B=z^n$ with $n\ge1$, $p_j=z^j$, $s_j=1$ and the orthonormal basis is $(1,z,\ldots,z^{n-1})$. This is also the derivative basis $(d_{0,0},\ldots,d_{0,n-1})$. The Gram matrix is $I_n$ and
$$
 k_w^B(z)=\sum_{\ell=0}^{n-1}(\overline w z)^\ell,\qquad
 [A]_{ij}=\begin{cases}1&i=j+1,\\0&\text{otherwise}.\end{cases}
$$
Multiplying $z^{n-1}$ by $z$ gives $z^n\in BH^2$, hence the last column is zero. The transpose is the backward shift on this basis, with a single chain of length $n$ at zero. When $B$ is a unimodular constant, both matrices have size $0\times 0$ and the kernel and space are zero.

### Two distinct nonreal zeros

Take $a=i/2$, $b=(1+i)/2$ and $B=b_a b_b$. Then $s_a=\sqrt{3}/2$, $s_b=1/\sqrt{2}$. The orthonormal basis and the two Gram matrices are
$$
 \begin{aligned}
 e_1(z)&=\frac{\sqrt{3}/2}{1+iz/2},&
 e_2(z)&=\frac{(z-i/2)/\sqrt{2}}{(1+iz/2)(1-(1-i)z/2)},\\
 G_{(e_1,e_2)}&=I_2,&
 G_{(k_a,k_b)}&=\begin{pmatrix}
 4/3&(6+2i)/5\\
 (6-2i)/5&2
 \end{pmatrix}.
 \end{aligned}
$$
For the latter, $\langle k_b,k_a\rangle=k_b(a)=4/(3-i)$. Its determinant is $8/3-8/5=16/15$. Here $P_{K_B}b_a=s_b e_2$ by the product split, because $\langle 1,s_b k_b\rangle=s_b$. Thus $Ae_1=a e_1+s_a s_b e_2$. The remainder in $ze_2=b e_2+s_b B$ projects to zero. The resulting matrices are
$$
 [A]_{(e_1,e_2)}=\begin{pmatrix}i/2&0\\ \sqrt{6}/4&(1+i)/2\end{pmatrix},
 \qquad
 [A^*]_{(e_1,e_2)}=\begin{pmatrix}-i/2&\sqrt{6}/4\\ 0&(1-i)/2\end{pmatrix}.
$$
In $(k_a,k_b)$, the adjoint is diagonal with entries $\overline a,\overline b$.

### One repeated nonreal zero

Take $B=b_a^2$ where $a=i/2$. There are two basis vectors even though there is only one distinct zero. Here
$$
 e_1(z)=\frac{\sqrt3/2}{1+iz/2},\qquad
 e_2(z)=\frac{(\sqrt3/2)(z-i/2)}{(1+iz/2)^2},\qquad
 (d_{a,0},d_{a,1})=\left(\frac1{1+iz/2},\frac{z}{(1+iz/2)^2}\right).
$$
The two Gram matrices are
$$
 G_{(e_1,e_2)}=I_2,\qquad
 G_{(d_{a,0},d_{a,1})}=\begin{pmatrix}
 4/3&8i/9\\ -8i/9&80/27
 \end{pmatrix}.
$$
The upper-right entry is $d_{a,1}(a)=a/(1-|a|^2)^2=8i/9$. The lower-right entry is $d_{a,1}'(a)=(1+|a|^2)/(1-|a|^2)^3=80/27$. The determinant is $256/81$. The two-factor compression calculation now gives $Ae_1=a e_1+(3/4)e_2$ and $Ae_2=a e_2$. Therefore
$$
 [A]_{(e_1,e_2)}=\begin{pmatrix}i/2&0\\3/4&i/2\end{pmatrix},
 \quad [A^*]_{(e_1,e_2)}=\begin{pmatrix}-i/2&3/4\\0&-i/2\end{pmatrix},
 \quad [A^*]_{(d_{a,0},d_{a,1})}=\begin{pmatrix}-i/2&1\\0&-i/2\end{pmatrix}.
$$
The last superdiagonal is one because the basis uses Taylor coefficient evaluations. Each operator has one eigenline and a double characteristic root.

## Notes on scope and sources

The dimension formula concerns a finite list of factors. For instance, Chapter 3's infinite product with positive real zeros $1-(j+1)^{-2}$ for $j\ge1$ gives infinitely many independent vectors in its model space. Each ambient kernel at a zero is orthogonal to the multiplier range by evaluation. For any finite subset of those distinct nonzero zeros, independence follows by multiplying a purported dependence by the product of the denominators and evaluating the resulting polynomial at their distinct reciprocal poles. [Chapter 3 summable example](DISK_BLASCHKE_ZERO_SETS_TEXTBOOK_EN.md) · [Garcia and Ross, §3.2](https://arxiv.org/abs/1312.5018v1)

[Lean, read] The fixed Mathlib projection API uses a closed orthogonal complement, a residue characterization and uniqueness of projection. Mathlib's inner product is conjugate-linear in the first slot. Its generic kernel evaluation reads $\langle k_w,f\rangle_{\mathrm{ML}}=f(w)$ for scalar input $1$, so it matches our formula with the order of the arguments reversed. The fixed analytic-order API supplies the local finite-order factorization and the vanishing criterion for iterated derivatives. The archived uses in the source ledger concern other Hilbert spaces or local analytic factorization. The finite disk proofs above are classical textbook proofs. [Source ledger](../sources/SOURCES.md#ch14-finite-model-spaces-sources) · [Chapter 14](14-masullos-trace-formula-route.md)
