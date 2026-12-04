# The Hardy reproducing kernel and finite interpolation

[Expository] This companion gives classical proofs for $H^2$ of the upper half-plane with Lebesgue boundary norm.

## Motivation

An $H^2$ function is holomorphic in the upper half-plane, while its norm measures an $L^2$ boundary class. The boundary theorem lets us recover the function from the class. How much can a unit of boundary norm buy at an interior point? If several values are prescribed, what is the least boundary norm that realizes them? The first question produces a vector in $H^2$ for each point. The second reduces to the matrix of pairings between those vectors. [Hardy boundary theorem](14-hardy-boundary-and-riesz-projections.md#proof-of-the-boundary-theorem)

## Example 1. A sharp bound at one point

Take $w=x_0+ia$, where $a>0$, and consider
$$
 R_w(z)=\frac{2ia}{z-x_0+ia}.
$$
It has $R_w(w)=1$. At height $s>0$, substituting $u=(x-x_0)/(s+a)$ and integrating with the arctangent gives
$$
 \int_{\mathbb R}|R_w(x+is)|^2\,dx
   =\frac{4a^2}{s+a}\int_{\mathbb R}\frac{du}{1+u^2}
   =\frac{4\pi a^2}{s+a}.
$$
The supremum as $s\downarrow0$ is $4\pi a$. Thus $R_w/\sqrt{4\pi a}$ has unit norm and attains the value $1/\sqrt{4\pi a}$ at $w$. Any bound of the form $|F(w)|\le C_w\|F\|_{H^2}$ needs at least this constant. We will prove that it suffices and that $bR_w$ is the unique least-norm choice with $F(w)=b$. Its norm is $\sqrt{4\pi a}\,|b|$, including when $b=0$.

## Definitions and the positive-frequency model

Put $\mathbb C_+=\{z:\operatorname{Im}z>0\}$. Write $\mathcal H=H^2(\mathbb C_+)$ for the holomorphic functions $F$ with
$$
 \|F\|_{\mathcal H}^2=\sup_{s>0}\int_{\mathbb R}|F(x+is)|^2\,dx<\infty.
$$
The published boundary theorem gives an isometric bijection between $\mathcal H$ and the range of $P_+$ on $L^2(\mathbb R,dx)$. Give $\mathcal H$ the inner product
$$
 \langle F,G\rangle_{\mathcal H}=\int_{\mathbb R}f(x)\overline{g(x)}\,dx
$$
for respective boundary classes $f,g$. It is linear in the first variable. We use the Fourier transform with phase $e^{-2\pi ixt}$ and its inverse with phase $e^{2\pi ixt}$. The multiplier of $P_+$ is $\mathbf1_{(0,\infty)}$. By Plancherel the map $F\mapsto h=\widehat f|_{(0,\infty)}$ is an isometry onto $L^2((0,\infty),dt)$, so $\mathcal H$ is complete. [Fourier normalization](14-hardy-boundary-and-riesz-projections.md#definitions-and-inherited-results) · [Projection algebra](14-hardy-boundary-and-riesz-projections.md#lemma-1-projection-algebra-on-lp)

For each $s>0$, the Poisson formula from the boundary theorem gives the slice transform $e^{-2\pi st}h(t)$ on $t>0$, extended by zero elsewhere. This product is in $L^2$ because its multiplier is bounded, and in $L^1$ by Cauchy–Schwarz since $e^{-2\pi st}\in L^2(0,\infty)$. Inverse Plancherel on $L^1\cap L^2$ thus gives a continuous representative of the slice by ordinary Fourier integration. The holomorphic slice is continuous and agrees with that representative almost everywhere, so they agree everywhere. In particular the inverse of the isometry is the map $T$ given by
$$
 (Th)(z)=\int_0^\infty h(t)e^{2\pi itz}\,dt.
$$
The integral converges absolutely at each interior $z$. Surjectivity in both directions is inherited from the boundary theorem, the multiplier identity and Plancherel. [Poisson reconstruction](14-hardy-boundary-and-riesz-projections.md#proof-of-the-boundary-theorem) · [Poisson multiplier](14-hilbert-transform.md#smooth-test)

A reproducing kernel Hilbert space is a Hilbert space of functions for which each point evaluation is a bounded linear functional. With our inner-product convention its kernel vector $K_w$ is characterized by $F(w)=\langle F,K_w\rangle_{\mathcal H}$. We write $K(z,w)=K_w(z)$. The characterization determines at most one vector, since the difference of two representing vectors would be orthogonal to every vector, including itself.

## Lemma 1. The kernel and the exact evaluation norm

For each $w=x_0+ia$ in $\mathbb C_+$,
$$
 K_w(z)=\frac{i}{2\pi(z-\overline w)},\qquad
 \|\operatorname{ev}_w\|^2=\|K_w\|_{\mathcal H}^2
 =K_w(w)=\frac{1}{4\pi a}.
$$
Equality in $|F(w)|\le (4\pi a)^{-1/2}\|F\|_{\mathcal H}$ holds exactly for scalar multiples of $K_w$, including zero. On the unit sphere these are $e^{i\theta}K_w/\|K_w\|_{\mathcal H}$, with $\theta\in\mathbb R$.

**Proof.** The evaluation integral pairs $h$ with
$$
 q_w(t)=\overline{e^{2\pi itw}}=e^{-2\pi it\overline w}
 \qquad (t>0).
$$
In particular $|q_w(t)|=e^{-2\pi at}$, and its squared norm is the integral of $e^{-4\pi at}$, namely $1/(4\pi a)$. The conjugate in $q_w$ accounts for the conjugate in the second slot of the pairing. For every $F=Th$,
$$
 F(w)=\int_0^\infty h(t)\overline{q_w(t)}\,dt
     =\langle F,Tq_w\rangle_{\mathcal H}.
$$
So $K_w=Tq_w$ and Cauchy–Schwarz gives the bound. Taking $F=K_w/\|K_w\|_{\mathcal H}$ proves sharpness. Equality in Cauchy–Schwarz with the fixed nonzero vector $q_w$ gives precisely the asserted multiples.

For $z\in\mathbb C_+$ set $\lambda=2\pi i(z-\overline w)$. Its real part equals $-2\pi(\operatorname{Im}z+a)<0$. Integration on $[0,A]$ gives $(e^{\lambda A}-1)/\lambda$. As $A\to\infty$, $e^{\lambda A}$ tends to zero and the integral is absolutely convergent. Thus
$$
 Tq_w(z)=\int_0^\infty e^{2\pi it(z-\overline w)}\,dt
        =-\frac{1}{2\pi i(z-\overline w)}
        =\frac{i}{2\pi(z-\overline w)}.
$$
At $z=w$ the denominator uses $w-\overline w=2ia$ and gives the positive real number $1/(4\pi a)$. The earlier rational test satisfies $R_w=4\pi a K_w$. For prescribed $F(w)=b$ the sharp bound forces norm at least $\sqrt{4\pi a}|b|$. The only multiple attaining it with that value is $bR_w$. $\square$

**Convention.** With Mathlib's inner product, linear in the second slot, reproduction reads $\langle K_w,F\rangle_{\mathrm{ML}}=F(w)$. The kernel vector as a function of $z$ is the same, and its pole is $\overline w$. The conjugated boundary kernel in our pairing is $\overline{K_w(x)}=1/(2\pi i(x-w))$, which agrees with the Cauchy formula. [Declaration ledger](../sources/SOURCES.md#ch14-hardy-kernel-sources)

## Lemma 2. The finite Gram matrix is positive definite

Let $w_1,\ldots,w_n$ be pairwise distinct interior nodes, with $n\ge1$. Write $K_j=K_{w_j}$ and define the Gram matrix with row indexed by the evaluation node,
$$
 G_{jk}=K_k(w_j)
       =\langle K_k,K_j\rangle_{\mathcal H}
       =\frac{i}{2\pi(w_j-\overline{w_k})}.
$$
Then $G$ is Hermitian and $c^*Gc>0$ for every nonzero column $c\in\mathbb C^n$, where $c^*$ denotes conjugate transpose.

**Proof.** First prove independence. If $\sum_k c_k K_k(z)=0$ for $z\in\mathbb C_+$, multiply by $(2\pi/i)\prod_\ell(z-\overline{w_\ell})$. The resulting polynomial
$$
 \sum_{k=1}^n c_k\prod_{\ell\ne k}(z-\overline{w_\ell})
$$
vanishes throughout $\mathbb C_+$, and is therefore identically zero. Evaluating it at $z=\overline{w_j}$ gives $c_j\prod_{\ell\ne j}(\overline{w_j}-\overline{w_\ell})=0$. The product is nonzero, with empty product one. Hence every $c_j=0$. This evaluation uses a polynomial identity on $\mathbb C$.

Conjugate symmetry gives $G_{kj}=\overline{G_{jk}}$. With our slot convention the expansion is
$$
 c^*Gc=\sum_{j,k}\overline{c_j}c_k\langle K_k,K_j\rangle_{\mathcal H}
       =\left\|\sum_k c_k K_k\right\|_{\mathcal H}^2.
$$
Independence makes the square strictly positive for nonzero $c$. In particular $G$ is invertible, because $Gc=0$ would force that square to vanish. In the second-slot-linear convention one writes the same entry as $\langle K_j,K_k\rangle_{\mathrm{ML}}$. $\square$

## Theorem. Finite interpolation of least norm

For any complex target column $b=(b_1,\ldots,b_n)^{\mathsf T}$ at these nodes, the unique minimum-norm interpolant is
$$
 F_{\min}=\sum_k c_k K_k,\qquad Gc=b,\qquad c=G^{-1}b.
$$
The minimum squared norm is $b^*G^{-1}b$. Every interpolant is $F_{\min}+U$, where
$$
 U\in \mathcal M^\perp,\qquad
 \mathcal M=\operatorname{span}\{K_1,\ldots,K_n\},\qquad
 \|F_{\min}+U\|_{\mathcal H}^2=b^*G^{-1}b+\|U\|_{\mathcal H}^2.
$$

**Proof.** The system is solvable for every $b$ by Lemma 2, and evaluating the sum verifies the constraints row by row. The joint evaluation map $F\mapsto(F(w_1),\ldots,F(w_n))^{\mathsf T}$ is bounded into Euclidean $\mathbb C^n$ by the sum of the squared bounds in Lemma 1. In particular its kernel is closed. By reproduction its kernel is exactly $\mathcal M^\perp$. Subtracting $F_{\min}$ from an arbitrary interpolant puts the difference in this kernel. Conversely every such addition preserves the values. Orthogonality to $\mathcal M$ kills the cross term of the squared norm. The norm of $F_{\min}$ is $c^*Gc=c^*b=b^*G^{-1}b$, since $G^{-1}$ is Hermitian. Equality in the norm comparison forces $\|U\|_{\mathcal H}=0$, hence $U=0$. $\square$

There are infinitely many interpolants. Choose one additional node $v$ distinct from all the others. The result at the enlarged set gives a nonzero function vanishing at the original nodes and equal to $1$ at $v$. Adding its scalar multiples gives distinct interpolants. For the empty node set every $F\in\mathcal H$ is admissible and the minimum is uniquely $F=0$. The finite argument is the restriction principle for a reproducing kernel space together with surjectivity proved here for distinct Hardy nodes. [Aronszajn, Part I, §5, p. 351](https://pages.stat.wisc.edu/~wahba/stat860/pdf2/aronszajn.pdf#page=16)

## Example 2. Two different heights and real parts

Take $w_1=i$ and $w_2=1+2i$. The diagonal entries are $1/(4\pi)$ and $1/(8\pi)$. In the first row and second column,
$$
 K_2(w_1)=\frac{i}{2\pi(-1+3i)}=\frac{3-i}{20\pi}.
$$
In the second row and first column the entry is its conjugate. Hence
$$
 G=\frac{1}{40\pi}\begin{pmatrix}10&6-2i\\6+2i&5\end{pmatrix},
 \qquad \det G=\frac{50-(36+4)}{(40\pi)^2}=\frac{1}{160\pi^2}.
$$
Taking the adjugate of the scaled matrix gives
$$
 G^{-1}=4\pi\begin{pmatrix}5&-6+2i\\-6-2i&10\end{pmatrix}.
$$
Thus for general targets $(u,v)^{\mathsf T}$ the minimum squared norm is
$$
 4\pi\left(5|u|^2+10|v|^2+2\operatorname{Re}\bigl((-6+2i)\overline u v\bigr)\right).
$$
In particular take $(u,v)=(1,i)$. Multiplying by $G^{-1}$ gives $c=4\pi(3-6i,-6+8i)^{\mathsf T}$, so
$$
 F_{\min}(z)=\frac{12+6i}{z+i}+\frac{-16-12i}{z-1+2i}.
$$
At $i$ the two terms are $3-6i$ and $-2+6i$, which sum to $1$. At $1+2i$ they are $3-3i$ and $-3+4i$, which sum to $i$. The cross term inside the parentheses is $2\operatorname{Re}((-6+2i)i)=-4$. The minimum squared norm is $44\pi$ and the minimum norm is $2\sqrt{11\pi}$.

## Remarks on the boundary and scope

**Contractive interpolation.** The [next Hardy companion](14-finite-nevanlinna-pick-interpolation.md) imposes a supremum-norm bound on the whole disk and derives the resulting finite Pick criterion. [Expository]

**Approach to the boundary.** Fix $x_0\in\mathbb R$ and put $w_y=x_0+iy$ for $y>0$. The normalized functions $U_y=\sqrt{4\pi y}\,K_{w_y}$ have norm one and
$$
 U_y(w_y)=\frac{1}{\sqrt{4\pi y}}.
$$
Thus the evaluation norms diverge as $y\downarrow0$. Each $U_y$ individually extends continuously to the real axis, with $U_y(x_0)=1/\sqrt{\pi y}$. Even on those continuous Hardy boundary representatives, evaluation at the fixed boundary point has no bounded extension in the $L^2$ norm. As an operation on arbitrary representatives of an $L^2$ class, point evaluation is already ill-defined because changing the value at one point preserves the class. This leaves the almost-everywhere boundary theorem intact.

**Repeated nodes.** At a repeated node the corresponding rows and columns of the Gram matrix coincide. Inconsistent repeated targets are impossible. Consistent repeats impose one value and can be removed before applying the theorem. The finite result concerns arbitrary values at distinct interior nodes.

**Place in the book.** The inputs here are the scalar unweighted boundary theorem, the real-line Fourier normalization and Plancherel. The A2 scattering Fourier transform acts on vector-valued line classes for compactly supported convolution kernels. Its orthogonal decomposition uses isometric embeddings. The A2 positive Gram argument used in the slope estimate concerns Hermitian bundle fibres. A separate A2 sharp-restriction argument uses the generic Mathlib RKHS to realize abstract positive semidefinite kernels for its row estimates. These are the formal uses compared in the source map. The half-plane evaluation, kernel and interpolation proofs belong to this classical companion. [Chapter 14](14-masullos-trace-formula-route.md) · [Fixed sources and read scope](../sources/SOURCES.md#ch14-hardy-kernel-sources)
