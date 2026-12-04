# The numerical range and the Toeplitz–Hausdorff theorem

**[Expository]** A Hermitian matrix gives a real interval of Rayleigh measurements, with its smallest and largest eigenvalues at the endpoints. What shape can those measurements form for an arbitrary complex matrix? Even the simplest nonzero nilpotent matrix gives a full disk. The Toeplitz–Hausdorff theorem says that in every finite dimension the measurements fill the segment between any two that occur. The proof reduces this question to two complex dimensions.

This companion uses the orthogonal compression from [Hermitian matrices: Courant–Fischer and interlacing](07-hermitian-minmax.md#compression-and-cauchy-interlacing) and the normal spectral coordinates from the [Hoffman–Wielandt companion](07-hoffman-wielandt.md#definitions-and-the-weighted-identity). It follows the finite Hermitian and Gram material in [Chapter 7](07-chains-of-theta-lifts.md).

## Three examples by hand

Write $x^\ast$ for conjugate transpose. In all three examples, up to a common factor of modulus one, every unit vector has the form
$$
x=(\cos t,e^{i\phi}\sin t)^{\mathsf T},\qquad
0\le t\le\pi/2,\quad 0\le\phi<2\pi.
$$
The common factor cancels in $x^\ast Ax$. At an endpoint of the $t$ interval the unused phase can be chosen arbitrarily.

**A Jordan block gives a disk.** Let
$$
J=\begin{pmatrix}0&1\\0&0\end{pmatrix}.
$$
Direct multiplication gives $x^\ast Jx=\tfrac12\sin(2t)e^{i\phi}$. Its modulus is at most $1/2$. For every $0\le r\le 1/2$, choose $t=\tfrac12\arcsin(2r)$ and choose $\phi$ to give the required argument. The full range is the closed disk of radius $1/2$ centered at zero, with both diameters of length $1$. The spectrum consists of $0$ alone, of algebraic multiplicity two. The range contains, for instance, $i/2$ from $x=(1,i)^{\mathsf T}/\sqrt2$. The diagonal matrices $JJ^\ast$ and $J^\ast J$ have diagonals $(1,0)$ and $(0,1)$, so $J$ is nonnormal.

**A normal matrix gives a line segment.** Let
$$
D=\begin{pmatrix}1+i&0\\0&3-i\end{pmatrix}.
$$
The value is $(1+i)\cos^2t+(3-i)\sin^2t$. Every weight $s\in[0,1]$ arises as $\sin^2t$ by choosing $t=\arcsin\sqrt{s}$, and the phase makes no difference. The spectrum consists of the two endpoints. The range is their entire segment, centered at $2$, with length $2\sqrt2$ and zero transverse width. The vector with $t=\pi/4$ gives the midpoint, which is outside the spectrum. Both $D^\ast D$ and $DD^\ast$ are diagonal with entries $2,10$.

**An upper triangular nonnormal matrix gives a filled ellipse.** Let
$$
T=\begin{pmatrix}3&8\\0&-3\end{pmatrix}.
$$
Its spectrum is $\{-3,3\}$. The squared norm of its first row is $73$ and that of its first column is $9$, so $TT^\ast\ne T^\ast T$. Direct multiplication gives
$$
x^\ast Tx=3\cos(2t)+4e^{i\phi}\sin(2t).
$$
Put $p=\sin(2t)\cos\phi$, $q=\sin(2t)\sin\phi$ and $r=\cos(2t)$. These are all the triples on the real unit sphere, by the usual polar parametrization. For $u+iv=x^\ast Tx$ we have $u=4p+3r$, $v=4q$. The triples
$$
\left(\frac{4p+3r}{5},\ q,\ \frac{-3p+4r}{5}\right)
$$
also run over that sphere because the displayed map is an orthogonal change of coordinates. Therefore $(u/5,v/4)$ lies in the closed unit disk. Conversely, for any $u^2/25+v^2/16\le1$, take the third new coordinate to be $\sqrt{1-u^2/25-v^2/16}$ and invert the orthogonal change. The resulting $(p,q,r)$ gives a unit vector by taking $2t=\arccos r$ and, if $p+iq\ne0$, taking $\phi$ to be its argument. Thus the range is the filled ellipse $u^2/25+v^2/16\le1$, centered at zero, with full axes $10$ and $8$ and foci $\pm\sqrt{25-16}=\pm3$. The foci are strictly inside the ellipse, and $4i$ is a boundary value from $t=\pi/4$, $\phi=\pi/2$.

## Definitions and compression

Work on $\mathbb C^n$ with $\langle x,y\rangle=x^\ast y$, conjugate linear in $x$, and $\|x\|_2=(x^\ast x)^{1/2}$. The **numerical range** is
$$
W(A)=\{x^\ast Ax:x\in\mathbb C^n,\ \|x\|_2=1\}.
$$
Write $\operatorname{spec}(A)$ for the set of eigenvalues, equivalently the $z\in\mathbb C$ for which $zI-A$ is singular. Use real convexity in the complex plane and write $\operatorname{conv}(S)$ for the convex hull, that is, all finite convex combinations of points of $S$. The hull of the empty set is empty. The matrix norm $\|M\|_2$ is the operator norm induced by the Euclidean norm, with value zero on the zero space.

**Lemma 1 (compression preserves the measurement).** Let $E\subseteq\mathbb C^n$ be a subspace of dimension $m$ and let $Q$ have as columns an orthonormal basis of $E$. With $B=Q^\ast A Q$,
$$
W(B)=\{x^\ast Ax:x\in E,\ \|x\|_2=1\}\subseteq W(A).
$$

**Proof.** The map $y\mapsto Qy$ is an isometry onto $E$, since $Q^\ast Q=I_m$. The orthogonal projector onto $E$ is $QQ^\ast$, as its value lies in $E$ and $Q^\ast(z-QQ^\ast z)=0$ for every $z$. The matrix $B$ represents $P_E A|_E$ in the chosen basis. In fact $QBy=QQ^\ast A Qy$. For each unit $y$ we have $y^\ast By=(Qy)^\ast A(Qy)$, and each unit $x\in E$ has the form $Qy$ for a unit $y$. This argument applies to any subspace, including one that is not invariant under $A$.

## The two-dimensional lemma

**Lemma 2 (filled ellipse).** For any $2\times 2$ complex matrix $B$, $W(B)$ is a filled ellipse, with a segment and a point as the degenerate cases.

**Proof.** Write $B=(b_{jk})$ and let $x=(a,b)^{\mathsf T}$ have norm one. The three real Pauli coordinates are
$$
p=2\operatorname{Re}(\bar a b),\qquad
q=2\operatorname{Im}(\bar a b),\qquad
r=|a|^2-|b|^2.
$$
Their squared norm is $4|a|^2|b|^2+(|a|^2-|b|^2)^2=1$. Conversely, given $p^2+q^2+r^2=1$ with $r>-1$, take
$$
a=\sqrt{\frac{1+r}{2}},\qquad b=\frac{p+iq}{2a}.
$$
Here $|b|^2=(1-r)/2$, so the vector is unit and gives the prescribed triple. If $r=-1$, then $p=q=0$ and the vector $(0,1)^{\mathsf T}$ gives the triple.

Expanding the quadratic form now gives $W(B)=c+L(S^2)$, where $S^2$ is the unit sphere in $\mathbb R^3$ and $L:\mathbb R^3\to\mathbb C$ is real linear:
$$
c=\frac{b_{11}+b_{22}}2,\qquad
L(p,q,r)=\frac{b_{12}+b_{21}}2\,p+
         \frac{i(b_{12}-b_{21})}2\,q+
         \frac{b_{11}-b_{22}}2\,r.
$$
Since the target is real two-dimensional, $\ker L$ has a unit vector $k$. Let $U$ be the closed unit ball in $\mathbb R^3$. For each $u\in U$, let $u_0$ be its orthogonal projection onto $(\ker L)^\perp$. Then $Lu_0=Lu$ and $\|u_0\|\le1$. The vector
$$
s=u_0+\sqrt{1-\|u_0\|^2}\,k
$$
has norm one by orthogonality and satisfies $Ls=Lu$. Thus $L(U)\subseteq L(S^2)$, and the reverse inclusion follows from $S^2\subseteq U$. This proves that the image includes the whole interior whenever it has real dimension two. It also gives convexity directly, since $U$ is convex.

To see the shape explicitly, identify the target with $\mathbb R^2$ and diagonalize the real symmetric positive semidefinite matrix $LL^{\mathsf T}$. If $L$ has rank two, choose orthonormal eigenvectors $e_1,e_2$ with eigenvalues $\sigma_1^2,\sigma_2^2>0$. The vectors $L^{\mathsf T}e_j/\sigma_j$ are orthonormal in $\mathbb R^3$, since their pairwise dot products are $e_i^{\mathsf T}LL^{\mathsf T}e_j/(\sigma_i\sigma_j)$. Their coordinates on $U$ range over the entire unit disk, by taking the orthogonal third coordinate zero. Hence in the target basis $(e_1,e_2)$, the image of $U$ is $u_1^2/\sigma_1^2+u_2^2/\sigma_2^2\le1$. In rank one the same calculation with the single positive eigenvalue gives the interval $[-\sigma_1,\sigma_1]$ on its eigenline, and rank zero gives $\{0\}$. Translating by $c$ gives the claimed shapes. [Elliptical range theorem](../sources/SOURCES.md#ch07-numerical-range-sources)

## Compactness, convexity, and the spectrum

**Theorem (Toeplitz–Hausdorff and the finite spectral comparison).** For any finite complex square matrix $A$, $W(A)$ is compact and convex, and
$$
\operatorname{spec}(A)\subseteq
\operatorname{conv}(\operatorname{spec}(A))\subseteq W(A).
$$
If $A$ is normal, meaning $A^\ast A=AA^\ast$, then $W(A)=\operatorname{conv}(\operatorname{spec}(A))$.

**Proof.** For $n=0$ there are no unit vectors and every $zI-A$ is invertible on the zero space. The range, spectrum and convex hull of the spectrum are empty. For $n=1$, writing $A=[\lambda]$, every unit vector gives $\lambda$, and both the range and the spectrum are $\{\lambda\}$. The assertions in both dimensions follow.

For $n\ge2$ the unit sphere is closed and bounded in the real Euclidean space $\mathbb R^{2n}$, hence compact. The function $x\mapsto x^\ast Ax$ is continuous, as a finite sum of terms $\bar x_j A_{jk}x_k$. Its image is compact.

For convexity choose any $w_1,w_2\in W(A)$ and unit witnesses $x_1,x_2$. Take $E=\operatorname{span}_{\mathbb C}\{x_1,x_2\}$. If $E$ is a line, its compression is scalar and $w_1=w_2$. Otherwise $\dim_{\mathbb C}E=2$ and Lemma 1 puts both values in the same $W(Q^\ast A Q)$. Lemma 2 puts the entire segment between them in that range, and Lemma 1 places it back in $W(A)$. This proves convexity for arbitrary $A$.

For each eigenvalue $\lambda$ choose a unit eigenvector $x$. Then $x^\ast Ax=\lambda x^\ast x=\lambda$, so the convex set $W(A)$ contains the convex hull of the spectrum. For the reverse inclusion when $A$ is normal, take an orthonormal eigenbasis $(v_j)$ with eigenvalues $(\lambda_j)$ using the normal spectral theorem. In the companion proof, the Hermitian real and imaginary parts of a normal matrix commute, so diagonalizing the second on each eigenspace of the first produces the common orthonormal basis. In this basis a unit vector $x=\sum_j c_j v_j$ gives
$$
x^\ast A x=\sum_j |c_j|^2\lambda_j,\qquad \sum_j|c_j|^2=1.
$$
Thus its value lies in the convex hull. Every convex combination can also be realized directly by choosing one basis index for each distinct eigenvalue and giving that index coefficient equal to the square root of its weight, with zeros on the other indices. [Normal spectral coordinates](07-hoffman-wielandt.md#definitions-and-the-weighted-identity)

## The resolvent outside the numerical range

**Proposition.** If $z\notin W(A)$, then $zI-A$ is invertible and
$$
\|(zI-A)^{-1}\|_2\le \frac{1}{\operatorname{dist}(z,W(A))}.
$$

**Proof.** For $n\ge1$, compactness of the nonempty $W(A)$ gives a strictly positive minimum $d=\min_{w\in W(A)}|z-w|$. For each unit $x$ we have, by Cauchy–Schwarz,
$$
\|(zI-A)x\|_2\ge |x^\ast(zI-A)x|=|z-x^\ast A x|\ge d.
$$
Scaling gives $\|(zI-A)x\|_2\ge d\|x\|_2$ for all $x$, including zero. Thus the kernel is trivial, and equal finite dimensions of domain and codomain give surjectivity and the inverse. Taking $x=(zI-A)^{-1}y$ gives $\|(zI-A)^{-1}y\|_2\le d^{-1}\|y\|_2$, which is the operator-norm bound. For $n=0$ the unique operator is its own inverse and has norm zero. Using $\operatorname{dist}(z,\varnothing)=+\infty$ and $1/(+\infty)=0$ gives the same inequality. [Resolvent precedent](../sources/SOURCES.md#ch07-numerical-range-sources)

## Remarks on Gram matrices and scope

If the columns of a rectangular matrix $C$ are $c_j$, then $G=C^\ast C$ has entries $\langle c_i,c_j\rangle$ and satisfies $x^\ast Gx=\|Cx\|_2^2$. Consequently $G$ is Hermitian positive semidefinite, and in positive dimension its range is the real interval $[\lambda_{\min}(G),\lambda_{\max}(G)]\subseteq[0,\infty)$. For a Hermitian $H$, the condition $W(H)\subseteq[0,\infty)$ is equivalent to positive semidefiniteness by normalizing each nonzero test vector. A nontrivial kernel of $C$ puts $0$ in $W(G)$, while an injective $C$ gives a strictly positive minimum in positive dimension by compactness. The zero-dimensional formulation is the vacuous quadratic-form test.

The formal Gram arguments used in the archive apply quadratic-form positivity and Hermitian spectral data directly. One such calculation uses the trace sum and positive eigenvalues of an inverse Gram matrix to find an eigenvalue at least the average. Another rewrites a lattice Gram matrix as $C^\ast C$ to bound its determinant below by zero. The present proofs are classical background for those ingredients. [Pinned declarations and actual uses](../sources/SOURCES.md#ch07-numerical-range-sources)
