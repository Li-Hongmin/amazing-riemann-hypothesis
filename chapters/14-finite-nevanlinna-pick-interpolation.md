# Finite Nevanlinna–Pick interpolation

[Expository] A classical Hardy-space companion to Chapter 14.

## Motivation

At distinct interior points, the Hardy kernel Gram matrix solves the finite $H^2$ interpolation problem for arbitrary complex data. Here we ask for a holomorphic function bounded in modulus by one everywhere on the disk. The point values of such a function must also act contractively on linear combinations of evaluation vectors. This imposes a matrix inequality involving the targets. We will prove that this inequality suffices, using the same change of coordinates as in Schwarz–Pick to remove one condition at a time. [Hardy kernel and least-norm interpolation](14-hardy-reproducing-kernel.md#theorem-finite-interpolation-of-least-norm) · [Schwarz–Pick](DISK_SCHWARZ_PICK_CONTRACTION_AND_RIGIDITY_TEXTBOOK_EN.md#schwarzpick-and-its-equality-cases)

## Examples

### Two points at and beyond the Schwarz–Pick bound

Prescribe $f(0)=0$ and $f(1/2)=t$ with $0\le t\le1$. The input pseudohyperbolic distance is $1/2$ and the output distance is $t$. The candidate matrix and its determinant are
$$
 P=\begin{pmatrix}1&1\\1&4(1-t^2)/3\end{pmatrix},
 \qquad \det P=\frac{1-4t^2}{3}.
$$
Indeed the two denominators involving $0$ equal one, and the last denominator is $1-1/4=3/4$. On a column $(u,v)^{\mathsf T}$ the quadratic form is $|u+v|^2+(1-4t^2)|v|^2/3$.

At $t=1/2$ the matrix has rank one. Schwarz equality at $1/2$ forces a rotation, and that value fixes the rotation to $f(z)=z$. At $t=3/4$ the determinant and the quadratic form on $(1,-1)^{\mathsf T}$ both equal $-5/12$. There is no Schur-class solution. The polynomial $3z/2$ realizes the data and has $H^2$ norm $3/2$ in the disk normalization below. Its supremum norm is also $3/2$.

### Three points with a unique quadratic Blaschke product

Take $(z_1,z_2,z_3)=(0,1/2,i/2)$ and $(w_1,w_2,w_3)=(0,1/4,-1/4)$. Since $w_j=z_j^2$, cancel $1-z_i\overline{z_j}$ from $1-(z_i\overline{z_j})^2$. Thus
$$
 P=\begin{pmatrix}
 1&1&1\\
 1&5/4&1-i/4\\
 1&1+i/4&5/4
 \end{pmatrix}
 =ee^*+vv^*,
 \qquad e=(1,1,1)^{\mathsf T},\quad v=(0,1/2,i/2)^{\mathsf T}.
$$
The quadratic form is $|c^*e|^2+|c^*v|^2$, so the two independent columns $e,v$ give rank two. Explicitly, subtract the first row from the second and third. The determinant becomes that of the lower-right block $\frac14\begin{pmatrix}1&-i\\ i&1\end{pmatrix}$, namely $(1-(-i)i)/16=0$. The leading two-by-two minor is $1/4$.

If $f$ solves the problem, Schwarz's lemma makes $g(z)=f(z)/z$, filled at zero by $f'(0)$, holomorphic and bounded by one. It must take $g(1/2)=1/2$ and $g(i/2)=i/2$. The pseudohyperbolic distance before and after $g$ is the same. Its numerator is $|(1-i)/2|=\sqrt{2}/2$ and its denominator is $|1+i/4|=\sqrt{17}/4$. Schwarz–Pick therefore makes $g$ an automorphism. Conjugating by $\phi_{1/2}$ gives a rotation fixing the nonzero point $\phi_{1/2}(i/2)$, so that rotation is the identity. Hence $g(z)=z$ and $f(z)=z^2$. Conversely $z^2$ is holomorphic, has supremum norm one, and gives all three values. It is the finite Blaschke product with two factors at zero, in the convention of Chapter 3. [Schwarz–Pick rigidity](DISK_SCHWARZ_PICK_CONTRACTION_AND_RIGIDITY_TEXTBOOK_EN.md#schwarzpick-and-its-equality-cases) · [The double center zero](DISK_BLASCHKE_ZERO_SETS_TEXTBOOK_EN.md#two-hand-calculations-expository)

## Definitions and theorem

Write $\mathbb D=\{z:|z|<1\}$. A **Schur function** is holomorphic on $\mathbb D$ with $\|f\|_\infty=\sup_{z\in\mathbb D}|f(z)|\le1$. This is the closed unit ball of $H^\infty(\mathbb D)$. A Hermitian matrix $P$ is **positive semidefinite**, written $P\succeq0$, if $c^*Pc\ge0$ for every complex column $c$, with $c^*$ the conjugate transpose.

**Finite Nevanlinna–Pick theorem.** Let $z_1,\ldots,z_n\in\mathbb D$ be distinct, with $n\ge1$, and let $w_1,\ldots,w_n\in\overline{\mathbb D}$. There exists a Schur function $f$ with $f(z_i)=w_i$ for all $i$ if and only if the Hermitian **Pick matrix**
$$
 P_{ij}=\frac{1-w_i\overline{w_j}}{1-z_i\overline{z_j}}
$$
is positive semidefinite. If it is positive semidefinite and singular, the solution is unique and is a finite Blaschke product of degree $\operatorname{rank}P$, where degree zero means a unimodular constant.

### The disk Hardy norm

For $h(z)=\sum_{m\ge0}h_m z^m$, let $H^2(\mathbb D)$ consist of the functions with $\sum_m|h_m|^2<\infty$. Conversely each square-summable coefficient sequence defines a holomorphic function, since Cauchy–Schwarz gives absolute uniform convergence on every closed subdisk. Give this Hilbert space the first-slot-linear pairing $\langle h,g\rangle=\sum_m h_m\overline{g_m}$, as in the line companion. For each $0<r<1$, uniform convergence of the power series on the circle allows termwise integration of the products of its partial sums. Orthogonality on the circle with probability measure and then monotone convergence as $r\uparrow1$ give
$$
 \int_0^{2\pi}|h(re^{i\theta})|^2\,\frac{d\theta}{2\pi}
 =\sum_{m\ge0}|h_m|^2r^{2m},
 \qquad
 \|h\|_{H^2}^2=\sup_{0<r<1}\int_0^{2\pi}|h(re^{i\theta})|^2\,\frac{d\theta}{2\pi}.
$$
This identity, with an infinite supremum allowed, holds for every holomorphic $h$. The vector $k_\zeta(z)=(1-z\overline\zeta)^{-1}$ has coefficients $\overline\zeta^m$, so $\langle h,k_\zeta\rangle=h(\zeta)$ by the geometric series. In particular $\langle k_{z_j},k_{z_i}\rangle=k_{z_j}(z_i)$. [Upper-half-plane convention](14-hardy-reproducing-kernel.md#definitions-and-the-positive-frequency-model)

## Lemmas

### 1. Multiplication and the kernel quadratic form

If $f$ is Schur, then multiplication $M_fh=fh$ is a contraction on $H^2(\mathbb D)$. The converse holds for any bounded multiplication operator on this space with operator norm at most one.

**Proof.** On each circle of radius $r$, $|f(re^{i\theta})h(re^{i\theta})|^2\le |h(re^{i\theta})|^2$. Taking the suprema of the radial integrals proves both that $fh$ belongs to the space and that $\|M_fh\|\le\|h\|$. By reproduction,
$$
 \langle h,M_f^*k_\zeta\rangle
 =\langle M_fh,k_\zeta\rangle
 =f(\zeta)h(\zeta)
 =\langle h,\overline{f(\zeta)}k_\zeta\rangle.
$$
Thus $M_f^*k_\zeta=\overline{f(\zeta)}k_\zeta$. For the converse, apply this identity to the nonzero $k_\zeta$ and use $\|M_f^*\|\le1$. For general bounded $M_f$, its adjoint norm agrees with $\|M_f\|$ by taking suprema in the adjoint pairing over pairs of unit vectors. $\square$

If $f(z_i)=w_i$ and $h=\sum_j c_j k_{z_j}$, expanding the two norm squares in the first-slot-linear convention gives
$$
 \|h\|^2-\|M_f^*h\|^2
 =\sum_{i,j}\overline{c_i}c_j
   (1-w_i\overline{w_j})\,k_{z_j}(z_i)=c^*Pc.
$$
Here the diagonal matrix of targets acts on the coefficients of $M_f^*h$ by the conjugated targets. Writing $G_{ij}=k_{z_j}(z_i)$ and $D_w=\operatorname{diag}(w_i)$ gives $P=G-D_wGD_w^*$. The second term measures the effect of the target values on the Gram quadratic form. Even with invertible $G$ and all targets in the disk, this difference can have a negative direction, as in the two-point calculation.

### 2. A zero diagonal entry and a positive pivot

Let $P$ be Hermitian. If $P\succeq0$ and $P_{ii}=0$, the $i$th row and column vanish. Indeed, if $p=P_{ij}\ne0$, test on $t e_i+e_j$ with $t=-Rp$ for a positive real $R$. The form equals $P_{jj}-2R|p|^2$, which is negative for large $R$.

For a block matrix with positive real $d$,
$$
 A=\begin{pmatrix}d&b^*\\b&C\end{pmatrix},
 \qquad S=C-bb^*/d,
$$
the quadratic form on $(t,x)^{\mathsf T}$ is
$$
 d\,|t+b^*x/d|^2+x^*Sx.
$$
Choosing $t=-b^*x/d$ proves necessity of $S\succeq0$ for $A\succeq0$, and the displayed sum proves sufficiency. The change of variables $(t,x)\mapsto(t+b^*x/d,x)$ is invertible, so it also gives $\operatorname{rank}A=1+\operatorname{rank}S$. This uses only the scalar pivot and allows a singular $S$. We will also use that $A\mapsto DAD^*$ for invertible diagonal $D$ preserves positivity and rank, by substituting $D^*c$ in the quadratic form and by invertibility.

### 3. Eliminate an interior value

For $a\in\mathbb D$ use the Chapter 1 automorphism $\phi_a(z)=(z-a)/(1-\overline a z)$ with inverse $\psi_a(u)=(u+a)/(1+\overline a u)$. On the closed disk both denominators are nonzero. Expanding the numerator after combining fractions gives
$$
 1-\phi_a(s)\overline{\phi_a(t)}
 =\frac{(1-|a|^2)(1-s\overline t)}
 {(1-\overline a s)(1-a\overline t)}.
$$
In fact the numerator before factoring is $(1-\overline a s)(1-a\overline t)-(s-a)(\overline t-\overline a)$. Taking $s=t$ gives the open-disk mapping and the boundary modulus identity. The same statements hold for $\psi_a=\phi_{-a}$. [The disk coordinates](DISK_SCHWARZ_PICK_CONTRACTION_AND_RIGIDITY_TEXTBOOK_EN.md#disk-coordinates-and-pseudohyperbolic-distance)

Assume now $|w_1|<1$. Put $u_i=\phi_{z_1}(z_i)$ and $v_i=\phi_{w_1}(w_i)$, so $u_1=v_1=0$ and $u_i\ne0$ for $i>1$. The normalized matrix $Q_{ij}=(1-v_i\overline{v_j})/(1-u_i\overline{u_j})$ satisfies $Q=DPD^*$ with
$$
 D=\operatorname{diag}\left(
  \sqrt{\frac{1-|w_1|^2}{1-|z_1|^2}}
  \frac{1-\overline{z_1}z_i}{1-\overline{w_1}w_i}
 \right)_{i=1}^n .
$$
The two-point identity proves this entry by entry, and every diagonal entry of $D$ is nonzero. The first row and column of $Q$ have all entries equal to one. For $i,j>1$ put $s_i=v_i/u_i$. The Schur complement of the pivot $1$ then has entries
$$
 Q_{ij}-1
 =\frac{u_i\overline{u_j}-v_i\overline{v_j}}{1-u_i\overline{u_j}}
 =u_i\overline{u_j}\frac{1-s_i\overline{s_j}}{1-u_i\overline{u_j}} .
$$
Writing $R$ for the Pick matrix of $(u_i,s_i)_{i>1}$, the complement is the congruence of $R$ by $\operatorname{diag}(u_i)_{i>1}$. In particular $P\succeq0$ implies $R\succeq0$, with $\operatorname{rank}P=1+\operatorname{rank}R$. At this stage the reduced targets could have been arbitrary complex numbers. Their membership in the closed disk follows from the nonnegative diagonal entries $(1-|s_i|^2)/(1-|u_i|^2)$ of $R$.

The solution sets also correspond. Given $f$ for the original data, the function $F(u)=\phi_{w_1}(f(\psi_{z_1}(u)))$ is Schur, vanishes at zero, and takes $F(u_i)=v_i$. The zero-based Schwarz lemma supplies $|F(u)|\le|u|$. The function $g(u)=F(u)/u$ extends at zero by $F'(0)$ and is Schur there by continuity. It satisfies $g(u_i)=s_i$ for $i>1$. Conversely, any Schur $g$ with these reduced values gives
$$
 f(z)=\psi_{w_1}\!\left(\phi_{z_1}(z)\,g(\phi_{z_1}(z))\right).
$$
The product inside the parentheses lies in the open disk since $|\phi_{z_1}(z)|<1$. The formula is holomorphic, gives $f(z_1)=w_1$, and inverts the normalization on every other value as well. Division and multiplication by $u$ are inverse on the normalized functions, including at zero by holomorphic extension. Thus the correspondence is bijective. [The Schwarz lemma at zero](DISK_SCHWARZ_PICK_CONTRACTION_AND_RIGIDITY_TEXTBOOK_EN.md#the-schwarz-lemma-at-zero)

## Proof of the theorem

Necessity is Lemma 1. For sufficiency suppose $P\succeq0$ and induct on $n$. At $n=1$ the constant $w_1$ solves the problem. The one-entry matrix is singular exactly when $|w_1|=1$, in which case the strong maximum modulus principle forces that same constant for every solution.

For any $n>1$, if some $|w_i|=1$, the corresponding diagonal entry is zero. Lemma 2 forces the whole row to vanish, hence $w_i\overline{w_j}=1$ and $w_j=w_i$ for every $j$. The resulting $P=0$ and the unique solution is the unimodular constant $w_i$, again by maximum modulus. If all targets equal one $b$ with $|b|<1$, the constant $b$ works. In this case $P=(1-|b|^2)G$ is positive definite. To see this for the disk, a vanishing combination of the $k_{z_j}$ has its first $n$ power coefficients zero, and the Vandermonde matrix on the distinct $\overline{z_j}$ is invertible. In Lemma 3 they give reduced data $s_i=0$, for which $g=0$ gives the constant solution.

In the branch with all targets interior, apply Lemma 3. It produces $n-1$ distinct nodes, a positive semidefinite reduced matrix, and closed-disk reduced targets. The induction hypothesis produces a reduced Schur $g$, and the inverse formula gives the required $f$. The induction applies when the reduced matrix is zero or singular, including the appearance of a unit-modulus reduced value. Every pivot used in Lemma 3 is one, and zero diagonal entries are handled before normalization.

If $P$ is singular in this interior branch, $\operatorname{rank}R=\operatorname{rank}P-1<n-1$. By induction $g$ is unique and is a finite Blaschke product of degree $\operatorname{rank}R$. The bijection gives uniqueness of $f$. To verify the degree, first multiply $g(u)$ by $u$, adding one zero with multiplicity. A finite Blaschke product of degree $d$ composed with a disk automorphism in the source has $d$ zeros, counted with multiplicity, and still has boundary modulus one. For postcomposition by $\psi_{w_1}$ the zeros are those of $B+w_1$, where $B(z)=\phi_{z_1}(z)g(\phi_{z_1}(z))$. The denominator $1+\overline{w_1}B$ is nonzero on the closed disk. Since $|B|=1>|w_1|$ on the circle, Rouché's theorem gives the same number of zeros for $B+w_1$ as for $B$. In each operation the rational function is holomorphic on a neighborhood of the closed disk and has boundary modulus one. Dividing out the Blaschke factors at all its interior zeros leaves a holomorphic function with its reciprocal also holomorphic on the closed disk and both of boundary modulus one. Maximum modulus in both directions makes the quotient a unimodular constant. Thus the degree is $\operatorname{rank}R+1=\operatorname{rank}P$. This completes the induction including the singular classification. $\square$ [Blaschke factors](DISK_BLASCHKE_ZERO_SETS_TEXTBOOK_EN.md#definitions) · [Rouché’s theorem](04-rouche-boundary-perturbation.md)

## Remarks

**Two-point test.** For two distinct nodes and interior targets, Lemma 3 leaves the single scalar $(1-|v_2/u_2|^2)/(1-|u_2|^2)$. Its nonnegativity is exactly $\rho(w_2,w_1)\le\rho(z_2,z_1)$, where $\rho(s,t)=|\phi_t(s)|$. At equality the reduced solution is the constant $v_2/u_2$ of modulus one. The reconstruction is the unique automorphism carrying the two data. With strict inequality one may already take $g$ constant of modulus less than one.

**Pairwise feasibility and the boundary.** At nodes $0,1/2,-1/2$, prescribe $0,1/2,1/2$. The two pairs with zero attain the Schwarz bound and the remaining pair has output distance zero. They are each feasible on their own. In the full matrix the first row and column are ones, the two remaining diagonal entries are $1$, and their mutual entry is $(3/4)/(5/4)=3/5$. The Schur complement is $\begin{pmatrix}0&-2/5\\-2/5&0\end{pmatrix}$, with form $-4/5$ on $(1,1)^{\mathsf T}$. There is no single Schur interpolant. For a unit-modulus target, take $f(0)=1$, $f(1/2)=0$. Both diagonal entries of $P=\begin{pmatrix}0&1\\1&4/3\end{pmatrix}$ are nonnegative but its determinant is $-1$. If the second target is also $1$, the matrix vanishes and $f\equiv1$ is the unique solution. If an input node lies on the unit circle, even its diagonal denominator vanishes. The theorem concerns interior evaluations.

**Cayley normalization.** For $Z,W$ in the upper half-plane set $\chi(Z)=(Z-i)/(Z+i)$, with inverse $z\mapsto i(1+z)/(1-z)$. Subtracting the numerator products gives
$$
 1-\chi(Z)\overline{\chi(W)}
 =\frac{-2i(Z-\overline W)}{(Z+i)(\overline W-i)}.
$$
With the published upper-half-plane kernel $K_W(Z)=i/[2\pi(Z-\overline W)]$, this gives
$$
 k_{\chi(W)}(\chi(Z))
 =\pi(Z+i)(\overline W-i)\,K_W(Z)
 =\alpha(Z)\overline{\alpha(W)}\,K_W(Z),
 \qquad \alpha(Z)=\sqrt\pi\,(Z+i).
$$
For upper-half-plane nodes $Z_j$ and the same disk targets $w_j$, the matrix with entries $(1-w_i\overline{w_j})K_{Z_j}(Z_i)$ is therefore diagonally congruent to the disk Pick matrix. Composition with $\chi$ transfers holomorphy and preserves the supremum norm. The factor also agrees with the boundary measures, since $|d\arg\chi(x)|/(2\pi)=dx/[\pi(1+x^2)]$. The line kernel uses $L^2(dx)$ and inverse Fourier phase $e^{2\pi itZ}$ on positive frequencies. [Line kernel](14-hardy-reproducing-kernel.md#lemma-1-the-kernel-and-the-exact-evaluation-norm) · [Line Fourier convention](14-hardy-boundary-and-riesz-projections.md#definitions-and-inherited-results)

**References.** Pick’s original disk-of-values criterion is in §6, pp. 20–21. Nevanlinna’s 1919 dissertation treats finite interpolation in its first section. For the modern matrix proof and singular case see Marshall’s Theorems 1–2 and Corollary 1, printed pp. 220–222. [Pick’s original scan](https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0077/PPN235181684_0077.pdf#page=27) · [Nevanlinna’s dissertation record](https://katalog.slub-dresden.de/id/0-1186398027) · [Marshall’s proof](https://scispace.com/pdf/an-elementary-proof-of-the-pick-nevanlinna-interpolation-2hqv0ekdbj.pdf#page=2)

**Scope.** The result is classical analytic background. The source ledger traces the fixed formal Schwarz, Gram and Schur-complement ingredients and the distinct A2 scattering and Gram consumers. The disk multiplier and interpolation arguments above are [Expository]. [Chapter 14](14-masullos-trace-formula-route.md#14427-fourier-convolution-and-the-reflected-mellin-multiplier) · [Declaration and literature ledger](../sources/SOURCES.md#ch14-pick-interpolation-sources)
