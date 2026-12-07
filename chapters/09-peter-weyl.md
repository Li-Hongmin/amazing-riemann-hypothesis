# Peter–Weyl: matrix coefficients and compact-group Fourier series

## Motivation

The functions $z^n$ on the circle turn translation into multiplication by scalars. On a nonabelian compact group, the entries of unitary representations take their place. Translation mixes the rows and columns of each representation matrix. The dimension of the representation determines the normalization of the Fourier coefficients.

There are two approximation questions. Which finite sums approximate a continuous function uniformly? Which coefficients give an orthogonal expansion in $L^2$? Both depend on having enough finite-dimensional representations to tell points apart. We obtain these representations from compact convolution on the regular representation.

This classical companion serves [Chapter 9, §9.4.30](09-heights-slopes-and-near-orthogonality.md#9430-recovering-the-k-finite-vectors-of-the-generated-closure) and the [representation-theoretic background of Chapter 12](12-galois-representations-and-local-langlands.md#124-lemmas-and-proofs). The textbook proofs and calculations are [Expository]. [Historical and declaration sources](../sources/peter-weyl-source-map.md)

## Two examples to keep in view

On $S^1$, the function $3-z+2z^{-2}$ has three frequencies. Projection onto a frequency extracts a single integral against its conjugate.

On $\mathrm{SU}(2)$ write
$$
u(z,w)=\begin{pmatrix}z&w\\-\overline w&\overline z\end{pmatrix},
\qquad |z|^2+|w|^2=1.
$$
Its four entries form one Fourier block. The formula $u_{11}(xy)=u_{11}(x)u_{11}(y)+u_{12}(x)u_{21}(y)$ mixes two entries. We will compute the projection onto this block directly from Haar integration.

## Definitions and analytic inputs

Let $K$ be compact Hausdorff and $dk$ its normalized regular Borel Haar measure. Existence and uniqueness of Haar measure are inputs. A right translate of a left Haar probability is also a left Haar probability. Inversion takes a right Haar probability to a left one. Thus $dk$ is invariant under both translations and inversion. Every nonempty open set has positive measure because finitely many of its left translates cover $K$. Consequently continuous representatives in $L^2(K)$ are unique.

A unitary representation $U$ on a complex Hilbert space $H$ is **strongly continuous** if every map $k\mapsto U(k)v$ is norm continuous. Inner products here are linear in the first variable. For a finite-dimensional unitary representation $\pi$ on $V_\pi$, let $c^\pi_{v,w}(k)=\langle\pi(k)v,w\rangle$. In an orthonormal basis set $c^\pi_{ij}=c^\pi_{e_j,e_i}$ and $d_\pi=\dim V_\pi$. Let $\widehat K$ contain one representative per equivalence class of continuous finite-dimensional irreducible unitary representations and put
$$
\mathcal C_\pi=\operatorname{span}\{c^\pi_{ij}:1\le i,j\le d_\pi\},
\qquad \mathcal A=\operatorname{span}\bigcup_{\pi\in\widehat K}\mathcal C_\pi .
$$
A vector is $K$-finite if its orbit spans a finite-dimensional complex vector space. In a finite-dimensional unitary representation, an invariant subspace has an invariant orthogonal complement, so induction on dimension gives an irreducible splitting. Any continuous finite-dimensional complex representation of $K$ admits an invariant positive-definite inner product by averaging $\langle\pi(k)v,\pi(k)w\rangle$ over $k$. The averaged diagonal is strictly positive for $v\ne0$ because every $\pi(k)$ is invertible. Thus the unitary convention covers every finite-dimensional continuous irreducible up to change of inner product.

Regularity gives density of $C(K)$ in $L^2(K)$. For a Borel set $E$ choose compact $F\subset E$ and open $O\supset E$ with $|O\setminus F|<\epsilon$. Normality gives a continuous function between $0$ and $1$ equal to $1$ on $F$ and zero outside $O$. Its squared $L^2$ error against $\mathbf 1_E$ is at most $\epsilon$. Approximate simple functions this way. The completed measure gives the same $L^2$ classes.

The left and right regular actions are
$$
(L_gf)(x)=f(g^{-1}x),\qquad (R_gf)(x)=f(xg).
$$
Both are invertible isometries. For $f\in C(K)$, the norms $\|L_gf-f\|_\infty$ and $\|R_gf-f\|_\infty$ tend to zero at $e$. For each $x$, joint continuity gives a product neighborhood of $(e,x)$ on which the difference is small. A finite cover in the $x$ variable gives one neighborhood of $e$ working for all $x$. Density, the triangle inequality and isometry extend this to strong continuity in $L^2$.

## Schur orthogonality

**Lemma 1.** For $\pi,\tau\in\widehat K$,
$$
\int_K c^\pi_{ij}(k)\overline{c^\tau_{ab}(k)}\,dk
=\begin{cases}
\delta_{ia}\delta_{jb}/d_\pi & \pi=\tau,\\
0 & \pi\ne\tau .
\end{cases}
$$

**Proof.** Average a linear map $B:V_\tau\to V_\pi$ by setting $\mathcal I(B)=\int_K\pi(k)B\tau(k)^\dagger\,dk$. Left invariance gives $\pi(g)\mathcal I(B)=\mathcal I(B)\tau(g)$. A nonzero intertwiner between irreducibles is invertible by its kernel and image. An endomorphism commuting with an irreducible action is scalar because its eigenspace for any complex eigenvalue is invariant. An invertible intertwiner between unitary irreducibles can be scaled to a unitary intertwiner because its positive adjoint product commutes with the source action and hence is scalar. Thus $\mathcal I(B)=0$ for distinct representatives. When $\pi=\tau$, trace invariance gives $\mathcal I(B)=(\operatorname{tr}B/d_\pi)I$. Take $B$ to send $e_b$ to $e_j$ and kill the other basis vectors. The $(i,a)$ entry is the claimed integral. $\square$

In particular $\mathcal C_\pi$ has dimension $d_\pi^2$ and the entries $\sqrt{d_\pi}\,c^\pi_{ij}$ are orthonormal across all blocks.

## Compact convolution supplies representations

**Lemma 2.** For each open symmetric neighborhood $N$ of $e$ there exists $h_N\in C(K)$ supported in $N$, nonnegative, of integral one, with $h_N(t^{-1})=h_N(t)$. The operator
$$
T_N f(x)=\int_K h_N(x^{-1}y)f(y)\,dy
        =\int_K h_N(t)f(xt)\,dt
$$
is compact and self-adjoint on $L^2(K)$, commutes with $L_g$ for every $g$, and takes values in continuous representatives. The $T_N$ converge strongly to the identity as $N$ shrinks, with uniform convergence on each $f\in C(K)$.

**Proof.** Choose an open neighborhood of $e$ whose closure lies in $N$. By normality take a continuous bump between zero and one, zero outside that neighborhood, with value one at $e$. Average with its inverse pullback and divide by its positive integral. Symmetric neighborhoods directed by reverse inclusion give the net.

The map $x\mapsto h_N(x^{-1}\cdot)$ is sup-norm continuous by joint continuity and the finite-cover argument above. Integrating against $f\in L^2\subset L^1$ gives a continuous representative. The kernel is Hermitian by inversion symmetry. To justify compactness and product measurability, use Stone–Weierstrass on $K\times K$ for the algebra of finite sums $a(x)b(y)$ with continuous scalar factors. These functions separate points by normality of $K$. Each resulting kernel has finite rank as an integral operator. A uniform kernel error of $\epsilon$ bounds the $L^2$ operator-norm error by $\epsilon$ since Haar has mass one. Thus the kernel is product measurable and the operator is compact. Fubini and Hermitian symmetry give self-adjointness.

Changing $y=gz$ proves $T_N L_g f(x)=T_N f(g^{-1}x)$. The second integral is also the norm integral of $h_N(t)R_t f$ in $L^2$. This holds on $C(K)$ by integration, and on all $L^2$ by density and boundedness. Norm integrals here exist since continuous Hilbert-valued functions on compact spaces have compact, hence separable, range. In both norms the error is bounded by $\sup_{t\in N}\|R_tf-f\|$ in the corresponding norm. Continuity of translation makes this tend to zero. $\square$

**Lemma 3.** The finite-dimensional continuous irreducible unitary representations separate points.

**Proof.** For fixed $N$, the compact self-adjoint spectral theorem says that $\overline{\operatorname{ran}T_N}$ is the closed span of its nonzero eigenspaces. An infinite orthonormal sequence in an eigenspace for $\lambda\ne0$ would have images at pairwise distance $\sqrt{2}|\lambda|$, contradicting compactness. Each such space is invariant under all $L_g$ by commutation. Its unitary action is strongly continuous by restriction from $L^2$, which in finite dimension gives continuity of the representation. By Lemma 2, the span of these spaces over all $N$ is dense in $L^2$.

If $g\ne e$ acted trivially on every such space, $L_g$ would be the identity on the dense span, hence on $L^2$. Choose $f\in C(K)$ with $f(g^{-1})\ne f(e)$ by normality. The continuous difference $L_g f-f$ is nonzero at $e$, so has positive $L^2$ norm. Therefore some eigenspace detects $g$. Some irreducible summand does as well, by the finite-dimensional splitting. For $x\ne y$ use $g=x^{-1}y$. The matrices of that summand at $x$ and $y$ differ, so an entry separates the two points. $\square$

**Remark.** Right translates in the convolution yield eigenspaces invariant under the left action. The kernel needs inversion symmetry for self-adjointness. Commutation with one regular action suffices.

## Uniform and Hilbert forms of Peter–Weyl

**Theorem 4.** For every compact Hausdorff $K$, $\mathcal A$ is a uniformly dense subalgebra of $C(K)$, and
$$
L^2(K)=\widehat{\bigoplus}_{\pi\in\widehat K}\mathcal C_\pi
$$
as a Hilbert orthogonal direct sum.

**Proof.** The trivial representation gives $1$. The product of two coefficients is the coefficient of the tensor representation on the corresponding pure tensors. That representation is unitary and splits in finite dimension, so its coefficients are finite sums of irreducible coefficients. Complex conjugation gives coefficients of the conjugate representation, which splits by the same argument. This proves the unital self-conjugate algebra property. Lemma 3 gives separation without using the density theorem. Stone–Weierstrass gives uniform density. Density of $C(K)$ in $L^2$ and $\|f\|_2\le\|f\|_\infty$ give density in $L^2$. Lemma 1 identifies the orthogonal blocks. $\square$

For $f\in L^2(K)$ define $\widehat f(\pi)=\int_K f(k)\pi(k)^\dagger\,dk$. Its $(j,i)$ entry is $\langle f,c^\pi_{ij}\rangle_{L^2}$. In each block the orthonormal basis from Lemma 1 gives
$$
P_\pi f(x)=d_\pi\,\operatorname{tr}(\widehat f(\pi)\pi(x)),\qquad
\|f\|_2^2=\sum_{\pi\in\widehat K}d_\pi\|\widehat f(\pi)\|_{\mathrm{HS}}^2 .
$$
The squared Hilbert–Schmidt norm is the sum of squared absolute values of matrix entries. Fourier inversion means $f=\lim_F\sum_{\pi\in F}P_\pi f$ in $L^2$, directed by finite subsets $F$ of $\widehat K$. Each $f$ has at most countably many nonzero blocks, since for each $m\ge1$ only finitely many of their squared norms can be at least $1/m$.

If $K$ is second countable, $L^2(K)$ is separable. In the regularity argument for an indicator, cover the compact inner approximation by finitely many basic open sets contained in the outer approximation. Rational complex simple combinations of indicators of finite unions of basic opens then form a countable dense set. The orthonormal family from Lemma 1 is countable, so $\widehat K$ is countable. The general Hilbert sum needs no second countability assumption.

For $R_g$, each fixed row is a copy of $\pi$, by $c^\pi_{ij}(xg)=\sum_b c^\pi_{ib}(x)c^\pi_{bj}(g)$. For $L_g$, each fixed column transforms by the contragredient because $\pi(g^{-1})_{ia}=\overline{\pi(g)_{ai}}$. In particular the label for the same block in the two regular actions is dualized.

## Compact-finite vectors in a Hilbert representation

**Corollary 5.** For any strongly continuous unitary representation $U$ of $K$ on $H$, the $K$-finite vectors form a dense linear subspace. The orthogonal projection onto the $\pi$-isotypic subspace, meaning the closed span of invariant copies of $\pi$, is
$$
Q_\pi v=d_\pi\int_K\overline{\chi_\pi(k)}\,U(k)v\,dk,\qquad
\chi_\pi(k)=\operatorname{tr}\pi(k).
$$

**Proof.** For continuous $a$, put $U(a)v=\int_K a(k)U(k)v\,dk$. The norm integral satisfies $\|U(a)v\|\le\|a\|_1\|v\|$. Left invariance gives $U(g)U(a)v=U(L_g a)v$. When $a\in\mathcal A$, its translates lie in a finite sum of coefficient spaces, so $U(a)v$ is $K$-finite. Strong continuity gives $\|U(h_N)v-v\|\le\sup_{k\in N}\|U(k)v-v\|\to0$. First choose $N$, then approximate $h_N$ uniformly by $a\in\mathcal A$, using Theorem 4. The operator bound proves density. The sum of two finite orbit spans is finite-dimensional, giving the linear-subspace assertion.

On a finite orbit span, split into unitary irreducibles. On a constituent $\tau$, Lemma 1 shows that $d_\pi\int_K\overline{c^\pi_{ij}(k)}\tau(k)\,dk$ is $E_{ij}$ for $\tau=\pi$ in matching coordinates, and zero otherwise. The diagonal sum acts as identity on the $\pi$ constituents and zero on the other constituents. Since the finite orbit spans form a dense union and $Q_\pi$ is bounded, its image lies in the closed span of the $\pi$ copies and it fixes that span. It is self-adjoint on the dense subspace of $K$-finite vectors by the same finite-dimensional calculation, and hence on $H$. For the trivial type the projector is the Haar average. $\square$

**Remark on smoothness.** For a compact Lie group, every $K$-finite vector has a smooth *restricted* orbit map by automatic smoothness of the continuous homomorphism into the unitary group of its finite-dimensional span. If $K$ is a compact Lie subgroup of a Lie group $G$ with a strongly continuous unitary action, a smooth $K$-finite vector commonly means a $K$-finite vector in $H^\infty$, the space of vectors with smooth $G$-orbit maps. These vectors are also Hilbert-norm dense. Indeed, average $U(g)v$ against smooth compactly supported bumps on $G$ of left Haar integral one with supports shrinking to the identity. Strong continuity gives convergence to $v$. The averages are smooth because acting by $x$ translates the scalar bump to $\psi(x^{-1}g)$, whose derivatives can be taken under the integral with common compact support locally in $x$. For a smooth vector $w$, $U(a)w$ with $a\in\mathcal A$ remains smooth, by differentiating the integral of $a(k)U(xk)w$ over compact $K$. Apply the corollary's approximation to $w$. In the translation action of $G=\mathbb R$ on $L^2(\mathbb R)$ with $K=\{0\}$, every vector is $K$-finite but the indicator of $[0,1]$ has difference quotient of norm $\sqrt{2/|t|}$ for $0<|t|<1$. Ambient smoothness is a separate condition.

## The circle by hand

A finite-dimensional unitary irreducible of $S^1$ is one-dimensional, because each representing operator commutes with the abelian action and is therefore scalar. The continuous characters are $z\mapsto z^n$, $n\in\mathbb Z$. Indeed pull back a character by $t\mapsto e^{it}$ and use the continuous argument lift on $\mathbb R$ with value zero at zero. The difference between the lifted value at $t+s$ and the sum at $t,s$ is continuous and takes values in $2\pi\mathbb Z$, so is zero by its value at $(0,0)$. The lift is continuous additive and hence linear. Periodicity forces its slope to be integral. Direct integration gives
$$
\frac1{2\pi}\int_0^{2\pi}e^{i(n-m)\theta}\,d\theta=\delta_{nm}.
$$
Thus $P_nf(z)=\widehat f(n)z^n$ with $\widehat f(n)=(2\pi)^{-1}\int_0^{2\pi}f(e^{i\theta})e^{-in\theta}\,d\theta$. For $3-z+2z^{-2}$ the coefficients at $0,1,-2$ are $3,-1,2$ and the squared norm is $14$.

For an infinite series take $f(e^{i\theta})=\theta-\pi$ for $0<\theta<2\pi$. Its mean is zero. Integration by parts gives $\widehat f(n)=i/n$ for $n\ne0$. The boundary term gives $i/n$ and the remaining exponential has mean zero. Pairing positive and negative frequencies and applying Parseval gives
$$
f(e^{i\theta})=-2\sum_{n\ge1}\frac{\sin(n\theta)}{n}\quad\text{in }L^2,
\qquad \frac{\pi^2}{3}=2\sum_{n\ge1}\frac{1}{n^2}.
$$
The left side of the last equality is $(2\pi)^{-1}\int_0^{2\pi}(\theta-\pi)^2\,d\theta$.

## The standard representation of SU(2) by hand

The standard representation $u$ is irreducible. An invariant line for the diagonal circle would be a coordinate line, and $u(0,1)$ exchanges those lines. Haar probability in the coordinates $(z,w)$ is the normalized round surface measure on the unit sphere in $\mathbb C^2$. Left multiplication acts real-linearly on the coordinate space and preserves the Frobenius norm, which is $\sqrt2$ times the coordinate norm. It therefore preserves round surface measure. Haar uniqueness identifies its normalization.

For $0<t<1$, set $z=\sqrt t\,e^{i\alpha}$ and $w=\sqrt{1-t}\,e^{i\beta}$. The induced metric in $(t,\alpha,\beta)$ is diagonal with entries $1/(4t(1-t)),t,1-t$. The surface element is $\frac12\,dt\,d\alpha\,d\beta$, and the two excluded circles have surface measure zero. Normalization gives $dt\,d\alpha/(2\pi)\,d\beta/(2\pi)$. In particular $t$ is uniform on $[0,1]$ and has moments $\int t^m\,du=1/(m+1)$ for integers $m\ge0$.

Let $c$ be the column with entries $(u_{11},u_{12},u_{21},u_{22})=(z,w,-\overline w,\overline z)$. The entries have distinct phase frequencies and zero means. The diagonal squared norms integrate to $1/2$ by the moments of $t$ and $1-t$. For bilinear products, only opposite phases survive. This gives all second-order integrals, with the other conjugation patterns obtained by conjugation and transpose.
$$
\int cc^\dagger\,du=\tfrac12 I_4,\qquad
\int cc^{\mathsf T}\,du=\tfrac12
\begin{pmatrix}0&0&0&1\\0&0&-1&0\\0&-1&0&0\\1&0&0&0\end{pmatrix}.
$$
In particular $\int u_{11}u_{22}\,du=1/2$ and $\int u_{12}u_{21}\,du=-1/2$. Equivalently $\int u_{ij}u_{ab}\,du=\varepsilon_{ia}\varepsilon_{jb}/2$, where $\varepsilon_{12}=1$, $\varepsilon_{21}=-1$ and the diagonal is zero. Thus the average of $u\otimes u$ is the rank-one projection onto $(e_1\otimes e_2-e_2\otimes e_1)/\sqrt2$. The conjugated products give $\int uBu^\dagger\,du=(\operatorname{tr}B/2)I_2$ for any complex $2$-by-$2$ matrix $B$.

The coefficient-block projection is
$$
P_u f=2\sum_{i,j=1}^2\left(\int f\,\overline{u_{ij}}\,du\right)u_{ij}.
$$
For $f=z|z|^2$, three entries vanish by phase integration and $\int f\,\overline z\,du=\int t^2\,du=1/3$. Hence $P_u f=2z/3$. The squared norm of $f$ is $1/4$, and that of its projection is $2/9$, leaving $1/36$ for the squared residual. For $|z|^2$ the projection is zero while projection onto constants gives $1/2$.

## What the hypotheses buy

**Removing compactness.** In the translation action of $\mathbb R$ on $L^2(\mathbb R)$, a nonzero finite-dimensional invariant subspace would contain a common eigenvector for the commuting unitary operators, by finite-dimensional splitting and the scalar argument for abelian groups. Under translation by $1$, the modulus of that eigenvector is invariant almost everywhere. The integral of its squared modulus is the same on all intervals $[j,j+1)$, $j\in\mathbb Z$. Square integrability forces those integrals to vanish. Thus the finite-orbit-span subspace is zero. Haar probability is unavailable because Lebesgue measure is infinite and every Haar measure is proportional to it.

**Replacing $L^2(K)$ by $C(K)$ in the Hilbert sum.** The circle sawtooth above has no continuous representative. Any such representative would agree with $\theta-\pi$ throughout the open arc by continuity and positivity on open sets, so would have incompatible limits at the omitted point. Its continuous Fourier partial sums are Cauchy in the Haar inner-product norm with no limit in $C(S^1)$ in that norm. Uniform density instead gives approximation in the sup norm by finite coefficient sums. That approximation theorem puts no condition on the convergence of the orthogonal partial sums in the sup norm.

## The archive interface in P10

**The regular actions [Expository].** Here the Hilbert sum is on $L^2(K,dk)$. In A2, $K$ is the compact block unitary subgroup of the matrix group preserving a signature form. The right regular representation in use acts on the $L^2$ space of that ambient group with its own Haar measure. The classical corollary applies to its restriction as an *action* on the same Hilbert space. The ambient $L^2$ vectors are almost-everywhere classes. Evaluating them on the subgroup or identifying them with a chosen derived module would require further input.

**The ambient action and the compact probability [Lean, read].** <code>DefsRep.lean:35–48</code> records strong orbit continuity and the derived action on a chosen submodule. <code>SquareIntegrableInnerProduct.lean:12–23,77–80</code> defines the ambient space and action and identifies right translation almost everywhere. <code>RregRep.lean:94–150</code> uses the measure-preserving $L^p$ action for continuity and transports through the signature-matrix realization. The separate <code>UnGrpHaarProbExists.lean:14–23</code> normalizes Haar on the compact unitary group. The two applications at <code>KdMeasImageProd.lean:60–61</code> supply the block probabilities for a local measure comparison. [Pinned lines and reading limits](../sources/peter-weyl-source-map.md)

**The fixed-layer step [Lean, read].** <code>PropsKfin.lean:17–48</code> proves invariance of the orthogonal complement and commutation with the orthogonal projection. It obtains surjectivity on the specified finite-dimensional stable space from the isometry and finite dimension. In <code>kfin_key</code>, subtract the projection onto the chosen layer. A nonzero remainder pairs with a vector of the dense generated module. A larger layer and the orthogonal difference give a finite-dimensional derived-stable space. At line 219, <code>kStable_of_isKStableSub</code> uses the orbit exponential series and finite-dimensional closedness to transport this stability to the group. After removing the part of that space orthogonal to the given $S$, choose a highest-weight vector in the remaining finite space. Its projection to $S$ is nonzero. At lines 281–283, <code>isWtOn_iff</code> turns the derived diagonal eigenvalues into a group torus character via a scalar orbit ODE, and the commuting projection preserves that weight. The cutoff places that highest-weight vector in the selected layer although it is orthogonal to it. The wrapper <code>data_kfin_le</code> uses the Casimir/gap cutoff for each of the finitely many torus weights in $S$ and takes their maximum. The earlier [fixed-layer proof](09-heights-slopes-and-near-orthogonality.md#9430-recovering-the-k-finite-vectors-of-the-generated-closure) supplies the cutoff.

**Direct consumers [Lean, read].** <code>PropsLowK.lean:27</code> puts the specified lowest compact type in the generated module before extracting a highest vector and invoking the lowest-weight result. <code>DatumEmbeddingMemHlam.lean:277–291</code> transports the given subspace into ambient $L^2$ and obtains inclusion in the algebraic datum <code>kfinLam</code>. Both conclusions give exact membership under the original hypotheses. To test the role of these hypotheses, let the circle act trivially on $\ell^2$. The finite-support vectors give a dense invariant subspace, while every vector is $K$-finite. Thus density and invariance of a chosen subspace alone cannot give the recovery. [Declaration and consumer register](../sources/peter-weyl-source-map.md)

**A separate compact completeness body [Lean, read].** The file <code>ComplexWhittaker/PeterWeyl.lean:429–432</code> delegates a specialized vanishing test on $U(2)$ to <code>Gwa7.eq_zero_of_forall_integral_coeff</code>. In its underlying proof, the four matrix coordinates separate points. The determinant relation and the adjugate let the annihilating functional extend from powers of rank-one tests times determinant powers to the algebra generated by coordinates and their conjugates. The production body applies the complex Stone–Weierstrass theorem to that algebra, then tests against the conjugate of the original function and uses injectivity of the continuous-function map to $L^2$. <code>KTypeExist.lean:24–62</code> uses the vanishing test on a continuous diagonal coefficient and evaluates it at the identity. The related <code>CoefInj.lean:12–29</code> uses translated tests and a nonzero determinant factor. This is completeness for specified tests on a fixed compact matrix group. [Exact production locations](../sources/peter-weyl-source-map.md#the-specialized-u2-completeness-body)

## Notes on provenance and scope

The theorem is classical work of Peter and Weyl. Knapp's account gives the Schur relations and the compact-operator proof of the $L^2$ theorem. Here a symmetric approximate identity gives a direct proof of point separation before the uniform density argument. The chapter supplies compact-group background for P14 [Expository]. The arithmetic Galois and partial local Langlands steps have their own entries in the [proof map](../notes/proof-map.md). Kernel replay and compiled Main reachability for this slice are [Open] in this run. [Literature and source map](../sources/peter-weyl-source-map.md)
