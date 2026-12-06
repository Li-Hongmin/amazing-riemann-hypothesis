# Resolution fibres and sheet-sum comparison

*Chapter 18 companion. Living draft.*

## Motivation

A projection to an affine space gives two ways to describe a point above a base value. On the original variety we have a Segre vector normalized by its first projected coordinate. On a resolution we have a point in a holomorphic chart, together with a local inverse of the projection when its derivative is invertible. To compare the two sums of densities, we need to answer two questions. Which resolved point gives each normalized vector? Does the density assigned by a chosen sheet agree with the density transported from that resolved point?

The first question is about fibres. A point can be exceptional because it lies over the resolution's excluded locus, or because its projected coordinate vanishes or the affine projection is singular. The second question involves two operations: rescaling the blocks of a lift and inverting the projection in source coordinates. Keeping track of them gives the weight and the squared complex Jacobian in the same summand. This is the ordinary resolution comparison for one variety and one section. It enters the chapter on [divisor pushforward](18-divisor-pushforward-and-fibre-densities.md) as a lower supply. The [weighted area companion](18-weighted-area-formula-and-integrable-sheet-sums.md) treats the separate passage to integrals. [Pinned source register](../sources/SOURCES.md#ch18-resolution-fibre-sources)

## Worked examples

For one complex variable the density convention used below is
$$
M(\phi)(z)=\frac{2}{\pi}\frac{\partial^2\phi}{\partial z\,\partial\bar z}(z)
          =\frac{1}{2\pi}\Delta\phi(z).
$$
In particular, `maDensity` and `maDens` both give $b/(\pi(1+b|z|^2)^2)$ for $\phi(z)=\tfrac12\log(1+b|z|^2)$, since $\partial_z\phi=b\bar z/(2(1+b|z|^2))$.

### Example 1. A smooth power cover

Fix $m\ge 2$. Embed the projective line by the degree-$m$ Veronese coordinates $(X_0,\ldots,X_m)=(U^m,U^{m-1}V,\ldots,V^m)$ in one projective block. Project by $\Psi(X)=(X_0,X_m)$. The two entries never vanish together. In the source parameter $z=V/U$ the affine projection is $q(z)=z^m$ and the normalized Segre vector is $w=(1,z,\ldots,z^m)$. At infinity use $v=U/V$ and the inverse target parameter $1/y$, in which the projection is $v\mapsto v^m$. The projective branch values are exactly $0$ and $\infty$. Both have a single preimage of local degree $m$. Away from them the derivative is nonzero. For every affine $y=\rho e^{i\theta}\ne 0$, the complete list of preimages is
$$
z_k=\rho^{1/m}\exp(i(\theta+2\pi k)/m),\qquad 0\le k<m.
$$
Indeed their moduli and arguments exhaust the two conditions on $z^m$. Their Segre vectors are distinct by the $X_1$ entry. Replacing $\theta$ by $\theta+2\pi$ permutes the list.

Use the identity resolution of the Veronese line with $J=(1)$. For the arithmetic data, $P$ is the kernel of $X_j\mapsto U^{m-j}V^j$ over $\mathbb Z$. It is horizontal, prime and homogeneous, with each $X_j$ surviving. Its quotient is integral over $\mathbb Z[U^m,V^m]$, since $X_j^m=X_0^{m-j}X_m^j$ there. Thus its Krull dimension is $3$, as required for $e=1$ and one block. The same relations imply that a nonzero cone point has $X_0$ or $X_m$ nonzero. On $X_0\ne0$ the relations $X_0^{j-1}X_j=X_1^j$ recover the chart of the line, and reversing the coordinates gives the second chart. These charts give the holomorphic lifts, orbit compatibility, and the inverse to the projective parametrization. The local affine maps are immersions because the displayed chart recovers $z$ (or $v$) by a coordinate ratio. For $J=(1)$ the source set over $J$ is empty. Any $f$ tested by the resolution's SNC field has no zeros on the cone points, so its evaluation in each lift is already a holomorphic unit and the list of divisor factors can be empty.

Take the section $s=2X_0$ and use the same smooth degree-one metric for the weight and for the single potential,
$$
h(X)=\left(\sum_{j=0}^m\binom mj|X_j|^2\right)^{1/2}.
$$
On the lift $(1,z,\ldots,z^m)$, the binomial theorem gives $h=(1+|z|^2)^{m/2}$. Write $r=\rho^{1/m}$. At every $z_k$ the weight is $g_k=\log 2-(m/2)\log(1+r^2)$ and the source density is $m/(\pi(1+r^2)^2)$. Since $|q'(z_k)|^2=m^2r^{2m-2}$, each resolved term is
$$
T_k=\frac{g_k}{\pi m\,r^{2m-2}(1+r^2)^2}.
$$
On a small disk about $y$, write $z_k(y')$ for the holomorphic inverse through $z_k$. The normalized sheet is $(1,z_k(y'),\ldots,z_k(y')^m)$. Differentiating $z_k(y')^m=y'$ gives $z_k'(y)=1/(m z_k^{m-1})$. Differentiating the sheet potential $\tfrac m2\log(1+|z_k(y')|^2)$ gives $m|z_k'(y)|^2/(\pi(1+r^2)^2)$ in the density convention above. Its weight at the centre is $g_k$. The two finite sums therefore both equal
$$
\frac{\log 2-(m/2)\log(1+r^2)}{\pi r^{2m-2}(1+r^2)^2}.
$$

In the alternative source coordinate $v=1/z$ at any of these points, the local lift is $(v^m,v^{m-1},\ldots,1)$. Its potential and projection are $\tfrac m2\log(1+|v|^2)$ and $v^{-m}$. The quotient of density by the squared projection derivative is
$$
\frac{|v|^{2m+2}}{\pi m(1+|v|^2)^2}
 =\frac{1}{\pi m r^{2m-2}(1+r^2)^2}.
$$
The weight is $\log(2|v|^m/(1+|v|^2)^{m/2})=g_k$. Multiplying this lift by $v^{-m}$ recovers the normalized vector and adds to the potential the harmonic term $-m\log|v|$. At $y=0$, the resolved regular fibre is empty and the original set fibre consists of $(1,0,\ldots,0)$. A sheet there would give a holomorphic $z(y')$ with $z(0)=0$ and $z(y')^m=y'$. The orders at zero would give $m\operatorname{ord}_0(z)=1$, which is impossible. The definition assigns zero to that original summand, so both sums are zero there as well. This equality at the excluded value is a feature of the example. Here $N_J$ is empty and $N_B=\{0\}$. Above $\infty$ the first projected coordinate is zero, outside the affine target of the comparison. With $m=1$ there is one preimage everywhere on the projective line and no branch value.

### Example 2. A node with two local branches

Take the germ $C$ given by $Y(Y-2X)=0$ over $\mathbb C$ with projection $(X,Y)\mapsto X$. Its normalization consists of two disks with coordinates $t$, labelled by $a=0,2$, and maps $\nu_a(t)=(t,at)$. To see the normalization directly, restrict a holomorphic germ $F(X,Y)$ to the two lines. The resulting pair $(f_0(t),f_2(t))$ has equal constant terms. Every such pair occurs via $f_0(X)+Y(f_2(X)-f_0(X))/(2X)$. The kernel is $(Y(Y-2X))$: vanishing on $Y=0$ first gives a factor $Y$ and then vanishing on $Y=2X$ gives the second factor. The full product of the two disk local rings is obtained by adjoining $(0,1)$, an idempotent satisfying a monic equation. The element $(t,t)$ is a non-zero-divisor, and dividing by powers of it puts any pair of meromorphic germs in the total fraction ring of the curve germ. The product of the disk rings is integrally closed there, since each one-variable holomorphic local ring is a discrete valuation ring. It is the integral closure and separates the two points over the node. [Stacks Project, Lemma 29.55.3 and Remark 53.19.9](../sources/SOURCES.md#ch18-resolution-fibre-sources)

In the single homogeneous block use lifts $(1,t,at)$ and projection $(X_0,X_1,X_2)\mapsto(X_0,X_1)$. Work over $|y|<\epsilon<1/4$. Put the node in the exceptional set downstairs and both preimages in the bad set upstairs. Both projections $q_a(t)=t$ have derivative $1$. For every $0<|y|<\epsilon$ the original fibre has exactly $(1,y,0)$ and $(1,y,2y)$, with unique regular preimages $(0,y)$ and $(2,y)$ in the respective disks. The normalized sheets are $\gamma_a(y')=(1,y',ay')$.

Use $h(X)=\sqrt{|X_0|^2+|X_1|^2+|X_2|^2}$ for both metrics and the section $s=2X_0$. Set $b_a=1+a^2$, so $b_0=1$ and $b_2=5$. Both the resolved term in $t$ and the normalized sheet term at $y$ are
$$
T_a(y)=\left(\log 2-\tfrac12\log(1+b_a|y|^2)\right)
       \frac{b_a}{\pi(1+b_a|y|^2)^2}.
$$
Here the source potential is $\tfrac12\log(1+b_a|t|^2)$ and the sheet potential is the same expression with $y'$ in place of $t$. The two sums equal $T_0(y)+T_2(y)$.

To check a varying coordinate change, put $v=t/(1+t)$ in either disk. Then $t=v/(1-v)$, with derivative $(1-v)^{-2}$. The potential in $v$ has density $b_a|1-v|^{-4}/(\pi(1+b_a|t|^2)^2)$, obtained by differentiating the composed potential. Projection in that chart has squared derivative $|1-v|^{-4}$, which cancels exactly. For a second lift of the same sheet prior to normalization, use $(1+t)(1,t,at)$. It changes the potential by $\log|1+t|$ and leaves the weight invariant because the numerator and the metric acquire the same factor $|1+t|$. Normalization divides that lift by $1+t$ and returns the displayed sheet. The coordinate change and the lift change thus leave each of the two regular terms unchanged for different reasons.

At $y=0$ the full resolved fibre has two distinct points and the normalized original set fibre has one vector $(1,0,0)$. Both branches give sheets through that vector, with respective weighted densities $\log 2/\pi$ and $5\log 2/\pi$. The original summand defined by a choice can take either value. In fact an analytic sheet through the node must use one of the two branches, since its normalized last coordinate $Y(y')$ satisfies $Y(y')(Y(y')-2y')=0$ as a holomorphic germ. The good resolved fibre is empty and its sum is zero. Both exceptional base sets of the local comparison are $\{0\}$, and this value also exhibits why sheet-choice independence is an a.e. assertion. This is a local model of the conditional theorem. The displayed two-line equation is reducible and supplies no prime $P$ of the required kind, and the two disks supply no compact global `AnLogRes`. The computations use only the displayed local geometry.

## Definitions and the exact hypotheses

Fix a finite block index type $K$, a finite coordinate type $\iota_k$ in each block, ideals $P,J$ in $\mathbb Z[Z_{ki}]$, and $e\in\mathbb N$. The set $C_P=\operatorname{mcPts}(P)$ consists of complex coordinate arrays with a nonzero entry in every block at which every member of $P$ evaluates to zero. Write $C_J$ for the corresponding set for $J$. For $z\in C_P$ set
$$
S(z)_i=\prod_{k\in K} z_{k,i(k)},\qquad i\in\prod_{k\in K}\iota_k.
$$
Block rescaling by $c=(c_k)$ multiplies the $k$-th block by $c_k\ne0$. Two lifts in the same orbit differ by such a rescaling. For the linear map $\Psi$ from the Segre vector space to $\mathbb C^{e+1}$ put
$$
F_y=\{w:\exists z\in C_P, S(z)=w, \Psi w=(1,y)\}.
$$
Normalization in this definition means the affine representative $\Psi(w)_0=1$. The normalization of a singular curve, as in Example 2, is a different construction.

The hypotheses `IsArithVar P (e + 1)` and `IsGoodProj P Ψ` say that $K$ is nonempty, $P$ is a relevant multihomogeneous prime horizontal over $\mathbb Z$, $\dim(\mathbb Z[Z]/P)=e+1+|K|$, and $\Psi S(z)\ne0$ for every $z\in C_P$. Relevance means some variable in each block lies outside $P$. Horizontality means $P\cap\mathbb Z=0$. In particular the good-projection condition concerns the whole projected vector.

An input $R:\operatorname{AnLogRes}(P,J,e)$ includes a compact Hausdorff space $X$ with a finite holomorphic atlas of complex dimension $e$. For each $x\in X$ it gives an open neighbourhood $U_x$ and a holomorphic lift $\ell_x:U_x\to C_P$. On common domains the lifts are in the same block orbit. Set $\ell(x)=\ell_x(x)$. The field `surj` says every $z\in C_P$ outside $C_J$ is in the orbit of some $\ell(x)$. The field `inj` says $\ell(x)\notin C_J$ and equality of the two lift orbits imply $x=x'$. The ideal $J$ is multihomogeneous and $J\nsubseteq P$. The structure also supplies the immersion condition in nonvanishing block-coordinate charts off $C_J$, the SNC factorization for multihomogeneous $f\notin P$ vanishing only over $C_J$ on $C_P$, and chartwise nullity of $\{x:\ell(x)\in C_J\}$. The theorem takes this structure as an input. [Resolution and point-set definitions](../sources/SOURCES.md#ch18-resolution-fibre-sources)

Write $d(x)=(\Psi S(\ell(x)))_0$. The maps `brQ` and `brW` on the affine locus are
$$
q(x)=\frac{\Psi S(\ell(x))_{1:e}}{d(x)},\qquad
W(x)=\frac{S(\ell(x))}{d(x)} .
$$
Here $1:e$ denotes the coordinates with positive index. Lean uses total division, but the affine formulas will be used at $d(x)\ne0$. Let $B=\operatorname{brBad}(R,\Psi)$. It is the union of the locus over $C_J$, the locus $d=0$, and the points $x$ with at least one chart $a_j$ containing $x$ in its source for which $Q_j=q\circ a_j^{-1}$ fails to be analytic with nonzero complex determinant at $a_j(x)$. Thus
$$
G_y=q^{-1}(\{y\})\setminus B
$$
consists of points outside all three failures.

For a Hermitian line datum $H$, the function $h_H$ is positive where every block is nonzero, and transforms as $h_H(cz)=h_H(z)\prod_k |c_k|^{a_H(k)}$ with integer exponents $a_H(k)$. Smoothness is required on that block-nonzero locus. Let $L=(L_i)_{i\in\mathrm{Fin}\,e}$ and $A$ be Hermitian line data with all $L_i$ and $A$ smooth. The polynomial $s$ satisfies `IsSectionOn P A s`: it lies outside $P$ and is multihomogeneous of a nonnegative multidegree equal to $a_A$. Define
$$
p_i(z)=\log h_{L_i}(z),\qquad
g(z)=\operatorname{logNorm}(A,s,z)=\log\frac{|s(z)|}{h_A(z)},\qquad
\Phi_i(x,x')=p_i(\ell_x(x')) .
$$
The log in the displayed archive definitions is Lean's total real logarithm, including at zero. The weight equality below uses equality of the norm ratios and holds with that convention even on zeros of $s$. The densities may be signed.

Write $M$ for the mixed Monge–Ampère density of a family of $e$ real potentials. With $H_i$ their complex Hessians, its value in the chosen coordinates is $e!(2/\pi)^e$ times the real part of the mixed discriminant, the coefficient of $\prod_i t_i$ in $\det(\sum_i t_i H_i)$ divided by $e!$. This agrees with the archive's alternating subset sum: a degree-$e$ monomial survives that sum only if each of the $e$ indices occurs. The empty determinant convention covers $e=0$. The definition `locDens` centres each potential at the point represented by the chart coordinate. In the chart $a_j$ selected by `chartIdx` through $x$, for $u=a_j(x)$ put
$$
\rho_j(u)=M\big((p_i\circ\ell_x\circ a_j^{-1})_i\big)(u),\qquad
\operatorname{pushDens}(R.\mathcal A,\Phi,q,x)=\frac{\rho_j(u)}{|\det_{\mathbb C} DQ_j(u)|^2}
\quad (x\notin B).
$$

A sheet through $w$ at $y$ is a map $\gamma$ of a base neighbourhood into block coordinates with $S(\gamma(y))=w$. In that neighbourhood it is complex differentiable with values in $C_P$ and $\Psi S(\gamma(y'))=(1,y')$. This is the germ condition in `IsSheet`, which is written using an eventual condition on a total map. Then `sheetDensity` is $g(\gamma(y))M((p_i\circ\gamma)_i)(y)$ for a chosen sheet, and zero when none exists. [Densities, section and sheet definitions](../sources/SOURCES.md#ch18-resolution-fibre-sources)

## Two exceptional base sets

**Lemma 1 (which projection images to remove) [Lean, read].** Put
$$
\begin{aligned}
N_J&=\{y:\exists z\in C_P\cap C_J, \Psi S(z)=(1,y)\},\\
N_B&=q\big(B\cap\{x:d(x)\ne0\}\big).
\end{aligned}
$$
Both sets have volume zero. The first is the set in `projB_null`. The second is the set in `brQ_image_null`.

**Proof for $N_J$.** Choose a multihomogeneous generator $f$ of $J$ outside $P$. Such a generator exists since otherwise the entire ideal would lie in $P$. The named `normPoly` supply provides a nonzero homogeneous complex polynomial $c$ with $c(\Psi S(z))=0$ whenever $z\in C_P$ and $f(z)=0$. Its specialization $c(1,Y)$ is nonzero. Indeed, if it vanished identically, homogeneity would give $c(v)=0$ on $v_0\ne0$, and the polynomial $v_0 c(v)$ would vanish everywhere. Then $c=0$ in the polynomial domain. Each $y\in N_J$ is a zero of $c(1,Y)$ because its witness lies in $C_J$. A nonzero polynomial on $\mathbb C^e$ has a null zero set. For the induction, view the polynomial as a polynomial in one coordinate. The vanishing set of its nonzero leading coefficient has measure zero by induction on the other coordinates. Every slice over the complement has finitely many roots. Fubini for the indicator of the closed zero set gives zero volume, starting with a nonzero constant on $\mathbb C^0$. This is the specialization and slice argument in `projB_null_of`. [Polynomial exceptional image](../sources/SOURCES.md#ch18-resolution-fibre-sources)

**Proof for $N_B$.** In any chart, around a centre $x$ with $d(x)\ne0$, use the single lift $\ell_x$ on $U_x$. The overlap relation gives the same quotient $q$ as the diagonal lifts since the product of the block scalars cancels. The resulting quotient of analytic functions is analytic at the centre. This proves `analyticAt_brQ` precisely on the required affine locus. In particular $B$ is contained in the union of the locus over $C_J$, the locus $d=0$, and the locus where $d\ne0$ and some projection determinant is zero. The field `R.null` supplies the first chartwise nullity. The named `psi0_null` and `ram_null` supply the other two. This gives `brBad_null` chart by chart. Each chart portion of $B\cap\{d\ne0\}$ is therefore null, and its coordinate projection is real differentiable on that portion. The equal-dimensional null-image lemma sends it to a null set. Equivalently here, the coordinate projection is analytic on a neighbourhood of each affine point, and one can cover that open locus by countably many smaller balls on which the projection is Lipschitz. Lipschitz maps in equal real dimensions preserve null sets by the volume estimate on a cover by small cubes. The union over the chart images contains $N_B$ and is null. The affine restriction is what gives differentiability where the null-image result is applied. [Chartwise exceptional image](../sources/SOURCES.md#ch18-resolution-fibre-sources)

## The fibre bijection

**Lemma 2 (normalizing a lifted point) [Lean, read].** For every $y$, $W$ maps $G_y$ into $F_y$ and is injective there. If $y\notin N_J\cup N_B$, this map is surjective as well.

**Proof.** If all $c_k$ are nonzero, block rescaling preserves membership in every multihomogeneous point set: evaluate on homogeneous generators, each of which gains a nonzero scalar factor. Using inverse scalars gives the reverse implication. The Segre product transforms by $S(cz)=(\prod_k c_k)S(z)$. For $x\in G_y$, choose one block $k_0$ and multiply just that block of $\ell(x)$ by $1/d(x)$. The result still lies in $C_P$. Its Segre vector is $W(x)$, and $\Psi W(x)=(1,q(x))=(1,y)$. This supplies the witness for $W(x)\in F_y$.

Conversely, take $w\in F_y$ and a witness $z\in C_P$ with $S(z)=w$. If $y\notin N_J$, then $z\notin C_J$. By $R.\mathrm{surj}$ there is an $x$ with $\ell(x)=cz$. Put $\mu=\prod_k c_k\ne0$. Then
$$
S(\ell(x))=\mu w,\qquad \Psi S(\ell(x))=\mu(1,y).
$$
Thus $d(x)=\mu$, $q(x)=y$ and $W(x)=w$. By scaling back by $c^{-1}$ one sees that $\ell(x)\notin C_J$. If $x$ were in $B$, it would now be an affine bad point above $y$, contrary to $y\notin N_B$. So the lift is in $G_y$.

For injectivity suppose $W(x)=W(x')$ with $x,x'\in G_y$. Then $S(\ell(x))=(d(x)/d(x'))S(\ell(x'))$. To see why proportional Segre products recover the same orbit, choose an index $i_k^0$ with $\ell(x')_{k,i_k^0}\ne0$ in every block. The corresponding Segre entry is nonzero for both lifts. Divide the Segre entry with the $k$-th index replaced by $i$ by that common pivot entry, using each lift's own denominator. The proportionality factor cancels and gives
$$
\frac{\ell(x)_{k,i}}{\ell(x)_{k,i_k^0}}
=\frac{\ell(x')_{k,i}}{\ell(x')_{k,i_k^0}}
\quad\text{for every }k,i .
$$
The ratios of pivot coordinates give nonzero block scalars relating $\ell(x)$ to $\ell(x')$. Since $\ell(x)\notin C_J$, $R.\mathrm{inj}$ yields $x=x'$. The finite-sum reindexing counts distinct normalized vectors and distinct good resolution points once each. By the supplied `fibreFinite`, $F_y$ is finite for every $y$. The injection also gives finiteness of $G_y$ for every $y$, as in `brFib_finite`. [Fibre lifting, normalization and injectivity](../sources/SOURCES.md#ch18-resolution-fibre-sources)

## The density of a lifted sheet

**Lemma 3 (using the selected resolution chart) [Lean, read].** At every $x\notin B$, with $y=q(x)$, there is an `IsSheet` through $W(x)$ at $y$ whose weighted density is exactly $g(\ell(x))\operatorname{pushDens}(R.\mathcal A,\Phi,q,x)$.

**Proof.** Take the very chart $a_j$ selected by `chartIdx`. Write $u=a_j(x)$ and $Q=q\circ a_j^{-1}$. The good-point condition makes $DQ(u)$ invertible and $Q$ analytic at $u$. The holomorphic inverse function theorem supplies a local inverse $\sigma$ at $y$ with $\sigma(y)=u$ and $D\sigma(y)=(DQ(u))^{-1}$. Restrict its domain so that $a_j^{-1}(\sigma(y'))\in U_x$. Start with the analytic lift
$$
\gamma_0(y')=\ell_x(a_j^{-1}(\sigma(y'))),\qquad \gamma_0(y)=\ell(x).
$$
Let $d_0(y')=(\Psi S(\gamma_0(y')))_0$. Shrink the domain again so $d_0$ is nowhere zero. Multiply one block of $\gamma_0(y')$ by $d_0(y')^{-1}$ to obtain $\gamma(y')$. The rescaling preserves $C_P$ and sends the Segre vector to $S(\gamma_0(y'))/d_0(y')$. The quotient agrees with the projection computed using the diagonal lifts, as in Lemma 1. Since $Q(\sigma(y'))=y'$, the projected vector is $(1,y')$, and at $y$ the Segre value is $W(x)$.

For the weight, multihomogeneity of $s$ and the matching degrees of $A$ give exactly the same positive product of absolute values in the numerator $|s|$ and denominator $h_A$. Hence $g(\gamma(y))=g(\gamma_0(y))=g(\ell(x))$. For each potential the change is $-a_{L_i}(k_0)\log|d_0|$. On a small neighbourhood this is the real part of a holomorphic function plus a constant: use the logarithm of $d_0(y')/d_0(y)$ near $1$. Its complex Hessian is zero. Since the metric is smooth on the block-nonzero locus, the complex Hessians of $p_i\circ\gamma$ and $p_i\circ\gamma_0$ agree at $y$.

It remains to compute the density of the unnormalized lift $\gamma_0$. In the Hessian convention of the archive, holomorphic reparametrization by $\sigma$ replaces each source Hessian $H_i$ by $(D\sigma)^{\mathsf T}H_i\,\overline{D\sigma}$. In the mixed derivative, differentiating the holomorphic derivative of $\sigma$ in an antiholomorphic direction gives zero. The two derivative factors come from the first derivatives of $\sigma$ and $\bar\sigma$. Taking the determinant of the sum with coefficients $t_i$ multiplies every coefficient by $|\det_{\mathbb C}D\sigma(y)|^2$. The same factor therefore multiplies the mixed density. Since $D\sigma(y)=(DQ(u))^{-1}$, this gives
$$
M((p_i\circ\gamma)_i)(y)
=\rho_j(u)|\det_{\mathbb C}D\sigma(y)|^2
=\frac{\rho_j(u)}{|\det_{\mathbb C}DQ(u)|^2}.
$$
Here the chartwise potential centre is $a_j^{-1}(u)=x$, which is also the centre used for $\ell_x$ in $\gamma_0$. This gives the same `locDens` in both expressions. The calculation is a pointwise derivative identity. [Local inverse, weight invariance and density law](../sources/SOURCES.md#ch18-resolution-fibre-sources)

## Choosing any sheet

**Lemma 4 (a.e. independence of the sheet) [Lean, read].** For a.e. $y$, simultaneously for every $w$ and every two sheets $\gamma,\gamma'$ through $w$ at $y$, the weighted density of $\gamma$ equals that of $\gamma'$.

**Proof.** First consider their normalized Segre maps. On a ball $D$, let a section mean here a complex differentiable map $G$ with $G(y')\in F_{y'}$ throughout $D$. The source proof extends such sections by zero outside $D$ so they are elements of a common function space. Two distinct sections on the same ball coincide only on a null set: a nonidentically zero coordinate of their difference is analytic by `osgood`, and the analytic zero-set theorem on the connected ball applies. For any positive integer $n$, if one chooses $n$ distinct sections on $D$ then at a.e. point of $D$ their evaluation gives $n$ distinct elements of the fibre. If the set of sections were infinite, this would hold for each $n$. Taking the countable intersection inside the positive-volume ball would contradict `fibreFinite`. Thus each ball has finitely many such sections. Using balls of rational positive radii with centres in a countable dense set gives a countable basis. If two sheets agree at $y$ in Segre value but give distinct Segre germs there, both restrict to sections on some basis ball containing $y$, on which their sections differ and their centre values coincide. The union over these balls and their pairs is null. This proves the collision-set assertion `badSet_null`.

Off that set, the Segre germs through $w$ agree. Both lifts are analytic near $y$ by coordinatewise `osgood`. Pick a nonzero pivot in every block of $\gamma(y)$ as in Lemma 2. Equality of Segre germs implies that the corresponding pivots of $\gamma'$ are nonzero too. On a smaller neighbourhood, their ratios $c_k=\gamma'_{k,i_k^0}/\gamma_{k,i_k^0}$ are nonvanishing holomorphic functions, and the Segre pivot argument gives $\gamma'=c\gamma$. The weight is unchanged by the degree match. The change in each potential is the sum of $a_{L_i}(k)\log|c_k|$ over blocks, a real part of a holomorphic germ plus a constant, so the Hessians and mixed density are unchanged. This is `density_eq` applied in `sheetIndep_of`. The exceptional set concerns all pairs of sheets at once. [Sheet germs and the independence proof](../sources/SOURCES.md#ch18-resolution-fibre-sources)

## The weighted sheet-sum theorem

**Theorem 5 (resolution fibre sum [Lean, read]).** For every finite $K$ and family of finite types $\iota_k$, every $P,J,e$, every $R:\operatorname{AnLogRes}(P,J,e)$, every complex-linear $\Psi$ as above, every family $L=(L_i)_{i\in\mathrm{Fin}\,e}$, every $A$ and every $s\in\mathbb Z[Z_{ki}]$, assume `IsArithVar P (e + 1)`, `IsGoodProj P Ψ`, `IsSmoothHerm (L i)` for all $i$, `IsSmoothHerm A` and `IsSectionOn P A s`. Then for volume-almost every $y\in\mathbb C^e$,
$$
\sum_{w\in F_y}\operatorname{sheetDensity}(P,\Psi,p,g,y,w)
=\sum_{x\in G_y} \operatorname{logNorm}(A,s,\ell(x))\,
                \operatorname{pushDens}(R.\mathcal A,\Phi,q,x).
$$

**Proof.** Fix $y$ outside $N_J\cup N_B$ and in the full-measure event of Lemma 4. Lemma 2 yields $F_y=W(G_y)$ and the injectivity needed to reindex the left sum by $x\in G_y$. For every such $x$, Lemma 3 produces a sheet through $W(x)$ at $q(x)=y$. The existence branch in the definition of `sheetDensity` now applies. Lemma 4 makes its chosen sheet agree in weighted density with the sheet from Lemma 3, which gives the summand on the right. Adding the equal summands proves the claim. Empty fibres give equal empty sums. Lean uses `finsum_mem_image` and then `finsum_mem_congr`; the geometric finiteness comes from the cited fibre supply. This is `InterBridgeA.lean:105–136`. [Theorem and line-by-line source map](../sources/SOURCES.md#ch18-resolution-fibre-sources)

## Remarks on the source boundary

The bijection holds pointwise on the complement of the two displayed base sets. The theorem as written intersects this complement with the a.e. event for sheet choice. It keeps the section metric's smoothness because that is part of the original interface, even though the pointwise rescaling of the log weight uses just the matching degrees. The ordinary sum uses one section weight on one variety and counts each good resolution point with its density. Length weights belong to the horizontal divisor sum in the parent chapter.

The local source reading follows the wrappers `projB_null` and `brQ_image_null` through their immediate proofs. The [homogeneous elimination companion](18-homogeneous-elimination-and-component-contraction.md) follows the production of <code>normPoly</code> from <code>normPoly_of</code> and <code>pcMinContract</code>. The lower proofs `volume_projection_zeroSet_null` and `ram_null'`, and the analytic zero-set supply used by `coincide_null` remain named inputs. So do the lower machinery for `osgood` and the finite polynomial system underlying `fibreFinite`. Resolution existence is the separate `ResExistsStatement`. At the ordinary consumers `resBridge` and `PtsIntegrable.of_resExists`, the same pointwise comparison is paired with separate integral and integrability supplies respectively. The complete `DivPushPointStatement` and `DivPushResSideStatement` remain [Open] here. [Source boundaries and consumers](../sources/SOURCES.md#ch18-resolution-fibre-sources)

The A2 archive is attributed to Levent Alpöge with Claude. The proofs in this chapter are textbook readings and the two examples are [Expository]. The pin and declaration locations identify the source read. Independent mathematical review, kernel replay and reachability from `Main` remain [Open]. [Archive and contribution record](../sources/SOURCES.md#ch18-resolution-fibre-sources)
