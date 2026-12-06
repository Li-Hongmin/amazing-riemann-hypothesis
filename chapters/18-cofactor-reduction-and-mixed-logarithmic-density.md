# Cofactor reduction and mixed logarithmic density

[Chapter 18](18-auditing-the-published-layer-case-studies.md#187-arithmetic-hilbertsamuel-through-small-sections) · [Arithmetic Poincaré–Lelong](18-arithmetic-poincare-lelong.md) · [Planar Green identities](18-planar-green-and-logarithmic-mass.md)

## Motivation

The logarithm of one coordinate detects a hyperplane. Planar Green gives its mass in the normal direction. In a mixed Monge–Ampère density there are also tangential derivatives and derivatives mixing normal and tangential directions. The coefficient of the normal derivative is a polarized minor of all the background Hessians.

A coefficient depending on position changes an integration by parts. The archive first moves derivatives onto a smooth regularization of the logarithm. Its Hessian has only a normal entry, so the polarized minor can be absorbed into a new compactly supported test. A second integration by parts gives a density with constant coefficients. The tangential derivatives integrate to zero in this last density.

## Opening example

In $\mathbb C^2$ take the background potential $2|\zeta|^2+3|w|^2+2\operatorname{Re}((1+2i)\zeta\bar w)$. Restricted to $\zeta=0$, its Hessian is $(3)$. The ambient density nevertheless uses both off-diagonal Hessian entries of the test. The first calculation below accounts for all four terms and recovers the same factor $3$ seen on the hyperplane.

## Definitions and normalization

Let $dA=dx\,dy$ and $dV_m=\prod_{a=1}^m dA(z_a)$. Write $m=n+1$ for the ambient complex dimension and $\iota_j(w)$ for insertion of zero in position $j$, keeping the other coordinates in order. Set $L_j(z)=\log|z_j|$ off the hyperplane and zero on it, as with the archive's total real logarithm.

For a real $C^2$ function $u$ let $H(u)_{ab}=\partial_{z_a}\partial_{\bar z_b}u$. Its real-coordinate formula is
$$
H(u)_{ab}=\tfrac14\bigl(u_{x_ax_b}+u_{y_ay_b}+i(u_{x_ay_b}-u_{y_ax_b})\bigr).
$$
The matrix is Hermitian and $H(u)_{jj}=\Delta_j u/4$, where $\Delta_j$ is the planar Laplacian on the normal slice. In the convention $dd^c=(i/\pi)\partial\bar\partial$ the coordinate density is
$$
\operatorname{ddcCoordDens}_j(u)=\frac2\pi H(u)_{jj}=\frac1{2\pi}\Delta_j u.
$$
The factor $2/\pi$ is relative to $dx_j\,dy_j$, since $i\,dz_j\wedge d\bar z_j=2\,dx_j\wedge dy_j$.

For $m$ complex $m$-by-$m$ matrices define the normalized mixed discriminant
$$
D_m(A_1,\ldots,A_m)=\frac1{m!}\sum_{S\subseteq\{1,\ldots,m\}}
(-1)^{m-|S|}\det\left(\sum_{r\in S} A_r\right).
$$
The archive's real density is
$$
M_m(u_1,\ldots,u_m)=K_m\,\operatorname{Re}D_m(H(u_1),\ldots,H(u_m)),
\qquad K_m=m!\left(\frac2\pi\right)^m.
$$
For identical slots the wedge power has coefficient $K_m\det H(u)$ relative to $dV_m$. In the expansion one needs every row and column index once. Pairing the $dz_a$ and $d\bar z_b$ contributes the determinant sign, while ordering the $m$ degree-two factors gives $m!$. Since the wedge product is symmetric in these factors, polarization gives $M_m$ as the coefficient of $dd^cu_1\wedge\cdots\wedge dd^cu_m$. Hermitian inputs give real discriminants because each subset determinant is real.

## Lemma 1. Polarization of the cofactor

Let $B=(B_1,\ldots,B_n)$ and let $E_{ab}$ be a matrix unit. Put $C_{ab}(B)=D_m(E_{ab},B_1,\ldots,B_n)$, and denote by $B_r^{\widehat a,\widehat b}$ the matrix with row $a$ and column $b$ deleted. Then
$$
D_m(A,B)=\sum_{a,b} A_{ab}C_{ab}(B),\qquad
C_{ab}(B)=\frac{(-1)^{a+b}}{m}
D_n(B_1^{\widehat a,\widehat b},\ldots,B_n^{\widehat a,\widehat b}).
$$

**Proof.** In the column expansion of $\det(\sum_r t_rA_r)$, assign one slot to each column. The alternating subset sum kills every assignment missing a slot, by pairing the subsets that differ by that slot. Each surviving assignment is a permutation. Thus $m!D_m$ is the coefficient of $t_1\cdots t_m$ and sums $m!$ determinants with one slot assigned to each column. The sign is inside each determinant. Assigning the slots introduces no additional sign. This proves symmetry, linearity in each slot, and $D_m(A,\ldots,A)=\det A$.

Expand the first slot in matrix units. Only assignments placing $E_{ab}$ in column $b$ can contribute. Laplace expansion there gives the sign $(-1)^{a+b}$. The $n!$ assignments of remaining slots give $n!D_n$ of the deleted matrices. Dividing by $m!$ gives $1/m$. The archive also proves the diagonal case directly in the subset sum. Pair the terms with and without $E_{jj}$. The determinant difference is the principal minor, and its subset sign is the sign in dimension $n$. Its general matrix-unit expansion uses the row version of the slot assignment.

For a smooth function $g$ of the normal coordinate alone, Lemma 1 yields a pointwise factorization. Write
$$
b_j(z)=\operatorname{Re}D_n\bigl(H(\phi_1)^{\widehat j,\widehat j},
\ldots,H(\phi_n)^{\widehat j,\widehat j}\bigr).
$$
Only $H(g(z_j))_{jj}=\Delta g(z_j)/4$ survives, with cofactor sign $+1$. Since $K_m/m=(2/\pi)K_n$, this gives
$$
M_m(g(z_j),\phi_1,\ldots,\phi_n)
=\frac{\Delta g(z_j)}{2\pi}K_n b_j(z).
$$

## Lemma 2. Integrating the Hessian against the coordinate logarithm

Let $h$ be real $C^2$ with compact support in $\mathbb C^m$. Each $L_j H(h)_{ab}$ is absolutely integrable and
$$
\int L_j H(h)_{ab}\,dV_m
=\begin{cases}
(\pi/2)\displaystyle\int h(\iota_j(w))\,dV_n(w), & (a,b)=(j,j),\\
0,& (a,b)\ne(j,j).
\end{cases}
$$

**Proof.** The second derivatives are bounded and supported on the support of $h$. Enclose it in a product of disks. The normal disk has finite logarithmic integral by $2\pi\int_0^R r|\log r|\,dr<\infty$. The remaining disks have finite product volume. Hence Fubini applies, and the restricted test has compact support in the projection of the original support.

For $(j,j)$ keep the remaining coordinates fixed and use the [planar Green identity with parameters](18-planar-green-and-logarithmic-mass.md#theorem-3-parameters-and-a-common-support-radius). The product bound applies over the projected support. The measure-preserving coordinate split has Jacobian of absolute value one. The factor $2\pi$ from Green times $1/4$ from the Hessian gives $\pi/2$, or unit mass for the normalized coordinate density.

For any other $(a,b)$ each of the four real second derivatives has a tangential direction. Commute real Hessian arguments if needed to make it the outside derivative, fix the remaining real coordinates and integrate over that real line. The logarithm is constant along the line. The first derivative of $h$ vanishes at both ends, so the integral is zero by the fundamental theorem of calculus. The absolute bound justifies restoring the other integrals.

The Lean implementation uses translations. For a tangential direction $X$ and a compactly supported $C^1$ function $G$, the integral of $L_j(z)G(z+tX)$ is constant by translation invariance. For $|t|<1$ the differentiated integrand is bounded by a constant times $|L_j|$ on the compact sum of the support of $dG$ and the closed ball of radius $\|X\|$. The bound permits differentiating the integral at zero. The code applies this to a first directional derivative of $h$, using symmetry if the tangent is the other argument, and combines four zero integrals with the signs and $1/4$ of the complex Hessian.

## Theorem. The mixed logarithmic density identity

Let $n\ge0$, $1\le j\le n+1$, and let $U\subseteq\mathbb C^{n+1}$ be open. Let $v:\mathbb C^{n+1}\to\mathbb R$ be $C^3$ with compact support $K\subset U$. Let $\phi_1,\ldots,\phi_n:\mathbb C^{n+1}\to\mathbb R$ be smooth on $U$. These are the hypotheses of `PoincareLelongData` with the coordinates numbered from one. Both integrands below are absolutely integrable and
$$
\int_{\mathbb C^{n+1}} L_j(z) M_{n+1}(v,\phi_1,\ldots,\phi_n)(z)\,dV_{n+1}(z)
=
\int_{\mathbb C^n} v(\iota_j(w))M_n(\phi_1\circ\iota_j,\ldots,\phi_n\circ\iota_j)(w)\,dV_n(w).
$$

**Proof.** The ambient density $F=M_m(v,\phi_1,\ldots,\phi_n)$ and the test $h=v b_j$ are continuous and supported in $K$. On $U$ this follows from the derivative orders and the polynomial defining $D_m$. Off $K$, $v$ and its derivatives vanish on a neighborhood. In particular both products are zero near each point outside $U$. The same reasoning gives $h\in C_c^3$ because the background Hessians are smooth on $U$. The complex-linear inclusion $\iota_j$ restricts the Hessian of each background to its principal minor by the second derivative chain rule. Thus the right integrand is $K_n h\circ\iota_j$ on the portion in $U$ and both products are zero elsewhere. The right side is absolutely integrable on the projected compact support. For the left side use the disk majorant of Lemma 2 for the bounded, compactly supported $F$.

Set $g_\epsilon(\zeta)=\tfrac12\log(|\zeta|^2+\epsilon)$ for $\epsilon>0$. Since $\partial_\zeta\partial_{\bar\zeta}f(|\zeta|^2)=f'(|\zeta|^2)+|\zeta|^2 f''(|\zeta|^2)$, its Hessian entry is
$$
\tfrac14\Delta g_\epsilon(\zeta)=\frac{\epsilon}{2(|\zeta|^2+\epsilon)^2}.
$$
For the smooth exchange use $T=dd^c\phi_1\wedge\cdots\wedge dd^c\phi_n$ on $U$, with empty product $1$. This form is closed. For real functions $a,b$, the $(1,1)$ part of $da\wedge d^cb$ is symmetric in $a,b$, as follows by inserting $d^c=(\partial-\bar\partial)/(2\pi i)$. Thus differentiating the compactly supported form $(g_\epsilon(z_j)d^cv-v\,d^c(g_\epsilon(z_j)))\wedge T$ gives the difference of the integrands in
$$
\int_U g_\epsilon(z_j)\,dd^c v\wedge T
=\int_U v\,dd^c(g_\epsilon(z_j))\wedge T.
$$
Stokes gives the equality. The Lean supply implements the exchange with cofactor entries. When differentiating a cofactor, multilinearity differentiates one background slot at a time. In the row divergence, third derivatives in the two holomorphic indices are symmetric and the paired determinant rows are alternating. For the column divergence the barred indices give the same symmetry and alternation. The summed derivatives of the cofactor therefore vanish. The product rule and compact support give the exchange through a symmetric real gradient pairing. The smooth densities and differentiated tests used in the integrations have bounded coefficients on compact supports. Restricting to $U$ or extending the integrands by zero gives the same integrals.

Let $\psi(z)=\sum_a |z_a|^2$ and $F_{\rm ref}=M_m(h,\psi,\ldots,\psi)$ with $n$ reference slots. Each Hessian is the identity in those slots, and the principal mixed minor is $1$. Lemma 1 gives
$$
v\,M_m(g_\epsilon(z_j),\phi_1,\ldots,\phi_n)
=K_n h\,\frac{\Delta g_\epsilon(z_j)}{2\pi}
=h\,M_m(g_\epsilon(z_j),\psi,\ldots,\psi).
$$
The smooth exchange on the right gives $\int g_\epsilon(z_j)F=\int g_\epsilon(z_j)F_{\rm ref}$ with measure $dV_m$. Both densities have continuous coefficients and compact support. For $0<\epsilon\le1$ and $\zeta\ne0$,
$$
|g_\epsilon(\zeta)|\le |\log|\zeta||+\tfrac12\log(1+|\zeta|^2).
$$
This follows by placing $g_\epsilon$ between $\log|\zeta|$ and $\tfrac12\log(1+|\zeta|^2)$. The first majorant times either density is integrable by the disk bound. The second is bounded on the projected supports. The exceptional hyperplane has zero ambient volume. Along $\epsilon=1/(k+1)$, dominated convergence on each side therefore replaces $g_\epsilon(z_j)$ by $L_j$.

Expand $F_{\rm ref}$ by Lemma 1. Its coefficients $C_{ab}(I,\ldots,I)$ are constant. Lemma 2 gives absolute integrability for each summand, so the two finite sums and real parts pass through the integral. All entries other than $(j,j)$ integrate to zero. Its cofactor is $1/m$, so its multiplier is
$$
K_m\frac1m\frac\pi2=n!\left(\frac2\pi\right)^n=K_n.
$$
This gives the integral of $K_n h\circ\iota_j$, the right side of the theorem. The cancellation occurs after the smooth exchange even when $b_j$ varies with both normal and tangential coordinates. $\square$

## Two calculations by hand

Use the real $C^3$ profile $p(t)=(1-t)^4$ for $0\le t\le1$, zero for $t>1$, and put $P(z)=p(|z|^2)$. At $t=1$ the value and first three derivatives match zero. For $0<t<1$ put $Q(t)=p'(t)+tp''(t)=-4+24t-36t^2+16t^3$, extended by zero for $t>1$. Then $\partial_z\partial_{\bar z}P=Q(|z|^2)$ and $\partial_zP=\bar z p'(|z|^2)$. Radial integration with $t=|z|^2$ gives the following moments:
$$
\begin{aligned}
\int P\,dA&=\pi/5,\\
\int Q(|z|^2)\,dA&=\pi(-4+12-12+4)=0,\\
\int\log|z|\,Q(|z|^2)\,dA&=\tfrac\pi2(4-6+4-1)=\pi/2,\\
\int\log|z|\,P(z)\,dA&=\tfrac\pi2(-1+1-6/9+4/16-1/25)=-137\pi/600 .
\end{aligned}
$$
Here $\int_0^1t^r\log t\,dt=-1/(r+1)^2$ by integration by parts. A factor $z$ or $\bar z$ times a radial function has angular mean zero. All these products admit the compact support bounds of Lemma 2.

### Complex dimension two with an off-diagonal Hermitian background

Take $v=P(z_1)P(z_2)$ and the quadratic background from the opening example. For $A=H(v)$ and $B=H(\phi)=\begin{pmatrix}2&1+2i\\1-2i&3\end{pmatrix}$, the $st$ coefficient of $\det(sA+tB)$ is
$$
2!D_2(A,B)=3A_{11}+2A_{22}-(1-2i)A_{12}-(1+2i)A_{21}.
$$
Write $P_a=P(z_a)$, $Q_a=Q(|z_a|^2)$ and $p'_a=p'(|z_a|^2)$. These four entries of $A$ are respectively $Q_1P_2$, $P_1Q_2$, $\bar z_1 z_2 p'_1 p'_2$ and $z_1\bar z_2 p'_1 p'_2$. Under integration against $\log|z_1|$, the first has integral $(\pi/2)(\pi/5)$ and the second has integral $(-137\pi/600)\cdot0$. The two mixed terms vanish by angular integration in $z_2$. Thus the left side is $(2/\pi)^2\cdot3\cdot\pi^2/10=6/5$. On the hyperplane the test is $P(z_2)$ and the background density is $(2/\pi)3$, giving $6/5$ again.

### Complex dimension three with two distinct slots

Take $v=P(z_1)P(z_2)P(z_3)$ and constant background Hessians
$$
B=\begin{pmatrix}2&1&0\\1&3&i\\0&-i&2\end{pmatrix},
\qquad C=\begin{pmatrix}1&0&2\\0&2&1\\2&1&4\end{pmatrix}.
$$
These arise from the real quadratic potentials $\sum_{a,b} B_{ab}z_a\bar z_b$ and $\sum_{a,b} C_{ab}z_a\bar z_b$. For $A=H(v)$ the coefficient of $rst$ in $\det(rA+sB+tC)$ is $\sum_{a,b}A_{ab}D_{ab}$, where $D_{ab}$ is the signed coefficient of $st$ in the deleted minor of $sB+tC$. For remaining rows $p,q$ and columns $u,t$, the unsigned coefficient is $B_{pu}C_{qt}+C_{pu}B_{qt}-B_{pt}C_{qu}-C_{pt}B_{qu}$. The diagonal terms are
$$
\begin{aligned}
D_{11}&=3\cdot4+2\cdot2-i\cdot1-1\cdot(-i)=16,\\
D_{22}&=2\cdot4+1\cdot2-0\cdot2-2\cdot0=10,\\
D_{33}&=2\cdot2+1\cdot3-1\cdot0-0\cdot1=7.
\end{aligned}
$$
The signed terms above the diagonal are
$$
\begin{aligned}
D_{12}&=-(1\cdot4+0\cdot2-i\cdot2-1\cdot0)=-4+2i,\\
D_{13}&=1\cdot1+0\cdot(-i)-3\cdot2-2\cdot0=-5,\\
D_{23}&=-(2\cdot1+1\cdot(-i)-1\cdot2-0\cdot0)=i.
\end{aligned}
$$
Below the diagonal the entries are $-4-2i$, $-5$, and $-i$ in positions $(2,1),(3,1),(3,2)$ because the minors transpose and conjugate. The normal deletion gives $\det(sB^{\widehat1,\widehat1}+tC^{\widehat1,\widehat1})=5s^2+16st+7t^2$. The normalized discriminant in two slots is $16/2!=8$ and the ambient unit-entry cofactor is $16/3!=8/3$.

Each of the six off-diagonal $A_{ab}$ is $\bar z_a z_b p'_a p'_b$ times the undifferentiated factors, so has zero angular integral in at least one tangential coordinate. Each of $A_{22}$ and $A_{33}$ integrates to zero by the factor $\int Q\,dA$ in its differentiated coordinate. The $A_{11}$ integral is $(\pi/2)(\pi/5)^2$. Thus the ambient value is $(2/\pi)^3\cdot16\cdot(\pi/2)(\pi/5)^2=64/25$. On the hyperplane the density is $2!(2/\pi)^2\cdot8$, and integration against $P(z_2)P(z_3)$ gives $64/25$.

## Remarks on hypotheses and source scope

**The bottom dimensions.** At $n=0$ the ambient dimension is one. The empty determinant and mixed density are both $1$, and $dV_0$ assigns unit mass to its only point. The theorem is planar Green with $v(0)$ on the right. At $n=1$ the ambient dimension is two and the tangential discriminant is its one Hessian entry, as computed in the first example. Ambient dimension zero has no coordinate to choose.

**What compact support buys.** Delete it in the planar case and take $v(z)=|z|^2$. Then $\Delta v=4$ and the tail of the absolute weighted integral for the normalized density over $1<|z|<R$ is $4\int_1^R r\log r\,dr=2R^2\log R-R^2+1$. There is no finite integral while $v(0)=0$. Even absolute integrability of the weighted Hessian alone is insufficient. The smooth test $v\equiv1$ has zero weighted density everywhere, yet the proposed right side is $1$. The two controls distinguish integrability from vanishing of the boundary term.

**The actual source path.** In A2, `fTerm_props` uses `greenMixed_thm` for every $(a,b)\ne(j,j)$ with the reference cofactors held constant, and `greenCoord_thm` for $(j,j)$. Then `integral_log_maDens_psiRef` sums those integrals. The proof of `log_norm_integral_at_coordinate` applies the smooth exchange, restricted Hessian, and factorial identity. `MixedDiscriminantCofactorExpansion` in `MetricProofs` is a separate block-diagonal calculation. There every slot has its own normal scalar and the column-assignment permutations split by which slot supplies the normal column. Writing the block in slot $r$ as $\operatorname{diag}(f_r,B_r)$, the parallel formula is
$$
(n+1)!\,D_{n+1}\bigl(\operatorname{diag}(f_1,B_1),\ldots,\operatorname{diag}(f_{n+1},B_{n+1})\bigr)
=\sum_r f_r\,n!\,D_n(B_1,\ldots,\widehat B_r,\ldots,B_{n+1}).
$$
For each $r$, the first column contributes $f_r$ and the remaining column assignments give the lower-dimensional discriminant. The analytic proof here uses the matrix-unit cofactor and its diagonal case. [Pinned source record](../sources/SOURCES.md#ch18-mixed-log-cofactor-sources)

**Where the arithmetic formula calls it.** The SNC coordinate sum `log_norm_integral_formula_snc` applies the identity to each exponent, using absolute integrability for the finite sum and the inherited vanishing for a holomorphic unit. `PLAux.pl_chart` applies that sum to the compactly supported chart extension of the test. `PLAux.pl_good` and `PLAux.pl_global` transport slice integrals to component atlases and sum the local identities. The resolution wrapper supplies `poincareLelong` as the analytic input to `arithmeticPoincareLelong_of`, where it is applied to the lifted section with the metric test and background potentials. The separate curvature term comes from the smooth metric part. Resolution existence, the atlas and global comparison supplies, and the full divisor pushforward through `DivPushResSideStatement` and `DivPushPointStatement` retain their existing boundaries. [Arithmetic Poincaré–Lelong](18-arithmetic-poincare-lelong.md) · [Divisor pushforward](18-divisor-pushforward-and-fibre-densities.md)

The classical normalization and smooth exchange appear in Demailly, *Complex Analytic and Differential Geometry*, Chapter III, (2.15) and (3.1), pp. 143–144. The coordinate proof and calculations here are textbook exposition. The archive comparison records local source reading. [Demailly’s manuscript](https://www-fourier.univ-grenoble-alpes.fr/~demailly/manuscripts/agbook.pdf)
