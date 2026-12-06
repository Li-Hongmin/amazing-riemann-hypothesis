# Regular projections and null critical loci

*Chapter 18 companion. Living draft.*

## Motivation

The resolution-side sum in [Divisor pushforward and fibre densities](18-divisor-pushforward-and-fibre-densities.md#remarks-on-producers-exceptional-fibres-and-the-consumer) is written in affine projection coordinates. A resolved point can lie outside the chosen affine patch, or it can lie inside the patch where the derivative loses rank. The first test uses a coordinate of a homogeneous lift. The second uses a Jacobian. Together they identify the exceptional set of source points in the archived argument. [Pinned declarations](../sources/SOURCES.md#ch18-regular-projection-sources)

## Example 1. A power map in two charts

`[Expository]` Let $m\ge2$ be an integer and take $p_m([S:T])=[S^m:T^m]$ on the complex projective line. Use source coordinates $z=T/S$ for $S\ne0$ and $u=S/T$ for $T\ne0$. The source lifts $(1,z)$ and $(u,1)$ differ on the overlap by the scalar $u$, since $u=z^{-1}$. The projected homogeneous lifts are
$$
A_z=(1,z^m), \qquad A_u=(u^m,1)=u^m A_z.
$$
In the first target patch the denominators are $1$ and $u^m$. Thus the quotient $q$ is $z^m$ and $u^{-m}$ in the two source charts, with the latter formula valid for $u\ne0$. On the overlap
$$
\frac{dq}{du}=-m u^{-m-1}
  =m z^{m-1}(-u^{-2}).
$$
The nonzero factor $-u^{-2}$ is the derivative of the source transition. In the second target patch the new quotient is $b=q^{-1}$, with denominators $z^m$ and $1$ in the two source charts. On the overlap
$$
\frac{db}{du}=(-q^{-2})\,\frac{dq}{du}=m u^{m-1}.
$$
The factor $-q^{-2}$ is the derivative of the target transition. The formula $b=u^m$ is valid at $u=0$ and has derivative vanishing to order $m-1$ there. The formula $q=z^m$ gives order $m-1$ at $z=0$. The local mapping degree at both points is $m$ by the exact power formulas. These are the two ramification points, with branch values $0$ and $\infty$. All other points have nonzero derivative. A finite nonzero value $r e^{i\theta}$ has the $m$ distinct preimages $r^{1/m}e^{i(\theta+2\pi k)/m}$, $0\le k<m$.

For the **fixed first-coordinate patch**, the regular set is the projective line with $0$ and $\infty$ removed. The interior of its closure is the whole source. In the $z$ chart the exceptional set is $z=0$, a determinant zero with denominator $1$. In the $u$ chart it is $u=0$, a denominator zero for that patch. Both sets have area zero, by covering the singleton with disks of radius $\epsilon$ and area $\pi\epsilon^2$. The branch values above were computed separately using target coordinates. For $m=1$ the same fixed patch omits $\infty$ even though the projective map is everywhere unramified.

## Definitions. Lifts, affine coordinates and regular points

Let $X=R.X$ for a given resolution $R$. Write $\chi_j:S_j\to T_j$ for a chart of the finite holomorphic atlas of $V\subseteq X$. Here $S_j$ is open in the subtype $V$ and $T_j$ is open in $\mathbb C^n$. Write $\alpha_k$ for an ambient chart of $R.A$ of dimension $n+1$. The inclusion $i:V\hookrightarrow X$ is a holomorphic map of atlases if it is continuous and $\alpha_k\circ i\circ\chi_j^{-1}$ is analytic at every point of the overlap. Source transitions $\chi_k\circ\chi_j^{-1}$ are analytic on their overlaps by the atlas axiom. Inverses are used on their open targets, and the derivative in the archive is the derivative of a germ there.

For each centre $a\in X$ the given resolution supplies an open neighbourhood $U(a)$ and a componentwise holomorphic lift $L_a(y)=R.\mathrm{lift}(a,y)$ for $y\in U(a)$. On overlaps lifts differ by nonzero scalars, one for each block. The Segre vector $s(L)$ at index $(i_k)_k$ is the product $\prod_k L_{k,i_k}$. For a linear projection $\Psi$ to $\mathbb C^{n+1}$, put
$$
A_a(y)=\Psi(s(L_a(y))),\qquad d(y)=A_y(y)_0.
$$
The fixed affine domain is $D=\{x\in V:d(i(x))\ne0\}$. On this domain $q(x)$ has coordinates $A_{i(x)}(i(x))_\ell/d(i(x))$, $1\le\ell\le n$. This is the geometric part of the archive's `projCoord`. Lean uses total division, so its quotient is also defined at denominator zeros, with value zero in each coordinate. A nonzero whole vector determines a projective point. Access to this particular patch requires its **first coordinate** to be nonzero.

Write $q_j=q\circ\chi_j^{-1}$ with the archived total values understood off the affine domain. Its complex Jacobian determinant at a point $v$ where it has a holomorphic germ is $J_j(v)=\det_{\mathbb C}Dq_j(v)$. The archived `projRegular` set $\mathcal R$ consists of the points $x\in D$ for which $J_j(\chi_j(x))\ne0$ for every chart $j$ containing $x$ in its source. In dimension zero the empty determinant is $1$. Closures and interiors of subsets of $V$ are relative to $V$. [Definitions and source locations](../sources/SOURCES.md#ch18-regular-projection-sources)

## Lemma 1. Ratios and their holomorphic germs

`[Lean, read]` On $U(a)$ the locally projected lift $A_a$ and the diagonal projected lift agree up to a nonzero scalar at each point. Their first-coordinate nonvanishing tests agree, and their coordinate quotients agree. In a chart containing $x\in V$, the fixed-centre lift $A_{i(x)}\circ i\circ\chi_j^{-1}$ is analytic at $\chi_j(x)$. If $x\in D$, so is $q_j$.

**Proof.** At $y\in U(a)$ apply the resolution's compatibility with centres $y$ and $a$, using $y\in U(y)$. The diagonal lift multiplies block $k$ of $L_a(y)$ by $c_k\ne0$. In every Segre entry the same product $c=\prod_k c_k$ comes out. Linearity of $\Psi$ gives $A_y(y)=cA_a(y)$. The two denominators therefore vanish together. Cancel $c$ in the ratios where the denominator is nonzero. At denominator zeros the equality of the total ratios also holds by the zero convention.

Let $v_0=\chi_j(x)$ and choose an ambient chart $\alpha_k$ about $i(x)$. Continuity of the inverse source chart and inclusion puts $i\circ\chi_j^{-1}$ in both the ambient chart source and $U(i(x))$ throughout a neighbourhood of $v_0$. For each block coordinate $p$ the pulled-back lift has the germ
$$
(L_{i(x),p}\circ\alpha_k^{-1})\circ(\alpha_k\circ i\circ\chi_j^{-1}).
$$
The inner germ is analytic by the holomorphic inclusion and the outer germ by the lift axiom. The ambient inverse identities give equality with the pulled-back lift on that neighbourhood. Each Segre coordinate is then a finite product of analytic germs. The linear map $\Psi$ is continuous in finite dimension and preserves analyticity.

At $x\in D$ the first coordinate of this fixed-centre lift is nonzero at $v_0$ and stays nonzero on a smaller neighbourhood. The analytic ratios there agree with $q_j$ by the lift comparison. This proves the analytic germ claim and also shows that $D$ is open in $V$. $\square$

The archived steps are `proj_segre_lift_eq`, `projCoord_eq` and `proj_ne_zero_iff`, then `lift_analyticAt`, `proj_analyticAt` and `analyticAt_chart` in the namespace `ProjRegular`. The lift lemma also gives eventual membership in $U(i(x))$. The proof uses holomorphy for a lift with a fixed centre. The scalar relating it to the diagonal representative only needs pointwise nonvanishing. [Pinned proof ranges](../sources/SOURCES.md#ch18-regular-projection-sources)

## Lemma 2. Determinant transport and openness

`[Lean, read]` At a point of $D$, the determinant test in any single source chart containing the point suffices for membership in $\mathcal R$. The set $\mathcal R$ is open in $V$.

**Proof.** For $x\in S_j\cap S_k$ put $v=\chi_j(x)$, $w=\chi_k(x)$ and $\tau=\chi_k\circ\chi_j^{-1}$. Its inverse germ at $w$ is $\sigma=\chi_j\circ\chi_k^{-1}$. The inverse source chart takes values in $S_k$ on a neighbourhood of $v$ because $S_k$ is open. The chart inverse identities there give $\sigma\circ\tau=\mathrm{id}$ and $q_j=q_k\circ\tau$ as germs. Differentiating the first gives $D\sigma(w)D\tau(v)=I$. Its determinant is $1$, so $\det_{\mathbb C}D\tau(v)\ne0$. Differentiating the second and using Lemma 1 gives
$$
J_j(v)=J_k(w)\det_{\mathbb C}D\tau(v).
$$
The nonzero factor transports the determinant test. In particular it applies to the chart selected by `chartIdx`.

At a regular point choose a source chart. Near its coordinate the local first coordinate stays nonzero and $q_j$ stays analytic. The derivative and its determinant are continuous there, so the determinant also stays nonzero. Returning to $V$ through the chart and applying transport at each nearby point gives a neighbourhood in $\mathcal R$. $\square$

The germ equalities and chain rule appear in `det_ne_zero_of_chart`. In `ProjRegular.proof` the three neighbourhood conditions are `goodT` for the analytic germ with nonzero determinant, nonvanishing of the first coordinate, and membership in the local lift domain. The proof returns openness, chart analyticity at every point of $D$ and the sufficiency of the selected chart's test. [Pinned proof ranges](../sources/SOURCES.md#ch18-regular-projection-sources)

**Target chart remark [Expository].** Where two target denominators are nonzero, the affine expressions differ by a holomorphic transition $\theta$. In coordinates normalized by $A_0$, switching to index $r$ divides the other coordinates by $A_r/A_0$ and includes the coordinate $A_0/A_r$. The reverse switch divides by $A_0/A_r$. The inverse germ identity gives $\det_{\mathbb C}D\theta\ne0$, and the chain rule multiplies the determinant by this additional factor. This defines intrinsic full rank where the projected vector is nonzero. The archived regular set uses the fixed patch $A_0\ne0$ and is independent of source charts and lift representatives on that domain.

## Lemma 3. Analytic determinants and null zero sets

`[Lean, read]` If $f:\mathbb C^n\to\mathbb C^n$ is analytic at $v$, then $\det_{\mathbb C}Df$ is analytic there. If $W\subseteq\mathbb C^n$ is open and connected, $h$ is analytic at every point of $W$ and some $w\in W$ has $h(w)\ne0$, then $\{u\in W:h(u)=0\}$ has volume zero. More locally, a set $E$ is null if for every $v\in E$ there are such a $W$ containing $v$ and such an $h$ with $E\cap W\subseteq\{h=0\}$. Both may depend on $v$.

**Proof.** Differentiating a holomorphic germ gives an analytic derivative-valued germ. Apply the continuous linear map that evaluates on the $k$th basis vector and takes its $i$th coordinate. This gives analyticity of each derivative matrix entry. The permutation formula for the determinant is a finite sum of signed products of the entries.

In one complex variable a zero is isolated unless the power series vanishes identically near that point. The latter case contradicts the nonzero witness by the identity theorem on the connected domain. Nullity then follows from local nullity of singletons and a countable subcover.

In higher dimension start with a product of disks, as in a ball for the coordinate maximum norm. Write a point as $(t,b)$ with $t\in\mathbb C$ and $b\in\mathbb C^{n-1}$. Pick a witness $(t_0,b_0)$ with $h(t_0,b_0)\ne0$. By induction the zeros of $b\mapsto h(t_0,b)$ form a null set in the tail product. At every other $b$ in that product, the one-variable slice $t\mapsto h(t,b)$ has a nonzero value at $t_0$, so its zero set in the first disk is null. The full zero set is relatively closed in the open product and is measurable. Tonelli now gives measure zero from these almost-everywhere null slices. For dimension zero the witness rules out any zero in the one-point space.

In an arbitrary open connected $W$, each zero has a product neighbourhood in $W$. Each such neighbourhood has a nonzero witness, since vanishing on it would force vanishing throughout $W$ by the identity theorem. This reduces to the product argument. In the final local assertion each $E\cap W$ is a subset of a null zero set. In both cases second countability gives a countable subcover, and countable subadditivity gives nullity. $\square$

The determinant proof follows `analyticAt_det_fderiv`. The direct supplier `NullZero.lean` proves the complex slicing argument and the local nullity criterion on preconnected open sets. The proof uses monotonicity for subsets of null sets. Mityagin gives a related real-analytic zero-set theorem. [Pinned proof ranges](../sources/SOURCES.md#ch18-regular-projection-sources) · [Mityagin, Proposition 0](https://arxiv.org/abs/1512.07276)

## Theorem 4. Nullity on the region approached by regular points

`[Lean, read]` For each choice of finite block data, ideals, $n$, resolution $R$, projection $\Psi$, subset $V$ and finite atlas of $V$, assume the inclusion is holomorphic, $V$ is closed in $X$ and $A_x(x)\ne0$ for every $x\in V$, as in `ProjRegularNull.Statement`. Put $O=\operatorname{int}_V(\overline{\mathcal R}^{\,V})$. For **every** chart $j$,
$$
\operatorname{vol}_{2n}\{u\in T_j:\chi_j^{-1}(u)\in O\setminus\mathcal R\}=0.
$$

**Proof.** Fix $j$ and call the set in braces $E$. For every $v\in E$ and **every** radius $r>0$ with $B(v,r)\subseteq T_j$, the ball corresponds to the open neighbourhood $\chi_j^{-1}(B(v,r))$ of $\chi_j^{-1}(v)$. It meets $\mathcal R$ because the centre lies in its closure. Thus there is $w\in B(v,r)$ with $\chi_j^{-1}(w)\in\mathcal R$. We choose this witness after choosing each ball.

First take the part $E_0$ where the diagonal denominator vanishes. At $v\in E_0$ set $a=i(\chi_j^{-1}(v))$. Take a ball in the chart target on which the inverse chart maps into $U(a)$ after inclusion and on which the first coordinate of $A_a\circ i\circ\chi_j^{-1}$ is analytic. By Lemma 1 its zeros agree with the diagonal denominator zeros there. A regular witness in the ball gives a nonzero value of that analytic function. Thus $E_0$ in this ball lies in a holomorphic zero set with a nonzero witness in the same ball.

Now take $E_1=E\setminus E_0$. At $v\in E_1$ Lemma 1 gives an analytic germ of $q_j$. Choose a ball in the chart target on which $q_j$ is analytic and the affine condition holds. Its determinant is analytic by Lemma 3, and nonzero at a regular witness in that ball. For every $u\in E_1$ in the ball the determinant is zero, since a nonzero value in this chart would imply regularity by Lemma 2. Apply the local version of Lemma 3 separately to $E_0$ and $E_1$. Their union is null. $\square$

**Quantifier remarks.** The proof of `ProjRegularNull.proof` introduces the closedness and whole-vector hypotheses without using them. They belong to the archived statement and appear also in the fibre discussion. For nullity the nonzero witness comes from closure, for each allowed ball about a point being tested. The archived statement has no additional global density hypothesis. The open set $\mathcal R$ lies in $O$ and is dense relative to $O$ by its definition. The theorem gives zero measure to the part of the boundary $\overline{\mathcal R}^{\,V}\setminus\mathcal R$ lying in $O$. If regularity is independently known to be dense in $V$, then $O=V$ and the full complement is chartwise null. The measure in the theorem is in the source chart. [Pinned statement and proof](../sources/SOURCES.md#ch18-regular-projection-sources)

## Example 2. Rank drop in two complex dimensions

`[Expository]` Take $F(z,w)=(z,zw)$ on $\mathbb C^2$ from the projected vector $(1,z,zw)$. The first coordinate is $1$. For instance, take the ambient lift $(1,z,w,a)$, the slice $a=zw$ and project by selecting $(1,z,a)$. The slice's ambient affine lift $(z,w,zw)$ has rank two even where the projection fails. Its derivative on $(h,k)$ is $(h,k,wh+zk)$, whose first two entries already determine $(h,k)$.

Directly $F(z+h,w+k)-F(z,w)=(h,wh+zk+hk)$, so
$$
DF(z,w)=\begin{pmatrix}1&0\\w&z\end{pmatrix},
\qquad J(z,w)=z.
$$
At $z=0$ the rank is one because the first column is nonzero and the second vanishes. The regular set $\{z\ne0\}$ is open and dense. Its complement $\{0\}\times\mathbb C$ has real four-dimensional volume zero. In a bounded product of disks this follows by Tonelli from the zero area of $\{0\}$ in the first disk. A countable union covers the whole complex line. The fibre of $(a,b)$ is the singleton $(a,b/a)$ for $a\ne0$, empty for $a=0$ and $b\ne0$, and the whole line $z=0$ over $(0,0)$. The source critical locus is a complex line and its image is a singleton.

`Failure without the local nonzero witness.` Keep the denominator $1$ and replace $F$ by $G(z,w)=(z,0)$ on the unit bidisk. The derivative has first diagonal entry $1$ and all other entries zero. Its determinant is identically zero. Here $\mathcal R=O=\varnothing$ and the nonregular set has volume $\pi^2$. Its critical image still lies in a null complex line in the base. If a domain has two disjoint bidisk components with the identity on one and $G$ in local coordinates on the other, a regular point exists on the first component and gives no witness in balls on the second. This illustrates the connectedness test in the analytic zero-set lemma and the local witness in Theorem 4. A nonzero projected vector can also have identically zero first coordinate, for example $(0,1,0)$, which lies outside the fixed affine patch everywhere.

## Remarks on the divisor pushforward calls

**Regular fibres.** The archive's `ProjRegularFibre.of_found` takes `hReg : ProjRegular.Statement`. At `PProjRegularFibre.lean:86` it extracts the chart analyticity clause. Lines 94–101 use it for real derivatives on the affine critical set. The equal-dimensional critical-image lemma `addHaar_image_eq_zero_of_det_fderivWithin_eq_zero` applies after restriction of scalars, using $\det_{\mathbb R}Dq=|\det_{\mathbb C}Dq|^2$. The chart analyticity clause is used again for local injectivity at line 120 with the regular determinant condition. The existing compact-fibre and finite-subcover argument is in the divisor chapter. That argument uses a null set in the base. Theorem 4 measures its exceptional set in the source. [Finite-fibre proof](18-divisor-pushforward-and-fibre-densities.md#remarks-on-producers-exceptional-fibres-and-the-consumer) · [Pinned critical-image lemma](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/Jacobian.lean#L643-L657)

**Density and a.e. comparison.** On a regular sheet `pushDens` divides `locDens` by $|J_j|^2$ in the selected chart. Lemma 2 guarantees a nonzero denominator in every source chart at that point. Change of variables for the density and integrability of the resulting sheet sum are further inputs. The ordinary resolution routes use chartwise area in the pushforward and integrability arguments, and compare the resulting sums by `brFibreSum_ae`. Their scopes are described in the divisor chapter. `ProjRegularDens.Statement` asks for the prescribed pulled-back `locDens` to vanish almost everywhere off $\mathcal R$ on each chart target. Theorem 4 covers only $O\setminus\mathcal R$. The ambient affine-lift rank condition of `ProjRankDropDens.proof` discussed in the divisor chapter is a separate condition, as Example 2 illustrates.

In `InterDivPushB.lean:103–118`, `divPushFibre_of` calls `DivPushResSideStatement` for each positive SNC coefficient, to obtain integrability of the corresponding `divFib` and equality of its integral with the corresponding atlas integral. Lines 119–120 exchange a finite sum and integral. Lines 121–124 then use `integral_congr_ae` on the base equality from `h2 : DivPushPointStatement`. This compares the weighted resolved sums with the horizontal sheet sums using the same projection. The full assembly retains both supplies as actual parameters. [Divisor chapter, Theorem 3](18-divisor-pushforward-and-fibre-densities.md#theorem-3-from-fibre-densities-to-the-weighted-divisor-integral)

**Reading level.** The proof-body readings use the A2 archive SHA-256 **9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc**. The general density statement, the full area-formula assembly and production of `DivPushResSideStatement` and `DivPushPointStatement` retain their inherited reading boundaries [Open]. Resolution existence through `resExists_of_hironaka`, including `GFLogStC`, `FinTypeQE` and the deeper log-resolution construction, retains its earlier boundary. Independent review of this companion, kernel replay and reachability from `Main` remain [Open]. [Declaration register](../sources/SOURCES.md#ch18-regular-projection-sources)
