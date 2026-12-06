# Divisor pushforward and fibre densities

*Chapter 18 companion. Living draft.*

[Arithmetic Poincaré–Lelong](18-arithmetic-poincare-lelong.md) obtains a divisor term on a log resolution. Its arithmetic formula uses horizontal components of the original divisor, weighted by local algebraic lengths. The step between these two expressions is a pushforward of the whole weighted sum. This chapter follows the code that supplies the comparison once the relevant fibre densities have been identified. [Chapter 18](18-auditing-the-published-layer-case-studies.md#187-arithmetic-hilbertsamuel-through-small-sections) · [Pinned sources](../sources/SOURCES.md#ch18-divisor-pushforward-sources)

## Motivation

Suppose a divisor meets a general projection fibre at two points, and the divisor has order three along the component that contains them. A unit test sees two sheets of weight three. The coefficient three comes from the divisor itself, and the two sheets come from the projection. On a branch fibre these two points can merge, while the scheme fibre still has the same length. The analytic integral sees the regular sheets almost everywhere on the base.

The resolution introduces another indexing set. One can integrate on its divisor components with their local orders, or over the affine projection base by summing resolved contributions in a fibre. To compare with the arithmetic divisor, that second expression must use the very same base and projection as the algebraic sheets. Only then does an almost-everywhere identity on the base compare the two sums.

## First example: a triple curve over a double cover

Work over $\mathbb C$. In the $(z,u)$ plane let $C$ be the line $u=0$ and $D$ the divisor $u^3=0$. Project by $t=z^2$. The reduced curve $C\to\mathbb A^1_t$ is finite flat of rank two, with basis $1,z$ over $\mathbb C[t]$. The thickened curve $D\to\mathbb A^1_t$ is finite flat of rank six. Indeed,

$$
\mathbb C[D]=\mathbb C[t,z,u]/(z^2-t,u^3)
=\bigoplus_{i=0}^1\bigoplus_{j=0}^2\mathbb C[t]z^iu^j .
$$

At the generic point of $C$ the local equation $u^3$ gives length three. The successive quotients of the $u$-adic filtration have residue field $\mathbb C(z)$. Compare two sorts of fibres.

- At $t=a\ne 0$, the two roots of $z^2=a$ are distinct. The Chinese remainder theorem gives two copies of $\mathbb C[u]/(u^3)$ for $D_a$. The reduced cover has local lengths $1,1$ and the divisor has lengths $3,3$, with sum $6$.
- At $t=0$, the reduced cover itself has the fibre ring $\mathbb C[z]/(z^2)$ of length two at its only point. The divisor fibre ring is $\mathbb C[z,u]/(z^2,u^3)$ of length six at that point, with the same six monomials as a $\mathbb C$-basis. The additional factor two is the ramification length.

This realizes the cycle calculation $[D]=3[C]$ and $f_{\ast}[D]=6[\mathbb A^1_t]$ under proper pushforward of cycles. The local fibre lengths here are over complex residue fields at closed points. The algebraic multiplicity of a component is defined at its generic point. In a finite locally free complex fibre, the local lengths add to the rank because the fibre algebra decomposes into its local Artin factors and their residue fields are $\mathbb C$. [Stacks, finite locally free morphisms](https://stacks.math.columbia.edu/tag/02K9) · [Generic lengths](https://stacks.math.columbia.edu/tag/02QV) · [Proper pushforward](https://stacks.math.columbia.edu/tag/02R3)

For an integral calculation set $d\lambda=dA/\pi$ on the complex plane, where $dA$ is ordinary area. On $C$ take the pullback of this base density and test it with $|z|^2$ on $|t|<1$. The real Jacobian of $z\mapsto z^2$ is $|2z|^2$. Thus the density in the $z$-plane is $4|z|^2d\lambda(z)$ before inserting the test. Direct polar integration gives

$$
3\int_{|z|<1}|z|^2\,4|z|^2\,d\lambda(z)
=24\int_0^1 r^5\,dr=4.
$$

On $0<|t|<1$ the Jacobian cancels on each local inverse sheet. Both inverse images have $|z|^2=|t|$, and the base density relative to $d\lambda(t)$ is therefore $6|t|$. Its integral is $12\int_0^1r^2\,dr=4$. Counting each sheet with coefficient one instead gives $4/3$. The missing factor affects every nonzero base point in the disk. The ramification value $0$ has measure zero, so the expression for the base density can be assigned any finite value there. Algebraically the length at $0$ still equals six. An exceptional set in the arithmetic comparison is also excluded on the base, by an almost-everywhere hypothesis whose scope is the chosen projection and the given arithmetic data. This example illustrates the distinction in positive dimension using a classical finite flat map.

## Definitions: two sums over one affine base

Use the data of the preceding companion. There are finite blocks $K$ with finite coordinate sets $\iota(k)$, an ideal $P$ in $S=\mathbb Z[X_{k,i}]$, and a section $s$ of the Hermitian line $A$ on $P$. The hypothesis `IsArithVar P (n + 2)` gives a nonempty set of blocks and a relevant multihomogeneous horizontal prime with quotient dimension $n+2+|K|$. The section is multihomogeneous of nonnegative multidegree matching $A$ and satisfies $s\notin P$. Let $L=(L_1,\ldots,L_n)$ be the background lines and $B$ the test line. Assume all these metrics, including those of $A$ and $B$, are smooth, and assume the degree vector of $B$ is zero. Write $v(z)=\log h_B(z)$ and $\phi_j(z)=\log h_{L_j}(z)$.

The set $\mathcal H$ consists of the relevant minimal primes $Q$ of $P+(s)$ with $Q\cap\mathbb Z=0$. Relevance asks for a coordinate outside $Q$ in each block. Its multiplicity is

$$
 b_Q=\operatorname{length}_{S_Q}\bigl(S_Q/(P+(s))S_Q\bigr).
$$

The Lean function `multAt` uses `Module.length` of the localized quotient, converted to a natural number. At a minimal prime of $P+(s)$ the quotient here is zero-dimensional Noetherian local, hence Artinian and of finite length. Noetherian finiteness of the minimal primes makes $\mathcal H$ finite. A vertical prime contains a nonzero integer, so it has no complex tuple on which all its polynomials vanish.

Let $R:\operatorname{AnLogRes}(P,J,n+1)$ be given. Its manifold is $X=R.X$, with atlas $R.A$, neighbourhoods $R.U(x)$ and lifts $R.\operatorname{lift}(x,y)$. The section on the resolution is locally represented by $s$ evaluated at those lifts. Take SNC data consisting of sets $E_k$ (Lean `W k`) and exponents $m_k\in\mathbb N$, with $k\in\operatorname{Fin}(r)$. Give each $E_k$ an $n$-dimensional finite holomorphic atlas $B_k$ with holomorphic inclusion in $R.A$. Let

$$
 J_k=\operatorname{mInt}\bigl(B_k,(\operatorname{potOf}R(L_j)\rvert_{E_k})_j,v_R\rvert_{E_k}\bigr),
 \qquad v_R(x)=v(R.\operatorname{lift}(x,x)).
$$

Here $\operatorname{mInt}$ is the archive's atlas integral. Its partition expression sums local density integrals weighted by a chart partition, with the definition totalized at zero if the partition type is empty.

The Segre vector $\operatorname{Seg}(z)$ has entries $\prod_{k\in K}z_{k,i(k)}$. For a linear map $\Psi$ on these vectors with target $\mathbb C^{n+1}$, `IsGoodProj Q Ψ` requires $\Psi\operatorname{Seg}(z)\ne0$ for all $z\in\operatorname{mcPts}(Q)$. Such tuples vanish on $Q$ and have a nonzero coordinate in every block. On the affine patch of the projective base with first coordinate nonzero, a point over $y\in\mathbb C^n$ has a normalized Segre representative $w$ with $\Psi w=(1,y)$. The fibre `fibre Q Ψ y` is the set of these vectors that come from complex tuples on $Q$. On the resolution put

$$
 q_\Psi(x)_i=\frac{(\Psi\operatorname{Seg}(R.\operatorname{lift}(x,x)))_{i+1}}
                  {(\Psi\operatorname{Seg}(R.\operatorname{lift}(x,x)))_0}.
$$

The code calls this `projCoord`. Its division is totalized. In positive dimension, a point with zero first coordinate is sent to the zero vector by this formula. In dimension zero a nonzero whole vector already has a nonzero first coordinate. Nonvanishing of the **whole** projection vector gives a projective map where it holds. The affine interpretation of the ratio additionally requires a nonzero first coordinate.

Use $F_k(y)$ for `divFib R L B Ψ (BW k) y`, the fibre sum of $v_R(x)$ times `pushDens` over $x\in E_k$ with $q_\Psi(x)=y$. In a chosen chart the density divides the mixed density of the restricted potentials by the squared modulus of the complex Jacobian determinant. This is the real Jacobian factor on the regular locus. At singular or non-affine points the displayed real-valued definitions are totalized, so ordinary inverse-sheet change of variables requires further arguments. Write $G_Q(y)$ for the other fibre sum,

$$
 G_Q(y)=\sum_{w\in\operatorname{fibre}(Q,\Psi,y)}
             \operatorname{sheetDensity}(Q,\Psi,\boldsymbol\phi,v,y,w).
$$

Its summand uses a chosen holomorphic lift of a local inverse sheet, evaluates $v$ at the lifted point and takes the mixed density of the pulled-back potentials. The definition returns zero if no sheet exists. Both inner sums above use Lean's `finsum`. This is an ordinary finite sum on finite support and takes the default value zero on infinite support. The argument below converts only the **outer** sum over horizontal primes to a finset using the finiteness of $\mathcal H$. It uses the inner sums as supplied, with volume on $\mathbb C^n$ as the base measure. [Definitions and line numbers](../sources/SOURCES.md#ch18-divisor-pushforward-sources)

## Lemma 1. A single good projection for every horizontal component

**Lemma [Lean, read].** Under `IsArithVar P (n + 2)` and `IsSectionOn P A s`, there exists one $\Psi$ with target $\mathbb C^{n+1}$ such that `IsGoodProj Q Ψ` holds for every $Q\in\mathcal H$.

**Proof.** For each $Q\in\mathcal H$, the divisor-dimension theorem `divSuppArith` gives `IsArithVar Q (n + 1)`. Let $C_Q$ be the quotient of $\mathbb Q[X_{k,i}]$ by the rational extension of $Q$. For each Segre index $a=(i(k))_k$, collect the corresponding monomial in every quotient as a tuple $v_a\in\prod_Q C_Q$. A rational linear combination of the $v_a$ has the same coefficients in every quotient.

First consider $r>n+1$ such combinations. In each factor $C_Q$ the $r$ evaluations are algebraically dependent. Here is how the archive obtains the bound. If $r$ Segre forms were independent, choose a block $k_0$ and append one nonzero coordinate from each other block. A term involving the Segre forms has the same degree in each block, and a power of an appended coordinate adds degree only in its own block. In a fixed multihomogeneous piece of a putative relation, the $k_0$ degree gives the total degree in the Segre forms. The remaining degrees determine every exponent of the appended variables. The piece therefore factors as a monomial in the appended variables times a polynomial in the Segre forms. The quotient is a multigraded domain, so the nonzero monomial can be cancelled. Independence of the original forms then kills the polynomial, piece by piece. This gives $r+|K|-1$ independent elements in the rational quotient. The dimension bound in `InterGoodC` adds one when passing to the integral ring. It uses ordinary Noether normalization over $\mathbb Q$ and the extension of chains over the horizontal locus by one prime. It follows that $r+|K|\le n+1+|K|$, which contradicts $r>n+1$.

For each $Q$ choose a nonzero relation polynomial $p_Q$ in the same $r$ variables over $\mathbb Q$. The product $\prod_Q p_Q$ is nonzero in that polynomial ring. Its evaluation at the $r$ combinations in the product algebra is zero because the $Q$-factor evaluates $p_Q$ to zero. This gives one relation even though the product algebra can have zero divisors. When $\mathcal H$ is empty the conclusion is vacuous and any $\Psi$ works.

Now use the linear normalization in `InterGoodE`. Start with all the $v_a$. If the current list $\ell_0,\ldots,\ell_r$ has more than $n+1$ entries, take a nonzero relation $F$. Its top homogeneous part $F_d$ has some nonzero value $c=F_d(1,\lambda_1,\ldots,\lambda_r)$ over $\mathbb Q$. Indeed, a homogeneous polynomial that vanishes on the first-coordinate-one patch over an infinite field vanishes on every tuple with first coordinate nonzero after scaling, and hence is zero. Put $\ell'_i=\ell_i-\lambda_i\ell_0$ for $i>0$. In

$$
 F(T,Y_1+\lambda_1T,\ldots,Y_r+\lambda_r T)
$$

the coefficient of $T^d$ is $c$. Evaluating $Y_i$ at $\ell'_i$ and $T$ at $\ell_0$ gives zero, so division by $c$ gives a monic equation for $\ell_0$ over the new forms. Each $\ell_i=\ell'_i+\lambda_i\ell_0$ is integral over their algebra too. Transitivity of integrality preserves the fact that all the $v_a$ are integral over the algebra of the current list. Iterating leaves at most $n+1$ forms. Their rational coefficients define $\Psi$, with zeros appended if necessary.

Evaluate the monic relations in the $Q$-factor for each $Q$. The evaluation of polynomial coefficients commutes with projection to that factor, so every Segre monomial is integral over the same forms specialized to $C_Q$. Suppose all the forms vanish at a tuple $z\in\operatorname{mcPts}(Q)$. Pick one nonzero coordinate per block, so the corresponding Segre entry $w_a$ is nonzero. Scaling a single block of $z$ by any $c'\in\mathbb C^\times$ preserves the zero locus of $Q$ and multiplies all Segre entries by $c'$. It keeps the forms zero. Evaluating the monic relation of that entry now gives the same monic complex polynomial, with coefficient variables specialized to zero, having every $c'w_a$ as a root. This is impossible for a nonzero polynomial. Thus the projection has no base point on any of the horizontal components. $\square$

The assembly is `divPushCommonProj` and `isGoodProj_of_intOver` in `InterDivPushC.lean:26–72,74–125`. The linearly transformed monic equation and descent occur in `InterGoodD.lean:86–146` and `InterGoodE.lean:11–89`. The multigraded argument and the dimension bound occur in `InterGoodG.lean:18–127` and `InterGoodC.lean:7–56`. [Declaration register](../sources/SOURCES.md#ch18-divisor-pushforward-sources)

## Lemma 2. Closed SNC components and the projection on their points

**Lemma [Lean, read].** In the given SNC data, every $E_k$ is closed in $X$. If $m_k\ne0$ and $\Psi$ is good on every member of $\mathcal H$, then $\Psi\operatorname{Seg}(R.\operatorname{lift}(x,x))\ne0$ for every $x\in E_k$.

**Proof.** The SNC chart about any $x$ assigns a coordinate to $E_k$ or records that the component is absent there. On its open domain the component is the coordinate zero set or the empty set. A point outside $E_k$ therefore has an open neighbourhood disjoint from it. In the coordinate case the neighbourhood is the inverse image of the complement of zero within the chart domain, and in the absent case the domain itself suffices.

Now let $x\in E_k$ and $m_k>0$. Use the chart and local lift supplied by the SNC condition at $x$. In that chart, the local section is a unit times the product of coordinate powers. The coordinate of $E_k$ vanishes at $x$, so the diagonal section vanishes there. Its lift $z=R.\operatorname{lift}(x,x)$ lies in $\operatorname{mcPts}(P)$ by the resolution field for lifts. Evaluation in $\mathbb C$ has a prime kernel containing $P+(s)$. Choose a minimal prime $Q$ of $P+(s)$ inside that kernel. Every coordinate nonzero at $z$ lies outside the kernel, hence outside $Q$, so $Q$ is relevant. The kernel contracts to zero in $\mathbb Z$ because the complex field has characteristic zero, so $Q$ is horizontal. The same $z$ is in $\operatorname{mcPts}(Q)$, and goodness on $Q$ proves the assertion at $x$. This argument allows the choice of $Q$ to depend on $x$. $\square$

The local equation, prime-kernel argument and passage to a nonzero projection are `snc_eval_zero`, `exists_divSupp_of_eval` and `proj_ne_zero_of_snc` in `InterDivPushB.lean:10–64`. The open-complement proof is inside `divPushFibre_of`, lines 72–102.

## Theorem 3. From fibre densities to the weighted divisor integral

**Theorem [Lean, read].** Take the arithmetic, resolution, smooth metric, section and SNC data in the definitions above, with the stated holomorphic inclusions. Use the following supplies.

1. **`DivPushResSideStatement`.** For data $P,J,n,R,L,B,\Psi$ with $P$ of arithmetic dimension $n+2$, smooth $L_j,B$ and $B.a=0$, take any closed $V\subseteq X$ with an $n$-dimensional finite holomorphic atlas and holomorphic inclusion in $R.A$. If the whole projected Segre vector is nonzero at every point of $V$, the corresponding `divFib` is integrable and its integral equals the weighted atlas integral on $V$.
2. **`DivPushPointStatement`.** With the full section and SNC data of the theorem and any $\Psi$ good on every horizontal component, the following equality holds for volume-almost every $y\in\mathbb C^n$:
   $$
      \sum_k m_k F_k(y)=\sum_{Q\in\mathcal H} b_Q G_Q(y).
   $$
3. **`PtsIntegrableStatement`.** On an arithmetic variety of dimension $e+1$, for a good projection into $\mathbb C^{e+1}$, $e$ smooth background lines, a smooth Hermitian line and an admissible section of it, the sheet sum with the section's log norm as weight is integrable over $\mathbb C^e$.
4. **`ResExistsStatement` and `ResBridgeStatement`.** The first supplies a resolution given a multihomogeneous ideal not contained in an arithmetic prime, with a resolving ideal inside the given ideal. The second compares the integral in any given good projection with the resolved atlas integral for smooth metric data and an admissible section, using its log norm as test weight. These are the inputs to `ptsIntegral_eq_at`.

Then, with $I_Q(\boldsymbol\phi;v)$ the archive's `ptsIntegral Q (pot L) v`,

$$
        \sum_k m_k J_k
        =\int_{\mathbb C^n}\sum_{Q\in\mathcal H}b_Q G_Q(y)\,dy
        =\sum_{Q\in\mathcal H}b_Q I_Q(\boldsymbol\phi;v).
$$

**Proof.** Choose one $\Psi$ by Lemma 1 for the entire calculation. For each $k$ with $m_k>0$, Lemma 2 and the holomorphic inclusion let the first supply give $F_k\in L^1$ and $J_k=\int F_k$. Hence $m_k F_k$ is integrable and $m_k J_k=\int m_k F_k$. If $m_k=0$, both $m_k J_k$ and the integral of $m_k F_k$ are zero. This case needs neither integrability of $F_k$ nor a nonzero projection on $E_k$.

Each weighted term is now integrable. Finite linearity gives $\sum_k m_k J_k=\int\sum_k m_k F_k$. The second supply gives equality almost everywhere with the horizontal sum, so `integral_congr_ae` proves the first displayed equality. The weight $b_Q$ already occurs in the pointwise input. Almost-everywhere congruence transports it under the integral.

For the second displayed equality, `divSuppArith` makes each horizontal $Q$ an arithmetic variety of dimension $n+1$. Use $B^{-1}$ with the constant section $1$. Its degree is zero, its metric is smooth by positivity of $h_B$ on the locus of nonzero blocks, and $1\notin Q$. Its log norm is $\log(1/(1/h_B))=v$. Thus `PtsIntegrableStatement` applied with $e=n$, $Q$, this same $\Psi$, $L$ and $(B^{-1},1)$ gives $G_Q\in L^1$. Each $b_Q G_Q$ is integrable, and finiteness of $\mathcal H$ justifies the second finite exchange. Pull the constant real coefficient out of each integral to get $\sum_Q b_Q\operatorname{ptsIntegralAt}(Q,\Psi,\boldsymbol\phi,v)$.

Finally, `ptsIntegral_eq_at` identifies this projected point integral with the one using the projection chosen in the definition of `ptsIntegral`. To compare the two projections, `ptsIndep_of` first obtains a single resolving object for $Q$ from the resolution existence supply. The bridge compares both projected integrals to the same integral on that object with the same metrics and log norm. This comparison uses the constant section just checked and gives the final equality. $\square$

The first equality is `divPushFibre_of` at `InterDivPushB.lean:66–124`. The second is the calculation in `resDivPush_of_fibre` at `InterDivPushA.lean:79–102`, using its finite support rewrite at lines 72–77 and the comparisons at `InterRed.lean:24–47`. Their combination is `resDivPush_of` at `InterDivPush.lean:6–9`. The conclusion with the middle expression omitted is `ResDivPushStatement` at `InterRed.lean:115–127`. [Pinned source register](../sources/SOURCES.md#ch18-divisor-pushforward-sources)

## A finite sum whose terms cannot be integrated separately

On $(0,1)$ with Lebesgue measure, let $f(x)=1/x$ and $g(x)=1-1/x$. Their sum has integral $1$. The individual signed integrals are $+\infty$ and $-\infty$, and their sum is undefined in extended-real integration. Lean's real-valued Bochner integral defaults to zero for a nonintegrable function, so the proposed equality would read $1=0+0$ there. This illustrates why the code proves integrability of every term before either finite exchange and why the zero-coefficient case takes place before applying the component estimate.

## Remarks on producers, exceptional fibres and the consumer

The [regular projections companion](18-regular-projections-and-null-critical-loci.md) proves the affine chart and determinant tests used here and gives the exact source-side nullity statement.

The [weighted area companion](18-weighted-area-formula-and-integrable-sheet-sums.md) proves the lower chart integral and absolute integrability steps used in the ordinary resolution comparison. It follows the same weight through the partition to the regular sheet sum.

The [resolution fibres companion](18-resolution-fibres-and-sheet-sum-comparison.md) proves the lower a.e. comparison `brFibreSum_ae` for one variety and section. It matches good resolution points with normalized Segre vectors and transports each weighted sheet density.

**Regular fibres on the resolution side.** One lower result is `ProjRegularFibre.of_found`. It takes the projection regularity interface `ProjRegular.Statement`. To prove compactness of a fixed affine fibre, pass to a local lift around a limit point and clear the denominator. The resulting homogeneous equations are closed under limits. If the first coordinate vanished at the limit, the equations would force every coordinate to vanish, contradicting the whole-vector condition. In each component chart the image of the Jacobian-zero set in the affine patch has volume zero by the equal-dimensional critical-image lemma. Off the union of those images the affine fibre is regular. Local invertibility gives, at each point of this compact fibre, a neighbourhood containing no other point of the fibre. A finite subcover gives finiteness. This is the actual proof of the regular-fibre finiteness supply. Integrating `divFib` also requires control of the density where the affine or regular condition fails. The A2 targets `ProjRegularNull.Statement` and `ProjRegularDens.Statement` track nullity and density vanishing, respectively. In `ProjRankDropDens.proof`, one divides by a nonzero coordinate in each block to form a local affine lift. Multihomogeneity writes each potential as its pullback by the affine lift plus the log modulus of a nonvanishing holomorphic function. The latter has zero complex Hessian. If the affine lift drops rank, all the pulled-back Hermitian Hessians have a common kernel, so the determinant polynomial of their linear combination vanishes. This proves the stated mixed-density vanishing for rank drop of the **ambient affine lift**. The Jacobian of the projection can vanish even at a point where that lift has full rank. The full `DivPushResSideStatement` remains an explicit input at the displayed assembly. The ordinary resolution comparison `resBridge` uses `pushForward_null` and `brFibreSum_ae`. Its source-side exceptional set and its integrability proof are for the resolution of a single variety. The companion supplier `PtsIntegrable.of_resExists` uses that same sheet comparison after the regular chart integrability step. These results explain the separate downstairs integrability and projection-independence inputs in Theorem 3. [OrbitLimits locations](../sources/SOURCES.md#ch18-divisor-pushforward-sources)

**Matching points with algebraic lengths.** The target `DivPushSheetSum.Statement` compares the contributions over a fixed normalized sheet vector $w$ above $y$. Its companion `DivPushBranchCount.Statement` asks for the sum over $k$ of $m_k$ times the number of resolved points above that same $w$ to equal the localized length. `DivPushResOrderSum.Statement` compares the sum of resolved orders with the length after complex base change at a minimal prime above $Q$. `DivPushMultComplex.Statement`, `ConeBranchLength.Statement`, `DivPushResBranches.Statement` and `DivPushResFibreGerms.Statement` name the base-change, branch-length, branch and germ comparisons visible below that level. One partial producer, `ResAboveCover.proof`, gives a neighbourhood cover from the points over a normalized representative, assuming `HilbertSamuel.NonvanishingDense.Statement`. The proof extends surjectivity from the dense nonvanishing locus by compactness and orbit compatibility, then uses the same compactness argument to force all sufficiently close points to be covered by the prescribed neighbourhoods. This gives neighbourhood coverage with the local lift domain. The germ target also specifies particular neighbourhoods for all branches. The other germ clauses and the comparison of orders with generic lengths still require their own arguments. These targets record work at the level of individual sheets and branches. In the proof of Theorem 3 the whole-base, almost-everywhere assertion is the parameter `h2 : DivPushPointStatement`. [Point-density targets and locations](../sources/SOURCES.md#ch18-divisor-pushforward-sources)

The finite-flat example shows why a proof on the base can discard branch values for integration while retaining full lengths in its algebraic interpretation. In the general statement the a.e. equality is part of `DivPushPointStatement`; the proof uses that equality on the base for the chosen data, without assuming it holds on every special fibre. The example also explains the difference between the cycle coefficient and the covering degree. In the theorem $m_k$ is an SNC exponent, $b_Q$ is a generic localized length, and sheet counts enter through the inner sums. There is no extra degree multiplier after those sums. [Classical cycle convention](https://stacks.math.columbia.edu/tag/02R3)

**Return to arithmetic Poincaré–Lelong.** In `Heights/Intersections/ImportsTail.lean:10–13`, `PoincareLelongAlt.proof` builds `ResDivPushStatement` using `resDivPush_of` and passes it to `poincareLelong_of_hironaka`. Its arguments include `GFLogStC` and `FinTypeQE` for the resolution input, and the three explicit supplies `PtsIntegrableStatement`, `DivPushResSideStatement` and `DivPushPointStatement`. The lower `arithmeticPoincareLelong_of` calls the completed pushforward at `InterRed.lean:157` and substitutes it into the subtraction at line 183. This returns the divisor term of the previous chapter with its original sign and multiplicities. [Arithmetic Poincaré–Lelong, Theorem 3](18-arithmetic-poincare-lelong.md#the-conditional-arithmetic-bridge)

**Reading level.** The public A2 pin is Levent Alpöge with Claude's joined `lean.tar.gz`, SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. The common projection, its displayed algebraic steps, the SNC checks and assembly above have a local proof-body reading. The two `DivPush` supplies in Theorem 3 remain [Open] at the level of their full production and review. The register names the inherited resolution, projection, measure and point-density inputs, with the scope of each local reading. Kernel replay, independent review of this companion and reachability from `Main` remain [Open]. [Source register](../sources/SOURCES.md#ch18-divisor-pushforward-sources) · [Chapter 16](16-open-problems-and-what-remains.md)
