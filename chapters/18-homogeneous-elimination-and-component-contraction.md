# Homogeneous elimination and component contraction

A resolution can identify points over a projected value only after excluding values that come from its exceptional locus. How can a polynomial in the base coordinates detect all those values? Start with a multihomogeneous equation for the exceptional locus and turn it into a polynomial in Segre coordinates. An integral relation over the projection coordinates gives coefficients to work with. If the relation has zero constant term, extracting a useful coefficient requires cancelling a power of the equation on **every** complex component.

The [resolution fibres companion](18-resolution-fibres-and-sheet-sum-comparison.md) proves the fibre bijection off two base sets and gives the almost-everywhere independence of the weighted sheet density. The first base set is the one treated here. For the general finite-free determinant norm and its polynomial, see [Chapter 6, §§6.4.25.1–2](06-stepanovs-method-and-multiplicity.md#determinant-norm-units). The algebra used here is a finite module of polynomial functions. Finite generation gives a monic relation, and the surviving coefficient and its homogeneous component are the outputs of the elimination.

The [geometric reducedness companion](18-geometric-reducedness-and-complex-components.md) proves radicality and dimension preservation on the minimal complex components. The contraction lemma below supplies the base prime in its height argument.

## Two calculations

**Example 1 (one rational component, two complex components).** [Expository] Use one block $(X,Y)$ and the ideal $P=(X^2-2Y^2)$ over $\mathbb Z$. The quotient has unique representatives $a(Y)+Xb(Y)$ with integral coefficients because the equation is monic in $X$. Over $\mathbb Q(Y)$ the equation is irreducible, since $\sqrt{2}$ is irrational and a rational function in $Y$ whose square is $2$ must be constant. The quotient over $\mathbb Z$ embeds into the resulting field over $\mathbb Q(Y)$, so $P$ is prime and horizontal. Both coordinates survive. The quotient is finite integral over $\mathbb Z[Y]$ and has dimension $2$, as required for $e=0$ and one block.

Put $\alpha=\sqrt{2}$. The complex minimal primes are $(X-\alpha Y)$ and $(X+\alpha Y)$. To compute either contraction, divide an integral polynomial by $X^2-2Y^2$ and substitute $X=\pm\alpha Y$ in the remainder. If $a(Y)\pm\alpha Yb(Y)=0$, comparison of rational and irrational parts in each coefficient gives $a=b=0$. Both contractions are $P$. The nonzero-block locus is the union of the two lines with their origin removed. On either line $Y\ne0$, so $\Psi(X,Y)=Y$ is a good projection to one coordinate. With $f=X$, the monic relation $U^2-2V_0^2=0$ has least nonzero index $0$. Its constant coefficient $-2V_0^2$ is homogeneous and vanishes on the projected $f$-zero set, which is empty. In the normalized chart $V_0=1$ the two Segre vectors are $(\alpha,1)$ and $(-\alpha,1)$, and $f$ has no zero on either.

**Example 2 (two blocks, a quadratic relation and a nonempty affine exception).** [Expository] Take blocks $(x,y)$ and $(u,v)$, and $P=(0)$ in $\mathbb Z[x,y,u,v]$. Here $e=2$ since the ring has dimension $5$. Segre coordinates and projection coordinates are

$$
 (A,B,C,D)=(xu,xv,yu,yv),\qquad
 (V_0,V_1,V_2)=(A,B+C,D).
$$

If all three target coordinates vanish, then $A=D=0$ and $C=-B$. Since $BC=AD=0$, also $B=C=0$. Two nonzero blocks have at least one nonzero coordinate product, so the projection is good. The coordinate $C$ satisfies $C^2-V_1 C+V_0V_2=0$ because $V_1=B+C$ and $V_0V_2=BC$.

Choose $f=y$ of multidegree $(1,0)$. The archive's degree choice is $d=1$ and we can choose $x$ and $u$ as the ideal-avoiding coordinates. The balancing monomial is $g=u$ and $f'=yu=C$. For a monic relation with missing low coefficients, use the following relation for $U=C$:

$$
 U^2(U+1+V_1)(U^2-V_1U+V_0V_2)
 =
 U^5+U^4+(V_0V_2-V_1-V_1^2)U^3+(1+V_1)V_0V_2U^2=0.
$$

The first two coefficients are zero and the coefficient at index $2$ is the nonzero polynomial $(1+V_1)V_0V_2$. Cancel the factor $C^2$ using the whole cone. At $y=0$ the resulting equation specializes to $(1+V_1)V_0V_2=0$. The degree-two component is $V_0V_2$ and the degree-three component is $V_1V_0V_2$. We can take the first. On $V_0=1$ it is $V_2$. In fact the original $y=0$ locus projects onto all $(V_0,V_1,0)\ne0$ by setting $x=1$, $u=V_0$, $v=V_1$. The extra plane $V_0=0$ in the eliminating zero set reflects the extra zeros from $u=0$. At $(x,y,u,v)=(1,0,1,1)$ the original relation with its initial factor gives only $0=0$. The cancelled equation gives the base condition at this point.

## Definitions and the statement

Let $K$ be a finite set of blocks, with a finite coordinate set $I_k$ in each block. Write $S_R=R[X_{k,i}: k\in K,\ i\in I_k]$ and use a subscript $\mathbb Q$ or $\mathbb C$ for coefficient extension. The block degree of a monomial in block $k$ is the sum of its exponents in that block. A polynomial of multidegree $a:K\to\mathbb N$ has that block degree in every monomial of its support. A multihomogeneous ideal admits a generating set of such polynomials, each with its own multidegree.

For $P\subset S_{\mathbb Z}$ write $P_{\mathbb C}=P S_{\mathbb C}$. The set $M(P)$, called <code>mcPts P</code>, consists of points of $V(P_{\mathbb C})$ having a nonzero coordinate in each block. The Segre vector $w(z)$ is indexed by the finite set $I=\prod_k I_k$, with $w_i(z)=\prod_k z_{k,i(k)}$. Let $\Psi:\mathbb C^I\to\mathbb C^{e+1}$ be complex linear and write $V(z)=\Psi(w(z))$. The condition <code>IsGoodProj P Ψ</code> says $V(z)\ne0$ for every $z\in M(P)$.

**Theorem (the original <code>NormPolyStatement</code>).** For every such finite family, ideal $P\subset S_{\mathbb Z}$, $e\ge0$, linear map $\Psi$, polynomial $f\in S_{\mathbb Z}$ and tuple $a:K\to\mathbb N$, assume:

- $K$ is nonempty and $P$ is a prime, multihomogeneous ideal. For every $k$ there is an $i(k)\in I_k$ with $X_{k,i(k)}\notin P$.
- $P\cap\mathbb Z=(0)$ and $\dim S_{\mathbb Z}/P=e+1+|K|$.

These first two clauses constitute <code>IsArithVar P (e + 1)</code>. The remaining hypotheses are:

- $\Psi$ is good on $M(P)$.
- $f$ has multidegree $a$ and $f\notin P$.

Then there exist $c\in\mathbb C[V_0,\ldots,V_e]$ and $m\in\mathbb N$ with $c\ne0$ and $c$ homogeneous of total degree $m$, such that for **every** $z\in M(P)$,

$$
 f_{\mathbb C}(z)=0\quad\Longrightarrow\quad c(V(z))=0.
$$

The polynomial and degree are selected after the data and hypotheses are fixed, before quantifying over points. The dimension is part of the original interface. The construction below uses the primeness, horizontal and block conditions without a dimension computation beyond that interface. [Exact Lean statement and definitions](../sources/SOURCES.md#ch18-homogeneous-elimination-sources)

## Lemma 1. Every complex minimal prime contracts to the integer prime

**Proof.** Localize $S_{\mathbb Z}$ at the nonzero integers to obtain $S_{\mathbb Q}$. Horizontality means those integers avoid $P$. Thus $P_{\mathbb Q}$ is prime, since its quotient is a localization of the domain $S_{\mathbb Z}/P$. If an integral polynomial lies in the contraction of $P_{\mathbb Q}$, multiplication by a nonzero integer puts it in $P$. Primeness and horizontality put the polynomial itself in $P$.

The coefficient map $S_{\mathbb Q}\to S_{\mathbb C}$ is flat. Indeed the target is the scalar base change by the flat $\mathbb Q$-module $\mathbb C$. Take a prime $Q$ minimal over $P_{\mathbb C}$. Its contraction to $S_{\mathbb Q}$ contains $P_{\mathbb Q}$. Flat going down gives a prime $Q'\subseteq Q$ contracting exactly to $P_{\mathbb Q}$. Because $P_{\mathbb Q} S_{\mathbb C}\subseteq Q'$, minimality gives $Q'=Q$. The composed contraction to $S_{\mathbb Z}$ is therefore $P$.

The [integer primes companion](18-integer-primes-and-generic-fibre-dimension.md) develops the separate dimension conclusion of `extQ_spec`.

This is the route of <code>pcMinContract</code> [Lean, read]. <code>extQ_spec</code> provides the prime and its integer contraction. <code>comap_of_mem_minimalPrimes_extC</code> uses flat going down and minimality for the second contraction. The extension of the **whole** rational ideal contracts by <code>comap_extC</code>, whose proof projects coefficients with a $\mathbb Q$-linear map $\ell:\mathbb C\to\mathbb Q$ satisfying $\ell(1)=1$. That supplies the ordinary contraction used by <code>pcContract</code>. The argument for <code>pcMinContract</code> instead supplies the contraction of each individual minimal prime, as needed below. [Pinned contraction bodies and classical going down](../sources/SOURCES.md#ch18-homogeneous-elimination-sources)

## Lemma 2. One integer factor cancels on the whole block-nonzero locus

Let $u\in S_{\mathbb Z}\setminus P$ and $H\in S_{\mathbb C}$. If $u_{\mathbb C}(z)H(z)=0$ for all $z\in M(P)$, then $H$ vanishes on $M(P)$.

**Proof.** Choose one coordinate $X_{k,i(k)}\notin P$ per block and put $b=\prod_k X_{k,i(k)}$. The integral polynomial $ub$ avoids $P$ by primeness. Consider any point $z$ of the full affine zero set $V(P_{\mathbb C})$. If $b(z)\ne0$, the chosen coordinates prove $z\in M(P)$, and the hypothesized product is zero. If $b(z)=0$, the new product $(ub)_{\mathbb C}(z)H(z)$ is zero directly. This step uses only a sufficient test for membership in $M(P)$, since other coordinates could be nonzero when one of the chosen coordinates vanishes.

By the Nullstellensatz, $(ub)_{\mathbb C}H$ belongs to $\sqrt{P_{\mathbb C}}$. This radical is the intersection of all minimal primes over $P_{\mathbb C}$. For each such $Q$, Lemma 1 ensures $(ub)_{\mathbb C}\notin Q$. From primality of $Q$ we get $H\in Q$. Intersecting gives $H\in\sqrt{P_{\mathbb C}}$, and evaluating at points of $M(P)$ proves the claim. Thus the argument in fact gives vanishing on the full affine zero set. This is the mechanism of <code>eval_eq_zero_of_mul</code> [Lean, read]. It applies when $P_{\mathbb C}$ splits, using the radical throughout. [Cancellation body](../sources/SOURCES.md#ch18-homogeneous-elimination-sources)

## Lemma 3. The good projection gives monic relations in Segre coordinates

If $P$ is multihomogeneous and $\Psi$ is good on $M(P)$, then for any polynomial $F$ in the Segre variables there exist $n\ge0$ and polynomials $c_j\in R=\mathbb C[V_0,\ldots,V_e]$, for $0\le j\le n$, with $c_n=1$ and

$$
 \sum_{j=0}^n c_j(V(z))F(w(z))^j=0
 \qquad(z\in M(P)).
$$

**Proof.** First, a monomial of the same degree $d$ in each block factors into $d$ Segre monomials. In each block list its variables with their multiplicities and take one variable from each list at each of the $d$ positions. For $d=0$ the monomial is $1$. Summing over monomials of a polynomial gives a representative in Segre variables of total degree at most $d$ with the same evaluations at every block vector. This is the conversion <code>diag_of_homog</code>.

Let $s_i=\prod_k X_{k,i(k)}$ denote a Segre monomial in the original ring. Let $\psi_j$ be the polynomial obtained from the $j$-th linear coordinate of $\Psi$ by substituting the $s_i$. It has degree $1$ in every block and evaluates to $V_j(z)$. At a zero of $P_{\mathbb C}+(\psi_0,\ldots,\psi_e)$, all the $s_i$ vanish, since $s_i(z)\ne0$ for even one $i$ would give a block-nonzero point with $V(z)=0$. By the Nullstellensatz, for each $i$ choose a positive $r_i$ with $s_i^{r_i}$ in that ideal. Write it as a member of $P_{\mathbb C}$ plus $\sum_j\psi_j h_j$, then take its component of block degree $(r_i,\ldots,r_i)$. The first summand stays in $P_{\mathbb C}$ because the ideal has multihomogeneous generators. Each $h_j$ is replaced by its component with all block degrees $r_i-1$, by addition of degrees. Apply the preceding Segre conversion to those components and evaluate on $M(P)$. This yields the actual <code>segre_rel</code> identities

$$
 w_i(z)^{r_i}=\sum_{j=0}^e V_j(z)\,G_{ij}(w(z)),\qquad
 \deg G_{ij}\le r_i-1 .
$$

Now work in the ring of $\mathbb C$-valued functions on $M(P)$, with $R$ acting by evaluation at $V(z)$. The $R$-subalgebra generated by the Segre coordinate functions is spanned as an $R$-module by the monomials with exponent in each $i$ less than $r_i$. In fact, if an exponent is at least $r_i$, substitute the displayed relation for a factor $w_i^{r_i}$. With each $V_j$ treated as a scalar in $R$, the remaining Segre monomials have smaller total degree. Induction establishes the spanning claim. The generating list is finite and includes $1$.

Multiplication by $F(w)$ is an endomorphism of this finite module. Choose expressions for the products of $F(w)$ with the listed generators in terms of those generators, with coefficients in $R$. If $t$ denotes multiplication by $F(w)$ and $E$ is the column of generators, write $tE=AE$ with this matrix $A$ over $R$. The adjugate of $tI-A$ shows that $\det(tI-A)$ kills each generator, and hence the entire module. The polynomial $\det(U I-A)$ is monic in the indeterminate $U$. Applying it under multiplication by $F(w)$ to $1$ gives the displayed relation. This is the classical finite-module integrality argument used by <code>exists_monic_rel</code> [Lean, read]. Its module sits in a ring of functions and can have relations between the listed generators. The construction needs neither a basis nor injectivity of the map from $R$ to that function ring. [Actual Segre relations and monic producer](../sources/SOURCES.md#ch18-homogeneous-elimination-sources)

## Lemma 4. A polynomial vanishing on a cone vanishes degree by degree

Let $T\subseteq\mathbb C^{e+1}$ be stable under multiplication by each $t\in\mathbb C^\times$. Suppose a nonzero polynomial $q$ vanishes on $T$. At least one nonzero homogeneous component of $q$ then vanishes on $T$.

**Proof.** Write $q=\sum_m q_m$ by total degree. For every fixed $v\in T$ the polynomial $\sum_m q_m(v)t^m$ vanishes for every $t\ne0$, because this is $q(tv)$. It is the zero polynomial, so $q_m(v)=0$ for every $m$. Some $q_m$ is nonzero as a polynomial because their sum is $q$. This is <code>exists_homog_of_cone</code> [Lean, read]. It uses only nonzero scalars, so $T$ can omit the origin or be empty. [Homogeneous component proof](../sources/SOURCES.md#ch18-homogeneous-elimination-sources)

## Proof of the elimination theorem

Put $d=\sum_k a(k)$, choose the coordinates $X_{k,i(k)}$ outside $P$, and define

$$
 g=\prod_k X_{k,i(k)}^{\,d-a(k)},\qquad f'=fg.
$$

Each exponent is nonnegative and $f'$ has degree $d$ in every block. Primeness gives $g\notin P$ and $f'\notin P$, including when some exponents are zero. By the conversion in Lemma 3 there is a Segre polynomial $F$ with $F(w(z))=f'_{\mathbb C}(z)$ for all $z$. Apply the monic relation of that lemma to this $F$. There is a least index $k_0$ such that $c_{k_0}\ne0$ as a polynomial because $c_n=1$. This choice is independent of $z$ and makes $k_0\le n$.

Substitute $\psi_j$ for the projection variables of each $c_j$ and form the polynomial in the original block variables

$$
 H=\sum_{j=k_0}^n c_j(\psi_0,\ldots,\psi_e)\,(f'_{\mathbb C})^{j-k_0}.
$$

Evaluation of the coefficient substitution gives $c_j(V(z))$. The monic relation says $(f'_{\mathbb C}(z))^{k_0}H(z)=0$ for every $z\in M(P)$. All coefficients below $k_0$ were zero polynomials. The integral polynomial $(f')^{k_0}$ avoids $P$, so Lemma 2 gives $H(z)=0$ throughout $M(P)$. This also covers $k_0=0$, for which the factor is $1$. If $f_{\mathbb C}(z)=0$, then $f'_{\mathbb C}(z)=0$. In $H(z)$ the term at $k_0$ has exponent zero and all higher terms vanish. We obtain $c_{k_0}(V(z))=0$.

Take $T=\{V(z):z\in M(P),\ f_{\mathbb C}(z)=0\}$, the image of the **original** zero locus. For $t\ne0$ choose one block, possible since $K$ is nonempty, and multiply that block of $z$ by $t$. Every block stays nonzero. A multihomogeneous generator of $P$ scales by its power of $t$, so the new point still annihilates $P$. The same scaling preserves the zero of $f$. Since each Segre monomial uses exactly one entry from that block, $w$ and hence $V$ are multiplied by $t$. Thus $T$ satisfies Lemma 4. Apply it to $q=c_{k_0}$ and take the resulting nonzero homogeneous $c$ and its degree $m$. The construction is the one in <code>normPoly_of</code> [Lean, read]. [Balancing, cancellation and final extraction](../sources/SOURCES.md#ch18-homogeneous-elimination-sources)

## Remarks on the hypotheses

**Dropping horizontality.** [Expository] With one block $(X,Y)$ take $P=(2)$ over $\mathbb Z$. It is a multihomogeneous prime, both coordinates avoid $P$, and the quotient $\mathbb F_2[X,Y]$ has dimension $2$ as for $e=0$. Upon extension to $\mathbb Q$ or $\mathbb C$ the ideal is the unit ideal. For example $1\notin P$ but $1$ maps into the extended ideal. Thus the first prime-extension and contraction step fails. The zero set in the original complex definition of $M(P)$ is empty because the polynomial $2$ cannot vanish there. Pointwise cancellation is vacuous in this control. In fact every nonhorizontal integer prime contains a nonzero integer, so a nonvacuous pointwise counterexample from deleting only horizontality is impossible in the original complex point set.

**Omitting a branch contraction.** [Expository] With the same one-block definitions take the horizontal multihomogeneous ideal $P_0=(XY)$. The geometric minimal primes $(X)$ and $(Y)$ contract to $(X)$ and $(Y)$ over $\mathbb Z$. The coordinate choices required for the product test exist, and the whole ideal contracts to $P_0$. On $M(P_0)$, the union of the two axes with their origin removed, $u=X\notin P_0$ and $H=Y$ satisfy $uH=0$ everywhere. The conclusion fails at $(0,1)$. In the proof, cancellation in $(Y)$ works and cancellation in $(X)$ fails. The good projection for $e=0$ can even be taken as $X+Y$. This control drops integral primeness, since Lemma 1 forces all contractions under the original horizontal prime hypotheses. In Example 1 the same obstruction occurs in the actual split horizontal prime if one allows a **complex** cause factor $u=X-\alpha Y$ with $H=X+\alpha Y$. The factor lies in exactly one minimal prime, and $H(\alpha,1)=2\alpha$. Together these controls distinguish contraction of the full ideal, contraction on just one branch and the integral cause factor used by the theorem.

**Zero dimensions and empty products.** For $e=0$ the projection has one coordinate, and the normalized affine base $\mathbb C^0$ is a singleton with unit volume. A nonzero homogeneous polynomial in $V_0$ is a nonzero scalar times $V_0^m$, including degree zero. Consequently the projected zero locus of $f$ under a good projection is empty in this case, and the exceptional set in the chart is empty as well. In the original statement $K$ cannot be empty, and relevance forces each $I_k$ to be nonempty. If a block were empty the relevance hypothesis would fail and $M(P)$ would be empty. If $K$ were empty the empty product would give the unique Segre entry $1$. There would be no block to rescale, so the cone argument as given uses nonemptiness. The ideal-avoiding product $b$ is fixed by $P$. The pointwise assertion that some Segre entry is nonzero uses one nonzero coordinate in each block of the given point, which can require a different choice. The balancing product $g$ uses the fixed ideal-avoiding coordinates and may vanish at block-nonzero points, as Example 2 illustrates.

## The first exceptional set in the resolution comparison

For a multihomogeneous ideal $J$ with $J\nsubseteq P$, take a multihomogeneous generator $f\in J\setminus P$. Such a generator exists because containment of every generator would imply $J\subseteq P$. A point in $M(P)\cap M(J)$ annihilates $f$. Apply the theorem, then restrict the eliminating polynomial to the normalized chart:

$$
 N_J=\{y\in\mathbb C^e:\exists z\in M(P)\cap M(J),\quad V(z)=(1,y)\}
 \ \subseteq\ \{y:c(1,y)=0\}.
$$

The dehomogenization and polynomial zero-set argument of [Lemma 1 in the resolution fibres companion](18-resolution-fibres-and-sheet-sum-comparison.md#two-exceptional-base-sets) makes the right-hand side a null set. In dimension zero it is empty. The call is to the projection coordinates with first entry fixed to $1$.

At <code>InterBridgeA.lean:93</code>, <code>normPoly</code> applies <code>normPoly_of</code> to <code>pcMinContract</code>. Lines 95–98 pass it to <code>projB_null_of</code>, whose application to the generator occurs at <code>InterBridgeO.lean:128</code>. Lines 112–119 of <code>InterBridgeA</code> unite $N_J$ with the null image $N_B$ of the chart-bad locus restricted to nonzero normalization denominator. They then intersect the complement with the a.e. event for <code>sheetIndep</code> before comparing the fibres and densities. The [resolution fibres companion](18-resolution-fibres-and-sheet-sum-comparison.md#remarks-on-the-source-boundary) supplies that comparison, including the two exceptional sets, the bijection and the uniform event for sheet choice.

**Reading scope.** [Lean, read] records local comparison with the cited A2 bodies. The source register lists the lower algebra used through library interfaces and along sibling paths. The comparison starts from a given resolution. <code>ResExistsStatement</code> treats existence separately and has its own <code>GFLogStC</code> and <code>FinTypeQE</code> inputs in the Hironaka route. The complete divisor-side and point-side densities, <code>DivPushResSideStatement</code> and <code>DivPushPointStatement</code>, retain their separate status in the [divisor pushforward companion](18-divisor-pushforward-and-fibre-densities.md). Independent review of this chapter, Lean kernel replay and reachability from <code>Main</code> remain [Open]. [Pinned source register](../sources/SOURCES.md#ch18-homogeneous-elimination-sources)
