# From complex differentiability to a power series on a polydisc

**§12.4.4 · The analytic input to an étale local section**

## Motivation

The coefficients of an étale presentation vary with the base parameter. In the [local-section construction](12-galois-representations-and-local-langlands.md#holomorphic-local-sections-of-étale-families), the input says that each scalar evaluation of a coefficient is complex differentiable on the same open parameter space. The analytic inverse takes the polynomial evaluation as an analytic map in both parameters and free coordinates. The product of the Cauchy kernels produces such a series directly at the given point.

## Two worked examples

**Example 1 (a product of two geometric kernels).** Put $F(x,y)=1/((1-x)(1-y))$ on $|x|,|y|<1$. The Cauchy circles of radii $1/2,1/2$ bound a closed polydisc in this domain. To compute the coefficient of $x^a y^b$, the integral in the theorem below factors into two copies of the moment
$$
\frac{1}{2\pi i}\oint_{|\zeta|=1/2}
     \frac{d\zeta}{(1-\zeta)\zeta^{j+1}}=1\qquad(j\ge 0).
$$
Indeed, $\sum_{k\ge 0}\zeta^k$ converges uniformly on the circle. After multiplication by $\zeta^{-j-1}$, only $k=j$ survives integration. Thus every coefficient is $1$. The first terms by total degree are $1+(x+y)+(x^2+xy+y^2)$. For the rectangular truncation $S_N=\sum_{a,b=0}^N x^ay^b$ with $N\ge 0$, the finite geometric identities give
$$
F-S_N=\frac{x^{N+1}+y^{N+1}-x^{N+1}y^{N+1}}{(1-x)(1-y)}.
$$
A bound on the sum of absolute values of the omitted monomials on $|x|,|y|\le 1/4$ is $(32/9)4^{-(N+1)}$. The two omitted strips $a>N$ and $b>N$ each contribute at most $(16/9)4^{-(N+1)}$. At $x=y=1/4$, $F=16/9$ and $S_1=25/16$, so the exact remainder is $31/144$.

**Example 2 (three coupled coordinates).** Set $H(x,y,z)=xy+yz+zx$ and $G(x,y,z)=1/(1-H(x,y,z))$. On the closed polydisc of radii $1/2,1/2,1/2$, $|H|\le 3/4$, so the denominator stays nonzero on an open neighborhood of that polydisc. On its torus the expansion $\sum_{k\ge 0}H^k$ is uniform. In $H^k$ choose $p,q,s$ copies of $xy,yz,zx$, respectively, where $p+q+s=k$. The resulting monomial has exponents $(a,b,c)=(p+s,p+q,q+s)$. The Cauchy moments keep just these exponents, so for a given $(a,b,c)$ compute
$$
p=(a+b-c)/2,\qquad q=(b+c-a)/2,\qquad s=(c+a-b)/2.
$$
If all three are nonnegative integers, the coefficient is $(p+q+s)!/(p!q!s!)$. Otherwise it is zero. In particular $[xyz]G=0$, $[xy]G=1$ and $[xy^2z]G=2$. The degree-four part is
$$
H^2=x^2y^2+y^2z^2+z^2x^2+2xy^2z+2xyz^2+2x^2yz.
$$
Through total degree $2N+1$ the sum is $\sum_{k=0}^N H^k$, since $H^k$ is homogeneous of degree $2k$. On $|x|,|y|,|z|\le 1/4$, $|H|\le 3/16$ and the remainder is $H^{N+1}/(1-H)$, bounded by $(16/13)(3/16)^{N+1}$. At $(1/4,1/4,1/4)$ this bound is attained. For $N=1$, $G=16/13$ and the truncation is $19/16$, giving remainder $9/208$.

## Definitions and inputs

For a finite coordinate set $I$, write $\mathbb C^I$ with the maximum norm, and let $n=|I|$. Complex differentiability at $a$ means Fréchet differentiability with a complex-linear derivative. For a center $a$ and positive radii $r_j$, let $P$ consist of the points $w$ with $|w_j-a_j|<r_j$ for all $j$. Write $\overline P$ for the closed polydisc and $\Gamma$ for the product of its boundary circles. Parametrize $\Gamma$ by the angular cube $Q=[0,2\pi]^I$, using
$$
\gamma_j(\theta)=a_j+r_j e^{i\theta_j},\qquad
J(\theta)=\prod_{j\in I} i r_j e^{i\theta_j}.
$$
An integral over $\Gamma$ with differential $\prod_j d\zeta_j$ means integration on $Q$ against $J(\theta)\,d\theta$, where $d\theta$ is product Lebesgue measure restricted to the cube. Every circle is oriented counterclockwise. For $\alpha\in\mathbb N^I$ use $h^\alpha=\prod_j h_j^{\alpha_j}$, $|\alpha|=\sum_j\alpha_j$, and $r^\alpha=\prod_j r_j^{\alpha_j}$. Normal convergence here means summability of the sup norms of the terms on each strictly smaller closed polydisc.

We use the one-variable Cauchy value formula on a circle whose closed disk is in the domain of complex differentiability, Bochner Fubini for integrable functions on products of finite measure spaces, the norm bound for a Bochner integral, and the scalar geometric series. The single-circle formula and its expansion were developed in Chapter 3. [Single-circle Cauchy expansion](03-landau-window-criterion.md#from-complex-differentiability-to-a-power-series)

Hartogs records the twice-iterated formula and credits the one-variable formula to Cauchy on pp. 223–224 of his 1906 paper. [Hartogs, *Einige Folgerungen aus der Cauchyschen Integralformel bei Funktionen mehrerer Veränderlichen*](https://publikationen.badw.de/de/003388866/003388866.pdf#page=2)

**Lemma (Cauchy on a polydisc).** Let $f:U\to\mathbb C$ be complex differentiable on the open set $U\subseteq\mathbb C^I$. If $\overline P\subseteq U$, then for every $w\in P$,
$$
\int_Q J(\theta)f(\gamma(\theta))
       \prod_{j\in I}(\gamma_j(\theta)-w_j)^{-1}\,d\theta
=(2\pi i)^n f(w).
$$

*Proof.* When $I=\varnothing$, $\mathbb C^I$ and $Q$ each have one point, the empty product is $1$, and the empty product measure gives that point mass $1$. This is evaluation at the only point. For $n>0$, the differences in the denominator satisfy $|\gamma_j-w_j|\ge r_j-|w_j-a_j|>0$. Hence the integrand is continuous on $Q$ and bounded there. It is Bochner integrable, as are all fixed-coordinate sections. A coordinate permutation permutes the interval factors and preserves the product measure. Fubini therefore gives the same torus integral in every coordinate order, with the product of circle derivatives supplying the differentials.

Use induction by taking the first circle as outer variable. For each value $\xi$ on that circle the insertion of $\xi$ into the first coordinate sends the closed tail polydisc into $\overline P$. Its affine coordinate insertion has complex-linear derivative, so the restricted function is complex differentiable on the open preimage of $U$, which contains that whole closed tail. The induction hypothesis with the tail of $w$ turns the inner integral into $(2\pi i)^{n-1}f(\xi,w_{\rm tail})$ times the unchanged first factor $(\xi-w_{\rm first})^{-1}$. This identity holds at every $\xi$ on the outer circle. Now $\xi\mapsto f(\xi,w_{\rm tail})$ is complex differentiable on the preimage of $U$ under the other affine insertion, an open set containing the full first closed disk. The one-variable formula multiplies by $2\pi i$ and evaluates at $w_{\rm first}$. The same argument applies for any first coordinate. $\square$

## The power series at the original point

**Theorem (finite-coordinate complex differentiability implies analyticity).** Let $I$ be any finite set, $U\subseteq\mathbb C^I$ open, $f:U\to\mathbb C$ complex differentiable at every point of $U$, and $a\in U$. Then there are positive radii $r_j$ with $\overline P\subseteq U$, and coefficients $A_\alpha$ for all $\alpha\in\mathbb N^I$, such that on the entire open polydisc $P$ centered at $a$,
$$
f(a+h)=\sum_{\alpha\in\mathbb N^I}A_\alpha h^\alpha,\qquad
A_\alpha=\frac{1}{(2\pi i)^n}\int_\Gamma f(\zeta)
                  \prod_j\frac{d\zeta_j}{(\zeta_j-a_j)^{\alpha_j+1}}.
$$
The series converges normally. For $M=\sup_\Gamma |f|$ it satisfies $|A_\alpha|\le M r^{-\alpha}$. These conclusions hold for every choice of positive radii with $\overline P\subseteq U$.

*Proof.* If $I=\varnothing$, $\overline P=P=\{a\}$ and the only coefficient is $A_0=f(a)$. Otherwise choose $\delta>0$ so that the open maximum-norm ball about $a$ of radius $\delta$ lies in $U$. Taking all $r_j=\delta/2$ puts the closed polydisc into that open ball. In particular the derivative exists at every point of its boundary as well as in its interior. For the rest of the proof use any of the stated choices of radii.

**The integration functional.** The Banach algebra $C(Q,\mathbb C)$ has the sup norm and pointwise operations. It is complete because a uniformly Cauchy sequence converges uniformly to a continuous function. The unnormalized functional of the formal proof is
$$
L_f(g)=\int_Q J(\theta)\,g(\theta)\,f(\gamma(\theta))\,d\theta .
$$
In the archive $g$ is defined on the subtype $Q$ and its argument in the ambient set integral is the coordinatewise clamp to $[0,2\pi]$. On $Q$ that clamp is the identity. For each $g$, the integrand is continuous on $Q$. Additivity and complex homogeneity follow from integral linearity. Since $|J|=\prod_j r_j$ and $Q$ has measure $(2\pi)^n$, we have
$$
|L_f(g)|\le (2\pi)^n M\Big(\prod_j r_j\Big)\|g\|_\infty .
$$
This is the continuous linear functional <code>fctlCLM</code>. Define $K(w)\in C(Q,\mathbb C)$ by $K(w)(\theta)=\prod_j(\gamma_j(\theta)-w_j)^{-1}$. The lemma gives $f(w)=(2\pi i)^{-n}L_f(K(w))$ for every $w\in P$.

**Analyticity of the kernel in sup norm.** Write $B_j(\theta)=\gamma_j(\theta)-a_j$ so that $|B_j|=r_j$. For $|h_j|<r_j$,
$$
(B_j-h_j)^{-1}=\sum_{k\ge0} B_j^{-k-1}h_j^k,\qquad
K(a+h)=\sum_{\alpha\in\mathbb N^I} K_\alpha h^\alpha,\qquad
K_\alpha=\prod_j B_j^{-\alpha_j-1}.
$$
The inverses here are continuous functions, since the denominators are nowhere zero. For any $0\le s_j<r_j$ put $t_j=s_j/r_j$. The sum of the sup norms on $|h_j|\le s_j$ is
$$
\sum_{\alpha}\|K_\alpha\|_\infty\prod_j s_j^{\alpha_j}
=\Big(\prod_j r_j^{-1}\Big)\prod_j(1-t_j)^{-1}.
$$
The equality comes from taking the limit of finite rectangular sums of the nonnegative majorant. Each box complement is contained in the union of the coordinate strips outside it, whose geometric tails tend to zero. Inside a box the sum factors as a product of partial geometric series. Passing to the limit gives the asserted identity in $C(Q,\mathbb C)$, uniformly on each smaller closed polydisc. This proves analyticity of the kernel at $a$ by its geometric expansion. In the archive the proof uses analyticity of inversion at the unit $B_j$, composed with the affine map $h\mapsto B_j-h_j1$, and then a finite product. The rotation of the angles supplies the $B_j$ but the analyticity here is in $w$.

**Coefficients and convergence for $f$.** The continuity bound permits $L_f$ to pass through the uniform limit. Thus $A_\alpha=(2\pi i)^{-n}L_f(K_\alpha)$ has the stated contour expression and bound. For every $w\in P$ we can choose $s_j<r_j$ with $|w_j-a_j|\le s_j$, so the locally uniform limit equals the original $f$ throughout $P$. More explicitly, on $|h_j|\le s_j$ the omitted terms of the sum over $0\le\alpha_j\le N$ have total sup norm at most
$$
M\prod_j(1-t_j)^{-1}\sum_j t_j^{N+1}\qquad (N\ge0).
$$
This bound tends to zero. The finite-subset sum is independent of enumeration because the whole family of term norms is summable. Grouping by total degree gives the same sum, since each degree contains finitely many multi-indices and the terms of degree at most $nN$ include the box of side $N$. The same normal-convergence argument applies to the kernel. To recover the coefficients from any such expansion, choose positive smaller radii and integrate it against the corresponding monomial denominators. Uniform convergence on that smaller torus permits termwise integration, and the one-circle moments of integer powers are zero except at exponent $-1$, where the integral is $2\pi i$. This also shows independence of the admissible radii.

**Coordinates and multilinear series.** A bijection $e:I\to\{1,\ldots,n\}$ sends $h$ to $(h_{e^{-1}(k)})_k$ and sends $\alpha$ to $(\alpha_{e^{-1}(k)})_k$. It preserves the monomial, reindexes the radii and permutes the integration factors. Equivalently, pull the function and domain along the resulting complex-linear coordinate isometry, expand at the transported center, then substitute the inverse permutation to obtain the series at $a$. A finite-dimensional complex vector space with a chosen coordinate isomorphism works by the same transport, since the map and its inverse are continuous complex-linear maps.

To see the multilinear form used by <code>AnalyticAt</code>, for every $\alpha$ of degree $d$ choose a list $j_1,\ldots,j_d$ containing each index $j$ exactly $\alpha_j$ times. In the degree-$d$ form use the term $A_\alpha\prod_{\ell=1}^d h^{(\ell)}_{j_\ell}$ on $d$ input vectors, and sum over $\alpha$ of degree $d$. The diagonal recovers the degree-$d$ homogeneous polynomial, with no factorial in this choice of form. If $0<\rho<\min_j r_j$, the sum over $d$ of its operator norm times $\rho^d$ is bounded by $M\prod_j(1-\rho/r_j)^{-1}$. This follows by bounding each coordinate projection by $1$ in the maximum norm. The same construction with $K_\alpha$ works in the Banach algebra. Degree zero is the constant term. These are convergent multilinear series representing the stated maps near $a$. $\square$

## The same evaluation in the étale section

Keep the open set $B\subseteq\mathbb C^{\mathrm{Fin}\,m}$, the original family $\phi_b:A\to\mathbb C$, and the original hypothesis that $b\mapsto\phi_b(c)$ is complex differentiable on $B$ for every $c\in A$. In <code>ExistsHolomorphicSections.lean:93–102</code> a point is $q=(b,x)$ with $b\in B$, and $\chi_q=\operatorname{eval}_2(\phi_b,x)$ evaluates polynomials in the free variables with those coefficients. Choose one closed base polydisc centered at $b$ inside $B$ using openness alone. For every $c$ the theorem gives the coefficients of $b'\mapsto\phi_{b'}(c)$ by applying the same contour formula on that polydisc to this very evaluation. The radii can be common to all $c$, while the sup bound can depend on $c$.

Pull back each resulting series along $(b',x')\mapsto b'$. If $a(X)=\sum_\beta c_\beta X^\beta$ is the original polynomial, the original scalar evaluation is
$$
\chi_{(b',x')}(a)=\sum_\beta \phi_{b'}(c_\beta)\,(x')^\beta .
$$
On the same open base polydisc times any positive-radius free-coordinate polydisc centered at $x$, expand $(x')^\beta$ by the finite binomial formula. Multiplying by the base series and taking the finite sum gives a normally convergent expansion at $q$ for this evaluation. The lemma <code>analyticAt_eval₂Hom</code> uses the coefficient germ at $b$ composed with the first projection at $q$ and each free coordinate supplied by the second projection followed by its coordinate projection. The resulting <code>hχ</code> is used at the original point $(b_0,(e(\psi(X_i)))_i)$ in the existing inverse and again at $q\in N$ in the zero-slice evaluation with the existing inverse. With $q\in N$, every original section evaluation $\sigma_q(r)$ on the quotient is evaluated by its original polynomial lift there. The inverse, descent and recovery are the ones in the [local-section construction](12-galois-representations-and-local-langlands.md#holomorphic-local-sections-of-étale-families). For $m=0$ the coefficient series has just its constant term at the unique base parameter.

## Remarks on the hypotheses and the sources

**Real differentiability.** The function $(z_1,z_2)\mapsto\overline{z_1}$ is real Fréchet differentiable on all of $\mathbb C^2$. Its restriction to the first complex line through zero has quotient $\bar t/t$ at zero, equal to $1$ for real $t\ne0$ and $-1$ for purely imaginary $t\ne0$. A convergent complex power series on a neighborhood of zero would restrict to a convergent one-variable complex power series there and give a unique derivative, a contradiction.

**A set with no open neighborhood of the center.** In $\mathbb C$, set $S=\mathbb R\cup e^{i\pi/4}\mathbb R$ and let $f(z)=\bar z^2$. At zero its complex derivative within $S$ can be taken to be zero, since $|f(h)|/|h|=|h|\to0$. At a nonzero $z\in S$ all sufficiently close points of $S$ lie on its own line of direction $d=1$ or $d=e^{i\pi/4}$. For an increment $h=dt$ with $t$ real one has
$$
f(z+h)-f(z)=2\bar z(\bar d/d)h+\bar h^2 .
$$
The first term defines a complex-linear map in $h$, and the second is of smaller order than $|h|$. Thus $f$ is complex differentiable within $S$ at every point of $S$. If a complex analytic germ agreed with it on $S$ near zero, its restriction to the real line would equal $x^2$. By uniqueness of the one-variable power series that germ would be $z^2$. On the second line $z=e^{i\pi/4}t$ with real $t\ne0$, this gives $it^2$, whereas $f(z)=-it^2$. The failure holds even for extension from the set. The same example in higher dimension is obtained by pulling back along the first coordinate and using $S\times\mathbb C^{n-1}$.

Osgood’s 1899 note assumes separate analyticity and a uniform bound on a two-variable product domain. His series (1) on p. 463 expands in one variable first and uses uniform convergence. He notes the extension in the number of variables on p. 464. The argument here uses joint complex differentiability to obtain continuity and takes coefficients directly from the torus integral. [Osgood, *Note über analytische Functionen mehrerer Veränderlichen*, pp. 462–464](https://link.springer.com/article/10.1007/BF01476172)

**Reading the formal proofs.** [Lean, read] here covers the indicated proof bodies at author-level local R3. In A2 (SHA-256 <code>9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc</code>), <code>ReciprocityTheory.AnForm.Osgood.osgood</code> is the finite-coordinate proof, in <code>ReciprocityTheory/AnalyticForms/AnalyticCharts/Osgood.lean:11–149</code> under <code>lean/src/</code>. The torus recursion and slice differentiability are in <code>OsgoodA.lean:11–129</code>. The Mathlib pin is <code>0df444a360eaa60ab8c11dca51a86af692955474</code>. [Mathlib torus integration and its product-measure step](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Integral/TorusIntegral.lean#L188) · [Declaration and reference map](../sources/SOURCES.md#ch12-polydisc-cauchy-sources)

The actual call at line 100 is to <code>GlobalTheory.SCV.analyticAt_of_differentiableOn</code>, in <code>Development/AbelianVarietyTheory/Proofs/CovolumeBounds/DifferentiableOnOfTendstoLocallyUniformlyOn.lean:294–297</code>. That proof applies the open-domain version to the interior of a neighborhood and has a different production chain. For finite-dimensional domain and complete complex codomain, it bounds the derivative and its quadratic error on balls, gets differentiability of directional derivatives from uniformly convergent difference quotients, and iterates to all derivative orders. Dividing the ball radius into $d$ steps gives an order-$d$ derivative bound $d!\,M(2\exp(1)/R)^d$ on the stated centered data. A one-variable Taylor expansion along each complex line identifies the diagonal values of the multilinear Taylor series, whose positive radius follows from the bound. Lines 256–288 then give <code>AnalyticAt</code>. The scalar polydisc proof above supplies the specialization needed at line 100. <code>AnalyticAtOfDifferentiableOnFin.lean:19–29</code> in <code>Development/AbelianVarietyTheory/Proofs/DivisorProofs/</code> is another consumer of <code>osgood</code> and explicitly transports by a finite reindexing.

The centered derivative bound and quadratic remainder used by the SCV call are proved in the [Schwarz companion section](12-higher-order-banach-schwarz-estimates.md#higher-order-schwarz-estimates-for-banach-valued-maps).

The coefficient formulas, sup-norm bounds and worked examples are given with their proofs above. The one-variable Cauchy and Taylor results, Bochner Fubini, and analytic inversion at a Banach algebra unit enter through their existing statements. Independent mathematical review of this section and replay in Lean are [Open].
