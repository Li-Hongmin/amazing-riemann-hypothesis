# Normalized cover charts and localization

Chapter 12 uses finite projective modules on single charts and moves regular functions between charts and their intersections. Start with a finite extension of the function field of projective space. On each base chart take the integral closure in the larger field. To compare the resulting rings, carry out both constructions inside their respective fields. The comparison uses the same product of coordinate ratios on the base and on the cover. This product controls how functions extend after multiplication and identifies the localization along which smoothness passes. [Chapter 12, §12.4.4](12-galois-representations-and-local-langlands.md)

## Two calculations on the projective line

**The standard charts.** Let $k$ have characteristic zero. On $\mathbb P^1_k$ with homogeneous coordinates $X_0,X_1$, put $t=X_1/X_0$ and choose $x_0=1,\ x_1=t$ in $F=k(t)$. For $I=\{0\}$ the ratios are $1,t$, and for $I=\{1\}$ they are $t^{-1},1$. The overlap $I=\{0,1\}$ uses both lists. The three rings are
$$
A_{\{0\}}=k[t],\qquad A_{\{1\}}=k[t^{-1}],\qquad A_{\{0,1\}}=k[t,t^{-1}].
$$
The last ring describes the open where both coordinates are nonzero. Starting from $i=0$ gives the product $1\cdot t=t$ and the localization $k[t][1/t]$. Starting from $i=1$ gives the product $t^{-1}\cdot 1=t^{-1}$ and the localization $k[t^{-1}][1/(t^{-1})]$. Each singleton uses product $1$. Each ring has fraction field $F$, since $t$ and $t^{-1}$ determine one another. For the identity extension $K=F$, the polynomial rings and their localization are integrally closed, so the normalized rings are those same three rings. The cover has degree one, the closures have module basis $1$ over their base rings, and the polynomial charts and Laurent overlap are smooth over $k$.

The overlap element $3t^{-2}+t^3$ clears with $t^2$ on chart $0$, giving $3+t^5$. On chart $1$ it clears with $(t^{-1})^3$, giving $3(t^{-1})^5+1$. Starting from chart $0$, the element $t^{-m}$ requires exponent at least $m$. Even in this example there is no exponent that clears the whole overlap ring at once. [Projective standard opens](https://stacks.math.columbia.edu/tag/01MB)

**The quadratic cover.** Keep these base rings and embed $F=k(t)$ in $K=k(u)$ by $t=u^2$. The polynomial $Z^2-t$ is irreducible over $F$, since a square has even order at $t=0$. It is separable in characteristic zero. Over chart $0$, $u$ is integral by this monic equation, and $k[u]$ is integrally closed in $k(u)$. Any element of $K$ integral over $k[t]$ is also integral over $k[u]$, so $k[u]$ is exactly the closure. On chart $1$ put $q=t^{-1}$ and $v=u^{-1}$, so $q=v^2$. The same argument with $Z^2-q$ gives the closure $k[v]$. Both rings have fraction field $K$. The two singleton module bases are $1,u$ over $k[t]$ and $1,v$ over $k[q]$, by separating even and odd exponents. Polynomial rings are smooth over $k$, so the singleton smoothness input holds, including at the points over $0$ and $\infty$.

Remove $0,\infty$ from the base and their preimages from the normalized source. This is exactly the overlap of the two charts. From $i=0$ the product is still $t$, with image $u^2$. From $i=1$ it is $q$, with image $v^2$. Thus
$$
\begin{aligned}
A_{\{0,1\}}&=k[t][1/t]=k[q][1/q],\\
B_{\{0,1\}}&=k[u][1/u^2]=k[v][1/v^2]=k[u,u^{-1}].
\end{aligned}
$$
Indeed $u/u^2=u^{-1}$ and $v/v^2=v^{-1}$. The Laurent ring is a free module over the Laurent base with basis $1,u$, again by parity, and is integrally closed in $K$. Hence it is precisely the closure of the Laurent base. The two overlap fraction fields are $F$ and $K$. For instance, $y=u^{-3}$ satisfies $y^2-t^{-3}=0$. The coefficient $t^{-3}$ clears with $t^3$. This gives the integral element $t^3y=u^3$, satisfying the scaled equation $Z^2-t^3=0$ over $k[t]$. The smaller power $t^2$ also clears the root itself, giving $t^2y=u$. The general argument finds a sufficient power from a chosen equation.

On the overlap the relative presentation is $A_{\{0,1\}}[U]/(U^2-t)$, whose derivative $2U$ is invertible. This is an étale map. With $0$ retained, the fibre is $k[U]/(U^2)$ and the module of relative differentials is $k[u]\,du/(2u\,du)$, nonzero at $u=0$. The chart at infinity gives the same calculation with $q,v$. A smooth morphism has geometrically regular fibres, so the retained branch points obstruct smoothness of the covering morphism despite finiteness and separability of $K/F$. The theorem below concerns smoothness of the normalized rings **over $k$**, which holds for $k[u]$ even at $u=0$. [Étale ring maps](https://stacks.math.columbia.edu/tag/00U1)

## The fixed chart data

**Definition.** Let $k,F,K$ be fields with compatible embeddings $k\to F\to K$ and $k\to K$, so the direct map to $K$ equals the composite. In the cover theorem $k$ has characteristic zero. Fix $d\ge 0$ and $x=(x_0,\ldots,x_d)$ in $F$. The condition <code>IsPd</code> has three parts. Every $x_j$ is nonzero, the $d$ ratios $x_j/x_0$ for $j\ne0$ are algebraically independent over $k$, and these ratios generate $F$ as a field over $k$.

For $I\subseteq\{0,\ldots,d\}$ set
$$
A_I=k[\,x_a/x_b\mid b\in I,\ 0\le a\le d\,]\subseteq F,\qquad
B_I=\{y\in K\mid y\text{ is integral over } A_I\}.
$$
Here integral means satisfying a monic polynomial over the indicated ring. In Lean $A_I$ is <code>rA</code>, and <code>rB</code> views the integral closure of $A_I$ in $K$ as a $k$-subalgebra by restriction of scalars. It has the same elements and operations as that integral closure, whose $A_I$-module structure supplies the finiteness assertion. The condition <code>IsFinCover</code> packages <code>IsPd</code>, finite dimensionality of $K$ over $F$, separability of $K/F$, and smoothness of $B_{\{i\}}$ over $k$ **for every single chart**. [Archive definitions](../sources/SOURCES.md#ch12-normalized-cover-chart-sources)

## One denominator on the base

**Lemma 1 (an embedded localization).** Let $A,B$ be $k$-subalgebras of a field $L$, with an $A$-algebra structure on $B$ agreeing with inclusion into $L$. Suppose $s\in A$ is nonzero, $s^{-1}\in B$, and every $b\in B$ satisfies $bs^N\in A$ for some $N\ge0$. Then the map $A[1/s]\to B$ is an isomorphism. If $A$ is smooth over $k$, so is $B$.

*Proof.* The agreement of maps ensures that the image of $s$ has the stated inverse. The localization map sends $a/s^N$ to the same fraction inside $L$. It is injective inside $L$ and is surjective because $b=(bs^N)/s^N$. In Lean the three checks are invertibility of the powers, representation by a numerator and a power, and the denominator criterion for equality of images. For the last check, equality in $B$ already implies equality in $L$ and hence in $A$, so the witness power is $1=s^0$. For smoothness use the inclusion $A\subseteq B$ to form the scalar tower. A principal localization is smooth over its source, and smooth maps compose. In the presentation $A[1/s]=A[Z]/(sZ-1)$ the derivative $s$ is a unit. [Archive declarations](../sources/SOURCES.md#ch12-normalized-cover-chart-sources)

**Lemma 2 (coordinate ratios).** Suppose <code>IsPd</code> holds. For a nonempty $I$, choose an $i\in I$ once and set
$$
s=s_{I,i}=\prod_{j\in I}\frac{x_j}{x_i}.
$$
Then $A_I=A_{\{i\}}[1/s]$ inside $F$. Also $A_I$ is a Noetherian integrally closed domain with fraction field $F$.

*Proof.* The generators with denominator $x_i$ occur among those of $A_I$. Each factor of $s$ belongs to $A_{\{i\}}$ and is nonzero. Because $j\in I$, the inverse factor $x_i/x_j$ belongs to $A_I$, giving $s^{-1}\in A_I$. For any generator $g=x_a/x_b$ with $b\in I$, remove the factor $x_b/x_i$ from the product and use
$$
gs=\frac{x_a}{x_i}\prod_{j\in I\setminus\{b\}}\frac{x_j}{x_i}\in A_{\{i\}}.
$$
Thus $s$ clears all generators once. A scalar needs exponent zero. If $ys^{N_1}$ and $zs^{N_2}$ lie in the singleton ring, the sum and product clear at exponent $N_1+N_2$. For the sum multiply the two cleared terms by the extra powers $s^{N_2}$ and $s^{N_1}$, respectively. For the product multiply the cleared terms together. All elements generated by the ratios therefore clear at some power. Conversely, if $ys^N\in A_{\{i\}}$, multiply by $(s^{-1})^N\in A_I$. Lemma 1 applies. The product depends only on $(I,i)$ and the exponent depends on the element.

The denominator change
$$
\frac{x_j}{x_0}=\frac{x_j/x_i}{x_0/x_i}
$$
puts all the ratios generating $F$ in the fraction field of $A_I$. Its denominator is nonzero by <code>IsPd</code>. Since $A_I\subseteq F$, the fraction field is exactly $F$. Finitely many ratios generate $A_I$ over the field $k$, so it is Noetherian by the Hilbert basis theorem.

The singleton $A_{\{i\}}$ is a polynomial ring on the $d$ ratios $x_j/x_i$ with $j\ne i$. Indeed these ratios generate $F$ by the same denominator change, using $x_i/x_i=1$. The field has transcendence degree $d$ by <code>IsPd</code>, so these $d$ generators are algebraically independent. Evaluation at the ratios identifies the polynomial ring with $A_{\{i\}}$. The polynomial ring is integrally closed, and localization at powers of the nonzero $s$ preserves integral closedness. [Integral closure and localization](https://stacks.math.columbia.edu/tag/0307) · [Archive declarations](../sources/SOURCES.md#ch12-normalized-cover-chart-sources)

## The same denominator on the cover

**Lemma 3 (localizing the normalized chart).** Under the fixed cover assumptions, let $\sigma$ be the image in $K$ of $s_{I,i}$, with $i\in I$. Then $B_I=B_{\{i\}}[1/\sigma]$ inside $K$. Also, $I\subseteq J$ implies $B_I\subseteq B_J$.

*Proof.* For monotonicity map a monic equation from $A_I$ to $A_J$. It still gives a monic equation for the same element in $K$. In particular $B_{\{i\}}\subseteq B_I$. The element $\sigma$ belongs to $B_{\{i\}}$ because it comes from $A_{\{i\}}$, and it is nonzero by injectivity of the field map. Its inverse lies in $B_I$ because $s^{-1}$ comes from $A_I$.

The production proof applies the usual localization rule for integral closure to this specific chart product. For $y\in B_I$ write a monic equation of degree $m\ge1$ as
$$
p(T)=T^m+\sum_{\ell=0}^{m-1}a_\ell T^\ell,\qquad a_\ell\in A_I.
$$
By Lemma 2 each $a_\ell$ clears at some power of $s$. Take their maximum $N$. Extra powers of $s$ stay in the singleton ring, so all $a_\ell s^N$ lie there. Scale the root by $\sigma^N$. A monic polynomial for $z=\sigma^N y$ over the singleton is
$$
Q(T)=T^m+\sum_{\ell=0}^{m-1}a_\ell(s^N)^{m-\ell}T^\ell.
$$
Each exponent $m-\ell$ is positive, so its coefficient contains the clearing factor $s^N$. Evaluating $Q$ at $z$ in $K$ gives $\sigma^{Nm}p(y)=0$. In the archive this is <code>scaleRoots</code> after mapping the coefficient ring into $F$. The leading coefficient stays $1$ and coefficients above degree $m$ stay zero, so the whole polynomial lifts from $A_{\{i\}}$. The exponent $N$ was chosen from the coefficients of one equation for $y$. Conversely, if $y\sigma^N$ lies in $B_{\{i\}}$, it lies in $B_I$ by monotonicity, and multiplication by $(\sigma^{-1})^N$ stays in $B_I$. Lemma 1 now applies. [General localization theorem](https://stacks.math.columbia.edu/tag/0307) · [Archive declarations](../sources/SOURCES.md#ch12-normalized-cover-chart-sources)

## The finite, fraction-field and smoothness assertions

**Theorem (<code>rB_finite_frac_smooth</code>) [Lean, read].** For the characteristic-zero field tower, $d$, $x$ and <code>IsFinCover</code> above, and for every nonempty $I$, the integral closure of $A_I$ in $K$ is a finite $A_I$-module, $K$ is the fraction field of $B_I$, and $B_I$ is smooth over $k$.

*Proof.* Choose $i\in I$. The three conclusions have distinct inputs.

1. **Finiteness.** By Lemma 2, $A_I$ is a Noetherian integrally closed domain with fraction field $F$. The cover supplies $[K:F]<\infty$ and separability of $K/F$. The finite-normalization theorem for a Noetherian normal domain in a finite separable extension gives a finite $A_I$-module. In <code>rA_finite</code> this is <code>IsIntegralClosure.finite</code> applied to $A_I,F,K$ and the indicated integral closure. This call uses normality of the base, the fraction-field identification and both field-extension facts. The standard trace argument uses separability for the nondegenerate trace pairing, normality for its integral values on products of integral elements, and Noetherianity to make a submodule of the resulting finite lattice finite. [Finite integral closure by the trace pairing](12-finite-integral-closure-by-trace.md) · [Finite normalization theorem](https://stacks.math.columbia.edu/tag/032L)
2. **Fraction field.** For $y\in K$ choose a monic polynomial over $F$ for $y$, available because $K/F$ is finite. By Lemma 2 its nonleading coefficients are fractions of elements of $A_I$. Choose a common nonzero denominator $a\in A_I$ for them. Scaling the root to $ay$ multiplies the coefficient of $T^\ell$ by $a^{m-\ell}$, where $m$ is the degree. Thus $ay$ is integral over $A_I$, and $y=(ay)/a$ is a quotient of elements of $B_I$. Because $B_I\subseteq K$, this proves the fraction-field assertion. This is the result used by <code>rB_frac</code> through <code>integralClosure.isFractionRing_of_finite_extension</code>. The argument needs the base fraction-field identification and algebraicity supplied by finiteness.
3. **Smoothness.** The field embedding sends the same $s$ to $\sigma$. Lemma 3 expresses $B_I$ as the principal localization of $B_{\{i\}}$ at $\sigma$. Take $B_{\{i\}}$ smooth over $k$ from <code>h.smooth i</code>, and apply Lemma 1 to that inclusion. This is the only smoothness input used by <code>rB_smooth</code>.

These are the three components in archive order. The fraction-field conclusion uses the specific embedded domain $B_I\subseteq K$, and the finite module is over the base ring of that same chart. $\square$

## Boundary cases and the smoothness hypothesis

For $I=\{i\}$ the product is $1$. In general if $s$ is a unit of the starting ring, localization is the identity there and on its integral closure, since the same inverse maps into the closure. In the projective data the singleton ring is polynomial and the factors with $j\ne i$ are distinct variables, so $s$ is a unit exactly for $I=\{i\}$. A nonunit $s$ cannot become a unit in $B_{\{i\}}$, since its inverse would then belong to $F$ and be integral over the integrally closed singleton base. For a nonunit $s$ there can be no uniform clearing exponent. The element $s^{-(N+1)}$ of the localization would give $s^{-1}$ after multiplication by $s^N$. This argument applies to both rings with their respective denominators.

For $d=0$, the generating family of ratios is empty, so <code>IsPd.gen</code> identifies $F$ with the image of $k$. There is one chart, and a nonempty $I$ is its singleton. Then $A_I=k$, $s=1$ and $B_I=K$, since every element of the finite extension is algebraic and hence integral over the field. Finiteness and the fraction-field assertion reduce to the field case. The smoothness input is the specified single-chart smoothness, which here also holds because a finite separable field extension is étale.

For $I=\varnothing$, the empty product is $1$ but there is no $i\in I$ to select. The ring $A_\varnothing$ is the image of $k$, and for $d>0$ its fraction field is smaller than $F$. For example, with $x=(1,t)$ and $K=F=k(t)$, the closure of $k$ in $k(t)$ is $k$. Indeed a nonconstant rational function in $t$ makes $t$ algebraic over its own generated field and hence cannot be algebraic over $k$. Thus $B_\varnothing=k$ has fraction field $k$, whereas the proposed fraction field would be $k(t)$. The nonempty-set hypothesis is substantive even though the product has an empty-set convention.

**Deleting the single-chart smoothness hypothesis [Expository].** Let $k$ have characteristic zero, let $F=k(a,b)$ with $a,b$ independent, and take $K=F(w)$ with $w^2=ab$. The order along $a=0$ is odd for $ab$, so $Z^2-ab$ is irreducible and $K/F$ is finite separable of degree two. Use $x=(1,1+a,b)$, whose two ratios from chart $0$ are independent and generate $F$. Here $A_{\{0\}}=k[a,b]$. Its closure in $K$ is
$$
C=k[a,b,w]/(w^2-ab).
$$
To see this, write $a=p^2,\ b=q^2,\ w=pq$ in $k[p,q]$. The fixed subring for the simultaneous sign change of $p,q$ consists of polynomials with monomials of even total degree. Their exponents are either both even or both odd, giving the direct sum $k[a,b]\oplus w k[a,b]$ and the single relation $w^2=ab$. An element in the fraction field of this fixed ring integral over it is integral over $k[p,q]$ and lies in that polynomial ring by normality. The element is fixed because it is a fraction of fixed elements, so it belongs to $C$. Thus $C$ is normal. It has fraction field $K$ and is finite free of rank two over $k[a,b]$. Any element of $K$ integral over the base is integral over $C$, proving the equality with the closure.

The branch divisors $a=0$ and $b=0$ meet at the origin. At the maximal ideal $(a,b,w)$ the relation has no linear term, so the cotangent space has basis the three classes of $a,b,w$, whereas the local dimension is two by the dimension of this hypersurface. The point is singular, so $C$ fails smoothness over $k$. This point even remains on the overlap $I=\{0,1\}$, because its product $s=1+a$ has value $1$ there. On the base the overlap is $k[a,b][1/(1+a)]$, and its closure is $C[1/(1+a)]$ by the coefficient argument of Lemma 3, which uses only the ratios and monic equations. Its local ring at the origin is unchanged by this localization. The ground-field smoothness conclusion can therefore fail on a genuine overlap when the single-chart hypothesis is dropped. Inverting $ab$ instead removes the branch divisors and makes $2w$ invertible, giving an étale algebra over the localized smooth base. [Smoothness and regular local rings](12-smooth-algebras-and-regular-local-rings.md)

## Where the result is used

<code>finite_cover_chart_smooth_normal</code> forwards the three conclusions. At <code>IntegralClosureProjectiveOverStandardOpenRing.lean:17</code>, <code>integralClosure_projective_rA</code> applies it to $I=\{i\}$, takes finiteness and smoothness, and leaves the fraction-field component unused at that call. It also takes the singleton polynomial equivalence for regularity of the base. In the published argument, smoothness gives regularity of the closure, and going down and miracle flatness then give flatness. Finite presentation gives projectivity. The fibre-trace argument uses that projectivity to reduce the trace. The reduced-fibre assumption enters in turning the reduced trace into a sum of values at geometric points. The ramified quadratic calculation satisfies the chart theorem and has a nonreduced fibre at the origin. [Miracle flatness and projective chart closures](12-miracle-flatness-and-projective-chart-closures.md) · [Fibre trace](12-galois-representations-and-local-langlands.md#from-the-finite-algebra-trace-to-the-reduced-fibre)

**Source scope.** For the geometric identification of the chart sections with the integral closures, see the existing [finite projective charts proof](12-galois-representations-and-local-langlands.md#why-finite-projective-charts-are-integral-closures). The proof here follows the named local bodies of the Alpöge–Claude A2 archive. In these bodies <code>h.smooth i</code> is a projection from <code>IsFinCover</code>. In the geometric application over $\mathbb C$, <code>exists_finCover_of_isFinite</code> supplies it from a smooth source via <code>affine_germ_subalgebra_smooth</code> on affine inverse images of standard opens, with the chart sections identified inside the function field. The separate pullback construction uses <code>smooth_sections_in_functionField</code>. The textbook proof takes the cover as given. The examples and deletion controls are expository calculations. The source register records the scope of the local body reading and the upstream geometric inputs. [Pinned declaration map](../sources/SOURCES.md#ch12-normalized-cover-chart-sources)
