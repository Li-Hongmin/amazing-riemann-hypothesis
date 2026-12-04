# Krasner approximation and absolute decomposition groups

In the [compatible Tate generator](10-congruence-modules-to-sha.md#10414-a-compatible-tate-generator-for-torsion-coefficients), the examples at $p=7$ and $p=19$ use the decomposition group of a chosen prolongation of the $p$-adic place to $\overline{\mathbb Q}$. The local invariant is evaluated on $G_{\mathbb Q_p}$. To use the same continuous cochains on both groups we need a topological isomorphism. The finite decomposition groups give compatible maps. Krasner approximation shows that the selected completions see every finite local extension and hence every local Krull neighbourhood of the identity.

## Two calculations [Expository]

**1. A ramified quadratic field from a nearby rational polynomial.** Set $K=\mathbb Q_3$, normalize $v_3(3)=1$, and take $\alpha^2=3$. The polynomial $f=X^2-3$ is Eisenstein. The extension has degree two and is totally ramified, since $v_3(\alpha)=1/2$ forces ramification index two. The only distinct conjugate is $-\alpha$, so the threshold is
$$
v_3(\alpha-(-\alpha))=v_3(2\alpha)=\tfrac12,
\qquad |2\alpha|_3=3^{-1/2}.
$$
Choose $g=X^2-21$. Its coefficient error has valuation $v_3(21-3)=2$. The polynomial $U^2-7$ has a simple root $1$ modulo $3$, with derivative $2$ there. Hensel's lemma gives $u\in\mathbb Z_3$ with $u^2=7$ and $u\equiv1\pmod 3$. Then $v_3(u+1)=0$ and $(u-1)(u+1)=6$, so $v_3(u-1)=1$. The root $\beta=u\alpha$ of $g$ satisfies
$$
v_3(\beta-\alpha)=\tfrac32>\tfrac12,
\qquad |\beta-\alpha|_3=3^{-3/2}<3^{-1/2}.
$$
Krasner gives $\mathbb Q_3(\alpha)\subseteq\mathbb Q_3(\beta)$. Equality also follows directly from $\beta/u=\alpha$. The embedding $\mathbb Q(\sqrt{21})\to\mathbb Q_3(\alpha)$ sending $\sqrt{21}$ to $\beta$ chooses the place $w$. The closure of its image contains $a+b\beta$ for every $a,b\in\mathbb Q_3$, by approximating both coordinates by rationals. The completion at $w$ is the prescribed ramified field.

**2. Equality at the threshold.** Keep $\alpha^2=3$ and take $\beta=3\in\mathbb Q_3$. Since $v_3(3)=1$ and $v_3(\alpha)=1/2$ differ, the valuation of their difference is the smaller one. Thus
$$
v_3(3-\alpha)=v_3(3+\alpha)=\tfrac12=v_3(2\alpha).
$$
The automorphism $\alpha\mapsto-\alpha$ fixes $\beta$ and moves $\alpha$. The field $\mathbb Q_3(\beta)=\mathbb Q_3$ has no element squaring to $3$, by the integral valuation of its nonzero elements. Both the stabilizer implication and the field inclusion can fail at equality.

## Krasner's lemma [Expository]

Let $K$ be a complete non-Archimedean field with a real-valued multiplicative absolute value. Use its unique extension to an algebraic closure $\bar K$. Write $G_K=\operatorname{Gal}(K^{\mathrm{sep}}/K)$ for the absolute group of the separable closure inside $\bar K$. For $\alpha$ separable over $K$, list the distinct roots of its minimal polynomial as $\alpha_1=\alpha,\alpha_2,\ldots,\alpha_n$. The conjugate distances $|\alpha-\alpha_i|$ for $2\le i\le n$ are positive. Their minimum $r_\alpha$ is positive for $n>1$.

**Lemma.** If $\beta\in\bar K$ and $|\beta-\alpha|<|\alpha_i-\alpha|$ for every $i>1$, then $K(\alpha)\subseteq K(\beta)$. When $n=1$ the hypothesis is empty and the conclusion is automatic. For an additive valuation with $|x|=c^{-v(x)}$ and $c>1$, the condition is $v(\beta-\alpha)>v(\alpha_i-\alpha)$ for every $i>1$.

**Proof.** First take $\beta$ separable. Every $K$-automorphism of $K^{\mathrm{sep}}$ is isometric by uniqueness of the extended absolute value. If $\sigma(\beta)=\beta$, then
$$
|\sigma(\alpha)-\beta|=|\alpha-\beta|,
\qquad |\sigma(\alpha)-\alpha|\le |\alpha-\beta|.
$$
A moved $\alpha$ would have one of the conjugate distances strictly greater than $|\alpha-\beta|$. Thus $\operatorname{Stab}_{G_K}(\beta)\subseteq\operatorname{Stab}_{G_K}(\alpha)$. The same calculation applies to $\operatorname{Gal}(N/K(\beta))$ for the compositum $N$ of the two splitting fields over $K$. Its fixed field in the finite Galois extension $N/K$ is exactly $K(\beta)$, so $\alpha$ lies in $K(\beta)$. For arbitrary algebraic $\beta$, use the finite Galois splitting field over $K(\beta)$ of the separable minimal polynomial of $\alpha$ over $K$. Its automorphisms fix $K$ and are isometric by the same uniqueness. The displacement estimate again puts $\alpha$ in the fixed field $K(\beta)$. [Milne, ANT v3.08, Proposition 7.60, pp. 131–132](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

### The decomposition-group statement in A2

**[Lean, read]** In A2, $E$ is a number field, $\Omega$ an $E$-algebra field, and $A$ a valuation subring of $\Omega$. The group $\operatorname{Dec}(A)$ consists of the $E$-algebra automorphisms carrying $A$ to itself. In the archive $\beta$ is the element to be recovered and $\beta'$ the nearby element. For the canonical multiplicative valuation $a_A$ of $A$, the hypothesis is
$$
a_A(\beta'-\beta)<a_A(d\beta-\beta)
\quad\text{for every }d\in\operatorname{Dec}(A)\text{ with }d\beta\ne\beta.
$$
The valuation takes values in an ordered group with zero. The proof obtains preservation of strict comparisons from the test $a_A(x/y)<1$ when $y\ne0$ and from preservation of $A$. If $\sigma\in\operatorname{Dec}(A)$ fixes $\beta'$ and moves $\beta$, apply the strict hypothesis to both $\sigma$ and $\sigma^{-1}$. Transporting the latter comparison by $\sigma$ bounds $a_A(\beta'-\sigma\beta)$ strictly by $a_A(\beta-\sigma\beta)$. The former bounds $a_A(\beta-\beta')$ by the same value. Adding the differences contradicts the ultrametric inequality. The statement wrapper forwards this implication. The Weil subgroup consumer combines it with a separate orbit-and-degree lemma to compare the stabilizers of its generators. [Declaration map](../sources/SOURCES.md#ch10-krasner-local-sources)

**[Expository]** The complete-field proof tests all conjugates and uses the full group over $K(\beta)$ for fixed-field descent. The A2 test ranges over the orbit under $\operatorname{Dec}(A)$ and yields containment of stabilizers inside that subgroup. The A2 declaration assumes a number field $E$ and an arbitrary $E$-algebra field $\Omega$. For example, take $E=\mathbb Q$, $\Omega=\mathbb Q(\sqrt2)$, and the place above $7$ selected by the root $3\bmod7$. The two simple roots $3$ and $-3$ modulo $7$ select distinct places, which the nonidentity automorphism swaps. Thus $\operatorname{Dec}(A)=1$. With $\beta=\sqrt2$ and $\beta'=0$ the A2 hypothesis and conclusion hold vacuously, yet $\sqrt2\notin\mathbb Q(0)$. A field conclusion requires an additional fixed-field identification.

## A number field with a prescribed completion [Expository]

**Simple-root stability.** Let $M$ be a complete non-Archimedean field and let $f$ have a simple root $a\in M$, with $d=f'(a)\ne0$. Given any $\eta>0$, every sufficiently close coefficient perturbation $g$ of the same degree has a root $b\in M$ with $|b-a|<\eta$. To prove this, write $g(a+Y)=\sum_{j=0}^n c_j(g)Y^j$. For $g$ close to $f$, the $c_j(g)$ are bounded by $B>0$, and $|c_1(g)-d|<|d|$. Choose a real $0<\rho<\min(1,\eta)$ with $B\rho<|d|$. Restrict the perturbation further so that $|c_0(g)|\le |d|\rho$. Put
$$
T(y)=y-g(a+y)/d.
$$
For $|y|,|z|\le\rho$, the difference-of-powers factorization gives $|y^j-z^j|\le\rho^{j-1}|y-z|$ for $j\ge1$. The Lipschitz constant of $T$ on the ball is therefore at most $\max(|1-c_1(g)/d|,B\rho/|d|)<1$. Since $|T(0)|\le\rho$, the ultrametric inequality shows that $T$ maps the ball to itself. Completeness gives a unique fixed point there. Adding $a$ gives the required root.

**Approximation theorem.** For every finite separable $M/\mathbb Q_p$, there is a number field $F$ with a place $w$ over $p$ and an isomorphism $F_w\simeq M$ over $\mathbb Q_p$. One may take $F$ embedded in $M$ with $[F:\mathbb Q]=[M:\mathbb Q_p]$.

**Proof.** Choose a primitive element $a$ of $M/\mathbb Q_p$ and its monic minimal polynomial $f$ of degree $n$. The field $M$ is complete in the extended absolute value. Approximate the lower coefficients by rationals and keep leading coefficient one, to obtain $g\in\mathbb Q[X]$. By simple-root stability in $M$ we can require a root $b\in M$ with $|b-a|<r_a$ for $n>1$, and use any positive radius for $n=1$. Krasner gives $M=\mathbb Q_p(a)\subseteq\mathbb Q_p(b)\subseteq M$. The minimal polynomial of $b$ over $\mathbb Q_p$ therefore has degree $n$, so it is $g$. This also proves that $g$ is irreducible over $\mathbb Q$. Set $F=\mathbb Q(b)$ with the place induced by $F\subset M$. The powers $1,b,\ldots,b^{n-1}$ form a $\mathbb Q_p$-basis of $M$. Approximating the coordinates by rationals makes $F$ dense in $M$, so its completion is $M$. In this degree-preserving construction $g$ is irreducible over $\mathbb Q_p$, so the factorization of $F\otimes_{\mathbb Q}\mathbb Q_p$ shows that $F$ has exactly one place over $p$. [Milne, ANT v3.08, Proposition 7.61 and Corollary 7.62, p. 132](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

## From finite completions to the absolute group [Expository]

Let $k$ be a number field, $v$ a finite place, and fix a $k$-embedding $\iota:\bar k\to\overline{k_v}$. The absolute value on the target induces a prolongation $\bar w$ on $\bar k$. At every finite extension $L/k$ inside $\bar k$, use its restriction $w_L=\bar w|_L$. The completion embedding identifies $L_{w_L}$ with $k_v\iota(L)$ inside $\overline{k_v}$. Indeed this compositum is finite over $k_v$ and complete. A finite spanning set from $\iota(L)$ shows by density of $k$ in $k_v$ that $\iota(L)$ is dense in the compositum. These images are nested along inclusions of $L$.

**Finite comparison.** For a finite Galois extension $L/k$ and each $w\mid v$, write $D_w(L/k)=\lbrace\sigma\in\operatorname{Gal}(L/k)\mid\sigma w=w\rbrace$. Choose an embedding of $L_w$ into the local algebraic closure. Since $L$ is generated by the roots of a separable polynomial over $k$, the completion is the splitting field of that polynomial over $k_v$. Thus $L_w/k_v$ is Galois. A member of $D_w(L/k)$ extends uniquely by continuity to $L_w$. Conversely, a $k_v$-automorphism of $L_w$ preserves the embedded copy of $L$ because it permutes those roots. It preserves the absolute value by uniqueness, so its restriction belongs to $D_w(L/k)$. Restriction and completion are inverse. For nested finite Galois levels with the induced places the isomorphisms commute with restriction, by agreement on the dense global fields. Each finite group has the discrete topology. [Milne, ANT v3.08, Proposition 8.10, p. 139](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

**Cofinality for the chosen places.** Repeat the coefficient argument with the dense subfield $k\subset k_v$. For each finite $M/k_v$ inside $\overline{k_v}$ it gives a root $b$ of a monic polynomial in $k[X]$ with $M=k_v(b)$. Since every polynomial in $k[X]$ splits in $\bar k$, all its roots in $\overline{k_v}$ lie in the image of $\iota$. Write $b=\iota(x)$ and take a finite Galois $L/k$ containing $x$. The already prescribed completion image $k_v\iota(L)$ contains $M$. The field realizing $M$ exactly may be nonnormal, and passage to its Galois closure may enlarge the completion. Containment gives a cofinal family of finite Galois extensions of $k_v$.

**Absolute comparison.** The stabilizer $D_{\bar w}$ in $G_k$ is the inverse limit of the $D_{w_L}(L/k)$ over finite Galois $L/k$ in $\bar k$. A compatible tuple defines an automorphism on the union $\bar k$ and preserves $\bar w$ because the absolute value of every element is tested on a level containing it. The subspace Krull topology has a basis of identity neighbourhoods given by the kernels of these finite restrictions. On the local side every kernel of restriction to a finite Galois extension contains one of the selected completion kernels. A compatible family of automorphisms of the selected completions acts on their union, which is $\overline{k_v}$ by cofinality. Its inverse family gives the inverse. The finite comparison thus induces a topological group isomorphism
$$
G_{k_v}\;\xrightarrow{\ \sim\ }\;D_{\bar w}\subseteq G_k.
$$
With the fixed embedding the map is restriction through $\iota$. The finite isomorphisms supply the coordinates. Cofinality supplies the union and the neighbourhood basis that ensure a bijection continuous in both directions.

**Places in a nonnormal extension.** For any finite $L/k$, each $k$-embedding $L\to\overline{k_v}$ induces a place above $v$, and each $w\mid v$ arises by embedding $L_w$. For $L=k(x)$, the different irreducible factors of the minimal polynomial over $k_v$ label the places above $v$ and present their completions. The finite decomposition-group comparison is stated for Galois levels and every place above $v$. The inverse limit uses one coherent selection of places. For example, $X^3-2$ is Eisenstein at $2$ and has a root over $\mathbb Q_5$ lifting $3\bmod5$. The other factor modulo $5$ is $X^2+3X+9$, with nonsquare discriminant $3\bmod5$, so the remaining quadratic is irreducible over $\mathbb Q_5$. Hence $\mathbb Q(\sqrt[3]{2})$ has completions of degrees one and two above $5$. Its group of global automorphisms is trivial since the field is real and the other roots are nonreal.

## How A2 uses the cofinality [Lean, read]

In the LocalLimits files the base is a finite subfield of $\overline{\mathbb Q}$ and the selected place comes from the embedding into the algebraic closure of its adic completion. <code>placeOfEmbedding</code> selects a factor of the finite product of completions by its idempotent. <code>completionEmbedding</code> embeds that factor. At a finite normal global level $F$ above the base, <code>localDecompHom</code> maps the absolute group of the completed base to the finite stabilizer of the selected prime ideal in the global Galois group of that level. This is continuous in the Krull topology with discrete finite target. <code>localDecompHom_surjective</code> extends a finite stabilizer element by <code>decompositionToLocal</code>, lifts that completed automorphism to the algebraic closure, and checks agreement on the embedded global level. [Declaration map](../sources/SOURCES.md#ch10-krasner-local-sources)

The approximation body scales a minimal polynomial to bound its coefficients and invokes the normed Krasner theorem from Mathlib through <code>exists_adjoin_eq_of_norm_coeff_sub_lt</code>. That argument finds a conjugate root by bounding the product of distances from a root of the approximating polynomial. The textbook simple-root argument starts with a specified root. In A2 the conjugate root is transported to the prescribed scaled element by a local automorphism, and equivariance keeps it in the same completion image. The proof then undoes the scaling. A common upper level handles a finite set and hence a basis of any finite intermediate field. Trivial action at a level fixes its entire completion image, so some level kernel lies inside any given Krull neighbourhood of the identity. [Declaration map](../sources/SOURCES.md#ch10-krasner-local-sources)

In Colimit.lean, <code>localCochains_injective</code> uses surjectivity to lift each entry of a finite tuple before testing equality of cochains. In <code>exists_level_factor</code> the proof takes one level controlling the identity neighbourhood for a locally constant cochain and one containing its finitely many values. At a common upper level any two lifts of each finite tuple entry differ by an element of the chosen kernel, so the value is independent of the lifts. These are the direct formal uses of surjectivity and cofinality. The absolute inverse-limit argument above gives the expository connection to the Tate examples. Local R3 covers the bodies and call sites in the declaration map. Lean replay, declaration reachability from Main, and independent review of this companion are [Open]. [Reading guide](00-preface.md#local-completion-guide) · [Declaration map](../sources/SOURCES.md#ch10-krasner-local-sources)

**The period group in the original Tate section.** Its formal transport uses another comparison, from the fixing subgroup of a finite intermediate field inside the chosen algebraic closure of $\mathbb Q_\ell$ to the group of that same closure over the intermediate field. The two groups already act on the same closure. A2 proves continuity using finite intermediate fields in the two Krull topologies, and the Tate generator calls this bicontinuity directly. [Declaration map](../sources/SOURCES.md#ch10-krasner-local-sources)
