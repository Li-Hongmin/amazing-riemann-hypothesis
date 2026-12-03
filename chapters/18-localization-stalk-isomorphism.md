# 18.3.43 The same local ring on a localized spectrum

<a id="ch18-localization-stalk-isomorphism"></a>

## Motivation

The point of a localization remembers which denominators were allowed. Its stalk remembers what those denominators do to elements of the ring, including zero divisors and nilpotents. This distinction matters in the DVR example. The image of the fraction-field spectrum is a principal open in the spectrum of the DVR. To restrict functions to the corresponding open of a scheme over the DVR, we need the structure sheaf on that image and the map that identifies it with the structure sheaf of the fraction-field spectrum.

The preceding localization theorem in §18.3.42 identifies the underlying subspace. We use that result, the prime extension–contraction correspondence, and the principal-open sheaf construction of §18.3.38. In particular, the compatible fractions used in that construction already give the sections on principal opens. Here we compute their germs and identify the actual map on those germs.

## Two calculations [Expository]

**Two stalks of the same ring.** Let $R=\mathbb Z/12\mathbb Z$. Its primes are $\mathfrak p_2=(\bar 2)$ and $\mathfrak p_3=(\bar 3)$, by the prime ideals of $\mathbb Z$ containing $(12)$. For $\mathfrak p_2$ the allowed denominators are $\bar1,\bar3,\bar5,\bar7,\bar9,\bar{11}$. Reduction modulo $4$ sends every such denominator to a unit, and its kernel $(\bar4)$ is killed by $\bar3$. Consequently the map $r/t\mapsto (r\bmod4)(t\bmod4)^{-1}$ identifies $R_{\mathfrak p_2}$ with $\mathbb Z/4\mathbb Z$. Indeed it is onto by constant fractions, and a fraction in its kernel has numerator divisible by $4$, so it is zero. The same argument using powers of $\bar3$ gives $R_{\bar3}\cong\mathbb Z/4\mathbb Z$. The open $D_R(\bar3)$ contains precisely $\mathfrak p_2$, and its localized prime is $(2)$ under this identification. Further localization there inverts only $1,3\bmod4$, which are already units with inverses $1,3$.

For $\mathfrak p_3$ the allowed denominators are $\bar1,\bar2,\bar4,\bar5,\bar7,\bar8,\bar{10},\bar{11}$. Reduction modulo $3$ sends them to the units $1,2$, with inverses $1,2$. Its kernel $(\bar3)$ is killed by $\bar4=\bar2^2$. The map $r/t\mapsto(r\bmod3)(t\bmod3)^{-1}$ therefore identifies both $R_{\mathfrak p_3}$ and $R_{\bar2}$ with $\mathbb F_3$ by the same surjectivity and kernel argument. The open $D_R(\bar2)$ consists of $\mathfrak p_3$, its localized prime is $(0)$, and the second localization again inverts units.

The section $\bar6/\bar3$ on $D_R(\bar3)$ gives the germ $2\bmod4$, since $6\cdot3^{-1}\equiv2\cdot3=2\bmod4$. This germ generates the maximal ideal $(2)$, is nonzero and squares to zero. The residue field there is $\mathbb F_2$ and both $\bar6/\bar3$ and the constant $\bar6$ have residue zero. On $D_R(\bar2)$ the germ of $\bar6/\bar2$ is zero, since $\bar2\bar6=0$ in $R$. The germ of $\bar1/\bar2$ is $2\in\mathbb F_3$, a unit. The maximal ideal at that point is zero and the residue field is $\mathbb F_3$. In particular the constant $\bar6$ distinguishes the two germs despite having residue zero at both points.


For the two-stage calculation at $\mathfrak p_2$, the powers of $\bar3$ are $\bar1,\bar3,\bar9$. In $(R_{\bar3})_{(2)}$ the element $(\bar5/\bar9)$ is an allowed outer denominator. Flattening gives
$$
\frac{\bar6/\bar3}{\bar5/\bar9}\longmapsto
\frac{\overline{54}}{\overline{15}}
=\frac{\bar6}{\bar3}\longmapsto 2\bmod4.
$$
At $\mathfrak p_3$, the powers of $\bar2$ are $\bar1,\bar2,\bar4,\bar8$. The element $(\bar5/\bar4)$ has nonzero image modulo $3$ and can be used as an outer denominator. Here
$$
\frac{\bar1/\bar2}{\bar5/\bar4}\longmapsto
\frac{\bar4}{\overline{10}}\longmapsto 1\bmod3 .
$$
These are the same prime-local rings before and after passing to the two open subschemes.

**A square-zero germ on a principal open.** Let $B=\mathbb F_5[\epsilon]/(\epsilon^2)$ and use $\epsilon$ for the class of the variable. Every element has a unique form $a+b\epsilon$. The only prime is $\mathfrak m=(\epsilon)$, since every prime contains $\epsilon$ and $B/(\epsilon)=\mathbb F_5$. Its complement consists of the $20$ elements with $a\ne0$. Their inverses are $a^{-1}-a^{-2}b\epsilon$, as multiplication shows. For $f=1+\epsilon$, the principal open $D_B(f)$ is the entire one-point space, and the powers allowed in the first localization are $f^n=1+n\epsilon$, with inverse $1-n\epsilon$ (coefficients taken modulo $5$). We have $B_f\cong B$ and $B_{\mathfrak m}\cong B$ by $z/t\mapsto zt^{-1}$, with inverse $z\mapsto z/1$. The extended prime is $(\epsilon)$ under $B_f\cong B$, so the second localization also inverts exactly the elements with nonzero constant term. For instance, in the iterated localization,
$$
\frac{(2+\epsilon)/f}{(3+2\epsilon)/f}
\quad\longmapsto\quad
(2+\epsilon)(3+2\epsilon)^{-1}
=(2+\epsilon)(2+2\epsilon)=4+\epsilon .
$$
Thus the germ of the constant $\epsilon$ and the germ of the section $\epsilon/f$ both equal $\epsilon$, since $\epsilon(1-\epsilon)=\epsilon$. This is a nonzero element of the maximal ideal. The unit $4+\epsilon$ has residue $4$, and the two square-zero germs have residue $0$ in $\mathbb F_5$. Localizing at $\epsilon$ instead gives the zero ring and the empty open, because an invertible square-zero element forces $1=0$. At the closed point there is no germ from a section on that empty open.

## Fractions at the corresponding prime

Let $R$ be a commutative ring with identity, allowing the zero ring, and let $S\subseteq R$ be multiplicative and contain $1$. Write $A=S^{-1}R$ and $i:R\to A$ for $r\mapsto r/1$. For a prime $\mathfrak p$ disjoint from $S$, write $T=R\setminus\mathfrak p$, $\mathfrak q=\mathfrak p A$ and $U=A\setminus\mathfrak q$. Then $R_{\mathfrak p}=T^{-1}R$ and $A_{\mathfrak q}=U^{-1}A$. The inherited correspondence gives $i^{-1}\mathfrak q=\mathfrak p$, and hence
$$
a/s\in\mathfrak q\quad\Longleftrightarrow\quad a\in\mathfrak p.
$$
For a multiplicative set $M$, the fraction rule in $M^{-1}C$ is $x/m=y/n$ if and only if some $w\in M$ satisfies $w(xn-ym)=0$. The witness is essential for rings with zero divisors.

**Lemma A (the localization tower) [Lean, read].** With this notation the induced map $\Psi:R_{\mathfrak p}\to A_{\mathfrak q}$ is an isomorphism of local $R$-algebras. Its formula and inverse are
$$
\Psi(r/t)=\frac{r/1}{t/1},
\qquad
\Phi\left(\frac{a/s}{b/v}\right)=\frac{av}{sb}
\quad(s,v\in S,\ b\notin\mathfrak p).
$$

*Proof.* For well-definedness, use the following calculation for any ring map $\rho:C\to E$ taking a multiplicative set $M$ to units. The formula $x/m\mapsto\rho(x)\rho(m)^{-1}$ respects the fraction relation because applying $\rho$ to $w(xn-ym)=0$ kills the cross difference, with $\rho(w)$ invertible. Multiplying by the two inverse denominators then gives equality. The fraction sum and product formulas show that the map preserves addition, multiplication and $1$. It is the unique ring map extending $\rho$, since $x/m=(x/1)(m/1)^{-1}$.

For $\Psi$ use $R\to A\to A_{\mathfrak q}$, where $i(t)\in U$ for each $t\in T$. For $\Phi$ first apply the calculation to $\lambda:A\to R_{\mathfrak p}$, $\lambda(a/s)=a/s$, using $S\subseteq T$. Every $b/v\in U$ has $b\in T$ and maps to a unit with inverse $v/b$. Apply the calculation again to $\lambda$ and $U$. In particular an outer equality with witness in $U$ stays an equality after applying $\lambda$, and the inner choices of $a/s,b/v$ have already been accounted for by the first calculation. Multiplying $(a/s)(v/b)$ gives the displayed inverse formula with $sb\in T$.

For $r/t$ the composite $\Phi\Psi$ gives $r/t$. For the other composite, in $A_{\mathfrak q}$ one has
$$
\frac{(av)/1}{(sb)/1}
=\frac{(a/1)(s/1)^{-1}}{(b/1)(v/1)^{-1}}
=\frac{a/s}{b/v},
$$
where on the middle expression all factors from $A$ are read in $A_{\mathfrak q}$. This gives $\Psi\Phi$ equal to the identity. Both maps commute with the original structure maps by the formula on $r/1$. Moreover $\Phi$ takes the image of $a/s\in A$ to $\lambda(a/s)$.

In $R_{\mathfrak p}$ a fraction $r/t$ is a unit if $r\notin\mathfrak p$, with inverse $t/r$. If $r\in\mathfrak p$ its image in $\operatorname{Frac}(R/\mathfrak p)$ is zero under reduction of numerator and denominator, so it cannot be a unit. The fractions with numerator in $\mathfrak p$ form the ideal $\mathfrak pR_{\mathfrak p}$, the unique maximal ideal because every element outside it is a unit. The same argument in $A$ gives the maximal ideal $\mathfrak qA_{\mathfrak q}$ there. Under $\Phi$, the numerator test $a/s\in\mathfrak q$ is exactly $av\in\mathfrak p$, since $v\notin\mathfrak p$. This proves locality and identifies the maximal ideals in both directions. Taking their quotients gives the residue-field isomorphism as a consequence.

## From fractions to germs

Let $X=\operatorname{Spec}R$ with structure sheaf $\mathcal O_X$. For $g\in R$, the principal-open section ring is $R_g$, with the canonical identification sending $r/1$ to the restriction of the constant section $r$. For $D_R(h)\subseteq D_R(g)$ the restriction $R_g\to R_h$ is the $R$-algebra map that inverts $g$ in $R_h$. For clarity, $g/1$ is a unit there because it belongs to no maximal ideal of $R_h$, by the principal-open prime correspondence and the inclusion of opens. This also applies to the zero ring, where $0=1$. The fraction calculation in Lemma A gives the restriction and its uniqueness. On $D_R(gh)$ it is explicitly $r/g^n\mapsto rh^n/(gh)^n$. Successive restrictions compose by uniqueness. We use the already established sheaf construction on this basis.

**Lemma B (the affine stalk and its induced map) [Lean, read].** At $\mathfrak p\in D_R(g)$ the germ of $r/g^n$ evaluates to $r/g^n\in R_{\mathfrak p}$, giving a canonical $R$-algebra isomorphism $\mathcal O_{X,\mathfrak p}\cong R_{\mathfrak p}$. For a ring map $\alpha:R\to C$ and $\mathfrak r\in\operatorname{Spec}C$ contracting to $\mathfrak p$, the induced stalk map in these coordinates is
$$
R_{\mathfrak p}\longrightarrow C_{\mathfrak r},\qquad r/t\longmapsto\alpha(r)/\alpha(t).
$$

*Proof.* A germ is a section on an open neighborhood, with two sections equivalent when they agree on a smaller neighborhood. Principal opens form a basis, so every germ has a principal-open representative. For $g\notin\mathfrak p$, the map $R_g\to R_{\mathfrak p}$ of Lemma A's fraction calculation sends $r/g^n$ to the indicated value. Its compatibility with restriction holds because both maps out of the original $R_g$ extend the same map on $R$ and send the inverse of $g$ to the inverse of its image. If two sections agree on some neighborhood then they agree on a principal open inside it, so they give the same value. Computing sums and products on a common principal neighborhood shows that evaluation is a ring homomorphism.

Every $r/t\in R_{\mathfrak p}$ is the value of the section $r/t$ on $D_R(t)$. Conversely suppose $r/g^n$ and $b/h^m$ evaluate to the same fraction. There is $w\notin\mathfrak p$ with $w(rh^m-bg^n)=0$. On $D_R(ghw)$ all three elements $g,h,w$ are units in the section ring because their product is a unit. Thus $rh^m=bg^n$ there and the two restrictions agree. The representatives define the same germ. These arguments prove bijectivity and the formula on constants proves the $R$-algebra assertion.

The inverse image of $D_R(g)$ under $\operatorname{Spec}\alpha$ is $D_C(\alpha(g))$. On that open the section map is $r/g^n\mapsto\alpha(r)/\alpha(g)^n$. It extends $\alpha$, and every restriction square commutes because both composite maps send $r\in R$ to the same image in the final section ring. The image of $\alpha(g)$ is a unit there, so the maps agree on all fractions. These basis maps are the maps of the affine spectrum construction. Equivalently, their evaluation at an original point $\mathfrak r$ is given by applying the local fraction map to the section value at its contraction. Taking the germ of $r/t$ on $D_R(t)$ now gives the asserted stalk map. The ideals of nonunits correspond by inverse image, since $\alpha(r)\in\mathfrak r$ if and only if $r\in\mathfrak p$.

## The open immersion and the DVR call

**Theorem C (the principal-open immersion) [Lean, read].** For every $R,S$ as above, the canonical $j:\operatorname{Spec}A\to\operatorname{Spec}R$ is a topological embedding with image the primes disjoint from $S$ and is an isomorphism on each induced stalk map. For $S=\{f^n:n\ge0\}$ it identifies the source as a scheme with $(D_R(f),\mathcal O_X|_{D_R(f)})$ by the original map $R\to R_f$.

*Proof.* The topological assertion is the inherited localization theorem. Lemma B identifies $j^\#$ at $\mathfrak q$ with $\Psi$ in Lemma A, so the isomorphism concerns the map supplied by $j$. For powers of $f$ the image is the open $D_R(f)$. Regard the source sheaf as a sheaf there via the homeomorphism. The section maps of $j$ now give a morphism from the restricted structure sheaf to that transported sheaf. Their stalk maps are the isomorphisms just proved, because neighborhoods inside an open containing a point compute the same stalk.

Here is the sheaf argument. Sections with the same image have equal germs by injectivity on stalks. They agree locally and hence agree by the sheaf axiom. To lift a section of the transported sheaf, choose at every point a preimage germ. Represent this germ by a section and shrink its neighborhood until the image agrees with the section being lifted. On each overlap the local lifts have equal image and hence agree by the injectivity argument. They glue to a preimage, uniquely. Thus the sheaf morphism is an isomorphism of rings on every open, with inverse compatible with restriction by uniqueness. Its maps on local rings are local, giving the desired isomorphism of locally ringed spaces onto the open subscheme. The empty open case follows by the sheaf axiom on the empty cover.

**Where the hypotheses enter.** If $\mathfrak p\cap S\ne\varnothing$, an element of $\mathfrak p$ becomes a unit and $\mathfrak pA=A$. There is no corresponding $\mathfrak q$ at which to compare germs. If $0\in S$, there are no source points. An arbitrary multiplicative set gives the intersection of the opens $D_R(s)$ over $s\in S$. The intersection need not be open, as for $\operatorname{Spec}\mathbb Q\to\operatorname{Spec}\mathbb Z$: the image consists of $(0)$, while each $D_{\mathbb Z}(n)$ containing $(0)$ also contains a prime $(\ell)$ for $\ell$ a prime number not dividing $n$. In Mathlib, a *preimmersion* requires a topological embedding and surjectivity on stalks. Even for an open underlying embedding, stalk surjectivity alone is weaker than the open immersion criterion. For example, the quotient $B\to B/(\epsilon)$ in the dual-number calculation induces a homeomorphism of singleton spaces and the surjective stalk map $B\to\mathbb F_5$, whose kernel is the nonzero ideal $(\epsilon)$.

**The same gluing coordinates.** For a singleton $D_R(g)=\{\mathfrak p\}$ from §18.3.38, each $t\notin\mathfrak p$ is a unit of $R_g$ because its spectrum has just one prime. The germ of a section is therefore its image under the canonical identification $R_g\cong R_{\mathfrak p}$. This is the coordinate used by the canonical tuple map in §18.3.39. On an overlap containing $\mathfrak p$, Lemma B gives the same germ from either compatible restriction.

**The original DVR and its pullback.** In A2 let $V$ be the same DVR, $\varpi$ the same irreducible, and $K=\operatorname{Frac}(V)$. The supplied $\operatorname{IsLocalization.Away}$ model says $K$ is a localization of $V$ at the powers of $\varpi$. The $V$-algebra isomorphism $V_\varpi\cong K$ therefore identifies the original map $V\to K$ with the composite of $V\to V_\varpi$ and that isomorphism. Contravariantly, the spectrum map is an isomorphism to $\operatorname{Spec}V_\varpi$ followed by the open immersion just proved. Its image is $D_V(\varpi)$. At its point the map of stalks identifies $V_{(0)}$ with $K_{(0)}=K$ via $r/t\mapsto r/t$ in the fraction field.

Now keep the original $p:X\to\operatorname{Spec}V$, flat, quasi-compact and quasi-separated as in A2. Let $s=p^\#(\varpi)\in\Gamma(X,\mathcal O_X)$, where $\varpi$ is the corresponding global section on $\operatorname{Spec}V$. The pullback of the open immersion is the open subscheme $D_X(s)$ of the same $X$. Indeed a point of $X$ lies above $D_V(\varpi)$ exactly when the pulled-back germ of $\varpi$ is a unit, since the map on local rings is local. A map to $X$ factors through this open precisely when its composite to $\operatorname{Spec}V$ factors through $D_V(\varpi)$, and the factorization through an open with the restricted sheaf is unique. This verifies the pullback description. The pullback projection acts on global sections as the restriction to $D_X(s)$ followed by the isomorphism of sections on the open and on the pullback. This is the factorization in <code>appTop_fst_injective</code>. Its injectivity uses the separate supplied regularity and restriction argument there. The resulting injectivity is used in <code>GlobalFunctionsDvrGeneric.bij_of_generic</code> on the first projection of the same pullback. <code>GlobalTheory.GenericRatSec.opensRange_genericι</code> also uses the unit open of that same pulled-back uniformizer.

**Source correspondence.** The fixed structure sheaf uses functions locally represented by fractions in the prime-local rings. Its proof evaluates a germ in the prime-local ring and maps a fraction back to a germ on the open of its denominator. The induced stalk comparison is proved by checking constants and then applying uniqueness of the prime localization map. The algebraic tower in the library verifies that the two-stage ring is a localization of the original ring, then takes the canonical algebra equivalence in the direction $\Psi$. The standard-open instance combines that isomorphism with the open embedding. The preimmersion declaration uses only the surjectivity component. [Declaration register](../sources/SOURCES.md#ch18-localization-stalk-sources)

[Lean, read] marks the cited bodies read at the fixed revision. The representative proofs and examples are the book's exposition. A2's <code>Bl.general_b_fact_further.goal1</code> is used as a named input for the fraction-field model. [Open] Independent review of this section, kernel replay and compiled reachability from <code>Main</code>.

[Back to Chapter 18](18-auditing-the-published-layer-case-studies.md#18343-the-same-local-ring-on-a-localized-spectrum)
