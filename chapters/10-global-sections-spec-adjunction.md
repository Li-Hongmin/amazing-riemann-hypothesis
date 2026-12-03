# 10.4.12.15 Morphisms to an affine scheme from global sections {#global-sections-spec-adjunction}

## Motivation [Expository]

In the closed-subscheme construction, a quotient chart receives a map from an inverse-image open of the source. That open may be nonaffine. If the affine chart has ring $R$ and its ideal $I$ maps to zero, there is a ring homomorphism from $R/I$ to the global sections of the source open. To use the chart we need a scheme morphism. We construct its point map and its sheaf map from that one ring homomorphism. [§10.4.12.14, gluing compatible affine ideals](https://li-hongmin.github.io/amazing-riemann-hypothesis/chapters/10-compatible-affine-ideals-closed-subscheme-gluing.html)

## Two calculations [Expository]

**A square-zero affine quotient.** Let $k$ be a field, $R=k[t]$ and $B=k[\epsilon]/(\epsilon^2)$. Take $\alpha:R\to B$ sending $t$ to $\epsilon$. The source $X=\operatorname{Spec}B$ has one point $\mathfrak m=(\epsilon)$, with $\mathcal O_{X,\mathfrak m}=B$. Evaluating $P(t)=a+bt+t^2H(t)$ gives $a+b\epsilon$. The inverse image of $\mathfrak m$ under $\alpha$ is $(t)$, so the point maps to $(t)$. The open $D_R(t)$ has empty inverse image and $D_R(1+t)$ has the whole source as inverse image. On $D_R(1+t)$ the section $1/(1+t)$ pulls back to $1-\epsilon$. The stalk map at the source point takes
$$
\frac{P(t)}{Q(t)}\longmapsto P(\epsilon)Q(\epsilon)^{-1},
\qquad Q(0)\ne0 .
$$
The inverse of $c+d\epsilon$ for $c\ne0$ is $c^{-1}-c^{-2}d\epsilon$. The kernel of $\alpha$ is $(t^2)$, and the quotient lift $R/(t^2)\to B$ sends $\bar t$ to $\epsilon$ and is an isomorphism. Thus the factor through $\operatorname{Spec}(R/(t^2))$ is the corresponding isomorphism. If the ideal is enlarged to $(t)$, the point still lies in its zero locus. A factor is impossible because $t$ would have to pull back to zero, whereas its actual pullback is the nonzero $\epsilon$.

**The projective line.** Glue $U=\operatorname{Spec}k[t]$ and $V=\operatorname{Spec}k[u]$ on the principal opens $D(t)$ and $D(u)$ by $u=t^{-1}$. A global section is a pair $(P(t),Q(u))$ with $P(t)=Q(t^{-1})$ in $k[t,t^{-1}]$. The positive powers on the left and the negative powers on the right must vanish. The global ring is therefore $k$, embedded as the two equal constants. The points $t=0$ and $u=0$ are distinct, while $\operatorname{Spec}k$ has one point. An affine scheme is canonically the spectrum of its global ring, so $\mathbf P^1_k$ is nonaffine. The map induced by the identity of $k=\Gamma(\mathbf P^1_k,\mathcal O)$ sends every point to $(0)$ and pulls a scalar back to the corresponding constant germ. At $t=0$ and $u=0$ the stalk maps are $k\to k[t]_{(t)}$ and $k\to k[u]_{(u)}$. This map is the unit for this source. [The Stacks Project, *Schemes*, Example 14.4, p. 26](https://stacks.math.columbia.edu/tag/01JE)

For a second map with this source, take $R=k[z]$ and $\alpha(P)=P(1)$. Every point maps to $(z-1)$. A principal open $D_R(g)$ pulls back to the whole source if $g(1)\ne0$ and to the empty open if $g(1)=0$. The stalk map sends $P(z)/Q(z)$ to the constant germ $P(1)/Q(1)$ for $Q(1)\ne0$. The kernel is $(z-1)$, so the quotient lift is the identity on $k$ in the quotient coordinates. The factor through $\operatorname{Spec}(k[z]/(z-1))$ is the same structure morphism to $\operatorname{Spec}k$.

## Definitions

Rings are commutative with identity, and ring maps preserve identity. The zero ring is allowed. For a scheme $X$ write $A_X=\Gamma(X,\mathcal O_X)$, $s_x$ for a germ, and $\mathfrak m_x$ for the maximal ideal of $\mathcal O_{X,x}$. For $s\in A_X$ write
$$
X_s=\{x\in X:s_x\in\mathcal O_{X,x}^{\times}\}.
$$
A morphism $f:X\to Y$ consists of a continuous map and compatible pullbacks $f^\#_W:\mathcal O_Y(W)\to\mathcal O_X(f^{-1}W)$ for opens $W\subseteq Y$. Its stalk maps are local. A homomorphism of local rings is local if it pulls the maximal ideal back to the maximal ideal, or equivalently reflects units. Write $f^\#_{\mathrm{glob}}$ for its global section map.

For $Y=\operatorname{Spec}R$ let $c_R:R\overset{\sim}{\longrightarrow}\Gamma(Y,\mathcal O_Y)$ be the canonical isomorphism taking $r$ to the section with germ $r/1$. We use the descriptions $\mathcal O_Y(D_R(r))=R_r$ and $\mathcal O_{Y,\mathfrak p}=R_{\mathfrak p}$ over $R$. Restrictions on the principal-open basis preserve the images of $R$. The construction uses sheaf gluing and these affine target facts, with $X$ arbitrary. [Principal-open sections and stalks](https://li-hongmin.github.io/amazing-riemann-hypothesis/chapters/18-localization-stalk-isomorphism.html)

## Lemma. A section is invertible on its unit locus [Expository]

The set $X_s$ is open, and $s|_{X_s}$ is a unit of $\mathcal O_X(X_s)$.

*Proof.* At $x\in X_s$, represent the inverse germ of $s_x$ by a section on a neighbourhood. Its product with $s$ has germ $1$ and therefore equals $1$ on a smaller neighbourhood. Every point there belongs to $X_s$, proving openness. Inverses are unique in every section ring, so the local inverses agree on intersections and glue on $X_s$. The product of the glued section with $s|_{X_s}$ is $1$ by sheaf uniqueness. On the empty open the section ring is the zero ring by the empty-cover sheaf axiom, and the conclusion holds there too. [The Stacks Project, *Schemes*, Lemma 6.2, p. 9](https://stacks.math.columbia.edu/tag/01HZ)

## Theorem. The affine-target correspondence [Expository]

For every scheme $X$ and ring $R$, there is a natural bijection
$$
\Phi_{X,R}:\operatorname{Hom}_{\mathrm{Sch}}(X,\operatorname{Spec}R)
  \longrightarrow \operatorname{Hom}_{\mathrm{CRing}}(R,A_X),
\qquad f\longmapsto f^\#_{\mathrm{glob}}\circ c_R .
$$

**Points and topology.** Given $\alpha:R\to A_X$, let $\alpha_x(r)=\alpha(r)_x$ and define
$$
F_\alpha(x)=\mathfrak p_x
 =\alpha_x^{-1}(\mathfrak m_x)
 =\ker\bigl(R\xrightarrow{\alpha_x}\mathcal O_{X,x}\longrightarrow
                  \mathcal O_{X,x}/\mathfrak m_x\bigr).
$$
This is a proper prime because the map to the residue field is unital. A point lies over $D_R(r)$ exactly when $\alpha(r)_x$ is a unit. Hence
$$
F_\alpha^{-1}(D_R(r))=X_{\alpha(r)} .
$$
This open-set formula gives continuity because the $D_R(r)$ form a basis.

**The map of sheaves.** Put $W_r=X_{\alpha(r)}$. On $D_R(r)$ define the map
$$
R_r\longrightarrow\mathcal O_X(W_r),\qquad
 a/r^n\longmapsto \alpha(a)|_{W_r}\,(\alpha(r)|_{W_r})^{-n}.
$$
The lemma makes the image of $r$ invertible. The universal property of localization supplies the well-defined ring map. For $D_R(v)\subseteq D_R(r)$, both composites from $R_r$ to $\mathcal O_X(W_v)$ extend the restriction of $\alpha$ to $W_v$. They agree by the same universal property. This also compares maps from two presentations of a single basic open, through the canonical section ring.

For any open $W\subseteq\operatorname{Spec}R$ and section on $W$, restrict to every basic open contained in $W$ and use the maps just constructed. Intersections are of the form $D_R(r)\cap D_R(v)=D_R(rv)$, so the resulting sections agree on the intersections of their preimages. These preimages cover $F_\alpha^{-1}W$, and the sheaf axiom gives a unique section there. Ring operations and compatibility with restriction can be checked on the same preimages, giving $\mathcal O_{\operatorname{Spec}R}\to (F_\alpha)_*\mathcal O_X$.

**Locality.** For $b\notin\mathfrak p_x$, the germ of $a/b$ on $D_R(b)$ represents $a/b$ in $R_{\mathfrak p_x}$. The stalk map is consequently
$$
R_{\mathfrak p_x}\longrightarrow\mathcal O_{X,x},\qquad
a/b\longmapsto\alpha(a)_x\,\alpha(b)_x^{-1}.
$$
The denominator is a unit, so the image lies in $\mathfrak m_x$ exactly when $a\in\mathfrak p_x$. By the numerator test in the localization, this is exactly membership in $\mathfrak p_xR_{\mathfrak p_x}$. The stalk map is local, completing the construction of the scheme morphism.

**Both inverse identities.** Taking $r=1$ in the basis formula gives $\Phi_{X,R}(F_\alpha)=\alpha$. Conversely, suppose $f$ is a scheme morphism and $\Phi_{X,R}(f)=\alpha$. At $x\in X$ the composite $R\to R_{f(x)}\to\mathcal O_{X,x}$ is $\alpha_x$ by compatibility of pullback with germs. The second arrow pulls $\mathfrak m_x$ back to the maximal ideal of $R_{f(x)}$, whose inverse image in $R$ is $f(x)$. Thus $f(x)=\mathfrak p_x$. Now $f$ and $F_\alpha$ have the same inverse images of opens. On $D_R(r)$ the section map of $f$ extends $\alpha$ restricted to $W_r$, by the restriction square from the whole target. Uniqueness of the localization lift identifies it with the displayed map. Sheaf uniqueness identifies the pullbacks on all opens. This gives $F_{\Phi_{X,R}(f)}=f$ as a morphism.

**Naturality.** For $g:X'\to X$ and $\beta:R'\to R$, the affine section formula says that $\operatorname{Spec}\beta$ pulls $c_{R'}(r')$ back to $c_R(\beta(r'))$. Composition of section maps now gives
$$
\Phi_{X',R'}(\operatorname{Spec}\beta\circ f\circ g)
  =g^\#_{\mathrm{glob}}\circ\Phi_{X,R}(f)\circ\beta .
$$
Taking either $g$ or $\beta$ to be an identity gives the two naturality squares. Applying the inverse gives $\operatorname{Spec}\beta\circ F_\alpha\circ g=F_{g^\#_{\mathrm{glob}}\circ\alpha\circ\beta}$. As functors $\mathrm{Sch}\to\mathrm{CRing}^{\mathrm{op}}$ and $\mathrm{CRing}^{\mathrm{op}}\to\mathrm{Sch}$, global sections and spectrum form the adjunction $\Gamma^{\mathrm{op}}\dashv\operatorname{Spec}$. [The Stacks Project, *Schemes*, Lemma 6.4, pp. 9–10](https://stacks.math.columbia.edu/tag/01I1)

## Remarks

**The unit and its production [Lean, read].** The unit is $\eta_X=F_{\operatorname{id}_{A_X}}$. Ring-variable naturality gives $F_\alpha=\operatorname{Spec}\alpha\circ\eta_X$. In Mathlib, $\eta_X$ is `Scheme.toSpecΓ`. The ring map `AlgebraicGeometry.toSpecΓ R` in `Spec.lean` is $c_R$. To construct the unit, `LocallyRingedSpace.toΓSpecFun` contracts the closed point of each stalk under the global germ map. `toΓSpecCApp` localizes the restriction to the inverse image of a basic open. `toΓSpecCBasicOpens` checks the restriction squares, and `toΓSpecSheafedSpace` extends the maps from the basis. `toStalk_stalkMap_toΓSpec` identifies the global germ map with the composite through the spectrum stalk into the local ring at the source point. To establish locality, `LocallyRingedSpace.toΓSpec` writes an element of the spectrum stalk as a fraction. If its image is a unit, multiplying by the image of the denominator shows the numerator has unit germ, so the numerator lies outside the prime and the fraction itself is a unit.

In ring coordinates the triangle equations are $(\eta_X)^\#_{\mathrm{glob}}\circ c_{A_X}=\operatorname{id}_{A_X}$ and $\operatorname{Spec}(c_R)\circ\eta_{\operatorname{Spec}R}=\operatorname{id}_{\operatorname{Spec}R}$. The first comes from $D(1)$. For the second the prime for $\eta_{\operatorname{Spec}R}$ contracts along $c_R$ to the original prime. The composite fixes the constants on every basic open, hence fixes the fractions. In the source, `identityToΓSpec` establishes unit naturality by comparing points using locality and comparing the maps on constants on each basic open. The natural isomorphism `SpecΓIdentity` runs in the inverse direction to $c_R$ on rings. The adjunction on locally ringed spaces uses this isomorphism to give the counit $(c_R)^{\mathrm{op}}$. The scheme adjunction uses the same unit and counit on the underlying morphisms. When $X$ is affine, $\eta_X$ is the canonical isomorphism to the spectrum of its sections. The projective-line calculation gives a many-to-one unit. [Pinned source map](https://li-hongmin.github.io/amazing-riemann-hypothesis/sources/SOURCES.html#chapter-10-global-sections-spec-adjunction)

**Empty and zero-ring cases [Expository].** If $X$ is empty, $A_X=0$, and both the morphism to any $\operatorname{Spec}R$ and the unital map $R\to A_X$ are unique. If $R=0$, its spectrum is empty and a unital $R\to A_X$ exists exactly when $A_X=0$. This holds exactly when $X$ is empty, since any point of a nonempty $X$ gives a unital map from $A_X$ to a nonzero local ring. Both Hom sets are empty when $X$ is nonempty and $R=0$. The unit ideal in a quotient lift can be killed only when the source is empty.

**Which hypotheses carry the correspondence [Expository].** If locality is removed, take the one-point source $\operatorname{Spec}k(t)$ and target $\operatorname{Spec}k[t]$. One ringed-space map sends the point to $(t)$ by using the inclusion $k[t]_{(t)}\hookrightarrow k(t)$ on the stalk. On an open containing $(t)$ pull back a section by taking its germ there and applying the inclusion. On any other open use the unique map to the zero ring. These maps commute with restriction. The global ring map is $k[t]\hookrightarrow k(t)$, which also gives the scheme morphism sending the point to $(0)$. The first map sends the nonunit $t$ to a unit on the stalk, and the two ringed-space maps differ on points. For a nonaffine target, even scheme morphisms may have the same global pullback. The two $k$-points $t=0$ and $u=0$ of $\mathbf P^1_k$ give distinct maps from $\operatorname{Spec}k$ and both induce the identity of $k$.

**The original quotient lift [Lean, read].** For the given $f:X\to\operatorname{Spec}A$ take the very ring map $\alpha=f^\#_{\mathrm{glob}}\circ c_A$. In Lean, `hI` is $I\subseteq\ker\alpha$, with $c_A$ written `(Scheme.ΓSpecIso A).inv`. Let $\pi:A\to A/I$ be the quotient and $\bar\alpha:A/I\to A_X$ its lift, so $\bar\alpha\circ\pi=\alpha$. The source defines `f.liftQuotient I hI` as $\operatorname{Spec}\bar\alpha\circ\eta_X$. Composition with $\operatorname{Spec}\pi$ gives $F_{\bar\alpha\circ\pi}=F_\alpha=f$. This is `Scheme.Hom.liftQuotient_comp` in its original orientation. Its proof uses the quotient identity, functoriality of spectrum, unit naturality for $f$ and the affine triangle identity for $A$. Conversely, a factor through the quotient forces the section map to kill $I$. The quotient lift and the morphism inducing it are each unique. [Pinned `AffineScheme.lean:1216–1237`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/AlgebraicGeometry/AffineScheme.lean#L1216-L1237)

**The overlap call [Lean, read].** In `glueDataT U V` the original source is $Z_U\times_U(U\cap V)$, mapped to $V$ and then to the spectrum in its affine coordinates. The ideal is $I_V$, with kernel containment supplied by `ideal_le_ker_glueDataObjι` in these coordinates. The quotient lift gives its map to $\operatorname{Spec}(R_V/I_V)$ over $V$. The original projection to $U\cap V$ and this lift agree after composition to $V$ by `liftQuotient_comp`. The pullback property gives the arrow into the swapped overlap. [Existing double-principal-open gluing](https://li-hongmin.github.io/amazing-riemann-hypothesis/chapters/10-compatible-affine-ideals-closed-subscheme-gluing.html)

**The image factor [Lean, read].** In `toImageAux` keep the original $f:X\to Y$, $I=f.\mathrm{ker}$, $Z=f.\mathrm{image}$ and $i=f.\mathrm{imageι}$. For each affine $U\subseteq Y$ set $R_U=\mathcal O_Y(U)$ and let $P_U=X\times_Y U$, with projections $p_U:P_U\to X$ and $v_U:P_U\to U$. The call uses `pullback.snd f U.1.ι ≫ U.1.toSpecΓ`, which is $P_U\xrightarrow{v_U}U\xrightarrow{\eta_U}\operatorname{Spec}R_U$ in the canonical coordinates of the open subscheme. The first projection identifies $P_U$ with the actual open $X_U=f^{-1}U$. The map from $R_U$ to $\Gamma(P_U,\mathcal O_{P_U})$ is $f^\#_U$ transported along this identification. The lemma `ideal_ker_le_ker_ΓSpecIso_inv_comp` transports the containment $I_U\subseteq\ker f^\#_U$ to this very ring map. The quotient lift is induced by $[r]\mapsto f^\#_U(r)$ in the inverse-image coordinates. The next arrow is `f.ker.subschemeCover.f U`, identifying the quotient chart with $Z_U=i^{-1}U$ in $Z$.

On the pullback cover the composites to $Y$ equal $f\circ p_U$ by `liftQuotient_comp` and the pullback square. The existing gluing cancels $i$ to compare overlap maps. This gives the original factor `toImageAux`. The definition of `toImage` expresses its point map in the support subtype, and `toImage_imageι` retains its composite with $i$. In particular, for $q=f.\mathrm{toImage}$ we have $q^{-1}(Z_U)=X_U$. Under `subschemeObjIso`, `toImage_app` is precisely the quotient section lift above. For quasi-compact $f$, the existing kernel formula gives $I_U=\ker f^\#_U$, which is the input to the existing `toImage_app_injective`. [Original kernel formula](https://li-hongmin.github.io/amazing-riemann-hypothesis/chapters/10-quasi-compact-morphism-kernel-quasi-coherence.html) · [Pinned image calls](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/AlgebraicGeometry/IdealSheaf/Subscheme.lean#L659-L758)

**The A2 consumer [Lean, read].** `GlobalTheory.FlatBaseChangeIdeal.toImage_std` in `MapComapFlat.lean:9–20` applies `isSchemeTheoreticallyDominant_iff` to $q$. Lines 12–16 compare ideal sheaf data on the same cover by $Z_U$, affine as preimages under the closed immersion $i$. Line 18 uses the inherited quasi-compactness of $q$ to compute the ideal of $q.\mathrm{ker}$ on $Z_U$. The comparison ideal is zero. The ring map tested there is $q^\#_{Z_U}:\mathcal O_Z(Z_U)\to\mathcal O_X(X_U)$ with domain $R_U/I_U$ in the chart coordinates. Line 20 calls `f.toImage_app_injective U` on the original $f$ and $U$. The resulting zero kernel gives the required comparison on the cover. At line 24 `ker_comap_flat` calls `toImage_std h` and uses the same $h.\mathrm{toImage}$ in the pullback comparison at lines 25–26. [Existing flat comparison](https://li-hongmin.github.io/amazing-riemann-hypothesis/chapters/10-flat-base-change-scheme-theoretic-image.html) · [A2 declaration record](https://li-hongmin.github.io/amazing-riemann-hypothesis/sources/SOURCES.html#chapter-10-global-sections-spec-adjunction)

**Attribution and status.** The Stacks Project Authors give the classical construction in *Schemes*, Lemmas 6.1–6.5, pp. 9–10, and the projective-line calculation in Example 14.4, p. 26. Junyan Xu is credited in the fixed Mathlib adjunction file, Andrew Yang in the affine scheme file that supplies the quotient lift, and Levent Alpöge with Claude supplied the A2 consumer. [Expository] marks this book's classical proof and calculations. [Lean, read] records author-level local R3 reading for the specified production and call bodies. [Open] applies separately to same-source preliminary review of this section, actual different-source final review, pinned kernel replay, compiled reachability from `Main`, and peer review. Build and deployment evidence concerns the publication. [Sources and verification scope](https://li-hongmin.github.io/amazing-riemann-hypothesis/sources/SOURCES.html#chapter-10-global-sections-spec-adjunction)
