# 10.4.12.12 Flat pullback of the same image ideal {#flat-base-change-scheme-theoretic-image}

## Motivation [Expository]

The map–comap cutoff in [§10.4.12.11](10-map-comap-torsion-uniform-cutoff.md#map-comap-torsion-uniform-cutoff) starts with the ideal $\tau$ on $W$ and takes the image ideal of the closed subscheme cut out by $\tau.\operatorname{comap}\pi$ on $W'$. The restriction argument needs the pullback of that very image ideal. A closed set only records which points are in the closure of an image. An ideal also records which functions vanish, including nilpotent functions. We want equality of ideals in the structure sheaf of the new base.

For a morphism $h:X\to Y$ and a base change $g:V\to Y$, write $X_V=V\times_Y X$ and $h_V:X_V\to V$. If $h$ is quasi-compact and $g$ is flat, then the scheme-theoretic image of $h_V$ is $V\times_Y\operatorname{Im}_{\mathrm{sch}}(h)$ as a closed subscheme over $V$. We will first prove the comparison on the original section rings, then apply it to the original factor through the image.

## Two calculations [Expository]

**Localization retains the nilpotent in the image.** Let $k$ be a field and put
$$
R=k[t,z,\epsilon]/(\epsilon^2),\qquad B_1=R/(z),\qquad B_2=R/(t,\epsilon).
$$
Take $h$ induced by $R\to B_1\times B_2$, using the two quotient maps. Every element of $R$ has a unique expression $a(t,z)+\epsilon b(t,z)$. It maps to zero in $B_1$ precisely when both $a$ and $b$ are divisible by $z$. It maps to zero in $B_2=k[z]$ precisely when $a(0,z)=0$, that is, when $t$ divides $a$. Thus in the kernel $a$ is divisible by $tz$ and $b$ by $z$, and conversely those two conditions suffice. The image ideal is $I=(tz,z\epsilon)$.

Base change to $S=R[t^{-1}]$, the ring of $D(t)$. To see flatness, suppose an element from an injected module becomes zero after inverting $t$. Then a power of $t$ kills its image and hence kills the original element. Here $S\otimes_R B_1=S/(z)$ and $S\otimes_R B_2=0$ because $t=0$ in $B_2$. Tensor distributes over this two-factor product. The new map is the quotient $S\to S/(z)$ under the resulting identification. Its kernel is $(z)=IS$ since $t$ is invertible. Both constructions give the same closed subscheme $\operatorname{Spec}(k[t,t^{-1},\epsilon]/(\epsilon^2))$ of $\operatorname{Spec}S$. The radical of $(z)$ is $(z,\epsilon)$ because the quotient by $(z,\epsilon)$ is reduced and $\epsilon^2=0$. This radical defines the reduced closed subscheme of the same underlying closed set. The class of $\epsilon$ survives in the actual image ring.

**A nonflat base change creates a new equation in a nonempty image.** Use
$$
R=k[t,x,\epsilon]/(\epsilon^3),\qquad B=k[t,u,\epsilon]/(\epsilon^2),
\qquad t\mapsto t,\quad x\mapsto tu,\quad \epsilon\mapsto\epsilon .
$$
Every element of $R$ has a unique form $a(t,x)+\epsilon b(t,x)+\epsilon^2 c(t,x)$. Substitution $x=tu$ is injective on $k[t,x]$. Writing $a(t,x)=\sum_j a_j(t)x^j$, the coefficient of $u^j$ in the image is $t^j a_j(t)$, which vanishes only for $a_j=0$. The same applies to $b$. The two coefficients in degrees zero and one in $\epsilon$ in $B$ are independent. Hence the kernel is exactly $I=(\epsilon^2)$.

Let $S=R/(t)=k[x,\epsilon]/(\epsilon^3)$. Multiplication by $t$ on $R$ is injective, as is seen on the three polynomial coefficients in $\epsilon$. Tensoring that injection with the nonzero module $S$ gives multiplication by zero on $S$, so $S$ is nonflat over $R$. Now $B\otimes_R S=B/tB=k[u,\epsilon]/(\epsilon^2)$. In the new section map $x$ goes to zero and $\epsilon$ goes to $\epsilon$. The image of $a(x)+\epsilon b(x)+\epsilon^2 c(x)$ is $a(0)+\epsilon b(0)$, so the new kernel is $(x,\epsilon^2)$, strictly larger than $IS=(\epsilon^2)$. The new image ring is $k[\epsilon]/(\epsilon^2)$, whereas the pulled-back old image has ring $k[x,\epsilon]/(\epsilon^2)$. The affine original morphism still satisfies quasi-compactness.

## Definitions and conventions

For any morphism $f:P\to Q$, write $f^\#_U$ for the map $\Gamma(U,\mathcal O_Q)\to\Gamma(f^{-1}U,\mathcal O_P)$. For quasi-compact $f$, the kernel sheaf $\mathcal I_f=\ker(\mathcal O_Q\to f_*\mathcal O_P)$ is quasi-coherent, and on each affine $U$ its sections are exactly $\ker f^\#_U$. In the fixed Mathlib, the general $f.\mathrm{ker}$ is the largest quasi-coherent ideal contained in the componentwise kernel, and `Scheme.Hom.ker_apply` gives this actual kernel formula under quasi-compactness. We use the formula for quasi-compact maps throughout the proof. [Proof of the original kernel formula (§10.4.12.13)](10-quasi-compact-morphism-kernel-quasi-coherence.md#quasi-compact-morphism-kernel-quasi-coherence) [Kernel and image declarations](../sources/SOURCES.md#chapter-10-flat-base-change-scheme-theoretic-image)

The scheme-theoretic image is the closed subscheme $Z(\mathcal I_f)\hookrightarrow Q$. A map into $Q$ factors through a closed subscheme $Z(\mathcal J)$ exactly when its structure map kills $\mathcal J$, which can be tested by the quotient maps on affines. Hence $Z(\mathcal I_f)$ is the smallest closed subscheme through which $f$ factors. A quasi-compact $f$ is *scheme-theoretically dominant* when $\mathcal I_f=0$, or equivalently the structure map is injective on sections over all opens. The affine condition suffices by restriction to the affine basis and the sheaf uniqueness axiom. *Topologically dominant* means that the point image is dense. For quasi-compact $f$, the underlying space of its scheme-theoretic image is the closure of its point image. Thus scheme-theoretic dominance implies topological dominance, and the converse holds when $Q$ is reduced. Indeed, on an affine open of a reduced target a function vanishing on the dense point image vanishes on every prime and therefore is zero. Over a nonreduced target even the reduction inclusion can have dense point image with a nonzero kernel. The reduced closed subscheme on the point closure has ideal $\sqrt{\mathcal I_f(U)}$ on each affine $U$. [Classical image and dominance](https://stacks.math.columbia.edu/tag/01R8) · [Pinned dominance definitions](../sources/SOURCES.md#chapter-10-flat-base-change-scheme-theoretic-image)

Write $\mathcal I.\operatorname{comap}g$ for the extended ideal in $\mathcal O_V$, the image of the sheaf pullback in $\mathcal O_V$. This is the defining ideal of $V\times_Y Z(\mathcal I)$. On a pair of affine opens $\operatorname{Spec}R\subseteq Y$ and $\operatorname{Spec}S\subseteq V$ mapping into it, the ring of the pulled-back closed subscheme is $S\otimes_R(R/I)=S/IS$, with $I$ the original affine ideal. This description of a closed immersion's pullback works for every base change, since tensoring the presentation $I\to R\to R/I\to 0$ with $S$ is right exact. For an ideal $T$ on $W'$, $T.\operatorname{map}\pi$ is the kernel of $Z(T)\hookrightarrow W'\xrightarrow{\pi}W$. [Pinned ideal operations](../sources/SOURCES.md#chapter-10-flat-base-change-scheme-theoretic-image)

## Lemma 1. The comparison with sections on the original pullback [Lean, read]

For a ring map $R\to A$ that is injective and an $R$-algebra $S$ flat as an $R$-module, the map $S\to A\otimes_R S$, $s\mapsto1\otimes s$, is injective. It is the tensor of $R\to A$ with $S$, using $R\otimes_RS=S$. The same argument applies to a restriction injection of modules, even when the first module is itself a section ring. The affine identification is the commutative-ring pushout in `CommRingCat.inr_injective_of_flat`.

Now let $f:P\to Q$ be quasi-compact and let $g:V\to Q$ be flat. Fix an affine open $U=\operatorname{Spec}R$ of $Q$ and an affine open $D=\operatorname{Spec}S$ of $V$ contained in $g^{-1}U$. The induced map $R\to S$ is flat by the affine criterion for a flat morphism. Put $P_U=f^{-1}U$, $A=\Gamma(P_U,\mathcal O_P)$ and $P_D=P_U\times_U D$. There is a canonical map
$$
\theta:A\otimes_R S\longrightarrow \Gamma(P_D,\mathcal O_{P_D}).
$$
It sends $a\otimes s$ to the product of the two pulled-back functions. We claim that $\theta$ is injective.

*Proof.* Choose a finite affine open cover $P_U=\bigcup_{i=1}^n P_i$ using quasi-compactness of $P_U$, and set $A_i=\Gamma(P_i,\mathcal O_P)$. The restriction map $A\to\prod_i A_i$ is injective by sheaf uniqueness. Flatness gives an injection after tensoring with $S$. A finite product of modules is their direct sum, so the natural map
$$
\left(\prod_i A_i\right)\otimes_R S\longrightarrow \prod_i(A_i\otimes_R S)
$$
is an isomorphism, with component the tensor of the $i$th projection. Its inverse sums the tensors of the inclusions into the finite direct sum. Each $P_i\times_U D$ is affine with ring $A_i\otimes_R S$, by the affine fibre product. The base-changed opens are the inverse images of $P_i$ under $P_D\to P_U$, so they cover $P_D$. Restricting $\theta(a\otimes s)$ to the $i$th open gives $(a|_{P_i})\otimes s$. Since pure tensors generate the tensor product additively, the composite of $\theta$ with the product of the restrictions is the injection just obtained. An element in the kernel of $\theta$ therefore vanishes. If $P_U$ is empty then $A$ is the zero ring and the comparison is injective as well.

This proves injectivity for the **whole** $P_D$ and its original comparison. The affine formulas come from the restricted cartesian squares, and only sheaf uniqueness on the original cover and the finite product enter the argument. The argument applies with arbitrary pairwise intersections. The pinned proof constructs this same commuting diagram as a pushout-section comparison and checks both ring coprojections, corresponding to $a\otimes 1$ and $1\otimes s$. [Section comparison and finite-cover proof](../sources/SOURCES.md#chapter-10-flat-base-change-scheme-theoretic-image)

## Lemma 2. The original image factor and its flat pullback [Lean, read]

Let $h:X\to Y$ be quasi-compact and factor it as $X\xrightarrow{q}Z\xrightarrow{i}Y$, where $Z=Z(\mathcal I_h)$ and $i$ is the closed immersion. Then $q$ is quasi-compact and scheme-theoretically dominant. A quasi-compact scheme-theoretically dominant morphism remains scheme-theoretically dominant after any flat base change.

*Proof of the first assertion.* For affine $U=\operatorname{Spec}R$ in $Y$, the inverse image $i^{-1}U$ is affine with ring $R/I$, where $I=\ker h^\#_U$. It has $q^{-1}(i^{-1}U)=h^{-1}U$. On exactly these two opens the map $q^\#_{i^{-1}U}$ is the induced map
$$
R/I\longrightarrow \Gamma(h^{-1}U,\mathcal O_X).
$$
Indeed the sections of $i$ give the quotient map $R\to R/I$, and the composite of the two section maps is $h^\#_U$. Its induced map is injective by the definition of $I$. These opens of $Z$ form an affine basis since $i$ is a closed embedding on spaces, and their inverse images under $q$ are quasi-compact by the hypothesis on $h$. An arbitrary affine open of $Z$ has a finite cover by these basis opens contained in it. Its inverse image under $q$ is therefore a finite union of quasi-compact opens, proving quasi-compactness of $q$. Injectivity on the basis gives $\mathcal I_q=0$. A section of that kernel restricts to zero on basis opens, and sheaf uniqueness makes it zero. This is the quotient-section map in `Scheme.Hom.toImage_app` and `toImage_app_injective`, which the earlier A2 proof consumes. [Image factor declarations](../sources/SOURCES.md#chapter-10-flat-base-change-scheme-theoretic-image)

*Proof of stability.* Take $f:P\to Q$ quasi-compact and scheme-theoretically dominant. Use the $U,D,R,A,S$ of Lemma 1. The section map on $D$ for $P\times_Q V\to V$ is the composite
$$
S\xrightarrow{s\mapsto 1\otimes s} A\otimes_R S
   \xrightarrow{\theta}\Gamma(P_D,\mathcal O_{P_D}).
$$
The first arrow is injective by flatness and $\ker f^\#_U=0$, and the second by Lemma 1. Every point of $V$ lies in such an affine $D$. Choose an affine neighbourhood of its image in $Q$, then choose an affine neighbourhood inside its inverse image. These $D$ cover $V$. For a kernel section over an arbitrary open in $V$, choose such neighbourhoods contained in that open. Its restriction vanishes on every one of them by the injectivity just proved. Thus the whole kernel sheaf is zero. Over each such $D$, the finitely many affine opens $P_i	imes_U D$ from Lemma 1 cover the inverse image of $D$. They give quasi-compactness of the projection on this affine basis and hence on all affine opens, so its affine kernel formula applies as well. The pinned `pullbackSnd` checks zero on this cover. The wrapper `of_isPullback` carries the result to the indicated projection of any chosen cartesian square by the canonical isomorphism with the standard pullback. [Flat dominance and transport](../sources/SOURCES.md#chapter-10-flat-base-change-scheme-theoretic-image)

## Theorem. The same kernel ideal after flat base change [Lean, read]

Let $h:X\to Y$ be quasi-compact and $g:V\to Y$ flat. With $h_V:V\times_Y X\to V$ as above, one has an equality of ideals in $\mathcal O_V$
$$
\mathcal I_{h_V}=\mathcal I_h.\operatorname{comap}g.
$$
The resulting identification $\operatorname{Im}_{\mathrm{sch}}(h_V)=V\times_Y\operatorname{Im}_{\mathrm{sch}}(h)$ is over $V$ and respects the maps from $V\times_Y X$.

*Proof.* We use the image factor of Lemma 2, with $\mathcal I_h$ as its ideal. The two cartesian squares for that factor are
$$
\begin{array}{ccccc}
 V\times_Y X &\xrightarrow{m}& V\times_Y Z &\xrightarrow{i_V}& V\\
 \downarrow &&\downarrow &&\downarrow g\\
 X &\xrightarrow{q}& Z &\xrightarrow{i}& Y .
\end{array}
$$
Here $m(v,x)=(v,q(x))$ in fibre-product notation. The right square is the defining pullback of $i$. A map into the upper-left pullback gives maps into $X$ and $V$ with equal composites to $Y$. The further map into $V\times_Y Z$ is then forced by $q$ and the universal property of that fibre product. Conversely, a compatible pair of maps into $X$ and $V\times_Y Z$ gives this same data into $X$ and $V$. This verifies the left square and $h_V=i_V\circ m$.

The middle vertical map is the base change of $g$ along $i$, hence flat. Since $q$ is quasi-compact and scheme-theoretically dominant, Lemma 2 makes $m$ scheme-theoretically dominant. Over an affine open $D\subseteq V$, sections of $h_V$ first pass to $\Gamma(i_V^{-1}D,\mathcal O_{V\times_Y Z})$ by the closed-immersion quotient, then inject into $\Gamma(h_V^{-1}D,\mathcal O_{X_V})$ by $m$. Thus the kernel of the composite equals the ideal of $i_V$ on $D$. The quotient formula for the pulled-back closed immersion gives that ideal as $\mathcal I_h.\operatorname{comap}g$ on affine opens $D$ mapping into an affine open of $Y$. Since these opens form a basis of $V$, the equality is of ideal sheaves. The same ideal in the same structure sheaf defines the same closed subscheme, and $m$ is the factor of $h_V$ through it. This is the section interpretation of the already read `ker_comap_flat` call, which uses `ker_comp`, `map_bot`, `ker_fst_of_isClosedImmersion` and `ker_subschemeι` for the last identification. [Original A2 factor and calls](../sources/SOURCES.md#chapter-10-flat-base-change-scheme-theoretic-image)

## Remarks

**Quasi-compactness cannot be dropped.** Let $R=k[t]$ and let $P$ be the disjoint union of $\operatorname{Spec}(R/(t^n))$ for all integers $n\ge1$, mapping to $\operatorname{Spec}R$. The inverse image of the affine target is the whole disjoint union. Its component cover has no finite subcover. The map on global sections is $R\to\prod_{n\ge1}R/(t^n)$ with kernel $\bigcap_{n\ge1}(t^n)=0$, since a nonzero polynomial has finite order of vanishing at zero. Every closed subscheme of the affine target is given by an ideal of $R$ and a factorization through it forces that ideal into this global kernel. Hence the actual smallest closed subscheme is the whole target. Base change along $R\to R[t^{-1}]$ is flat and kills every component, giving the empty scheme. The new image has unit ideal, whereas the pullback of the old image ideal is zero. The obstruction in the infinite product is witnessed by $(1\bmod t^n)_n$. This tuple survives localization because no one power of $t$ kills it, but it maps to zero in the product of the localizations, each of which is zero. The finite-product step of Lemma 1 has failed. On the original target the point image is just the closed point $(t)$, illustrating the role of quasi-compactness in comparing the scheme-theoretic image to the point closure.

**The original map–comap call.** Keep $W,W',V,V',\pi,g,g',\pi'$ and the diagram of `MapComapFlat.lean:46–54`.
$$
\begin{array}{ccccc}
 Z(T)\times_{W'} V' &\longrightarrow& V' &\xrightarrow{\pi'}& V\\
 \downarrow &&\downarrow g' &&\downarrow g\\
 Z(T)&\xrightarrow{\iota_T}& W' &\xrightarrow{\pi}& W .
\end{array}
$$
In the original right-hand cartesian square, $\pi$ is quasi-compact and $g$ is flat. The left-hand square pulls back the original closed immersion $\iota_T$. In the already read `map_comap_flat`, vertical pasting of these pullbacks in the source's orientation gives the base change of $h=\pi\circ\iota_T$. This composite is quasi-compact and $\mathcal I_h=T.\operatorname{map}\pi$. The leftmost upper object is the closed subscheme of $V'$ defined by $T.\operatorname{comap}g'$. Its map to $V$ is the base change of $h$, via the indicated pullback isomorphism. The theorem therefore returns the equality on the given $V$
$$
(T.\operatorname{map}\pi).\operatorname{comap}g
     =(T.\operatorname{comap}g').\operatorname{map}\pi'.
$$
The wrapper `GlobalTheory.T.map_comap_eq_comap_map_of_flat` forwards this same equality.

At the call in `MapComapIdealSheafEqOfIsIsoRestrict.lean:32–36`, the slot $V$ is the original open $U$, $V'=\pi^{-1}U$, the vertical maps are the open immersions, $\pi'=\pi|_U$ and $T=\tau.\operatorname{comap}\pi$. Flatness is that of $U\hookrightarrow W$. The left side is the restriction of the original $\tau'=(\tau.\operatorname{comap}\pi).\operatorname{map}\pi$. The right side transports the restriction of $T$ through the given isomorphism $\pi|_U$. In [the cutoff section](10-map-comap-torsion-uniform-cutoff.md#lemma-2-the-image-ideal-over-the-original-isomorphism-open-lean-read), the isomorphism identifies it with $\tau|_U$ and the argument takes sections on each original affine $D(f)\subseteq U$. The cutoff uses that equality for the same $\tau$ and $\tau'$. [Declaration-by-declaration trace](../sources/SOURCES.md#chapter-10-flat-base-change-scheme-theoretic-image)

**Sources and review.** The Stacks Project Authors prove the classical scheme-theoretic image and flat base-change statements in *Morphisms of Schemes*, Lemmas 6.3 and 26.16, printed pp. 10 and 48–49 of version ed88ff78. The pinned declaration map records the new author-level local R3 reading of the image-section and flat-comparison proofs, the inherited A2 call scope, and the deeper library inputs. Same-source preliminary review of this section, actual different-source final review, Lean kernel replay and compiled reachability from `Main` are [Open]. [Printed classical statements](https://stacks.math.columbia.edu/download/morphisms.pdf#page=10) · [Pinned declarations and attribution](../sources/SOURCES.md#chapter-10-flat-base-change-scheme-theoretic-image)
