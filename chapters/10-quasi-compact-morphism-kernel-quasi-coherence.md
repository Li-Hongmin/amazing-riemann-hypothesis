# 10.4.12.13 Quasi-coherence of the original kernel {#quasi-compact-morphism-kernel-quasi-coherence}

## Motivation [Expository]

In [§10.4.12.12](10-flat-base-change-scheme-theoretic-image.md#flat-base-change-scheme-theoretic-image), the original morphism $h:X\to Y$ factors through its scheme-theoretic image. On an affine open $U=\operatorname{Spec}R$ in $Y$, the proof uses the ring $R$ modulo the kernel of the actual pullback of sections to $h^{-1}U$. To give these quotients one scheme structure, the kernels must agree with localization. The inverse image of $U$ can be nonaffine, so the affine localization formula applies directly only on its affine charts. The required fact is that a numerator which vanishes above $D(s)$ is killed on all of $h^{-1}U$ by one power of the pullback of $s$.

## Two calculations [Expository]

**A closed immersion with a surviving nilpotent.** Let $k$ be a field, $R=k[t,\epsilon]/(\epsilon^3)$ and $B=R/(\epsilon^2)$. Let $f:\operatorname{Spec}B\hookrightarrow\operatorname{Spec}R$ be the quotient immersion. A section of $R$ has a unique expression $a+b\epsilon+c\epsilon^2$ with $a,b,c\in k[t]$. The section map drops the last coefficient. Its kernel is $k[t]\epsilon^2=(\epsilon^2)$.

Take any $s=p+q\epsilon+r\epsilon^2$ in $R$. Both on the target and on the source, a prime contains $s$ exactly when it contains $p$, since it contains $\epsilon$. If $p=0$, both basic opens are empty and the section rings and kernel are zero. If $p\ne0$, inverting $p$ makes $s$ a unit by the finite geometric series for $1+(q\epsilon+r\epsilon^2)/p$. Inverting $s$ makes $p$ a unit by the same argument applied to $p=s-(q\epsilon+r\epsilon^2)$. Thus the rings and map on the two original basic opens are
$$
k[t,p^{-1}][\epsilon]/(\epsilon^3)
 \longrightarrow k[t,p^{-1}][\epsilon]/(\epsilon^2).
$$
Coefficient comparison now gives the kernel $k[t,p^{-1}]\epsilon^2=(\epsilon^2)R_s$. This includes constant nonzero $p$. For $p\ne0$, the class of $\epsilon$ in the source section ring is nonzero with square zero. The quotient by the actual kernel retains that class. Every target affine open in this example is a basic open: the underlying space is $\operatorname{Spec}k[t]$, where any proper closed subset is cut out by a polynomial. The formulas therefore compute all the affine kernel values.

**A nonaffine inverse image and two different killing powers.** Set $A=k[t,z]$, $B_1=A/(tz)$ and $B_2=A/(t^2z)$. Glue $X_1=\operatorname{Spec}B_1$ and $X_2=\operatorname{Spec}B_2$ along their opens $D(t)$ by the identity of $k[t,t^{-1}]$, their common section ring there. The quotient maps from $A$ agree after restriction to the overlap, so they define one morphism $f:X=X_1\cup X_2\to Y=\operatorname{Spec}A$. Over any principal open of $Y$ its preimage is covered by the two principal opens in the charts given by the image of the defining section. Each of those is affine. Every quasi-compact open of $Y$ is covered by finitely many principal opens, which proves $f$ is quasi-compact.

The global section ring of $X$ consists of pairs $(b_1,b_2)$ agreeing after inverting $t$. To evaluate at the two origins $(t,z)$, set $z=0$ in each $b_i$ and then set $t=0$. The polynomials obtained by setting $z=0$ agree in $k[t,t^{-1}]$, hence in $k[t]$. Every global section therefore has equal values at the two origins. They are distinct because neither belongs to the gluing open. If $X$ were affine, the two points would give distinct prime ideals of its global section ring. Their evaluation kernels coincide, so $X$ is nonaffine.

The section map on $Y$ sends $a$ to its pair of residue classes. Its kernel is
$$
(tz)\cap(t^2z)=(t^2z)
$$
by the inclusion of the second ideal in the first. Above $D(t)\subset Y$ the two chart opens coincide with the overlap, and the actual section map is $A_t\to k[t,t^{-1}]$, given by $z\mapsto0$. Its kernel is $(z)$, exactly $(t^2z)A_t$. For the numerator $z$ the least killing power of $t$ is $1$ in $B_1$ and $2$ in $B_2$. Indeed $z\notin(tz)$ and $tz\notin(t^2z)$ in $A$, and each displayed relation supplies the corresponding vanishing. In the global section ring of $X$, $tz$ still has a nonzero second component and $t^2z$ has both components zero. Thus $z/t^m=(t^2z)/t^{m+2}$ gives an original kernel numerator for every $m\ge0$.

## Definitions and basic-open facts

For a morphism of schemes $f:X\to Y$ and an open $V\subseteq Y$, write
$$
 f^\#_V:\Gamma(V,\mathcal O_Y)\longrightarrow\Gamma(f^{-1}V,\mathcal O_X),
 \qquad K_f(V)=\ker f^\#_V .
$$
The pointwise kernels form an ideal subsheaf $K_f=\ker(\mathcal O_Y\to f_*\mathcal O_X)$. In fact naturality restricts its sections, and a glued section of $\mathcal O_Y$ belongs to the kernel when its image vanishes on the preimages of the covering opens. Quasi-compactness of $f$ means that the inverse image of every quasi-compact open is quasi-compact, in the finite-subcover sense.

For a section $t$ over an open $P$ of a scheme, let $D_P(t)$ be the open where its germs are units. For $P_i\subseteq P$, write $t_i=t|_{P_i}$. Then $D_{P_i}(t_i)=P_i\cap D_P(t)$. A scheme morphism induces local maps of stalks, which preserve and reflect units. Consequently $f^{-1}D_U(s)=D_{f^{-1}U}(f^\#_U(s))$. If $U=\operatorname{Spec}R$, the restriction $R\to\Gamma(D_U(s),\mathcal O_Y)$ is $R\to R_s$. For an ideal $J\subseteq R$ its extension $JR_s$ is the image of $J_s$ inside $R_s$.

## Lemma. A common killing power on a quasi-compact open

Let $P$ be a quasi-compact open subscheme of any scheme, and let $x,t\in\Gamma(P,\mathcal O_P)$. If $x|_{D_P(t)}=0$, there exists $N\ge0$ such that $t^N x=0$ in $\Gamma(P,\mathcal O_P)$.

**Proof.** Choose a finite cover of $P$ by affine opens $P_i$ contained in $P$, using the affine basis and quasi-compactness. Write $x_i=x|_{P_i}$ and $t_i=t|_{P_i}$. By transitivity of restriction, $x_i$ is zero on $D_{P_i}(t_i)=P_i\cap D_P(t)$. The affine section map there is localization at $t_i$. The localization equality with zero gives some $n_i\ge0$ with $t_i^{n_i}x_i=0$. Put $N=\max(\{0\}\cup\{n_i\}_i)$. For each $i$, multiply by $t_i^{N-n_i}$ to obtain $t_i^N x_i=0$. The two global sections $t^N x$ and $0$ agree on the cover, hence agree by sheaf uniqueness. The empty cover of the empty scheme is included, with $N=0$. $\square$

## Theorem. The original kernel is quasi-coherent

Let $f:X\to Y$ be quasi-compact. For every affine open $U=\operatorname{Spec}R$ of $Y$ and all $s\in R$, the restriction of sections induces the canonical identification
$$
 K_f(U)_s \ \xrightarrow{\ \sim\ }\ K_f(D_U(s))
 \qquad\text{as ideals inside }R_s .
$$
Consequently the original kernel sheaf $K_f$ is quasi-coherent and agrees with the largest quasi-coherent ideal subsheaf contained in it.

**Proof.** Set $P=f^{-1}U$, $D=D_U(s)$ and $t=f^\#_U(s)$. The two paths from $R$ to $\Gamma(f^{-1}D,\mathcal O_X)$ are the same by naturality. In symbols, with $\rho_Y$ and $\rho_X$ the restrictions on the target and source,
$$
 f^\#_D\circ\rho_Y=\rho_X\circ f^\#_U .
$$
Thus the image of every $a\in K_f(U)$ in $R_s$ is killed by $f^\#_D$. Since the latter is a ring map, the extended ideal $K_f(U)R_s$ lies in $K_f(D)$.

Conversely let $a/s^m\in K_f(D)$, where $a\in R$ and $m\ge0$. Multiplying by the image of $s^m$ gives $f^\#_D(a/1)=0$. By the same square, the section $x=f^\#_U(a)$ restricts to zero on $f^{-1}D=D_P(t)$. The original $P$ is quasi-compact because $U$ is affine and $f$ is quasi-compact. The lemma gives $t^N x=0$ on $P$ for some $N\ge0$. Multiplicativity gives
$$
 f^\#_U(s^Na)=t^Nx=0 .
$$
Therefore $s^Na$ belongs to the original ideal $K_f(U)$ and $a/s^m=(s^Na)/s^{m+N}$ lies in its extension to $R_s$. The argument includes zero divisors and nilpotent $s$. The exponent is chosen for the specified numerator, and can depend on it. The affine localization rules used here are the usual fraction and ideal extension rules. [Localization and exactness](12-galois-representations-and-local-langlands.md#why-localization-preserves-short-exact-sequences)

To pass to sheaves, write $J=K_f(U)$. On the principal-open basis of $U$, the associated module sheaf $\widetilde J$ has sections $J_s$, embedded in $R_s$ by exactness of localization. The identifications just proved are those embeddings. They commute with further restrictions since both sheaves restrict inside $\mathcal O_U$. They give $\widetilde J\simeq K_f|_U$ as ideal subsheaves, since isomorphisms on a basis induce an isomorphism of sheaves. This holds for each affine $U$, proving quasi-coherence. The raw kernel is now itself a candidate for the largest quasi-coherent ideal inside it, and that largest ideal is bounded above by it. The two inclusions give equality. $\square$

## Remarks

**The two constructions in the fixed source.** In Mathlib, `Scheme.Hom.ker` sends the family of affine section kernels to `IdealSheafData.ofIdeals`. This takes the supremum of the compatible families lying below it. Suprema are formed on affine components, since extension of ideals along a basic-open restriction preserves suprema. For quasi-compact $f$, `ker_apply` builds an `IdealSheafData` directly from the raw affine kernels: its compatibility field records the two inclusions in the theorem. The support field is the prescribed intersection of zero loci. Applying `ofIdeals_ideal` to that very family gives back the same data and yields equality on each original $U$. In the compact-open lemma, the fixed proof passes from chartwise exponents to a finite supremum, then checks the restrictions of that single power before using sheaf uniqueness. [Declaration map and pinned lines](../sources/SOURCES.md#chapter-10-quasi-compact-morphism-kernel-quasi-coherence)

**If quasi-compactness is deleted.** Use the same $R=k[t]$, $P=\coprod_{n\ge1}\operatorname{Spec}(R/(t^n))$ and map $f:P\to\operatorname{Spec}R$ from the [boundary example in §10.4.12.12](10-flat-base-change-scheme-theoretic-image.md#remarks). On the original $Y=\operatorname{Spec}R$, that computation gives $K_f(Y)=0$. On the open $D_Y(t)$ in the same $Y$, the preimage is empty and the section map is $R_t\to0$, so $K_f(D_Y(t))=R_t$. The localization of the original kernel is zero, strictly smaller than $R_t$. Any quasi-coherent ideal contained in the raw kernel has zero sections on $Y$ and hence is zero on the affine target. Thus the general `f.ker` is zero on both opens, while the raw kernel has unit ideal on $D_Y(t)$. The earlier tuple $(1\bmod t^n)_n$ is $f^\#_Y(1)$ itself. It restricts to zero above $D_Y(t)$, yet every proposed exponent $N$ leaves a nonzero component $t^N\bmod t^{N+1}$. This gives the failure at the precise common-power step.

**The original image immersion and section injection.** Apply the theorem to the same quasi-compact $f$ and write $I=f.\mathrm{ker}$ for the Mathlib ideal data. Let $i:Z\hookrightarrow Y$ be `f.imageι`, the closed immersion defined by $I$, and $q:X\to Z$ be `f.toImage`, with $i\circ q=f$. On the original affine $U=\operatorname{Spec}R$, the open $U_Z=i^{-1}U$ has section ring identified with $R/I(U)$ by `subschemeObjIso`, and $q^{-1}U_Z=f^{-1}U$. Under this identification the section arrows are
$$
 R \xrightarrow{\text{quotient}} R/I(U)
   \xrightarrow{q^\#_{U_Z}} \Gamma(f^{-1}U,\mathcal O_X).
$$
Their composite is $f^\#_U$. The first arrow is surjective, so the second is exactly the quotient lift used in `toImage_app`. A class $a+I(U)$ lies in its kernel precisely when $a\in K_f(U)=I(U)$, hence the second arrow is injective. This is the original `toImage_app_injective`, on the inverse image of the original $U$ under the same $i$. The factor $q$ is quasi-compact by cancellation through the closed immersion, as in the predecessor. Applying `ker_apply` again, now to $q$ on the affine opens $U_Z$, converts those injections into the zero ideal there. These opens cover $Z$, so $q.\mathrm{ker}=0$. These are the two uses in `MapComapFlat.lean:18–20`: line 18 evaluates the kernel of $q$, while line 20 invokes the injection whose proof evaluates the kernel of $f$. [Fixed Mathlib and A2 calls](../sources/SOURCES.md#chapter-10-quasi-compact-morphism-kernel-quasi-coherence)

**Return to the map–comap cutoff.** In `ker_comap_flat` of the same file, take $f=h$ and let $g:V\to Y$ be the given flat map. The original $q=h.\mathrm{toImage}$ is the dominant arrow pulled back along $V\times_Y Z\to Z$ in [§10.4.12.12](10-flat-base-change-scheme-theoretic-image.md#flat-base-change-scheme-theoretic-image). That section supplies the equality between the pullback of the same $I$ and the kernel of the original projection $V\times_Y X\to V$. In `map_comap_flat`, the input $h$ is $\pi\circ\iota_T$ with $\iota_T:Z(T)\hookrightarrow W'$. Its $I$ is $T.\operatorname{map}\pi$. The other kernel is $(T.\operatorname{comap}g').\operatorname{map}\pi'$ via the original pasted square. In the cutoff application, $T=\tau.\operatorname{comap}\pi$, $g$ is the inclusion of the original isomorphism open $U_0\subseteq W$, $g'$ includes $\pi^{-1}U_0$, and $\pi'$ is the restricted isomorphism. The existing restriction argument returns the equality on the original $D(b)\subseteq U_0$, where $b$ is the section of the cutoff ideal called `f` in `MapComapInfSupPowEq.lean:23–39`. That equality is the input to the denominator step and the Artin–Rees cutoff of [§10.4.12.11](10-map-comap-torsion-uniform-cutoff.md#map-comap-torsion-uniform-cutoff). [A2 declaration map](../sources/SOURCES.md#chapter-10-quasi-compact-morphism-kernel-quasi-coherence)

**Classical reference and reading status.** The Stacks Project Authors prove the quasi-coherence statement in *Morphisms of Schemes*, Lemma 6.3(1), printed p. 10. Their proof uses a finite disjoint union of affine charts and takes the kernel into its quasi-coherent direct image. The proof above follows the uniform-power construction in the fixed Mathlib by Andrew Yang. The mathematical proof and examples here are classical exposition. Author-level local R3 [Lean, read] applies to the two kernel constructions, the uniform-power bodies and the specified quotient and consumer connections in the declaration map. This section's formal replay, compiled reachability from `Main`, mathematical review and peer review are [Open]. [Stacks 01R8](https://stacks.math.columbia.edu/tag/01R8) · [Printed p. 10](https://stacks.math.columbia.edu/download/morphisms.pdf#page=10) · [Source and status record](../sources/SOURCES.md#chapter-10-quasi-compact-morphism-kernel-quasi-coherence)
