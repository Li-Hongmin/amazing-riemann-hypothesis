# 18.3.46 Closed subgroups and cohomological dimension

<a id="closed-subgroup-coinduced-summand-dimension"></a>

The simple-coefficient test used here is proved in [§18.3.47](18-simple-coefficient-criterion.md#simple-coefficient-criterion-for-p-dimension).

**Motivation.** The Sylow argument compares a compact totally disconnected group $G$ with one of its closed subgroups $H$. We want to prove $\operatorname{cd}_p(H)\le \operatorname{cd}_p(G)$. The simple-coefficient test for $H$ starts with a discrete $H$-module $A$. To use the open-overgroup extension theorem, we need coefficients defined on all of $G$. The archive embeds the original $A$ as an $H$-equivariant direct summand of a particular discrete $G$-module restricted to $H$. A class can then travel through the larger coefficient and return to $A$. [Open-overgroup extension, §18.3.26](18-auditing-the-published-layer-case-studies.md#18326-extending-continuous-cohomology-from-a-closed-subgroup) · [Pro-Sylow existence, §18.3.45](18-pro-sylow-existence.md#pro-sylow-existence-finite-quotients)

## Examples

**A finite normal layer with a sign action.** [Expository] Put $p=3$, $G=S_3\times C_4$, $H=S_3\times\{0\}$ and $V=\{1\}\times\{0,2\}$, with $C_4$ written additively. Write $S_3=\langle r,t\mid r^3=t^2=1,\ trt=r^{-1}\rangle$ and $A=\mathbb F_3$ with $r^it^j$ acting by $(-1)^j$. This one-dimensional discrete module is simple. The open subgroup $HV=S_3\times\{0,2\}$ is proper, and $H\cap V=\{1\}$. A function in the $V$-fixed algebraic coinduction is determined by its values $(b_0,b_1)$ at $(1,0)$ and $(1,1)$, with
$$
f(r^it^j,k)=(-1)^j b_{[k]_2}
$$
where $[k]_2$ is the parity of $k$. Left multiplication by $H$ multiplies the value by its sign. A right $G$-translation by $(r^{i'}t^{j'},k')$ sends the pair to $((-1)^{j'}b_{[k']_2},\,(-1)^{j'}b_{[1+k']_2})$. In particular the even layer fixes the whole pair, and $H$ acts by its sign on both entries. The section sends $a$ to $(a,0)$, supported in $HV$, and evaluation returns $b_0$. Each is $H$-linear, and evaluation of the section returns $a$.

A one-cochain on the original coefficients is $c(r^it^j,0)=i\bmod 3$. For $h=(r^it^j,0)$ and $h'=(r^{i'}t^{j'},0)$ the product has $r$-exponent $i+(-1)^j i'$ modulo $3$. Thus
$$
(dc)(h,h')=(-1)^j i'-(i+(-1)^j i')+i=0.
$$
Each one-coboundary has value $ra-a=0$ at $(r,0)$, whereas $c(r,0)=1$. In the fixed coefficient, the lifted cochain is $(i,0)$ and evaluates back to $c$. Its extension to $U=HV$ is $D(r^it^j,k)=(i,0)$ for even $k$. There the action is still sign on both coordinates and the first coordinate of $dD$ is the displayed zero, while the second is identically zero. Restriction gives $(i,0)$ on $H$ and the extended class is nonzero by evaluation after restriction. In degree zero the invariants of both $A$ and $M|_H$ are zero, since $t$ acts as $-1$ and $2$ is invertible in $\mathbb F_3$.

**A closed subgroup of the $p$-adic integers.** [Expository] Take additive $G=\mathbb Z_p$, $H=p\mathbb Z_p$, $A=\mathbb F_p$ with its trivial action, and $V=p^2\mathbb Z_p$. The original $H$ is closed and open. Here $H\cap V=V$, a nontrivial subgroup which acts trivially on $A$, and $HV$ in multiplicative notation is $H+V=H$. A fixed coinduced function is constant on the $p$ cosets modulo $p$: left $H$-equivariance gives this condition, and it already implies right $V$-invariance. Identify its space with $\mathbb F_p^p$, with $e_j$ the function supported at residue $j\in\mathbb Z/p\mathbb Z$ taking value $1$ there. Translation by $x$ sends $e_j$ to $e_{j-[x]_p}$, where $[x]_p$ is reduction modulo $p$. The section is $a\mapsto ae_0$ and evaluation sends $\sum_j b_j e_j$ to $b_0$. The restriction of both actions to $H$ is trivial. In particular any choice of representative of an element of $H$ modulo $V$ gives the same section value there.

For $h=pu$ define $c(h)=[u]_p$. Division by $p$ on $H$ is unique, and this locally constant cochain is a homomorphism. For $h'=pu'$ the differential is $[u']_p-[u+u']_p+[u]_p=0$. Coboundaries in degree one vanish since the action is trivial. The lifted cochain $c(h)e_0$ is a cocycle by the same calculation and evaluates to $c$. We can take the open overgroup to be $U=H$ itself and the extending cochain to be this lift. If a cocycle $z$ on all of $G$ with these fixed coinduced coefficients extended its class, the restriction would equal $c(h)e_0$ as a cochain, since coboundaries on $H$ vanish. The cocycle identity would give $z(p)=\sum_{i=0}^{p-1} i\cdot z(1)$, where $i\cdot$ denotes translation by $i$. This sum has every coordinate equal to the sum of the coordinates of $z(1)$. It cannot be $e_0$, which has both a $0$ and a $1$ coordinate. The open-overgroup theorem permits a choice of $U$ after the class is given. In degree zero all vectors of $A$ and $M|_H$ are invariant, and $1\mapsto e_0\mapsto1$ also recovers the original nonzero degree-zero class.

## Definitions

Fix a prime $p$, a compact totally disconnected topological group $G$, and a closed subgroup $H$ with the induced topology. A discrete module is a module with open stabilizer for each vector, or equivalently with a continuous action when its underlying set has the discrete topology. The module used to start the proof is the given simple discrete $H$-module $A$ with $pA=0$. It is an abelian group with compatible $\mathbb F_p$-vector space structure. A2 uses integer representations over $\operatorname{ULift}\mathbb Z$. Simplicity tests the lattice of $H$-stable submodules. We write $ha$ for the given action. [A2, §18.3.46 sources](../sources/SOURCES.md#chapter-18-closed-subgroup-dimension-sources)

For a group $L$ and a discrete $L$-module $B$, $C^q(L,B)$ consists of locally constant inhomogeneous cochains $L^q\to B$. We use the differential and restriction of §18.3.26. Write $H^q(L,B)$ for the resulting cohomology. The extended natural number $\operatorname{cd}_p(L)$ is the least nonnegative bound $n$ beyond which the $p$-primary part of $H^q(L,B)$ vanishes for every discrete torsion module $B$, with $\top$ if no finite bound works. In degree zero the cochains form $B$ and the cocycles form $B^L$. [Continuous cochains, §18.3.26](18-auditing-the-published-layer-case-studies.md#18326-extending-continuous-cohomology-from-a-closed-subgroup) · [A2, dimension definition and criterion](../sources/SOURCES.md#chapter-18-closed-subgroup-dimension-sources)

Write $\mathcal C$ for the underlying algebraic coinduction $\operatorname{Coind}_H^G A$:
$$
\mathcal C=\{f:G\to A\mid f(hx)=h f(x)\text{ for all }h\in H,\ x\in G\},
\qquad (g\cdot f)(x)=f(xg).
$$
It has pointwise addition and scalar multiplication. Associativity gives $(g\cdot f)(hx)=h(g\cdot f)(x)$ and $g_1\cdot(g_2\cdot f)=(g_1g_2)\cdot f$. For an open normal $V\trianglelefteq G$, set $M=\mathcal C^V$, the functions satisfying $f(xv)=f(x)$ for all $x\in G,\ v\in V$. It is the original `coindFixedRep` when equipped with the restricted $G$-action below. Denote restriction of this coefficient to a subgroup $L$ by $M|_L$. [Pinned Mathlib, `Representation.coindV`, `Representation.coind` and `Rep.coind`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RepresentationTheory/Coinduced.lean#L56-L86)

## The fixed layer and its section

**Lemma (one level for the whole original coefficient).** [Lean, read] There is an open normal $V\trianglelefteq G$ with $(H\cap V)$ acting trivially on all of $A$.

**Proof.** Closedness makes $H$ compact. For a nonzero $a_0\in A$, the open stabilizer of $a_0$ has finite index, by compactness and its open coset cover. Thus $Ha_0$ is finite. Its $\mathbb F_p$-span is finite, $H$-stable and contains $a_0$, so simplicity makes it all of $A$. If the coefficient is zero, it is already finite. This is the $pA=0$ case of the finite stable submodule supply.

For each $a\in A$ choose an open normal $W_a\trianglelefteq H$ in its stabilizer. The inherited open normal neighborhood basis applies to the compact totally disconnected $H$. Take $W_0=\bigcap_{a\in A}W_a$, which is open normal and fixes all of $A$. By the induced topology there is an ambient open identity neighborhood $O$ with $O\cap H=W_0$. The open normal neighborhood basis in $G$ gives $V\subseteq O$. Then $H\cap V\le W_0\le W_a$ for every $a$. These are the choices $W$, $W_0$, $V$ and `hfix` in the dimension proof. [A2, `Subgroup.lean:57–76,255–267` and direct supplies](../sources/SOURCES.md#chapter-18-closed-subgroup-dimension-sources) · [Normal neighborhood basis, §18.3.45](18-pro-sylow-existence.md#pro-sylow-existence-finite-quotients) · [Common levels for discrete actions, §15.4.3.21](15-discrete-action-common-normal-level.md)

**Lemma (the splitting at this level).** [Lean, read] For this same $V$, the module $M$ is a discrete $G$-representation with $pM=0$. There are $H$-linear maps
$$
A\xrightarrow{j}M|_H\xrightarrow{e}A,\qquad e\circ j=\operatorname{id}_A.
$$

**Proof.** The submodule $M$ is stable under $G$ by normality: for $g\in G$ and $v\in V$,
$$
(g\cdot f)(xv)=f(xvg)=f(xg(g^{-1}vg))=f(xg)=(g\cdot f)(x).
$$
Here $g^{-1}vg\in V$ and $f\in M$. This is the action used by `coindFixed_le_comap` and `coindFixedRep`. Each stabilizer in $G$ contains $V$, and any subgroup containing an open subgroup is open as a union of its cosets. This proves discreteness of $M$ and, by intersecting stabilizers with a subgroup, of every $M|_L$. Pointwise multiplication by $p$ is zero because $pA=0$. In the compact case $G/V$ is finite and the functions of $M$ factor through it, so this $M$ is finite as well. Its discreteness follows directly from its open stabilizers.

For evaluation put $e(f)=f(1)$. It is linear by pointwise operations and $e(h\cdot f)=f(h)=h f(1)$ by left equivariance. This is `coindFixedEval` with domain $M|_H$.

For the section put $D=H\vee V=HV$, using normality of $V$. For each $x\in D$ choose $s(x)\in H$ with $s(x)^{-1}x\in V$, as in `supSection`. Let $\pi:G\to G/V$ be the quotient. If $h_1,h_2\in H$ have the same image then $h_1^{-1}h_2\in H\cap V$, so $h_2a=h_1((h_1^{-1}h_2)a)=h_1a$. This is `rho_eq_of_inv_mul_mem`. Thus the function
$$
j(a)(x)=
\begin{cases}
s(x)a & x\in HV,\\
0 & x\notin HV
\end{cases}
$$
is independent of the representative used to evaluate it. This is `summandFun` on the original $A$. Membership in $D$ is unchanged by left or right multiplication by $H$ and by right multiplication by $V$, since these groups lie in $D$. On $D$ we have the following three checks.

- For $h\in H$, $\pi(s(hx))=\pi(hs(x))$, so $j(a)(hx)=h j(a)(x)$. This gives the left equivariance required for membership in $\mathcal C$. Off $D$ both sides are zero.
- For $h\in H$, $\pi(s(xh))=\pi(s(x)h)$, so $j(a)(xh)=s(x)(ha)=j(ha)(x)$. This checks that $h\cdot j(a)=j(ha)$ for the right-translation action. Off $D$ both sides are zero. The quotient calculation here uses normality of $V$: if $x=s(x)v$, then $xh=s(x)h(h^{-1}vh)$.
- For $v\in V$, $\pi(s(xv))=\pi(s(x))$, so $j(a)(xv)=j(a)(x)$. Both sides vanish off $D$. This puts $j(a)$ in the same fixed layer $M$.

For each $x$ the value is linear in $a$, since it is given by one representation operator on $D$ and by zero off $D$. These facts give `summandMap` as a map into $M|_H$. Finally $s(1)\in H\cap V$ and acts as the identity. Thus $e(j(a))=j(a)(1)=a$, the equation `summandMap_comp_coindFixedEval`. Explicitly, any $f\in M|_H$ equals $j(e(f))+(f-j(e(f)))$, with the second term in $\ker(e)$. If an element $j(a)$ lies in $\ker(e)$ then $a=0$. This exhibits the direct sum as $H$-modules. [A2, `Subgroup.lean:82–239` and `Closed.lean:50–61`](../sources/SOURCES.md#chapter-18-closed-subgroup-dimension-sources)

**Passage to cochains.** Postcomposition by an $H$-linear map of discrete coefficients preserves locally constant cochains and commutes with the differential. Linearity passes through the signed faces, and equivariance passes through the first action term. Applied to $j$ and $e$, it gives $e_*j_*=\operatorname{id}$ already on cochains and therefore on $H^q(H,A)$. In degree $0$ this is the same identity on $A^H$: both maps preserve invariant vectors because they commute with $H$. In the archive the order is `summandMap ≫ coindFixedEval`, applying the section first and evaluation second. [A2, `ContinuousCochains/Functoriality.lean:17–51,76–86`](../sources/SOURCES.md#chapter-18-closed-subgroup-dimension-sources)

## The dimension bound

**Theorem 18.3.46.** [Lean, read] Under the above hypotheses,
$$
\operatorname{cd}_p(H)\le\operatorname{cd}_p(G).
$$

**Proof.** If $\operatorname{cd}_p(G)=\top$, the inequality is immediate in the extended naturals. Otherwise write $\operatorname{cd}_p(G)=n$ for $n\in\mathbb N$. The simple-coefficient criterion `cdp_le_iff_forall_simple` on the compact group $H$ reduces the claim to $H^{n+1}(H,A)=0$ for every discrete simple $H$-module $A$ killed by $p$. Fix one such $A$ and construct $V,M,j,e$ as above.

Fix any $y\in H^{n+1}(H,M|_H)$. The open-overgroup extension theorem `exists_cohomologyResLE_eq` gives an open $U\le G$ containing this $H$ and a class $y'\in H^{n+1}(U,M|_U)$ with $\operatorname{res}_H^U(y')=y$. The coefficient on both sides is the restriction of the same $M$, and the restriction map uses the identity on its underlying values. The overgroup is chosen for $y$ and may use a further normal subgroup in the extension theorem.

By `cdp_openSubgroup_le` the very same $U$ has $\operatorname{cd}_p(U)\le \operatorname{cd}_p(G)=n$. The coefficient $M|_U$ is discrete and killed by $p$, so `subsingleton_cohomology_of_cdp_le` gives $H^{n+1}(U,M|_U)=0$, using $n<n+1$. In particular $y'=0$ and $y=\operatorname{res}_H^U(0)=0$. This proves vanishing for all classes on $H$ with the fixed larger coefficient. For any $x\in H^{n+1}(H,A)$, we have $j_*(x)=0$ by that vanishing, hence $x=e_*j_*(x)=0$. The simple-coefficient criterion concludes the desired finite bound. If $n=0$, the dimension test uses degree $1$ throughout, while the coefficient splitting still holds separately in degree $0$. [A2, `Subgroup.lean:247–299`](../sources/SOURCES.md#chapter-18-closed-subgroup-dimension-sources) · [Open-overgroup theorem, §18.3.26](18-auditing-the-published-layer-case-studies.md#18326-extending-continuous-cohomology-from-a-closed-subgroup)

## Remarks and boundaries

**The same pro-Sylow subgroup.** [Lean, read] Let $P$ be the closed pro-$p$ Sylow subgroup constructed in §18.3.45. With $H=P$, the theorem gives $\operatorname{cd}_p(P)\le\operatorname{cd}_p(G)$ from closedness. The named input `cdp_le_cdp_closedSubgroup` uses closedness and $\operatorname{ofNat}(p)\nmid\operatorname{superIndex}(P)$ to give $\operatorname{cd}_p(G)\le\operatorname{cd}_p(P)$ on the same subgroup. Antisymmetry gives `cdp_closedSubgroup_eq`, and applying it to the two fields of `IsProSylow` gives `cdp_eq_of_isProSylow`. In `DimensionSylow.lean:62–70` and `FiniteVanishing/Vanishing.lean:135–145` it is this equality on the already chosen $P$ that transports the dimension test. Pro-$p$ is used in the subsequent trivial-coefficient criterion. The class-extension calls there use their original ambient coefficients, respectively the given $\ell$-element module and the local roots of unity. The auxiliary $M$ above is internal to the dimension inequality. [Pro-Sylow existence and consumer details, §18.3.45](18-pro-sylow-existence.md#pro-sylow-existence-finite-quotients) · [A2 call sites](../sources/SOURCES.md#chapter-18-closed-subgroup-dimension-sources)

**The fixed layer and the coefficient condition.** [Expository] In the algebraic coinduction for $G=\mathbb Z_p$, $H=\{0\}$ and $A=\mathbb F_p$, the function that is $1$ at $0$ and $0$ elsewhere has stabilizer $\{0\}$. That subgroup is non-open. Taking an open $V$-fixed layer is what supplies discreteness for the entire chosen coefficient. Also, if $f\in M$ then $f(h)=f(1)$ for $h\in H\cap V$ by right invariance, while $f(h)=h f(1)$ by left equivariance. Thus the image of evaluation is contained in $A^{H\cap V}$. For the finite sign example, taking $V_{\mathrm{bad}}=S_3\times\{0,2\}$ makes $A^{H\cap V_{\mathrm{bad}}}=0$, since $t$ acts by $-1$ in $\mathbb F_3$. Evaluation is zero there and cannot split onto the original $A$.

**Where closedness enters.** [Expository] Closedness permits the compactness inference at `Subgroup.lean:255` and the call to `exists_cohomologyResLE_eq` at line 282. The algebra of the section only requires the displayed $V$ and its coefficient condition. To see the loss of uniform cochain control without closedness, put $H=\mathbb Z$ with its induced topology in $G=\mathbb Z_p$ and take $\alpha\in\mathbb Z_p\setminus\mathbb Z$. The degree-one cochain $c(h)=v_p(h-\alpha)\bmod 2$ with values in the discrete trivial module $\mathbb F_2$ is locally constant: for a given $h$, variation by $p^{v_p(h-\alpha)+1}\mathbb Z_p$ leaves the valuation unchanged. For any $k\ge0$, take integers $h,h'$ in the nonempty open sets specified by $v_p(h-\alpha)=k$ and $v_p(h'-\alpha)=k+1$. Such integers exist by density. They are congruent modulo $p^k$ but their values differ. Thus no single open normal level controls this cochain, since every such level contains some $p^k\mathbb Z_p$. This tests the compactness step for cochains. The example makes no assertion about failure for a cohomology class or about cohomological dimensions.

**Where ambient compactness enters.** [Expository] The refinement from the intrinsic $W_0$ to an ambient open normal $V$ can fail. Let $K=\mathbb F_2((t))$ with its $t$-adic topology, $G=K\rtimes\mathbb Z$ with $\mathbb Z$ discrete acting on the additive $K$ by multiplication by $t^m$ for $m\in\mathbb Z$, and $H=K\times\{0\}$. The product topology gives a totally disconnected topological group, with $H$ closed and open. The projection to the infinite discrete $\mathbb Z$ shows $G$ is noncompact. On the simple module $A=\mathbb F_3$, let $h\in H$ act by $(-1)^{[t^0]h}$, using its coefficient of $t^0$ in $\mathbb F_2$. The coefficient functional is additive and continuous, since its kernel contains $t\mathbb F_2[[t]]$. Yet any ambient open normal $V$ contains $t^k\mathbb F_2[[t]]$ in $H$ for some $k$ by openness. Conjugation by $(0,m)$ gives all $t^{k+m}\mathbb F_2[[t]]$ inside $V$, whose union is $H$. Hence $H\cap V=H$ acts nontrivially, and no such $V$ allows this evaluation to split onto $A$. This is failure of the original fixed-layer construction under the reduced assumptions.

**Classical reference and status.** [Paper] Neukirch, Schmidt and Wingberg, *Cohomology of Number Fields*, 2nd ed., electronic v2.3, (3.3.1)–(3.3.2), printed pp. 172–173, give the dimension definition and simple-coefficient criterion. Proposition (3.3.5), p. 174, proves closed-subgroup monotonicity using Shapiro with continuous induced coefficients. Corollary (3.3.6), p. 174, gives the Sylow equality. Their Shapiro lemma (1.6.4), p. 62, uses the locally constant induced module. The proof here follows A2's fixed layer, explicit section and open-overgroup argument. The proof-body reading is local author-level R3. Same-source preliminary review, actual independent review, pinned kernel replay and compiled reachability from `Main` are [Open]. [NSW, PDF pp. 186–188](https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/NSW2.3.PDF#page=186) · [NSW, PDF p. 76](https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/NSW2.3.PDF#page=76) · [Fixed sources and credits](../sources/SOURCES.md#chapter-18-closed-subgroup-dimension-sources)
