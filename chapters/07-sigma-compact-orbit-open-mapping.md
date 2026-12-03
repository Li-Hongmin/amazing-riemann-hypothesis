# Open orbit maps for sigma-compact groups

## Motivation

In [Chapter 7, Proposition 7.3u](07-chains-of-theta-lifts.md#7435-levels-in-the-unipotent-radical-and-supports-on-a-cell), a compact piece of the Bruhat cell $C_w=PwQ$ must be covered by neighborhoods in which the right factor of a cell point stays under control. The relevant map is $P\times Q\to C_w$, $(p,q)\mapsto pwq$, with $C_w$ carrying its topology from the matrix group. Surjectivity gives factors for each point. Openness gives a stronger statement: factors chosen near the identity already reach a whole neighborhood of $w$ **in the cell**. The [compact exhaustion section](07-countable-compact-exhaustions.md) supplies the countable compact cover on the group side. Here we prove the open mapping step used with that cover.

## Two orbit maps by hand

**The open Bruhat cell in $\mathrm{GL}_2$.** Let $F$ be a non-Archimedean local field, with ring of integers $\mathcal O$ and uniformizer $\varpi$. Take $P=Q=B$, the invertible upper triangular matrices, and let $w=\begin{pmatrix}0&1\\1&0\end{pmatrix}$. For $\ell=\begin{pmatrix}\alpha&\beta\\0&\delta\end{pmatrix}$ and $r=\begin{pmatrix}\epsilon&\zeta\\0&\eta\end{pmatrix}$ in $B$, multiplication gives
$$
\ell w r=\begin{pmatrix}
\beta\epsilon & \alpha\eta+\beta\zeta\\
\delta\epsilon & \delta\zeta
\end{pmatrix}.
$$
Its lower-left entry is nonzero. Conversely, for $M=\begin{pmatrix}a&b\\c&d\end{pmatrix}$ in $\mathrm{GL}_2(F)$ with $c\ne0$, put
$$
\ell(M)=\begin{pmatrix} b-ad/c & a/c\\0&1\end{pmatrix},
\qquad
r(M)=\begin{pmatrix}c&d\\0&1\end{pmatrix}.
$$
The diagonal entries $b-ad/c=-\det(M)/c$ and $c$ are nonzero. Substitution into the product gives $\ell(M)wr(M)=M$. Thus $BwB$ is the open set $c\ne0$. At $M=w$ both factors are the identity.

For $j\ge1$, let $D_j=B\cap(1+\varpi^j M_2(\mathcal O))$. The image of $D_j\times D_j$ under $(\ell,r)\mapsto \ell wr$ equals the set of $M\in\mathrm{GL}_2(F)$ with $M-w\in\varpi^j M_2(\mathcal O)$. In one direction, write $\ell=1+S$ and $r=1+T$. Then $\ell wr-w=Sw+wT+SwT$ has all entries in $\varpi^j\mathcal O$. In the other direction, $a,d\in\varpi^j\mathcal O$ and $b,c\in1+\varpi^j\mathcal O$, so $c$ is a unit, $a/c\in\varpi^j\mathcal O$ and $(b-ad/c)-1\in\varpi^j\mathcal O$. The displayed factors lie in $D_j$. For example, over $\mathbb Q_3$ the matrix $\begin{pmatrix}3&4\\4&3\end{pmatrix}$ has determinant $-7$ and lies in the first such neighborhood. Its factors have top rows $(7/4,3/4)$ and $(4,3)$, respectively, and the product has top row $(3,7/4+9/4)=(3,4)$.

Now let an open subset $E$ of $B\times B$ contain $(\ell_0,r_0)$. The $D_j$ form a neighborhood basis at $1$, so $\ell_0D_j\times D_j r_0\subset E$ for some $j$. Its image is the left and right translate by $\ell_0,r_0$ of the neighborhood just calculated. This gives a neighborhood of $\ell_0wr_0$ in the image of $E$ for every such pair. Products in $D_j$ stay congruent to $1$ modulo $\varpi^j$. Each matrix in $D_j$ has unit determinant, so its inverse is integral and is also congruent to $1$. Thus inversion preserves $D_j$, giving the same neighborhood calculation for the action with an inverse on the right. This is the small-factor calculation behind the congruence-neighborhood use of openness. The [two-ball example in §7.4.3.5](07-chains-of-theta-lifts.md#7435-levels-in-the-unipotent-radical-and-supports-on-a-cell) uses the same cell for a support-level calculation.

**A $p$-adic translation action.** Let $(\mathbb Q_p^2,+)$ act on $\mathbb Q_p$ by $(s,t)\cdot x=x+s+p^{-2}t$. The action is jointly continuous, and $(y-x,0)$ sends $x$ to $y$. The products of the compact balls in the compact exhaustion section give the group's $\sigma$-compactness. The target is locally compact Hausdorff and hence Baire. For integers $i,j$, the image at $x$ of the neighborhood
$$
(s_0+p^i\mathbb Z_p)\times(t_0+p^j\mathbb Z_p)
$$
is exactly
$$
x+s_0+p^{-2}t_0+p^{\min(i,j-2)}\mathbb Z_p.
$$
Indeed the possible increments are $p^i u+p^{j-2}v$ with $u,v\in\mathbb Z_p$. Both terms lie in the larger of the two balls, and every increment there is obtained by setting the variable for the smaller ball to zero. The resulting ball is open, and these boxes form a basis in the source. For $p=3$, $x=1/9$, $(s_0,t_0)=(1/3,3)$ and $(i,j)=(2,3)$, the image is $7/9+3\mathbb Z_3$. To hit $7/9+3u$ with $u\in\mathbb Z_3$, take $s=1/3$ and $t=3+27u$. The stabilizer at every point consists of the pairs $(-p^{-2}t,t)$, so openness here coexists with a whole line of possible lifts.

## Definitions and hypotheses

Write a continuous left action as $G\times X\to X$, $(g,x)\mapsto g\cdot x$. Thus $1\cdot x=x$ and $(gh)\cdot x=g\cdot(h\cdot x)$. Each fixed $g$ acts by a homeomorphism of $X$, since its inverse is the action of $g^{-1}$. Transitivity means that for any $x,y\in X$ some $h\in G$ satisfies $h\cdot x=y$. For $A\subset G$ write $A\cdot x=\{a\cdot x:a\in A\}$, the image under the orbit map $\phi_x(g)=g\cdot x$. An open map carries every open subset of its domain to an open subset of its specified codomain.

A neighborhood of a point contains an open set containing that point. A $\sigma$-compact space is a countable union of compact subsets. A Baire space is one in which every countable intersection of open dense subsets is dense. In a nonempty Baire space, a countable closed cover $X=\bigcup_i F_i$ has a member with nonempty interior. Indeed, if each $F_i$ had empty interior, then each complement would be open dense. Their intersection would be empty and dense in a nonempty space, a contradiction. This is the closed-cover consequence used in the proof. We also use the second Baire theorem that locally compact Hausdorff spaces are Baire. [Proof on the original cell](07-local-compactness-baire.md#the-second-baire-theorem)

The signature of Mathlib's `isOpenMap_smul_of_sigmaCompact` at line 97 has a topological group $G$, a Hausdorff Baire space $X$, a jointly continuous action and transitivity, with $\sigma$-compactness on $G$. It takes the point $x\in X$ as an argument. Thus whenever the proof starts, $X$ is nonempty. The proof works with the stated topology on $G$ and uses Hausdorffness on $X$ when it closes the compact images.

## A small closed symmetric neighborhood

**Lemma.** For every neighborhood $U$ of $1$ in a topological group there is a closed neighborhood $V$ of $1$ with $V^{-1}=V$ and $VV\subset U$.

**Proof.** By continuity of multiplication at $(1,1)$, choose an open neighborhood $O$ of $1$ with $OO\subset U$. This is obtained by intersecting the two open neighborhoods of $1$ given by continuity in the product. Choose an open neighborhood $S$ of $1$ with $SS\subset O$ in the same way, and intersect $S$ with $S^{-1}$ to make it symmetric. If $z\in\overline S$, then $zS$ is an open neighborhood of $z$ and meets $S$. Write a point in the intersection as $zs=t$ with $s,t\in S$. It follows that $z=ts^{-1}\in SS$. Thus $\overline S\subset O$. Put $V=\overline S$. Inversion is a homeomorphism, so $V^{-1}=\overline{S^{-1}}=V$. Finally $VV\subset OO\subset U$. The fixed Mathlib lemma takes a closed neighborhood inside $O$ and symmetrizes it by intersection. The closure calculation supplies that shrinking directly.

## Open mapping theorem for a transitive action

**Theorem.** Let $G$ be a $\sigma$-compact topological group and $X$ a Hausdorff Baire space with a jointly continuous transitive left $G$-action. For every $x\in X$, the map $\phi_x:G\to X$, $\phi_x(g)=g\cdot x$, is continuous, surjective and open. In particular, if $U$ is any neighborhood of $1$ in $G$, then $U\cdot x$ contains a neighborhood of $x$ in $X$.

**Proof.** Continuity is the restriction of joint continuity to $g\mapsto(g,x)$, and transitivity gives surjectivity. Fix $x$ and $U$ as in the theorem, and take $V$ from the lemma.

1. **Countably many compact slices.** Take the compact covering $G=\bigcup_{n\ge0}K_n$ and use the countable neighborhood-cover lemma with the neighborhood $gV$ of each $g$. It yields a countable set $S_0\subset G$ of centers with $G=\bigcup_{g\in S_0}gV$. For $(n,g)\in\mathbb N\times S_0$ set
   $$
   A_{n,g}=K_n\cap gV,\qquad F_{n,g}=A_{n,g}\cdot x.
   $$
   Left multiplication on $G$ is a homeomorphism, so $gV$ is closed. The intersection $A_{n,g}$ is compact as a closed subset of $K_n$. Its continuous image $F_{n,g}$ is compact in $X$ and hence closed there by Hausdorffness. The index set $\mathbb N\times S_0$ is countable, even if some of its slices are empty. For $y\in X$, choose $h$ with $y=h\cdot x$, then $n$ with $h\in K_n$ and $g\in S_0$ with $h\in gV$. This places $y$ in $F_{n,g}$ and proves coverage.
2. **An interior point in an actual image.** By Baire, for some $(n,g)$ there is a nonempty open set $O_0=\operatorname{int}_X(F_{n,g})$. We have $O_0\subset F_{n,g}\subset g\cdot(V\cdot x)$. The set $O_1=g^{-1}\cdot O_0$ is open, nonempty and contained in $V\cdot x$. The use of closed slices is what permits this last membership in the image. In closure notation, even $g^{-1}\cdot\overline{F_{n,g}}=g^{-1}\cdot F_{n,g}\subset V\cdot x$. The compactness argument provides this equality separately for every slice.
3. **Return to the specified point.** Choose $y\in O_1$ and take $v\in V$ with $y=v\cdot x$. Then $v^{-1}\cdot O_1$ is open and contains $x$. For $z\in O_1$ write $z=v_z\cdot x$ with $v_z\in V$. We have $v^{-1}\cdot z=(v^{-1}v_z)\cdot x$, with $v^{-1}v_z\in V^{-1}V=VV\subset U$. Thus $x\in v^{-1}\cdot O_1\subset U\cdot x$. This proves the identity-neighborhood statement `smul_singleton_mem_nhds_of_sigmaCompact`.
4. **Move the reference point in the domain.** Let $E\subset G$ be open and $k\in E$. The right translate $Ek^{-1}$ is a neighborhood of $1$. With the new base point $x'=k\cdot x$, we have $\phi_{x'}(hk^{-1})=\phi_x(h)$ for every $h\in G$. By the identity-neighborhood result, $(Ek^{-1})\cdot x'=\phi_x(E)$ contains an open neighborhood of $x'$. This holds for every $k\in E$, so every point of $\phi_x(E)$ is interior. The empty image is open as well.

Here the ordinary compact covering and the countable neighborhood-cover lemma are the inputs from [the compact exhaustion section](07-countable-compact-exhaustions.md). The proof needs neither local compactness of the acting group nor a base of compact open subgroups. The closed cover lives in $X$, with no finer quotient topology imposed on it.

## The original double coset and its consumers

**The $P\times Q$ action.** Let the ambient $G$ be a locally compact Hausdorff $\sigma$-compact topological group, let $P,Q$ be closed subgroups, and fix $x\in G$ such that $C=PxQ$ is locally closed. The closed-subspace and product results make $P\times Q$ $\sigma$-compact. A locally closed subset is an intersection of an open and a closed subset. With the inherited topology, $C$ is locally compact Hausdorff by the open and closed subspace results for local compactness. Thus $C$ is Baire, by the cited second Baire theorem on this very subtype.

Define $(p,q)\cdot y=pyq^{-1}$ for $y\in C$. For $y=p_0xq_0$ the result is $(pp_0)x(q_0q^{-1})\in C$. The product of acting elements $(p,q),(r,s)$ acts by $(pr)y(qs)^{-1}=p(rys^{-1})q^{-1}$, and $(1,1)$ acts as the identity. The action is continuous into $C$ since its ambient formula is continuous and its values lie in $C$ with the subspace topology. For $y_1=p_1xq_1$ and $y_2=p_2xq_2$, the element $(p_2p_1^{-1},q_2^{-1}q_1)$ sends $y_1$ to $y_2$:
$$
(p_2p_1^{-1})(p_1xq_1)(q_2^{-1}q_1)^{-1}
=p_2xq_1q_1^{-1}q_2=p_2xq_2.
$$
The theorem applies at the original $x=1x1\in C$. Its open map sends $(p,q)$ to $pxq^{-1}$. Precomposing with the homeomorphism $(p,q)\mapsto(p,q^{-1})$ gives the open map $(p,q)\mapsto pxq$ **onto $C$**. This is precisely the order of the steps in `GeometricLemmaOrbit.lean:12–73`.

**Small factors and compact lifting.** For $y\in C$ the equality $PyQ=C$ lets us use the same statement at $y$. Given ambient neighborhoods $U_P,U_Q$ of $1$, the product $(P\cap\operatorname{int}U_P)\times(Q\cap\operatorname{int}U_Q)$ is open in $P\times Q$ and contains $(1,1)$. Its image under $(p,q)\mapsto pyq$ is open in $C$ and contains $y$. By the subspace topology, it is $C\cap V_y$ for an ambient open neighborhood $V_y$ of $y$. Thus each $z\in C\cap V_y$ has a factorization $z=pyq$ with $p\in P\cap U_P$ and $q\in Q\cap U_Q$. This is `exists_nhds_inter_doubleCoset_subset`.

For a compact $K_c\subset C$, the compact lifting lemma uses that conclusion with $U_P=G$ and a compact identity neighborhood $U_Q=K_1$. Choose a finite subcover of $K_c$ by the neighborhoods $V_{c_i}$ and factor the same centers as $c_i=p_i x q_i$. Then
$$
\Lambda=\bigcup_i q_i(Q\cap K_1)\subset Q
$$
is compact because $Q$ is closed and the union is finite. For $z\in K_c\cap V_{c_i}$ the local expression $z=p c_i q$ gives $z=(pp_i)x(q_i q)$ with $q_iq\in\Lambda$. When $K_c=\varnothing$ the empty union suffices. This is the compact right-factor set of `exists_isCompact_subset_doubleCoset`.

**The support and averaging handoff.** In the original call take $P,Q$ to be the two closed block parabolics, $x=w$ the permutation matrix, and $C=PwQ$. The frame hypothesis $C=\overline C\cap Y$ with $Y$ open is the actual local-closedness witness. The original compact set is $K_c=K_0\cap\{f\ne0\}\cap\overline C$, where $K_0$ is the integral matrix group and $\{f\ne0\}$ is clopen and contained in $Y$. In particular $K_c\subset C$. Using the existing Iwasawa decomposition, if $q\in Q$ and $f(wq)\ne0$, write $wq=pk$ with $k\in K_0$. Covariance forces $f(k)\ne0$, and $k=p^{-1}wq\in C$, so the compact lift gives $k=p' w l$ with $l\in\Lambda$. Then $w(q l^{-1})w^{-1}=pp'\in P$. Thus $q\in H\Lambda$ for $H=Q\cap w^{-1}Pw$. This is the same compact fibre as in [Proposition 7.3u](07-chains-of-theta-lifts.md#7435-levels-in-the-unipotent-radical-and-supports-on-a-cell).

The root-group consumer applies that fibre to $q=um$ when $u\in N$, $m$ belongs to the Levi of $Q$, and $f(wum)\ne0$. It obtains $um=hl$ with $h\in H$ and $l\in\Lambda$. With $b=\operatorname{pr}_L(h)$ and $c=\operatorname{pr}_L(l)$, one has $bc=m$, so $u=(hb^{-1})(blm^{-1})$. The established support estimates put $hb^{-1}$ in $A=N\cap H$ and $blm^{-1}$ in $N_{e_1+e_0+e_0+e_1}$, where $e_0$ bounds $\Lambda$ and its inverses and $e_1$ bounds $m$ and its inverse. This is the `CellSupp` witness at the same $f,m,w$. In [the finite averaging argument](07-chains-of-theta-lifts.md#74328-why-compact-subgroup-averaging-needs-no-topology-on-the-representation-space), the support witnesses for $f$ and its average at $m$ enter `exists_cellSupp_pair`. The evaluation then uses one enlarged level containing both support levels and $mKm^{-1}$ for the original compact subgroup $K$ being averaged. The support estimates and the equality of the two evaluations are the existing arguments. The other direct branch of the small-factor lemma takes $U_P=U_Q$ equal to the original congruence subgroup and $y=w$ in `exists_level_near_permGL`, supplying the two restricted factors for the cell bump. [Declaration ranges](../sources/SOURCES.md#chapter-7-open-orbit-maps)

## Failure boundaries and further consequences

**Omit $\sigma$-compactness.** Give the additive group $\mathbb R$ the discrete topology and let it act by translation on $\mathbb R$ with its usual topology. This is jointly continuous because on each open slice $\{g\}\times\mathbb R$ the action is the usual continuous translation by $g$. The action is transitive, and the target is locally compact Hausdorff and Baire. Every compact subset of the discrete group is finite, by the singleton open cover, so the uncountable group is not $\sigma$-compact. The orbit map sends the open singleton $\{0\}$ to $\{x\}$, which has empty interior. This is the example identified in the Mathlib header.

**Omit Baire.** Give the additive group $\mathbb Q$ the discrete topology and let it act by translation on $\mathbb Q$ with its subspace topology from $\mathbb R$. The group is $\sigma$-compact by its countably many compact singletons, and the target is Hausdorff. The action is jointly continuous on the open slices and transitive as above. Each target singleton is closed with empty interior by density of the rationals in the real line, so their countable cover shows that the target is not Baire. Again the image of the open singleton $\{0\}$ is $\{x\}$, which is not open.

**Orbit quotients and group morphisms.** If $G_x=\{g:g\cdot x=x\}$, equality of two orbit values is equivalent to $h^{-1}g\in G_x$, or $gG_x=hG_x$. The bijection $G/G_x\to X$ from the quotient by these cosets is continuous by the quotient topology. For any open subset of $G/G_x$, its preimage in $G$ is open and the orbit map sends that preimage onto its image in $X$. The bijection is therefore open and a homeomorphism. Also, if $f:G\to H$ is a continuous surjective homomorphism into a Hausdorff Baire topological group, the action $g\cdot h=f(g)h$ is jointly continuous and transitive, and its orbit map at $1$ is $f$. This is the final corollary in the Mathlib file, whose target assumption on operations is just continuity of multiplication.

## Sources and reading scope

[Paper] I. N. Bernstein and A. V. Zelevinsky give the classical precedent for $l$-groups countable at infinity acting on $l$-spaces in §§1.5–1.6 of *Representations of the group GL(n, F), where F is a non-Archimedean local field*. Their compact-open subgroup cosets provide compact images for a Baire argument. Proposition 1.5 gives an open orbit and its open orbit map when the number of orbits is finite. Corollary 1.6 specializes to the transitive case and uses the convention $G_x\backslash G\to X$, $G_xg\mapsto g^{-1}\cdot x$. Inversion identifies this convention with the quotient above. See the English translation, *Russian Mathematical Surveys* 31(3), 1976, pp. 6–7 for these sections, and the Russian original, pp. 10–11. [English translation](https://www.uni-muenster.de/imperia/md/content/theoretische_mathematik/topologie/bernstein-zelevinsky.pdf) · [Journal DOI](https://doi.org/10.1070/RM1976v031n03ABEH001532)

[Lean, read] Sébastien Gouëzel's fixed Mathlib `OpenMapping.lean:30–122` gives the exact action hypotheses, the identity-neighborhood lemma at lines 41–89 and the open-map production at lines 97–108. The direct category call is `Topology/Baire/Lemmas.lean:204–217,249–259`. Damien Thomine's local compactness instance is consumed at `Topology/Baire/LocallyCompactRegular.lean:20–59`. The A2 call and its consumers are by Levent Alpöge with Claude, archive SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. Mathlib is fixed at `0df444a360eaa60ab8c11dca51a86af692955474`. The English proof and worked calculations are by Hongmin Li with OpenAI Codex. Local R3 records reading of the specified bodies. Lean kernel replay, compiled declaration-level reachability from `Main` and independent mathematical review of this section are open. [Fixed Mathlib proof](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/Algebra/Group/OpenMapping.lean#L30-L122) · [Source record](../sources/SOURCES.md#chapter-7-open-orbit-maps)
