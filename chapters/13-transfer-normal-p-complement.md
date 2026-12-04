# 13.4.53 The transfer homomorphism and Burnside's normal $p$-complement theorem

## Motivation

The finite-group background of `P16` repeatedly needs to split a finite group along a prime. [§13.4.46](13-abelian-hall-complements.md) and [§13.4.48](13-schur-zassenhaus-existence.md) start from a normal Hall subgroup and produce a complement to it. This section goes in the opposite direction. The given subgroup is a Sylow $p$-subgroup $P$, and the conclusion is a normal subgroup $K$ with $G=KP$ and $K\cap P=\{1\}$, a *normal $p$-complement*. The hypothesis is that $P$ is central in its normalizer. The tool is the transfer homomorphism $V\colon G\to P$, a product of coset-representative corrections. Its restriction to $P$ turns out to be the power map $u\mapsto u^{[G:P]}$, which is a bijection of $P$ because $p$ does not divide the exponent. The kernel is then the required complement.

The pinned Mathlib file `Mathlib/GroupTheory/Transfer.lean` contains this theorem as `MonoidHom.ker_transferSylow_isComplement'`, and we read it together with its suppliers. The A2 archive does not call that theorem. It calls the transfer homomorphism itself, with the power formula `transfer_eq_pow`, inside a central-extension argument for $\mathrm{SL}_2(\mathbb Z/p^a)$. Both the Mathlib theorem and the archive call are recorded at the end. The transfer of class field theory and the Harish–Chandra transfer of [§13.4.7](13-greens-theorem-and-the-literature-layer.md#1347-parabolic-induction-and-the-virtual-character-subtraction) are different objects and are not used here.

## Worked examples

Permutations are composed from right to left, as in [§13.4.48](13-schur-zassenhaus-existence.md). The transversal convention used throughout is fixed in the next subsection; the examples anticipate it.

**$S_3$ at $p=2$.** Take $P=\{1,(12)\}$. The normalizer $N_{S_3}(P)$ contains $P$ and has order $2$ or $6$; it is not $S_3$ because $(123)(12)(132)=(23)\notin P$. So $N_{S_3}(P)=P$, which is abelian, and $P\subseteq Z(N_{S_3}(P))$. The index is $[S_3:P]=3$. The left cosets of $P$ are
$$
C_0=P=\{1,(12)\},\qquad C_1=(13)P=\{(13),(123)\},\qquad C_2=(23)P=\{(23),(132)\},
$$
because $(13)(12)=(123)$ and $(23)(12)=(132)$. Use the representatives $t_0=1$, $t_1=(13)$, $t_2=(23)$.

For $g=(123)$: $g t_0=(123)\in C_1$ and $t_1^{-1}gt_0=(13)(123)=(12)$; $gt_1=(123)(13)=(23)\in C_2$ and $t_2^{-1}gt_1=1$; $gt_2=(123)(23)=(12)\in C_0$ and $t_0^{-1}gt_2=(12)$. The product of the three corrections is $(12)\cdot 1\cdot(12)=1$. Thus $V((123))=1$.

For $g=(12)$: $gt_0=(12)\in C_0$ with correction $(12)$; $gt_1=(12)(13)=(132)\in C_2$ with correction $(23)(132)=(12)$; $gt_2=(12)(23)=(123)\in C_1$ with correction $(13)(123)=(12)$. The product is $(12)^3=(12)$. Thus $V((12))=(12)=(12)^{[S_3:P]}$.

Since $V$ will be a homomorphism onto $P$, the kernel has order $3$. It is $A_3=\{1,(123),(132)\}$, the normal $2$-complement: $A_3\cap P=\{1\}$ and $A_3P=S_3$.

**$A_4$ at $p=3$.** Take $P=\langle(123)\rangle$, of order $3$ and index $4$. The group $A_4$ has four Sylow $3$-subgroups, one for each fixed point, so $[A_4:N_{A_4}(P)]=4$ and $N_{A_4}(P)=P$. Again $P\subseteq Z(N_{A_4}(P))$. The Klein four-group
$$
V_4=\{1,\ a=(12)(34),\ b=(13)(24),\ c=(14)(23)\}
$$
meets $P$ trivially and has four elements, so it is a left transversal of $P$: the cosets are $P,aP,bP,cP$. Let $u=(123)$. Then $u\cdot 1=u\in P$ with correction $u$. Next $ua=(123)(12)(34)=(134)$, and $(134)=c\,(123)$, so $ua\in cP$ with correction $c^{-1}ua=(123)$. Similarly $ub=(243)=a\,(123)$ and $uc=(142)=b\,(123)$. The four corrections are all equal to $(123)$, and $V(u)=(123)^4=(123)=u^{[A_4:P]}$. The coset permutation of $u$ has the fixed point $P$ and the $3$-cycle $aP\mapsto cP\mapsto bP\mapsto aP$.

For $a=(12)(34)$: $a\cdot1=a$, $a\cdot a=1$, $ab=c$, $ac=b$, each landing exactly on a representative, so all corrections are $1$ and $V(a)=1$. The same holds for $b$ and $c$. Hence $V_4\subseteq\ker V$, and since $\ker V$ has order $4$, $\ker V=V_4$. As a check of the homomorphism property, $(124)=c\,(132)$, so $V((124))=V(c)V((132))=(132)$.

**$S_3$ at $p=3$, where the hypothesis fails.** Now $P=A_3$ is normal, $N_{S_3}(P)=S_3$, and $Z(S_3)=\{1\}$, so $P\not\subseteq Z(N_{S_3}(P))$. The transfer is still defined. With the transversal $\{1,(12)\}$ and $u=(123)$, both cosets are fixed by $u$. The corrections are $u$ itself and $(12)^{-1}(123)(12)=(132)$. Their product is $1$. So $V(u)=1$, whereas $u^{[S_3:P]}=u^2=(132)$. The step that fails is the fusion step below: $(12)^{-1}u(12)$ lies in $P$ but differs from $u$. On $(12)$ the two cosets are swapped and $V((12))=1^{-1}(12)^2\cdot1=1$. The transfer is trivial, its kernel is all of $S_3$, and indeed $S_3$ has no normal subgroup of order $2$, so no normal $3$-complement exists.

**$P=\{1\}$.** If $p$ does not divide $|G|$, the Sylow $p$-subgroup is trivial, the hypothesis holds, the transfer is the trivial homomorphism, and $K=G$ is the normal $p$-complement. The theorem below includes this case.

These calculations, including the transversal independence and homomorphism checks for every element, are replayed by the certificate recorded in the [sources](../sources/SOURCES.md#ch13-transfer-sources).

## Definitions

Let $G$ be a finite group, $H\le G$ a subgroup of index $n=[G:H]$, and $A$ an abelian group with a homomorphism $\varphi\colon H\to A$. We use **left cosets** $gH$ and the action of $G$ on $G/H$ by left multiplication. A **left transversal** is a set $T=\{t_1,\dots,t_n\}$ containing exactly one element of each left coset.

For $g\in G$ and each $i$, the element $gt_i$ lies in exactly one coset $t_{\sigma_g(i)}H$. Define
$$
h_i(g)=t_{\sigma_g(i)}^{-1}\,g\,t_i\in H .
$$
The map $\sigma_g$ is a permutation of $\{1,\dots,n\}$ because left multiplication by $g$ permutes the cosets.

**Definition (transfer).** The transfer of $G$ to $A$ through $\varphi$ is
$$
V(g)=V_{\varphi}(g)=\prod_{i=1}^{n}\varphi\bigl(h_i(g)\bigr)=\prod_{i=1}^n\varphi\bigl(t_{\sigma_g(i)}^{-1}gt_i\bigr)\in A .
$$
The order of the factors is irrelevant since $A$ is abelian. When $H$ itself is abelian we take $A=H$ and $\varphi=\mathrm{id}$ and write $V\colon G\to H$.

The inverse sits on the *representative of the target coset*. If one instead uses right cosets $Hg$ and a right transversal, then $t_ig=h_i'(g)\,t_{\tau_g(i)}$ with $h_i'(g)=t_ig\,t_{\tau_g(i)}^{-1}$, and the inverse sits on the right. Mixing the two conventions, for instance writing $t_{\sigma(i)}gt_i^{-1}$, does not produce an element of $H$ in general. All statements below are for the left convention. In the pinned Mathlib file the definition is `MonoidHom.transfer`, built from the difference `Subgroup.leftTransversals.diff ϕ T (g • T)`, a product over $q\in G/H$ of $\varphi(\alpha(q)^{-1}\beta(q))$ where $\alpha(q)$ is the representative of $q$ in $T$ and $\beta(q)$ the representative of $q$ in $g\cdot T$. Writing $q=gt_iH$ gives $\beta(q)=gt_i$ and $\alpha(q)=t_{\sigma_g(i)}$, so the factor is $\varphi(t_{\sigma_g(i)}^{-1}gt_i)$, the same as above.

For a prime $p$, a **normal $p$-complement** of $G$ is a normal subgroup $K$ with $G=KP$, $K\cap P=\{1\}$ and $p\nmid|K|$ for a Sylow $p$-subgroup $P$. Equivalently, $K$ is a normal subgroup whose order is the $p'$-part $|G|/|P|$ of $|G|$.

## Lemmas

**Lemma 1 (independence of the transversal).** $V_\varphi(g)$ does not depend on the choice of the left transversal.

*Proof.* Let $T'=\{t_1',\dots,t_n'\}$ be a second transversal indexed so that $t_i'H=t_iH$, so $t_i'=t_ik_i$ with $k_i\in H$. Then $gt_i'=gt_ik_i=t_{\sigma_g(i)}h_i(g)k_i=t'_{\sigma_g(i)}\bigl(k_{\sigma_g(i)}^{-1}h_i(g)k_i\bigr)$, and the coset of $gt_i'$ is the same as that of $gt_i$, so the permutation is unchanged and the new corrections are $h_i'(g)=k_{\sigma_g(i)}^{-1}h_i(g)k_i$. Applying $\varphi$ and multiplying in the abelian group $A$,
$$
\prod_i\varphi(h_i'(g))=\Bigl(\prod_i\varphi(k_{\sigma_g(i)})\Bigr)^{-1}\Bigl(\prod_i\varphi(h_i(g))\Bigr)\Bigl(\prod_i\varphi(k_i)\Bigr)=\prod_i\varphi(h_i(g)),
$$
because $\sigma_g$ is a permutation, so $\prod_i\varphi(k_{\sigma_g(i)})=\prod_i\varphi(k_i)$. $\square$

**Lemma 2 (homomorphism).** $V_\varphi(gg')=V_\varphi(g)V_\varphi(g')$ for all $g,g'\in G$.

*Proof.* For each $i$, $g't_i=t_{\sigma_{g'}(i)}h_i(g')$ and then $g\,t_{\sigma_{g'}(i)}=t_{\sigma_g(\sigma_{g'}(i))}h_{\sigma_{g'}(i)}(g)$. Hence
$$
gg't_i=t_{\sigma_g\sigma_{g'}(i)}\;h_{\sigma_{g'}(i)}(g)\,h_i(g'),
$$
so $\sigma_{gg'}=\sigma_g\sigma_{g'}$ and $h_i(gg')=h_{\sigma_{g'}(i)}(g)h_i(g')$. Applying $\varphi$ and taking the product over $i$, the first factors run over $h_j(g)$ for $j=\sigma_{g'}(i)$, which is a reindexing, so $V_\varphi(gg')=V_\varphi(g)V_\varphi(g')$. $\square$

**Lemma 3 (evaluation along the orbits).** Fix $g\in G$ and let $\langle g\rangle$ act on $G/H$ by left multiplication. Let $O_1,\dots,O_r$ be the orbits, with $|O_j|=m_j$, so $\sum_j m_j=n$, and choose a coset $s_jH\in O_j$ for each $j$. Then $s_j^{-1}g^{m_j}s_j\in H$ and
$$
V_\varphi(g)=\prod_{j=1}^r\varphi\bigl(s_j^{-1}g^{m_j}s_j\bigr).
$$

*Proof.* The orbit $O_j$ is $\{s_jH,\ gs_jH,\dots,g^{m_j-1}s_jH\}$ with these $m_j$ cosets distinct and $g^{m_j}s_jH=s_jH$, since $m_j$ is the length of the cycle of $s_jH$ under the permutation induced by $g$. In particular $s_j^{-1}g^{m_j}s_j\in H$. By Lemma 1 we may compute $V_\varphi(g)$ with the transversal consisting of the elements $g^ks_j$ for $1\le j\le r$ and $0\le k<m_j$. For $k<m_j-1$, the element $g\cdot g^ks_j=g^{k+1}s_j$ is itself a representative, so its correction is $1$. For $k=m_j-1$, the element $g\cdot g^{m_j-1}s_j=g^{m_j}s_j$ lies in the coset of $s_j$ and its correction is $s_j^{-1}g^{m_j}s_j$. Multiplying the nontrivial corrections over $j$ gives the formula. $\square$

Each $m_j$ divides the order of $g$, and $m_j=1$ exactly when $gs_jH=s_jH$, that is, $s_j^{-1}gs_j\in H$. For the examples above, $(123)$ on the three cosets of $\{1,(12)\}$ has one orbit of length $3$ and $V((123))=1^{-1}(123)^3\cdot1=1$; the element $(12)$ has orbits of lengths $1$ and $2$ and $V((12))=(12)\cdot(13)^{-1}(12)^2(13)=(12)$. In $A_4$ the element $(123)$ has orbits of lengths $1$ and $3$ and $V((123))=(123)\cdot a^{-1}(123)^3a=(123)$.

**Lemma 4 (abelian Sylow subgroup).** Let $P$ be a Sylow $p$-subgroup of $G$ with $P\subseteq Z(N_G(P))$. Then $P$ is abelian, and $N_G(P)=C_G(P)$.

*Proof.* $P\le N_G(P)$ and every element of $P$ commutes with every element of $N_G(P)$, in particular with every element of $P$. The inclusion $C_G(P)\le N_G(P)$ always holds, and the hypothesis says that $N_G(P)$ centralizes $P$. $\square$

**Lemma 5 (control of fusion).** Let $P$ be a Sylow $p$-subgroup of $G$ with $P\subseteq Z(N_G(P))$. If $x\in P$, $g\in G$ and $g^{-1}xg\in P$, then there is $n\in N_G(P)$ with $g^{-1}xg=n^{-1}xn$, and consequently $g^{-1}xg=x$.

*Proof.* Put $y=g^{-1}xg\in P$ and $C=C_G(x)$. Since $P$ is abelian by Lemma 4, $P\le C_G(x)=C$. Also $gPg^{-1}\le C$: for $z\in P$, $z$ commutes with $y$, so $gzg^{-1}$ commutes with $gyg^{-1}=x$. Both $P$ and $gPg^{-1}$ have order $|P|$, the full power of $p$ dividing $|G|$, hence also the full power of $p$ dividing $|C|$. They are Sylow $p$-subgroups of $C$. Sylow's conjugacy theorem *in the group $C$* gives $c\in C$ with $c\,(gPg^{-1})\,c^{-1}=P$. Put $n=cg$. Then $nPn^{-1}=P$, so $n\in N_G(P)$, and
$$
n^{-1}xn=g^{-1}c^{-1}xcg=g^{-1}xg,
$$
because $c$ commutes with $x$. Finally $n\in N_G(P)$ centralizes $P\ni x$ by hypothesis, so $n^{-1}xn=x$. $\square$

The conjugacy theorem is invoked only inside the centralizer $C_G(x)$, where both subgroups are known to lie. It is not assumed that every $G$-conjugation between elements of $P$ is realized by $N_G(P)$; that is the conclusion. The $S_3$ example at $p=3$ shows the conclusion can fail when $P$ is not central in its normalizer: there $(12)$ normalizes $P=A_3$ and conjugates $(123)$ to $(132)$.

**Lemma 6 (coprime power maps).** Let $P$ be a finite abelian $p$-group and $n$ an integer with $p\nmid n$. Then $u\mapsto u^n$ is an automorphism of $P$.

*Proof.* It is a homomorphism because $P$ is abelian. If $u^n=1$ then the order of $u$ divides both $n$ and $|P|$, which are coprime, so $u=1$. An injective self-map of a finite set is bijective. $\square$

## The main theorem

**Theorem (Burnside).** Let $G$ be a finite group, $p$ a prime, and $P$ a Sylow $p$-subgroup with $P\subseteq Z(N_G(P))$. Then $K=\ker V$, for the transfer $V\colon G\to P$, is a normal $p$-complement: $K\trianglelefteq G$, $G=KP$, $K\cap P=\{1\}$, and $p\nmid|K|$. Moreover $V(u)=u^{[G:P]}$ for $u\in P$, $V$ is surjective, and $G/K\cong P$.

*Proof.* By Lemma 4, $P$ is abelian, so the transfer $V\colon G\to P$ with $\varphi=\mathrm{id}_P$ is defined, is independent of the transversal (Lemma 1), and is a homomorphism (Lemma 2). Write $n=[G:P]$.

*Restriction to $P$.* Let $u\in P$. Apply Lemma 3 with $H=P$ and $g=u$: $V(u)=\prod_j s_j^{-1}u^{m_j}s_j$ where $s_j^{-1}u^{m_j}s_j\in P$. Each $u^{m_j}$ lies in $P$ and is conjugated by $s_j$ into $P$, so Lemma 5 gives $s_j^{-1}u^{m_j}s_j=u^{m_j}$. Hence
$$
V(u)=\prod_j u^{m_j}=u^{\sum_j m_j}=u^{n}.
$$

*Surjectivity.* Since $P$ is a Sylow subgroup, $p\nmid n$. By Lemma 6, the restriction $V|_P\colon u\mapsto u^n$ is an automorphism of $P$. In particular $V(G)\supseteq V(P)=P$, so $V$ is surjective, and $\ker V\cap P=\ker(V|_P)=\{1\}$.

*The kernel.* $K=\ker V$ is normal, and $G/K\cong V(G)=P$, so $|K|=|G|/|P|=n$ and $p\nmid|K|$. The product set $KP$ is a subgroup since $K$ is normal, and $|KP|=|K||P|/|K\cap P|=|G|$, so $KP=G$. $\square$

**Corollary 1 (uniqueness and characterization).** Under the hypotheses of the theorem, $K$ is the set of elements of $G$ whose order is prime to $p$. In particular the normal $p$-complement is unique.

*Proof.* If $g$ has order prime to $p$, then $V(g)\in P$ has order dividing both that order and $|P|$, so $V(g)=1$ and $g\in K$. Conversely every element of $K$ has order dividing $|K|$, which is prime to $p$. Any normal $p$-complement $K'$ has order $n$ prime to $p$, so $K'\subseteq K$, and equality follows from $|K'|=|K|$. $\square$

**Corollary 2 (cyclic Sylow subgroup for the smallest prime).** Let $p$ be the smallest prime dividing $|G|$ and suppose a Sylow $p$-subgroup $P$ is cyclic. Then $P\subseteq Z(N_G(P))$, so $G$ has a normal $p$-complement.

*Proof.* Write $|P|=p^k$ with $k\ge1$ (if $k=0$ there is nothing to prove). Conjugation gives a homomorphism $N_G(P)\to\mathrm{Aut}(P)$ with kernel $C_G(P)$, so $[N_G(P):C_G(P)]$ divides $|\mathrm{Aut}(P)|=|(\mathbb Z/p^k)^\times|=p^{k-1}(p-1)$. On the other hand $P\le C_G(P)$ because $P$ is abelian, so $[N_G(P):C_G(P)]$ divides $[N_G(P):P]$, which divides $[G:P]$ and is prime to $p$. Hence $[N_G(P):C_G(P)]$ divides $p-1$. It also divides $|G|$, whose prime factors are all $\ge p$, while the prime factors of $p-1$ are all $<p$. So $[N_G(P):C_G(P)]=1$ and $N_G(P)=C_G(P)$, which is the hypothesis of the theorem. $\square$

For example, a group of order $2m$ with $m$ odd has a Sylow $2$-subgroup of order $2$, cyclic, and $2$ is the smallest prime; so it has a normal subgroup of order $m$. For $S_3$ this is $A_3$ and for the dihedral group of order $10$ it is the rotation subgroup; both are covered by the recorded certificate. More generally, a group whose order is squarefree and whose Sylow subgroup for the smallest prime is cyclic has a normal complement for that prime.

## Remarks

**The role of the hypothesis.** The three places where $P\subseteq Z(N_G(P))$ enters are Lemma 4 (so that the target of $V$ is abelian and $\varphi=\mathrm{id}$ is allowed), the inclusion $P\le C_G(x)$ in Lemma 5 (abelian $P$), and the last line of Lemma 5 (the normalizer centralizes $x$). Without the last line one still gets $g^{-1}xg=n^{-1}xn$ for some $n\in N_G(P)$ whenever $P$ is an abelian Sylow subgroup; this is Burnside's fusion lemma for abelian Sylow subgroups. The transfer is defined for every subgroup of finite index and every abelian target, with no hypothesis at all.

**Comparison with the Hall complements of §§13.4.46, 13.4.48, 13.4.51.** There the hypothesis is a normal Hall subgroup $N$ and the conclusion is some complement $H$ (abelian $N$ in §13.4.46 by averaging a factor set, general $N$ in §13.4.48 by induction, with conjugacy of complements for solvable $N$ in §13.4.51); complements need not be normal or unique, as the three transpositions of $S_3$ show. Here the hypothesis is a condition on a Sylow subgroup $P$, which is a Hall subgroup but not normal in general, and the conclusion is the *normal* subgroup $K$, unique by Corollary 1. Once $K$ exists, $P$ is a complement to the normal Hall subgroup $K$, so §13.4.48 applied to $K$ recovers a complement, but §13.4.48 cannot produce $K$ itself. Neither statement is a special case of the other.

**What the archive uses.** The A2 archive does not call Burnside's theorem. In the central-extension lemma for $\mathrm{SL}_2(\mathbb Z/p^{a})$ at `Sl2CentralExtensionCommutatorSq.lean:20–57`, a finite-index abelian subgroup $A$ of a group $E$ is built as the preimage of a cyclic subgroup, and for a central element $x$ of $E$ lying in the commutator subgroup, the pinned `MonoidHom.transfer_eq_pow` gives $V(x)=x^{[E:A]}$ while `Abelianization.commutator_subset_ker` gives $V(x)=1$; hence $x^{[E:A]}=1$. The fusion hypothesis of `transfer_eq_pow` is discharged there directly because $x$ is central, not through Lemma 5. This is the transfer argument of Lemma 3 with $H=A$ and all corrections already central. The lemma feeds `sq_eq_one_of_mem_ker_commutator_central_ext_sl` and, through `ExistsHomToKernelSqCentralExtensionSlTwoZMod.lean:240`, the coprime-level class-invariant descent at `ClassInvariantDescentCoprimeLevelModPow.lean:277`.

**Statement fidelity of the pinned theorem.** The Mathlib theorem `MonoidHom.ker_transferSylow_isComplement'` takes `P : Sylow p G` and `hP : normalizer P ≤ centralizer (P : Set G)`, with `[Fact p.Prime]`, `[Finite (Sylow p G)]` and `[P.FiniteIndex]`, and returns `IsComplement' (transferSylow P hP).ker P`, that is, $(k,u)\mapsto ku$ is a bijection $K\times P\to G$. The hypothesis `hP` is exactly $N_G(P)\le C_G(P)$, which is equivalent to $P\subseteq Z(N_G(P))$ as in Lemma 4. The companion `not_dvd_card_ker_transferSylow` gives $p\nmid|K|$, and normality is automatic for a kernel. `transferSylow_eq_pow` is the restriction formula $V(u)=u^{[G:P]}$, proved from `transfer_eq_pow` and the fusion lemma `Sylow.conj_eq_normalizer_conj_of_mem`, whose body conjugates inside `centralizer (zpowers x)` exactly as in Lemma 5. The bijectivity of the power map is `IsPGroup.powEquiv'`. The orbit formula of Lemma 3 is `transfer_eq_prod_quotient_orbitRel_zpowers_quot`, whose transversal `transferTransversal` consists of the elements $g^k s_j$ above. All of these bodies were read; the prose proofs here are our own and follow Burnside's original argument rather than the formal one. The theorem is therefore **[Lean, read]** for the statement and its proof chain, with the hand calculations as **[Expository]** certificates. [Declaration-level mapping](../sources/SOURCES.md#ch13-transfer-sources)

**History.** Burnside proved the theorem in the second edition of *Theory of Groups of Finite Order* (1911), §243, Theorem II, using a monomial representation; the fusion step cites his §123. The transfer map is attributed to Schur (1902) and was rediscovered by Artin (1929); its name *Verlagerung* is due to Hasse. The infinite groups of class field theory and the Harish–Chandra transfer of parabolic induction share the name only.
