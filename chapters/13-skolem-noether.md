# 13.4.55 The Skolem–Noether theorem for central simple algebras

[The local matrix chapter](10-local-matrix-algebra-innerness.md) proves that every unital endomorphism of $M_n(R)$ over a commutative local ring $R$ is conjugation by an invertible matrix. [The field argument of §10.4.7.9](10-congruence-modules-to-sha.md#10479-full-cocycle-span-in-the-residually-nonisomorphic-branch) treats matrix units over a field. Both arguments use matrix units, so both require the algebra to be a matrix algebra from the outset. The archive's Brauer layer also conjugates inside algebras that carry no chosen matrix units: crossed products, the generic matrix algebra behind reduced norms, and division algebras. Its tool is the classical Skolem–Noether theorem. This companion proves that theorem for finite-dimensional algebras over a field, following the route of the pinned Lean file. Each module-theoretic lemma it consumes is proved here. The two chapters cited above are used only for comparison. Nothing here gives a new proof of their local statements, and nothing here bears on RH.

## Two calculations first

**Quaternions.** Let $\mathbb H$ be the real algebra with basis $1,i,j,k$ and
$$
i^2=j^2=k^2=-1,\qquad ij=-ji=k,\qquad jk=-kj=i,\qquad ki=-ik=j .
$$
Put $u=1+k$. Since $(1+k)(1-k)=1-k^2=2$, the inverse is $u^{-1}=\tfrac12(1-k)$. Then
$$
ui=i+ki=i+j,\qquad (i+j)(1-k)=i-ik+j-jk=i+j+j-i=2j,
$$
so $uiu^{-1}=j$. In the same way $uj=j+kj=j-i$ and $(j-i)(1-k)=j-i-i-j=-2i$, so $uju^{-1}=-i$. Finally $u$ commutes with $k$, so $uku^{-1}=k$. The automorphism $\sigma(x)=uxu^{-1}$ is the quarter turn $i\mapsto j$, $j\mapsto -i$ about the $k$-axis. Conversely, suppose we are only told that $\sigma$ is the real-linear map with $1\mapsto1$, $i\mapsto j$, $j\mapsto-i$, $k\mapsto k$. It respects the defining relations, since $\sigma(i)^2=j^2=-1$, $\sigma(j)^2=(-i)^2=-1$ and $\sigma(i)\sigma(j)=j(-i)=k=\sigma(k)$. The theorem below says that such an automorphism must be conjugation by some unit, and the proof will produce one. [Expository]

**A field inside $2\times2$ matrices.** Let $K=\mathbb Q$, $A=M_2(\mathbb Q)$ and $B=\mathbb Q(\sqrt2)$. The matrices
$$
F=\begin{pmatrix}0&2\\1&0\end{pmatrix},\qquad
G=\begin{pmatrix}1&1\\1&-1\end{pmatrix}
$$
both satisfy $F^2=G^2=2I$. Hence $f(a+b\sqrt2)=aI+bF$ and $g(a+b\sqrt2)=aI+bG$ are two unital $\mathbb Q$-algebra embeddings $B\to A$. Take
$$
U=\begin{pmatrix}1&1\\0&1\end{pmatrix},\qquad
UF=\begin{pmatrix}1&2\\1&0\end{pmatrix}=GU .
$$
Thus $G=UFU^{-1}$. Both $g$ and $\beta\mapsto Uf(\beta)U^{-1}$ are linear and agree on $1$ and $\sqrt2$, so $g(\beta)=Uf(\beta)U^{-1}$ for every $\beta\in B$. The full solution space of $WF=GW$ consists of
$$
W=\begin{pmatrix}p&p+r\\r&p-r\end{pmatrix},\qquad \det W=p^2-2pr-r^2=(p-r)^2-2r^2 .
$$
Since $\sqrt2$ is irrational, $\det W=0$ forces $p=r=0$. Every nonzero intertwiner here is invertible. This is a special feature: if $B=\mathbb Q$ and $f=g$ is the unique unital map, every matrix intertwines, including the noninvertible $E_{11}$. The proof must therefore produce an isomorphism, not merely a nonzero intertwiner. [Expository]

## Definitions

Throughout, $K$ is a field. A **$K$-algebra** is an associative ring $A$ with $1$ together with a ring map $K\to A$ whose image lies in the center; it is finite-dimensional if $\dim_K A<\infty$. Algebra maps are $K$-linear, multiplicative and unital. A ring is **simple** if it is nonzero and its only two-sided ideals are $0$ and itself. A $K$-algebra $A$ is **central** if its center is $K\cdot1$. A **finite-dimensional central simple $K$-algebra** is all three.

For a $K$-algebra $B$, the **opposite algebra** $B^{\mathrm{op}}$ is the same vector space, with elements written $b^{\circ}$ and product $b^{\circ}c^{\circ}=(cb)^{\circ}$.

For $K$-algebras $A$ and $C$, the tensor product $A\otimes_K C$ is a $K$-algebra with $(a\otimes c)(a'\otimes c')=aa'\otimes cc'$. If $(c_\iota)$ is a $K$-basis of $C$, every $x\in A\otimes_K C$ has a unique expansion $x=\sum_\iota x_\iota\otimes c_\iota$ with finitely many nonzero $x_\iota\in A$. We call $x_\iota$ the **coefficients** of $x$ and $\operatorname{supp}x=\{\iota:x_\iota\ne0\}$ its **support**.

A module $M$ over a $K$-algebra $R$ is a $K$-vector space through $K\to R$; "finite-dimensional" refers to $\dim_K M$. It is **simple** if it is nonzero and has no submodules other than $0$ and $M$.

## Lemmas

**Lemma 1 (opposites and kernels).** (a) $B$ is simple if and only if $B^{\mathrm{op}}$ is simple. (b) A unital ring map $h\colon B\to A$ from a simple ring to a nonzero ring is injective.

*Proof.* (a) A subset $I$ is a two-sided ideal of $B$ if and only if $I^{\circ}$ is one of $B^{\mathrm{op}}$, since the two conditions $bI\subseteq I$ and $Ib\subseteq I$ trade places. (b) The kernel is a two-sided ideal, and it does not contain $1$ because $h(1)=1\ne0$. So it is $0$. $\square$

**Lemma 2 (coefficients under multiplication by $A\otimes1$).** For $a\in A$ and $x\in A\otimes_K C$, the coefficients of $(a\otimes1)x$ are $ax_\iota$ and those of $x(a\otimes1)$ are $x_\iota a$. Consequently neither product has larger support than $x$.

*Proof.* $(a\otimes1)\sum_\iota x_\iota\otimes c_\iota=\sum_\iota ax_\iota\otimes c_\iota$, and the expansion is unique. The other side is identical. $\square$

**Lemma 3 (the commutant of $A\otimes1$).** Let $A$ be central. If $x\in A\otimes_K C$ commutes with every $a\otimes1$, then $x=1\otimes c$ for some $c\in C$.

*Proof.* By Lemma 2 and uniqueness of coefficients, $ax_\iota=x_\iota a$ for all $a$ and $\iota$. Centrality gives $x_\iota=k_\iota\cdot1$ with $k_\iota\in K$. Then $x=\sum_\iota k_\iota1\otimes c_\iota=1\otimes\sum_\iota k_\iota c_\iota$. $\square$

**Proposition 4 (simplicity of the tensor product).** If $A$ is central simple and $C$ is simple, then $A\otimes_K C$ is simple.

*Proof.* The algebra is nonzero, since $A$ and $C$ are nonzero vector spaces. Let $I\ne0$ be a two-sided ideal. Among the nonzero elements of $I$, choose $x$ with support of the smallest size $n\ge1$, and fix $\iota_0\in\operatorname{supp}x$.

*Step 1: normalize one coefficient.* Let $J$ be the set of coefficients $y_{\iota_0}$ of elements $y\in I$ with $\operatorname{supp}y\subseteq\operatorname{supp}x$. Sums and negatives of such $y$ stay in $I$ with support inside $\operatorname{supp}x$. By Lemma 2, $(a\otimes1)y$ and $y(a\otimes1)$ do as well, and their $\iota_0$-coefficients are $ay_{\iota_0}$ and $y_{\iota_0}a$. So $J$ is a two-sided ideal of $A$. It contains $x_{\iota_0}\ne0$, so $J=A$ by simplicity. Choose $y\in I$ with $\operatorname{supp}y\subseteq\operatorname{supp}x$ and $y_{\iota_0}=1$. Then $y\ne0$, and minimality forces $\operatorname{supp}y=\operatorname{supp}x$.

*Step 2: commutators are shorter.* For $a\in A$ put $z=(a\otimes1)y-y(a\otimes1)\in I$. By Lemma 2 its coefficients are $ay_\iota-y_\iota a$. The coefficient at $\iota_0$ is $a-a=0$, and every coefficient outside $\operatorname{supp}y$ is $0$. Thus $z$ has support of size at most $n-1$, so $z=0$ by minimality. Hence $y$ commutes with all of $A\otimes1$, and Lemma 3 gives $y=1\otimes c$ with $c\ne0$.

*Step 3: descend to $C$.* The set $J'=\{c'\in C: 1\otimes c'\in I\}$ is a two-sided ideal of $C$, because $(1\otimes d)(1\otimes c')(1\otimes d')=1\otimes dc'd'$. It contains $c\ne0$, so $J'=C$ by simplicity. Thus $1\otimes1\in I$ and $I$ is everything. $\square$

**Corollary 5.** Let $A$ be finite-dimensional central simple and $B$ finite-dimensional simple. Then $R=A\otimes_K B^{\mathrm{op}}$ is a simple $K$-algebra of dimension $\dim_K A\cdot\dim_K B$.

*Proof.* Lemma 1(a) and Proposition 4 with $C=B^{\mathrm{op}}$. The dimension is that of a tensor product of vector spaces. $\square$

**Proposition 6 (modules over a finite-dimensional simple algebra).** Let $R$ be a finite-dimensional simple $K$-algebra. There is a simple left $R$-module $L$ with $\dim_K L\ge1$ such that every finite-dimensional left $R$-module $M$ is isomorphic to $L^{m}$ for some $m\ge0$. Then $\dim_K M=m\dim_K L$. In particular, two finite-dimensional $R$-modules of the same $K$-dimension are isomorphic.

*Proof.* *A simple module.* Nonzero left ideals exist, for instance $R$. Let $L$ be one of smallest $K$-dimension. Submodules of $L$ are left ideals contained in $L$, so $L$ is a simple module.

*Copies of $L$ cover $R$.* For $r\in R$, the map $\rho_r\colon L\to R$, $l\mapsto lr$, is a homomorphism of left modules. Its kernel is a submodule of $L$, hence $0$ or $L$. So $Lr$ is either $0$ or isomorphic to $L$. The $K$-span $LR$ of all products $lr$ is a left ideal, and it is closed under right multiplication. It is therefore a two-sided ideal. It contains $L=L\cdot1\ne0$, so $LR=R$ by simplicity. Write $1=\sum_{t=1}^{s}l_tr_t$. For any $r$ we get $r=r\cdot1=\sum_t(rl_t)r_t\in\sum_tLr_t$, so $R=Lr_1+\cdots+Lr_s$.

*Copies of $L$ cover $M$.* Let $m_1,\dots,m_q$ be a $K$-basis of $M$. Each $m\in M$ is $\sum_j c_jm_j=\sum_j(c_j1_R)m_j$, so $M=\sum_jRm_j=\sum_{t,j}Lr_tm_j$. The map $l\mapsto lr_tm_j$ is a module homomorphism out of the simple module $L$. Its image $Lr_tm_j$ is therefore $0$ or isomorphic to $L$. Discard the zero ones and call the rest $N_1,\dots,N_p$.

*From a sum to a direct sum.* Put $P_0=0$. For $\nu=1,\dots,p$ let $P_\nu=P_{\nu-1}+N_\nu$ if $N_\nu\cap P_{\nu-1}=0$, and $P_\nu=P_{\nu-1}$ otherwise. The intersection is a submodule of the simple module $N_\nu$, so in the second case $N_\nu\subseteq P_{\nu-1}$. At the end every $N_\nu$ lies in $P_p$, so $P_p=M$. Each summand added meets the previous sum in $0$, so $M$ is the internal direct sum of the chosen $N_\nu$. If $m$ of them were chosen, then $M\cong L^m$ and $\dim_KM=m\dim_KL$.

*Comparison.* If $\dim_KM=\dim_KM'$ and $M\cong L^m$, $M'\cong L^{m'}$, then $m\dim_KL=m'\dim_KL$. Since $\dim_KL\ge1$, $m=m'$, and $M\cong L^m\cong M'$. $\square$

The proof uses only the fact that kernels and images of maps between simple modules are $0$ or everything. It does not use the division algebra $\operatorname{End}_R(L)$ or the matrix form of $R$ from Wedderburn's theorem.

**Definition 7 (twisted modules).** Let $A,B$ be $K$-algebras and $h\colon B\to A$ an algebra map. Write $A_h$ for the vector space $A$ with
$$
(a\otimes b^{\circ})\cdot x=a\,x\,h(b)\qquad(a,x\in A,\ b\in B).
$$

**Lemma 8.** This formula defines a left $A\otimes_KB^{\mathrm{op}}$-module structure on $A_h$, and $K$ acts by ordinary scalar multiplication.

*Proof.* For fixed $(a,b)$ the map $x\mapsto axh(b)$ is $K$-linear, and it depends $K$-bilinearly on $(a,b)$. So it extends linearly to a map $A\otimes_KB^{\mathrm{op}}\to\operatorname{End}_K(A)$. On pure tensors,
$$
\bigl((a\otimes b^{\circ})(a'\otimes b'^{\circ})\bigr)\cdot x=(aa'\otimes(b'b)^{\circ})\cdot x=aa'x\,h(b')h(b)=(a\otimes b^{\circ})\cdot\bigl((a'\otimes b'^{\circ})\cdot x\bigr).
$$
Both sides are bilinear in the two factors, so multiplicativity holds for all elements. The identity $1\otimes1^{\circ}$ acts as $x\mapsto x$, and $c\otimes1^{\circ}$ acts as multiplication by $c\in K$. $\square$

**Lemma 9 (homomorphisms are right multiplications).** Let $f,g\colon B\to A$ be algebra maps and $\varphi\colon A_f\to A_g$ a homomorphism of $A\otimes_KB^{\mathrm{op}}$-modules. Put $w=\varphi(1)$. Then
$$
\varphi(x)=xw\quad(x\in A),\qquad f(b)\,w=w\,g(b)\quad(b\in B).
$$
Conversely, every $w$ with $f(b)w=wg(b)$ for all $b$ defines such a homomorphism $x\mapsto xw$.

*Proof.* In $A_f$ we have $x=(x\otimes1^{\circ})\cdot1$. Hence $\varphi(x)=(x\otimes1^{\circ})\cdot\varphi(1)$, computed in $A_g$, which is $xwg(1)=xw$. Next $f(b)=(1\otimes b^{\circ})\cdot1$ in $A_f$, so $\varphi(f(b))=(1\otimes b^{\circ})\cdot w=wg(b)$. The first formula also gives $\varphi(f(b))=f(b)w$. Conversely, if $f(b)w=wg(b)$, then $axf(b)w=axwg(b)$. This says that $x\mapsto xw$ carries the action of $a\otimes b^{\circ}$ on $A_f$ to its action on $A_g$. $\square$

## The theorem

**Theorem 10 (Skolem–Noether).** Let $A$ be a finite-dimensional central simple $K$-algebra, $B$ a finite-dimensional simple $K$-algebra, and $f,g\colon B\to A$ unital $K$-algebra maps. There is $u\in A^{\times}$ with
$$
g(b)=u\,f(b)\,u^{-1}\qquad\text{for all }b\in B.
$$

*Proof.* Let $R=A\otimes_KB^{\mathrm{op}}$. By Corollary 5 it is a finite-dimensional simple $K$-algebra. By Lemma 8, $A_f$ and $A_g$ are $R$-modules, and both have $K$-dimension $\dim_KA$. Proposition 6 gives an isomorphism $\varphi\colon A_f\to A_g$ with inverse $\psi\colon A_g\to A_f$.

Put $w=\varphi(1)$ and $v=\psi(1)$. Lemma 9, applied to $\varphi$ and to $\psi$ with the roles of $f$ and $g$ exchanged, gives
$$
\varphi(x)=xw,\qquad \psi(y)=yv,\qquad f(b)w=wg(b).
$$
Then $1=\psi(\varphi(1))=wv$ and $1=\varphi(\psi(1))=vw$. So $w$ is a unit with $w^{-1}=v$. Multiplying $f(b)w=wg(b)$ on the left by $v$ gives
$$
g(b)=v\,f(b)\,w=v\,f(b)\,v^{-1}.
$$
The theorem holds with $u=v=\psi(1)$. $\square$

**Corollary 11 (automorphisms are inner).** Every $K$-algebra endomorphism $\sigma$ of a finite-dimensional central simple $K$-algebra $A$ has the form $\sigma(x)=uxu^{-1}$ with $u\in A^{\times}$. In particular, $\sigma$ is an automorphism, and every $K$-algebra automorphism of $A$ is inner.

*Proof.* Apply Theorem 10 with $B=A$, which is simple, $f=\mathrm{id}$ and $g=\sigma$. Conjugation by $u$ has inverse conjugation by $u^{-1}$. $\square$

**The unit is unique up to the centralizer.** If $u$ and $u'$ both satisfy Theorem 10, then $u^{-1}u'$ commutes with every $f(b)$. In Corollary 11 the centralizer of $A$ is its center $K$, so $u'\in K^{\times}u$. Thus $A^{\times}/K^{\times}\cong\operatorname{Aut}_K(A)$. For $A=M_n(K)$ this is $\mathrm{PGL}_n(K)$.

### The proof on the quaternion example

Take $A=B=\mathbb H$, $f=\mathrm{id}$ and $\sigma$ the quarter turn. The map $\varphi(x)=x(1-k)$ is a module homomorphism $A_{\mathrm{id}}\to A_\sigma$. By Lemma 9 this amounts to $b(1-k)=(1-k)\sigma(b)$, which holds because $(1-k)^{-1}b(1-k)=ubu^{-1}=\sigma(b)$ with $u=1+k$. Its inverse is $\psi(y)=\tfrac12y(1+k)$. The proof returns $\psi(1)=\tfrac12(1+k)$, a real multiple of the $u$ found by hand, as the uniqueness statement predicts. The certificate below checks the module identity on all $64$ basis triples. [Expository]

### Exhaustive check over $\mathbb F_3$

Over $K=\mathbb F_3$, an algebra endomorphism of $M_2(\mathbb F_3)$ is determined by the images $X,Y$ of $E_{12},E_{21}$. These satisfy $X^2=Y^2=0$ and $XY+YX=I$. The script `verify.py` lists all $81^2$ pairs and finds $24$ solutions. Each is $(gE_{12}g^{-1},gE_{21}g^{-1})$ for some $g\in\mathrm{GL}_2(\mathbb F_3)$, and $24=48/2=\lvert\mathrm{PGL}_2(\mathbb F_3)\rvert$. It also finds exactly six matrices with $X^2=-I$, that is, six embeddings $\mathbb F_9=\mathbb F_3[t]/(t^2+1)\to M_2(\mathbb F_3)$. They are pairwise conjugate, and the centralizer of one has order $8=\lvert\mathbb F_9^{\times}\rvert$. These finite checks illustrate Theorem 10. They do not replace its proof. [Expository]

## Boundaries

**Without centrality.** View $A=\mathbb C$ as an $\mathbb R$-algebra; it is simple but its center is $\mathbb C\ne\mathbb R$. Complex conjugation $c$ is an $\mathbb R$-algebra automorphism. Every inner automorphism of a commutative ring is the identity, so $c$ is not inner. In the proof, $t=i\otimes i^{\circ}\in\mathbb C\otimes_{\mathbb R}\mathbb C^{\mathrm{op}}$ commutes with $\mathbb C\otimes1$ but is not of the form $1\otimes z$, so Lemma 3 fails. Since $t^2=1$, the element $e=\tfrac12(1+t)$ is a central idempotent other than $0$ and $1$. Thus $R$ is not simple, and Proposition 4 fails. On $A_{\mathrm{id}}$, $t$ acts by $x\mapsto ixi=-x$; on $A_c$ it acts by $x\mapsto ix\,c(i)=x$. So $e$ acts as $0$ on $A_{\mathrm{id}}$ and as $1$ on $A_c$. For a homomorphism $\varphi\colon A_{\mathrm{id}}\to A_c$ we get $\varphi(x)=e\cdot\varphi(x)=\varphi(e\cdot x)=0$. The two modules have the same real dimension $2$, yet no isomorphism exists. Proposition 6 is not available without simplicity. [Expository]

**Ring automorphisms versus $K$-linear ones.** Entrywise complex conjugation on $M_2(\mathbb C)$ is a ring automorphism sending $iI$ to $-iI$. Inner automorphisms fix the center pointwise, so it is not inner. Theorem 10 concerns $K$-algebra maps only. A ring automorphism of a central simple algebra maps the center $K$ onto itself and is $K$-linear exactly when it fixes $K$ pointwise. For $K=\mathbb R$ this is automatic. A ring automorphism of $\mathbb R$ fixes $\mathbb Q$ and maps squares to squares, so it preserves the order. An order-preserving map fixing $\mathbb Q$ is the identity, because rationals lie between any two reals. Hence every ring automorphism of $\mathbb H$ is $\mathbb R$-linear, and inner by Corollary 11. [Expository]

**No conclusion for non-local coefficient rings.** Theorem 10 is stated over a field. It does not imply the local-ring statement of [the local matrix chapter](10-local-matrix-algebra-innerness.md), which has its own proof through a unit entry of an idempotent. It also does not extend to arbitrary commutative rings. Rosenberg and Zelinsky show that for a Dedekind ring $C$ the outer automorphisms of $\operatorname{End}_C(P)$, where $P$ is projective of rank $n$, correspond to ideal classes whose $n$th powers are principal. [Rosenberg–Zelinsky, p. 1109](https://doi.org/10.2140/pjm.1961.11.1109) This chapter neither proves nor uses that result, and it extends no Brauer-group classification.

**Literature routes.** Stacks Theorem 11.6.1 lets $B\otimes_KL^{\mathrm{op}}$ act on a simple $A$-module, with $L$ its endomorphism skew field. It relies on Lemmas 11.4.6–11.4.7. [Stacks 074P](https://stacks.math.columbia.edu/tag/074P) Milne first treats $A=M_n(K)$ and then reduces through $B\otimes_KB^{\mathrm{op}}$ and a centralizer. [Milne, *Class Field Theory* v4.03, IV.2.10–2.12, p. 129](https://www.jmilne.org/math/CourseNotes/CFT.pdf) The route above follows the archive's file, which lets $A\otimes_KB^{\mathrm{op}}$ act on two twisted copies of $A$.

## In the archive

The pinned A2 file `GroundTheory/Brauer/SkolemNoether.lean` proves the module comparison as `nonempty_linearEquiv_of_finrank_eq` (lines 11–37). The Mathlib steps it uses are `IsSimpleRing.isIsotypic` and `IsIsotypicOfType.linearEquiv_fun`, together with the dimension count $m\dim S=n\dim S$. The file defines the twisted action `bimoduleHom` (lines 47–61) and the type `Twist` (lines 63–112), proves `map_val` and `map_val_apply` (Lemma 9), and proves `exists_unit_conj` (lines 126–143) and `AlgEquiv.exists_unit_conj` (lines 145–148) [Lean, read]. The theorem's unit is $v=\psi(1)$, as above. `GroundTheory/Brauer/TensorSimple.lean` supplies Lemmas 2–3 and Proposition 4 (lines 13–72 and 122–222), with the same minimal-support argument [Lean, read]. The five direct call sites of `exists_unit_conj` and `bimoduleHom`, in crossed products, the double centralizer, minimal polynomials and reduced norms, are listed in the [source map](../sources/skolem-noether-source-map.md). These are static readings at the pinned hashes; no kernel replay was run for this chapter.
