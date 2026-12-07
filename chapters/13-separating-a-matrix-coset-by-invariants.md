# Separating a matrix coset by invariants

## Motivation

Suppose a tensor is fixed by a matrix subgroup $\Gamma$. To prove that its stabilizer inside $\mathrm{SL}$ is exactly $\Gamma$, we need to detect any matrix $Y$ outside $\Gamma$. A left-invariant polynomial can detect $Y$ by giving different values on the identity and on $Y$. The two orbits for left multiplication are $\Gamma$ and $\Gamma Y$. We will prescribe the values $0$ and $1$ on these entire sets, and then preserve those values when applying Reynolds.

The closed-image companion asks which invariant tuples are attained. Here we ask when two particular matrices can be distinguished by an invariant. The relevant Reynolds property is preservation of each of the two vanishing ideals. [Closed-image companion](13-closed-images-of-generating-invariants.md) · [Reynolds from stable complements](09-reynolds-from-complements.md)

## Two examples in $\mathrm{SL}_2$

Write $X=\begin{pmatrix}a&b\\c&d\end{pmatrix}$ for a variable matrix. All the polynomial identities below hold on the full matrix space.

**Example 1 (the diagonal torus) [Expository].** Take
$$
\Gamma=\left\{D(t)=\begin{pmatrix}t&0\\0&t^{-1}\end{pmatrix}:t\in\mathbb C^\times\right\},
\qquad
Y=\begin{pmatrix}1&2\\0&1\end{pmatrix}.
$$
The equations $b=c=0$ and $ad-1=0$ define $\Gamma$ and have rational coefficients. The identity, multiplication, adjugate and determinant properties follow from $D(t)D(s)=D(ts)$ and $\operatorname{adj}(D(t))=D(t^{-1})$. A field automorphism sends $D(t)$ to $D(\sigma(t))$. The coset consists of the matrices $\begin{pmatrix}t&2t\\0&t^{-1}\end{pmatrix}$. The coordinate substitution under left multiplication is
$$
(a,b,c,d)\longmapsto(ta,tb,t^{-1}c,t^{-1}d).
$$
Thus the raw polynomial $p=bd$ satisfies $p(D(t)X)=(tb)(t^{-1}d)=bd$. Its values are $p(I)=0$ and $p(Y)=2$. The normalized polynomial $f=bd/2$ satisfies $f(D(t)X)=f(X)$, and its values on $D(t)$ and $D(t)Y$ are $0$ and $(2t)t^{-1}/2=1$. The unit decomposition is $1=f+(1-f)$, with $f$ vanishing on $\Gamma$ and $1-f$ on $\Gamma Y$. The weight-zero projection described below gives a Reynolds witness for this torus: its finite averages use roots of unity in the torus, and the invariant monomials for the torus are precisely the same weight-zero monomials.

**Example 2 (the two-element center) [Expository].** Take
$$
\Gamma=\{I,-I\},\qquad Y=\begin{pmatrix}1&3\\0&1\end{pmatrix}.
$$
The equations $b=c=0$, $d-a=0$, $a^2-1=0$ define precisely $\Gamma$. Multiplication and adjugation act on the sign, each determinant is one, and every field automorphism fixes both elements. The raw polynomial $p=b^2$ satisfies $p((\epsilon I)X)=(\epsilon b)^2=b^2$ for each $\epsilon\in\{1,-1\}$. It takes values $0$ at $I$ and $9$ at $Y$. Hence $f=b^2/9$ is left invariant and takes values $0$ at $\epsilon I$ and $(3\epsilon)^2/9=1$ at $\epsilon Y$. Here one can start with the noninvariant polynomial $u=b^2/9+c$. We have $u=0$ on $\Gamma$ and $u=1$ on $\Gamma Y$. The finite average sends $u$ to
$$
\frac{u(X)+u(-X)}{2}
=\frac{(b^2/9+c)+(b^2/9-c)}{2}=\frac{b^2}{9}.
$$
The same average sends $1-u$ to $1-b^2/9$. This average gives a Reynolds witness on the full polynomial ring: its output is fixed by sign, it fixes sign-invariant polynomials, invariant factors pass through both summands, and both summands preserve every sign-stable subspace.

## Definitions and hypotheses

Fix a finite index set $\iota$, write $\mathrm{Mat}$ for the space of complex square matrices indexed by $\iota$, and put $A=\mathbb C[x_{ij}:i,j\in\iota]$. Write $f(Z)$ for evaluation with $x_{ij}\mapsto Z_{ij}$. The rational evaluation uses the same entries and the coefficient embedding $\mathbb Q\to\mathbb C$. Here and below $\Gamma Y=\{gY:g\in\Gamma\}$ denotes the orbit of $Y$ under left multiplication by $\Gamma$.

**The group hypothesis.** The A2 record `IsQGroup` contains the following data. The set $\Gamma$ contains $I$, is closed under multiplication and adjugation, and each of its elements has determinant one. It is stable under entrywise field automorphisms of $\mathbb C$. Finally, if a complex matrix satisfies every rational-coefficient equation vanishing on $\Gamma$, it belongs to $\Gamma$. The determinant and adjugate fields give inverse closure. The proof below uses the rational equation condition through the inclusion of rational equations among complex equations.

**Pullbacks and invariants.** For a fixed matrix $g$, the polynomial $L_g f$ is formed by substituting $\sum_k g_{ik}x_{kj}$ for $x_{ij}$. For a fixed matrix $h$, the right pullback $Q_h f$ substitutes $\sum_k x_{ik}h_{kj}$. Evaluation on generators and then on sums and products gives
$$
(L_g f)(Z)=f(gZ),\qquad (Q_h f)(Z)=f(Zh).
$$
In particular $(L_g(L_h f))(Z)=f(hgZ)$. The convention uses pullback by the displayed matrix, with no inverse in the substitution. A polynomial is left invariant if $f(gZ)=f(Z)$ for every $g\in\Gamma$ and $Z\in\mathrm{Mat}$.

**The Reynolds hypothesis.** A2's `IsReynolds` is a record for a given complex-linear map $R:A\to A$. Its field `inv` gives an invariant $R(f)$ for every $f$, and `fix` gives $R(f)=f$ for invariant $f$. Its field `mul` gives $R(af)=aR(f)$ for invariant $a$. Its field `stable` says that if a complex-linear subspace $U\subseteq A$ satisfies $L_gU\subseteq U$ for every $g\in\Gamma$, then $R(U)\subseteq U$. We use `stable`, `fix` and `inv` below. For the construction of such an operator under a stable-complement hypothesis and for the compact model, see the earlier companions. [Stable complements](09-reynolds-from-complements.md) · [Compact matrix groups](13-compact-reynolds-model.md)

## The two vanishing ideals

For $S\subseteq\mathrm{Mat}$ define $I(S)=\{f\in A:f(Z)=0\text{ for all }Z\in S\}$. Evaluation preserves addition and multiplication, so this is an ideal and a complex-linear subspace. If $S$ is nonempty, $1$ belongs to no such vanishing ideal. Put $J=I(\Gamma)$ and $J_Y=I(\Gamma Y)$. Both are proper because $I\in\Gamma$ and $Y=IY\in\Gamma Y$. They are the ideals of **all** complex polynomials vanishing on the indicated sets.

**Lemma 1 (disjointness gives a unit decomposition) [Expository].** Under `IsQGroup`, if $\det Y=1$ and $Y\notin\Gamma$, then $J+J_Y=A$.

**Proof.** If a complex matrix $Z$ annihilates $J$, take any rational polynomial vanishing on $\Gamma$. Extending its coefficients to $\mathbb C$ preserves evaluation, so that extended polynomial belongs to $J$ and vanishes at $Z$. The rational equation condition now puts $Z$ in $\Gamma$.

Assume $J+J_Y$ is proper. Extend it to a maximal ideal $\mathfrak m$. The weak Nullstellensatz identifies $\mathfrak m$ with the kernel of evaluation at a single assignment of complex entries, hence at one matrix $Z$. Every polynomial from either ideal then vanishes at that same $Z$. In particular $Z\in\Gamma$ by the preceding paragraph. The maximal-ideal input is the finite complex polynomial ring case of the earlier residue-field argument. [Finite-type fields and complex points](12-galois-representations-and-local-langlands.md#why-finite-type-fields-over-jacobson-rings-are-finite) · [Stacks Project, Theorem 10.34.1](https://stacks.math.columbia.edu/tag/00FV)

Set $B=\operatorname{adj}(Y)$. The adjugate identities give both $YB=I$ and $BY=I$. For every $f\in J$, its right pullback $Q_B f$ belongs to $J_Y$, since for $g\in\Gamma$,
$$
(Q_B f)(gY)=f((gY)B)=f(g(YB))=f(g)=0.
$$
Evaluating the very same pullback at $Z$ gives $f(ZB)=0$. This holds for every $f\in J$, so $W=ZB$ belongs to $\Gamma$. Thus $\det W=1$, $\operatorname{adj}(W)\in\Gamma$, and $\operatorname{adj}(W)W=I$. The required order of cancellation is
$$
WY=(ZB)Y=Z(BY)=Z,\qquad
Y=(\operatorname{adj}(W)W)Y=\operatorname{adj}(W)Z\in\Gamma.
$$
The last membership uses closure under multiplication with $\operatorname{adj}(W)$ on the left and $Z$ on the right. This contradicts the choice of $Y$. Thus $J+J_Y=A$. $\square$

**Lemma 2 (left stability) [Expository].** Both $J$ and $J_Y$ are stable under $L_g$ for every $g\in\Gamma$.

**Proof.** Take $f\in J$ and $h\in\Gamma$. Then $(L_g f)(h)=f(gh)=0$ because $gh\in\Gamma$. Take $f\in J_Y$ and $hY\in\Gamma Y$. Then $(L_g f)(hY)=f(g(hY))=f((gh)Y)=0$ because $(gh)Y\in\Gamma Y$. These two calculations give stability in the complex-linear sense required by the record. $\square$

## Proof of separation

**Theorem (normalized invariant separation) [Expository].** Let $\Gamma$ satisfy `IsQGroup` and let the complex-linear map $R$ satisfy `IsReynolds` for $\Gamma$. For every $Y\in\mathrm{SL}_{\iota}(\mathbb C)$ outside $\Gamma$, there is a left $\Gamma$-invariant polynomial $f$ on $\mathrm{Mat}$ with $f(I)=0$ and $f(Y)=1$.

**Proof.** Lemma 1 puts $1$ in $J+J_Y$, so write $1=u+v$ with $u\in J$ and $v\in J_Y$. Lemma 2 allows the two applications of `stable`, giving $R(u)\in J$ and $R(v)\in J_Y$. The constant $1$ is invariant, so linearity and `fix` give $R(u)+R(v)=R(1)=1$. Evaluating at $I$ gives $R(u)(I)=0$ by its ideal membership. Evaluating at $Y$ gives $R(u)(Y)=1$ since $R(v)(Y)=0$. Finally $R(u)$ is invariant by `inv`, so take $f=R(u)$. It has the same respective values on the two entire orbits. $\square$

**Classical comparison.** For an affine variety with reductive group action, Brion's Theorem 1.24(iv) takes two closed stable subsets and identifies the intersection of their images in the invariant quotient. The proof uses the same operation of applying Reynolds to a sum of stable ideals. Part (v) then distinguishes distinct closed orbits. Here the argument works directly in the full matrix-entry ring with the supplied operator and obtains the two prescribed values. [Brion, *Introduction to actions of algebraic groups*, Theorem 1.24(iv)–(v), printed pp. 8–9](https://www.numdam.org/book-part/CCIRM_2010__1_1_1_0/)

## What the hypotheses control

**Dropping the equation-closedness field [Expository].** Let $H$ consist of $D(t)=\operatorname{diag}(t,t^{-1})$ for all roots of unity $t$, inside the diagonal torus $T\subset\mathrm{SL}_2(\mathbb C)$. It has the group and field-automorphism properties of `IsPre`. To see that it is Zariski dense in $T$, restrict any ambient polynomial to $D(t)$. The result is a Laurent polynomial in $t$. If it vanishes at every root of unity, multiplication by a power of $t$ gives an ordinary polynomial with infinitely many zeros, so the restriction vanishes on $T$. In particular $Y=D(2)$ satisfies all rational equations of $H$ and lies outside $H$.

This example retains an `IsReynolds` witness. Give $a,b$ weight $1$ and $c,d$ weight $-1$. The invariant polynomials for $H$ are exactly the weight-zero ones. Indeed, in each monomial the substitution by $D(t)$ multiplies the coefficient by $t^w$ for its weight $w$, and for $w\ne 0$ some root of unity has $t^w\ne1$. The projection $R$ discards the nonzero weights, fixes the invariants and commutes with multiplication by a weight-zero polynomial. For any polynomial $p$ of degree $D$, its weights lie between $-D$ and $D$. Choose an integer $N>D$ and a primitive $N$th root $\zeta$. Averaging the $N$ polynomials $L_{D(\zeta^k)}p$ gives $R(p)$, since the sum of the powers of $\zeta^w$ is zero for every nonzero weight in that range. If $p$ lies in an $H$-stable subspace, all these summands lie in it, which proves `stable`.

For an $H$-invariant polynomial $f$, the Laurent polynomial $f(D(t))-f(I)$ vanishes at every root of unity. The same density argument gives $f(D(2))=f(I)$. Separation therefore fails even with the four Reynolds fields. Both $H$ and $HY$ are dense in $T$, because multiplication by $Y$ is an algebraic automorphism of $T$. Their vanishing ideals are both $I(T)$.

**Dropping preservation of stable subspaces in the projection step [Expository].** Use the two-element center and $Y=\begin{pmatrix}1&3\\0&1\end{pmatrix}$ from Example 2. In the finite-dimensional stable space $V=\operatorname{span}_{\mathbb C}\{1,c,b^2\}$, the fixed space is $\operatorname{span}_{\mathbb C}\{1,b^2\}$. The linear projection $P$ defined by $P(1)=1$, $P(b^2)=b^2$, and $P(c)=2-b^2/9$ has that fixed space as image and fixes it pointwise. But $\mathbb Cc$ is stable and $P(c)\notin\mathbb Cc$. In fact $c$ vanishes on both $\Gamma$ and $\Gamma Y$, whereas $P(c)$ has values $2$ and $1$ at $I$ and $Y$. Start with the exact decomposition $u=b^2/9+c$, $v=1-u$ in Example 2. It gives
$$
P(u)=2,\qquad P(v)=-1,\qquad P(u)+P(v)=1 .
$$
The first polynomial now takes the same value $2$ at $I$ and $Y$, and the second takes value $-1$ at $Y$. The projected pair has even lost the original inequality. This is a failure of the ideal-preservation step for a projection onto invariants. The finite-average calculation above exhibits a separator for this group.

## Return to the tensor stabilizer

**Formal reading [Lean, read].** In A2, `CosetSep.vanC` defines the ideal by pointwise vanishing. The body of `CosetSep.evC_ltr` proves the left substitution by polynomial induction. `CosetSep.exists_rtr` constructs a right pullback by the same induction, with coefficient $B_{kj}$ on the right-translation coordinate sum. `CosetSep.evC_map` and `CosetSep.mem_of_forall_vanC` implement the change from rational to complex equations. In `CosetSep.vanC_sup_eq_top`, lines 85–92 extract one point and evaluate both ideals there. Lines 93–111 use the two adjugate identities in the order of Lemma 1. The production theorem `exists_isInv_evC_one_ne` first proves the exact evaluations $0$ and $1$ and then returns their inequality. The public `GlobalTheory.T.exists_leftInvariantPoly_separating_coset` forwards that theorem. [Declaration register](../sources/SOURCES.md#ch13-coset-separation-sources)

In `ExistsTensorStabiliserClosedSLOrbit.lean:14–25`, A2 already has a Reynolds witness and a rational tensor tuple $t$ fixed by $\Gamma$. The tuple is a finite family of rows in Kronecker powers, and the action $t\cdot Z$ acts on the right. The producer of $t$ supplies, for each left-invariant polynomial $f$, a polynomial $P$ with $f(Z)=P(t\cdot Z)$ for every complex matrix $Z$. Suppose $\det Y=1$ and $t\cdot Y=t$. If $Y\notin\Gamma$, line 22 invokes the separating wrapper with that same $\Gamma$, Reynolds witness and $Y$. Line 23 applies the supplied factorization to the separator. The identity action and the fixed-row hypothesis give
$$
f(I)=P(t\cdot I)=P(t)=P(t\cdot Y)=f(Y).
$$
This contradicts the returned inequality. The producer already gives the other direction, namely that every $g\in\Gamma$ fixes $t$. The closed-orbit branch uses the separate closed-image theorem at lines 33–59. The rational Zariski-closure and adelic suppliers in the class-finiteness argument retain their cited reading scope. [Closed image and onward use](13-closed-images-of-generating-invariants.md) · [A2 declarations and verification scope](../sources/SOURCES.md#ch13-coset-separation-sources)
