# Local matrix algebra innerness and determinant invariance

## Motivation

The trace comparison in [Chapter 10, §10.4.10](10-congruence-modules-to-sha.md#10410-from-an-adjugate-entry-to-a-frobenius-witness) produces an endomorphism of a matrix algebra over a quotient of the finite local coefficient ring. The proof needs its effect on the determinant of a group element. [The field argument in §10.4.7.9](10-congruence-modules-to-sha.md#10479-full-cocycle-span-in-the-residually-nonisomorphic-branch) already explains how matrix units give a change of basis over a field. Here the matrix units must give an invertible change of basis over the local ring itself. The determinant computation then takes place in the annihilator quotient used by the trace argument.

## Example over the integers modulo nine [Expository]

Work over $R=\mathbb Z/9\mathbb Z$. The matrix $J$ below has determinant $1$. Multiplication in either order gives $JJ^{-1}=J^{-1}J=I_2$.
$$
J=\begin{pmatrix}1&0\\3&1\end{pmatrix},
\qquad
J^{-1}=\begin{pmatrix}1&0\\6&1\end{pmatrix}.
$$
Define $\theta(X)=JXJ^{-1}$. For a nonscalar matrix $X$ we obtain
$$
X=\begin{pmatrix}2&4\\1&5\end{pmatrix},\qquad
JX=\begin{pmatrix}2&4\\7&8\end{pmatrix},\qquad
\theta(X)=\begin{pmatrix}8&4\\1&8\end{pmatrix}.
$$
The determinants are $2\cdot5-4\cdot1=6$ and $8\cdot8-4\cdot1=60\equiv6\pmod9$. Both are nonunits. Modulo $3$ the conjugation becomes the identity, although $\theta(X)\ne X$ over $R$.

The same ring shows why cancellation needs a unit. The element $3$ is nonzero and has no inverse, since every $3a$ is a multiple of $3$. In particular $3\cdot1=3\cdot4$ in $R$, while $1\ne4$.

## Definitions

Let $R$ be a nonzero commutative local ring, with unique maximal ideal $\mathfrak m$ and residue field $k=R/\mathfrak m$. Write $\bar a$ for reduction of a scalar, and $\bar X$ for reduction of a matrix entrywise. An element $a$ of $R$ is a unit exactly when $\bar a\ne0$. Indeed, every nonunit generates a proper ideal and hence lies in the unique maximal ideal, and a proper ideal contains no units.

Write $E_{ij}$ for the matrix with a $1$ at $(i,j)$ and zeros elsewhere. A unital $R$-algebra endomorphism of $M_n(R)$ preserves sums, products, the identity and the scalar matrices $aI_n$. In particular $\theta(aX)=\theta((aI_n)X)=a\theta(X)$. Reduction has kernel $\mathfrak m M_n(R)$, the matrices with every coefficient in $\mathfrak m$ in the basis $E_{ij}$. Linearity preserves this kernel, so $\theta$ induces a unital $k$-algebra endomorphism after reduction. Conjugation by $J\in\mathrm{GL}_n(R)$ means $X\mapsto JXJ^{-1}$. [Stacks Project, Local rings](https://stacks.math.columbia.edu/tag/07BH)

## Lemmas on reduction and invertibility

**Determinant and reduction [Expository].** For a commutative ring, the determinant is the signed sum of products of entries indexed by permutations. Consequently any ring homomorphism commutes with taking the determinant entrywise, and $\det(aX)=a^n\det X$ because each term uses $n$ entries. Multiplicativity follows from alternating multilinearity in the columns. Expand the columns of $XY$ as linear combinations of the columns of $X$. Tuples with repeated columns vanish, and the permutation tuples contribute the common factor $\det X$ times the signed expansion of $\det Y$. The cofactor expansion gives $X\operatorname{adj}(X)=\operatorname{adj}(X)X=(\det X)I_n$. Thus a matrix with unit determinant has inverse $(\det X)^{-1}\operatorname{adj}(X)$, and an invertible matrix has unit determinant by multiplicativity. Over $R$ it follows that $X$ is invertible precisely when $\bar X$ is invertible over $k$.

**A unit entry in an idempotent [Lean, read].** If $P^2=P$ and $P\ne0$, then some $P_{ab}$ is a unit. If every entry were in $\mathfrak m$, we would have $\overline{I_n-P}=I_n$. Hence $\det(I_n-P)$ reduces to $1$ and $I_n-P$ is invertible over $R$ by the determinant criterion. Since $P(I_n-P)=0$, multiplication by this inverse gives $P=0$, a contradiction. In particular $Pe_b$ is a vector in the image of $P$ with a unit in coordinate $a$. The proof uses reduction of $I_n-P$ to lift invertibility over the residue field. [A2, SkolemNoether.lean:41–61](../sources/SOURCES.md#chapter-10-local-matrix-algebra-innerness)

## The local matrix algebra theorem [Lean, read]

Let $n$ be a nonnegative integer and $\theta\colon M_n(R)\to M_n(R)$ a unital $R$-algebra endomorphism. There exists $J\in\mathrm{GL}_n(R)$ such that $\theta(X)J=JX$ for every $X$. Equivalently $\theta(X)=JXJ^{-1}$ for every $X$. In particular every such endomorphism is an automorphism, and every $R$-algebra automorphism of $M_n(R)$ is inner. Moreover
$$
\det\theta(X)=\det X\qquad\text{for every }X\in M_n(R).
$$
This is the scope of A2's `KStar.Tree.exists_conj_of_algHom` and `KStar.Tree.det_algHom`, with $n$ denoted by `r` and $R$ by `B`. At $n=0$ the matrix algebra has a single element, $J=I_0$ and the determinant is the empty product $1$. [A2, SkolemNoether.lean:5–10,126–133](../sources/SOURCES.md#chapter-10-local-matrix-algebra-innerness)

### Proof in positive size

**Image matrix units.** Set $F_{ij}=\theta(E_{ij})$. Multiplicativity, additivity and preservation of $1$ give
$$
F_{ij}F_{kl}=\delta_{jk}F_{il},
\qquad \sum_j F_{jj}=I_n .
$$
Fix any index $i_0$ and put $P=F_{i_0i_0}$. The product law gives $P^2=P$ and $F_{jj}=F_{ji_0}P F_{i_0j}$ for all $j$. If $P=0$, the sum would give $I_n=0$, which is impossible in positive size over $R$. By the unit-entry lemma there are $a,b$ with $c=P_{ab}\in R^\times$. Put $v=Pe_b$, where $e_b$ is the $b$th standard column. Then $Pv=v$ and $v_a=c$. [A2, SkolemNoether.lean:11–61](../sources/SOURCES.md#chapter-10-local-matrix-algebra-innerness)

**The two matrices.** Take column $j$ of $J$ to be $F_{ji_0}e_b=F_{ji_0}v$ and row $i$ of $K$ to be $e_a^{\mathsf T}F_{i_0i}$. The Lean proof writes these matrices as sums of matrix-unit products.
$$
J=\sum_j F_{ji_0}E_{bj},\qquad K=\sum_i E_{ia} F_{i_0i}.
$$
The product has entries $(KJ)_{ij}=e_a^{\mathsf T}F_{i_0i}F_{ji_0}e_b=\delta_{ij}c$, so $KJ=cI_n$. Taking determinants gives $\det K\det J=c^n$. Since $c$ is a unit, $(c^n)^{-1}\det K$ is an inverse for $\det J$. The determinant criterion now supplies $J^{-1}$ over $R$. Equivalently the relation reduces to $\bar K\bar J=\bar c I_n$, so $\bar J$ is invertible and its determinant lifts to a unit. Both computations concern this same $J$ constructed over $R$. [A2, SkolemNoether.lean:62–97](../sources/SOURCES.md#chapter-10-local-matrix-algebra-innerness)

**Intertwining and determinant.** For any $p,q,j$, the $j$th column of $F_{pq}J$ is
$$
F_{pq} F_{ji_0}e_b=\delta_{qj}F_{p i_0}e_b.
$$
This is also the $j$th column of $JE_{pq}$. Expanding $X=\sum_{p,q}X_{pq}E_{pq}$ and using $R$-linearity gives $\theta(X)J=JX$. The inverse of $J$ now gives the conjugation formula, whose inverse as a map is conjugation by $J^{-1}$. Taking determinants directly in the intertwining equation gives
$$
\det\theta(X)\det J=\det J\det X=\det X\det J .
$$
Cancel $\det J$ using its inverse. The argument applies to every $X$, including matrices whose determinants are zero or nonunits. [A2, SkolemNoether.lean:95–133](../sources/SOURCES.md#chapter-10-local-matrix-algebra-innerness)

**Remarks [Expository].** In size one the map fixes all $[a]=aI_1$, so it is the identity, $J=[1]$ suffices and $\det[a]=a$. In the size-two example with $i_0=a=b=1$, the images $F_{11},F_{21},F_{12}$ are
$$
\begin{pmatrix}1&0\\3&0\end{pmatrix},\qquad
\begin{pmatrix}0&0\\1&0\end{pmatrix},\qquad
\begin{pmatrix}6&1\\0&3\end{pmatrix}.
$$
The first two supply columns $(1,3)^{\mathsf T},(0,1)^{\mathsf T}$ of the original $J$. The first and third supply rows $(1,0),(6,1)$ of $K=J^{-1}$, and $c=1$. For the field precedent, Skolem–Noether compares two homomorphisms from a simple algebra into a finite central simple algebra over a field, including the matrix algebra and its identity map. The local proof above uses the idempotent and unit calculation supplied by A2. [Stacks Project, Theorem 11.6.1 and Lemma 11.6.2](https://stacks.math.columbia.edu/tag/074P)

## The determinant in the original trace comparison [Lean, read]

### The annihilator quotient

Use the notation of §10.4.10. Let $A$ be the commutative local coefficient ring and $f,f'\colon S\to M_r(A)$ the two surjective unital $A$-algebra maps. The private lemma in `TwistTrace.lean` assumes
$$
\operatorname{tr}(f(z)U)=\operatorname{tr}(f'(z)U')quad(z\in S),
\qquad f'(z_0)=u f(z_0),\qquad \det f(z_0)\in A^\times .
$$
Here $z_0\in S$ and $u\in A$. The conclusion is $(u^r-1)U=0$. Define $I=\operatorname{Ann}_A(U)=\{a\in A:aU=0\}$, the annihilator of the submodule spanned by $U$. If $f'(z)=0$, choose $p,q$ with $f(p)=E_{ki}$ and $f(q)=E_{jl}$. Since $f'(pzq)=0$, the trace comparison gives $\operatorname{tr}(f(z)_{ij}E_{kl}U)=f(z)_{ij}U_{lk}=0$. Varying $k,l$ shows that every $f(z)_{ij}$ lies in $I$.

If $I=A$, then $U=0$ and the conclusion holds. Otherwise $B=A/I$ is nonzero and local. Indeed $I\subseteq\mathfrak m_A$ and every maximal ideal of $B$ pulls back to a maximal ideal of $A$, so $\mathfrak m_A/I$ is its unique maximal ideal. Write $\pi$ for entrywise quotient and $[a]$ for the image of $a\in A$. Choose $s_{ij}\in S$ with $f'(s_{ij})=E_{ij}$ and set
$$
L(Y)=\sum_{i,j} Y_{ij}\,\pi(f(s_{ij}))\qquad(Y\in M_r(B)).
$$
For $z\in S$, the element $z-\sum_{i,j} f'(z)_{ij}s_{ij}$ has $f'$-image zero, so its $f$-image is zero after applying $\pi$. This proves $L(\pi f'(z))=\pi f(z)$. At $z=1$ this gives $L(I_r)=I_r$. Since $\pi f'$ is surjective, take preimages $v,w$ of any two matrices and apply the same identity at $vw$ to see that $L$ preserves multiplication. The $B$-linear map $L$ is therefore the unital $B$-algebra endomorphism $\theta$ constructed in the archive. [A2, TwistTrace.lean:6–69](../sources/SOURCES.md#chapter-10-local-matrix-algebra-innerness)

### Substitution and cancellation

Set $D=\det f(z_0)$. Apply `det_algHom` to $Y=\pi f'(z_0)$ over $B$. The determinant on the left is
$$
\det\theta(\pi f'(z_0))=\det(\pi f(z_0))=[D].
$$
The determinant on the right is
$$
\det(\pi f'(z_0))
  =[\det f'(z_0)]
  =[\det(u f(z_0))]
  =[u]^r[D].
$$
The defining identity for $\theta$ gives the first equality on the left. Compatibility of determinant with the quotient map gives the first equality on the right and the last on the left. The power $r$ comes from scaling all $r$ columns. The quotient map sends the inverse of $D$ to an inverse of $[D]$. Thus $1\cdot[D]=[u]^r[D]$ implies $[u]^r=1$ in $B$. Equivalently $u^r-1\in I$, which is precisely $(u^r-1)U=0$ over $A$. The determinant of the conjugating matrix was the unit in the local theorem. Here the unit is the image of $\det f(z_0)$, and the equality is in the original annihilator quotient. [A2, TwistTrace.lean:70–76](../sources/SOURCES.md#chapter-10-local-matrix-algebra-innerness)

### The finite local call in Chapter 10

In `twist_smul_eq_zero`, $S=A[G]$, and the maps take $[g]$ to $T(g)$ and $\chi(g)T(g)$ respectively, with $\chi\colon G\to A$ multiplicative and unital. Each $\chi(g)$ has inverse $\chi(g^{-1})$. The full $A$-span of the matrices $T(g)$ therefore gives both surjections, and linearity extends the trace identity from group elements to $S$. With $z_0=[g_0]$, $u=\chi(g_0)$ and $D=\det T(g_0)$, the required unit comes from $T(g_0)^{-1}=T(g_0^{-1})$. Polarization in the mother chapter supplies this trace identity with $U=x(h)y(h')^{\mathsf T}$ and $U'=J_0^{-1}y(\iota h)x(\iota h')^{\mathsf T}J_0$, where $J_0$ is the intertwiner in the conjugate-dual hypothesis. In coordinates the quotient calculation returns
$$
(\chi(g_0)^r-1)x(h)_a y(h')_b=0.
$$
In the finite local specialization of `Step`, `span_twist_eq_top` passes from the residual full span over the base coefficient ring to the integral span by Nakayama, transports the matrix units to $A$, and rescales the generators by the given units. The cyclotomic input supplies $g_0$ for which $\chi(g_0)^r-1=\ell^\nu e$ with $e$ the image of a unit from the base coefficient ring. Multiplying by $e^{-1}$ in $A$ gives $\ell^\nu x(h)_a y(h')_b=0$. This is the coordinate annihilation used under the vanishing assumption in [the subgroup-evaluation proof of §10.4.10](10-congruence-modules-to-sha.md#lemma-from-the-class-to-a-nonzero-subgroup-evaluation-lean-read). The latter proof ranges over all $h,h'$ in the small subgroup and hands the resulting nonzero evaluation to the prime-selection step. [Declaration and call sites](../sources/SOURCES.md#chapter-10-local-matrix-algebra-innerness)

The [source record](../sources/SOURCES.md#chapter-10-local-matrix-algebra-innerness) scopes these tags to static readings of the pinned bodies and their calls. The finite-ring example and the expanded determinant calculations are textbook material.
