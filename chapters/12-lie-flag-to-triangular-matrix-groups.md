# From Lie's flag to triangular connected matrix groups

**Chapter 12 · P14 representation companion.** [Expository]

## Motivation

Differentiating a matrix action reveals which subspaces are preserved by its infinitesimal operators. Can the entire group see the same subspaces? For a connected complex matrix Lie group the answer is yes. The analytic Lie–Kolchin theorem says that if the Lie algebra is solvable, a single basis makes **every** group element upper triangular. The diagonal entries in this basis are characters on the one-dimensional successive quotients.

We use the common eigenvector theorem from the [Lie companion](12-lie-theorem-solvable-lie-algebras.md). The [Engel companion](12-engel-nilpotent-lie-algebras.md) treats flags lowered by nilpotent operators, and [Cartan's trace criteria](12-cartan-trace-criteria.md) give a way to recognize solvability. Here the problem is to pass from the infinitesimal action to the group action. [Sources and declaration map](../sources/SOURCES.md#ch12-lie-kolchin-sources)

## Two examples

Write $E_{ij}$ for the matrix sending the $j$th coordinate vector to the $i$th and the other coordinate vectors to zero. For complex numbers $u,v$, put

$$
D(u,v)=
\begin{cases}
(e^u-e^v)/(u-v)&u\ne v,\\
e^u&u=v .
\end{cases}
$$

If a diagonal matrix $A$ has entries $d_i$, then for $k\geq 1$ the entry at $(i,j)$ of $(A+xE_{ij})^k$, with $i\ne j$, equals $x\sum_{r=0}^{k-1}d_i^{k-1-r}d_j^r$. Each contributing term uses $E_{ij}$ exactly once. Summing with coefficient $1/k!$ gives $xD(d_i,d_j)$, including the equal-diagonal case since $\sum_{k\geq 1}kd_i^{k-1}/k!=e^{d_i}$. The same computation works with several off-diagonal positions if the product of any two corresponding matrix units, even with a diagonal matrix between them, vanishes.

### Invertible upper triangular matrices

In any dimension the group $B_n$ of invertible upper triangular matrices has the coordinate flag $V_j=\operatorname{span}(e_1,\dots,e_j)$. The group is open in the vector space of upper triangular matrices, which is therefore its Lie algebra. A commutator has zero diagonal, and a product of $r$ strictly upper triangular matrices can have a nonzero entry only at least $r$ places above the diagonal. Thus each further derived step doubles the minimum distance from the diagonal, until the derived algebra vanishes. The group is path connected because its diagonal entries range over $\mathbb C^\times$ and its strictly upper triangular entries range freely over $\mathbb C$. Powers of an upper triangular matrix act on the $j$th flag layer by powers of its $j$th diagonal entry, so its exponential acts there by the scalar exponential of that entry.

In dimension two the matrices have the form $\begin{pmatrix}a&b\\0&d\end{pmatrix}$ with $a,d\ne 0$.

For $X=\begin{pmatrix}u&x\\0&v\end{pmatrix}$ the formula above gives

$$
\exp X=\begin{pmatrix}e^u&xD(u,v)\\0&e^v\end{pmatrix}.
$$

The full flag is $0\subset \mathbb C e_1\subset \mathbb C^2$. For the infinitesimal action, the weights on the two layers are $u$ and $v$. The exponential acts on $e_1$ by $e^u$, and on the class of $e_2$ by $e^v$, because its first-coordinate contribution vanishes in the quotient. A group element acts on the two layers by $a$ and $d$. Choose logarithms $u,v$ with $e^u=a$, $e^v=d$. Every element can be recovered explicitly as
$\exp(\operatorname{diag}(u,v))\exp((b/a)E_{12})$,
since the second exponential is $I+(b/a)E_{12}$.

### A three-dimensional nonabelian solvable group

On $\mathbb C^3$ with basis $f_1,f_2,f_3$, consider

$$
M(a,b,c)=
\begin{pmatrix}
a&b&c\\
0&a^{-1}&0\\
0&0&1
\end{pmatrix},
\qquad a\in\mathbb C^\times,\quad b,c\in\mathbb C.
$$

Multiplication gives $M(a,b,c)M(d,e,f)=M(ad,ae+bd^{-1},af+c)$, and the inverse is $M(a^{-1},-b,-a^{-1}c)$. These coordinates identify the group with the complex manifold $\mathbb C^\times\times\mathbb C^2$ and show it is connected of complex dimension three. The map to $a$ is a homomorphism with abelian kernel, so the group itself is solvable. Its Lie algebra has basis $H=\operatorname{diag}(1,-1,0)$, $E=E_{12}$ and $F=E_{13}$ in the $f$ basis. The brackets are $[H,E]=2E$, $[H,F]=F$ and $[E,F]=0$. The derived algebra is the nonzero abelian plane $\mathbb C E+\mathbb C F$.

To recover the flag in a different set of coordinates, write $f_1=e_1+e_2$, $f_2=e_2$, $f_3=e_3$. The two matrices $E$ and $F$ have common kernel $\mathbb C(e_1+e_2)$ and have only the eigenvalue zero, so this common eigenline is forced. Both operators vanish on the quotient by it. There $H$ has eigenvectors $[e_2]$ and $[e_3]$, of weights $-1$ and $0$. Choosing $[e_2]$ and taking the inverse image gives the plane $\mathbb C e_1+\mathbb C e_2$. This yields the full flag $0\subset \mathbb C(e_1+e_2)\subset \mathbb C e_1+\mathbb C e_2\subset\mathbb C^3$.

For $X=uH+xE+yF$, the two off-diagonal matrix units contribute independently, so

$$
\exp X=M\bigl(e^u,xD(u,-u),yD(u,0)\bigr).
$$

At $u=0$ this is $I+xE+yF$, since $(xE+yF)^2=0$. On the flag layers the weights of $X$ are $u,-u,0$, and the exponential acts by $e^u,e^{-u},1$. Indeed in the original $e$ coordinates,
$M(a,b,c)(e_1+e_2)=a(e_1+e_2)$,
$M(a,b,c)e_2=b(e_1+e_2)+a^{-1}e_2$, and
$M(a,b,c)e_3=c(e_1+e_2)+e_3$.
These equations exhibit the same line and plane for the whole group.

If $e^u=a$, there is always a factorization
$M(a,b,c)=\exp(uH)\exp((b/a)E+(c/a)F)$.
The element $M(-1,1,0)$ requires more than one exponential in this group. If $e^u=-1$, then $u\ne0$ and $e^{-u}=-1$ as well, so $D(u,-u)=0$ and the $(1,2)$ entry of any such exponential is zero. Here $\exp(\pi iH)\exp(-E)$ gives the desired product.

## Definitions and scope

Let $V$ be a finite-dimensional complex vector space. We use a complex matrix Lie group $G\subset GL(V)$ with its structure as an embedded complex Lie subgroup. Connectedness means connectedness in the ordinary manifold topology. The tangent space $\mathfrak g=T_I G$ is a complex Lie algebra inside $\operatorname{End}_{\mathbb C}(V)$, with bracket $[X,Y]=XY-YX$. Its defining action on $V$ is $v\mapsto Xv$. Write $\mathfrak g^{(0)}=\mathfrak g$ and $\mathfrak g^{(j+1)}=[\mathfrak g^{(j)},\mathfrak g^{(j)}]$, where brackets denote the linear span. Solvability means $\mathfrak g^{(j)}=0$ for some $j$.

A full flag in $V$ is a chain $0=V_0\subset V_1\subset\cdots\subset V_n=V$ with $\dim V_j=j$, where $n=\dim V$. For the Lie algebra, invariance means $XV_j\subset V_j$ for all $X,j$. For the group it means $gV_j=V_j$ for all $g,j$. The equality for a group follows from the inclusions for all elements, since the inverses are also in the group.

## Exponentials and invariant subspaces

**Lemma 1 (restriction and quotient).** Suppose $A\in\operatorname{End}_{\mathbb C}(V)$ preserves a subspace $W$. Then $\exp(A)W=W$, and for the inclusion $\iota:W\to V$ and quotient map $q:V\to V/W$ we have

$$
\exp(A)\iota=\iota\exp(A|_W),
\qquad
q\exp(A)=\exp(\overline A)q,
\qquad
\overline A(qv)=q(Av).
$$

**Proof.** Equip the finite-dimensional spaces with norms. The exponential series $\sum_{k\geq 0}A^k/k!$ converges in operator norm by comparison with $\sum_{k\geq 0}\|A\|^k/k!$. The identity $A\iota=\iota A|_W$ and the quotient identity $qA=\overline A q$ give the corresponding identities for each power by induction, starting with the identity operators. Multiplication by each fixed linear map is continuous in operator norm. Summing the identities gives the two formulas. In particular each $\exp(A)w$ lies in the same $W$ we started with. The series for $A$ and $-A$ multiply to $I$: in degree $k$ the coefficient is $\sum_{j=0}^k(-1)^j/(j!(k-j)!)$, which vanishes for $k>0$. Thus $\exp(-A)$ is the inverse and also preserves $W$. This gives equality. The same argument works for any scalar multiple of $A$. If $C:V\to\mathbb C^n$ is the coordinate map for any basis, then $CA^kC^{-1}=(CAC^{-1})^k$ for every $k$. Taking the series shows that $C\exp(A)C^{-1}$ is precisely the exponential of the coordinate matrix. $\square$

**Lemma 2 (exponentials generate the connected group).** For $X\in\mathfrak g$, the matrix $\exp X$ belongs to $G$. For connected $G$, an arbitrarily small neighborhood of $0$ in $\mathfrak g$ supplies exponentials that generate $G$.

**Proof.** Left multiplication by $g$ carries $X\in T_I G$ to the tangent vector $gX\in T_gG$. The resulting smooth vector field has a local real-time integral curve starting at $I$. In the ambient matrix space that curve solves $A'(t)=A(t)X$, $A(0)=I$. Termwise differentiation on compact time intervals shows that the series $\exp(tX)$ solves the same equation, so uniqueness gives $\exp(tX)\in G$ for small real $t$. For any $s\in\mathbb R$, choose a positive integer $m$ with $s/m$ in that interval. The absolutely convergent series product and the binomial formula give $\exp(tX)\exp(uX)=\exp((t+u)X)$. Hence $\exp(sX)=\exp((s/m)X)^m\in G$. Taking $s=1$ proves the first assertion.

The series map on $\mathfrak g$ is holomorphic with ambient differential $X\mapsto X$ at $0$, since its terms of degree at least two are $O(\|X\|^2)$ there. As a map into the embedded submanifold $G$ it therefore has differential $\operatorname{id}_{\mathfrak g}:T_0\mathfrak g\to T_I G$. The inverse function theorem gives an open neighborhood $U$ of $I$ in $G$ formed by exponentials of elements in any prescribed neighborhood of $0$, by shrinking the chart. The subgroup $K$ generated by $U$ is open, because every $k\in K$ has an open neighborhood $kU\subset K$. The complement of $K$ is a union of the other left cosets, all open. Connectedness forces $K=G$. Every element is consequently a finite product of exponentials, since the inverse of any factor $\exp X$ is $\exp(-X)$. $\square$

**Corollary (the same invariant subspaces).** For connected $G$, a complex subspace $W\subset V$ is invariant under $G$ exactly when it is invariant under $\mathfrak g$.

**Proof.** Lemma 1 makes every Lie algebra invariant subspace invariant under all exponentials, and Lemma 2 then makes it invariant under their products. Conversely, for $G$-invariant $W$, the curve $\exp(tX)w$ stays in $W$ for real $t$. Its derivative at $0$ is $Xw\in W$, since $W$ is closed. $\square$

## The triangularization theorem

**Theorem (analytic Lie–Kolchin).** Let $G\subset GL(V)$ be a connected complex matrix Lie group whose Lie algebra $\mathfrak g$ is solvable. Then $G$ preserves a full flag in $V$ and is simultaneously upper triangular in a single basis.

**Proof.** Start with $V_0=0$, which is invariant under both actions. Suppose $V_j$ has been constructed and is invariant under both, with $j<n$. Write $q_j:V\to V/V_j$ for the quotient. The formula $X_j q_j=q_j X$ defines the Lie algebra action on the quotient. In fact $[X_j,Y_j]q_j=q_j[X,Y]$, and surjectivity of $q_j$ yields the bracket identity. This is a finite-dimensional module of the same solvable $\mathfrak g$ over $\mathbb C$. Apply the common eigenvector theorem to get a line $L_j\subset V/V_j$ on which $X_j$ acts by a scalar $\lambda_{j+1}(X)$ for every $X\in\mathfrak g$.

Set $V_{j+1}=q_j^{-1}(L_j)$. The inverse-image formula gives $XV_{j+1}\subset V_{j+1}$ and $\dim V_{j+1}=j+1$. For the group, the action on $V/V_j$ is the one induced by the original action, because $V_j$ is already $G$-invariant. Lemma 1 gives $q_j\exp X=\exp(X_j)q_j$. The exponential on $L_j$ is multiplication by $e^{\lambda_{j+1}(X)}$, so every original $\exp X$ preserves $q_j^{-1}(L_j)$. By Lemma 2 the whole original $G$ preserves that inverse image. Iterating gives a full flag in $V$. In dimension zero the empty basis and the trivial flag already suffice.

Choose $v_j\in V_j$ lifting a nonzero vector of $V_j/V_{j-1}$. Inductively the first $j$ vectors form a basis of $V_j$. The $j$th column of each group matrix is the coordinate vector of $gv_j\in V_j$, so every entry below its diagonal is zero in this single basis. $\square$

## What the hypotheses do

**Without connectedness.** Let $\omega=e^{2\pi i/3}$ and take $R=\operatorname{diag}(\omega,\omega^{-1})$ and $S=\begin{pmatrix}0&1\\1&0\end{pmatrix}$ on $\mathbb C^2$. The relations $R^3=S^2=I$ and $SRS=R^{-1}$ show that the generated group consists of $R^j$ and $SR^j$ for $0\leq j<3$. They are six distinct matrices, with a cyclic normal subgroup of index two. The group is finite and discrete, with zero Lie algebra, so every line is infinitesimally invariant. A group-invariant line must be an eigenspace of $R$, hence one of the two coordinate axes. The matrix $S$ exchanges those axes. Thus there is no common line.

**Without solvability.** The determinant-one group $SL_2(\mathbb C)$ is a complex Lie subgroup. Expanding $\det(I+tY)$ shows that at any $g$ of determinant one the derivative in direction $gY$ is $\operatorname{tr}Y$. This derivative is surjective, so the level set is an embedded complex submanifold. For connectedness, put $U(t)=I+tE_{12}$ and $L(t)=I+tE_{21}$. For a determinant-one matrix with upper-left entry $a\ne0$ and other off-diagonal entries $b,c$, direct multiplication gives

$$
\begin{pmatrix}a&b\\c&d\end{pmatrix}
=L(c/a)\operatorname{diag}(a,a^{-1})U(b/a).
$$

Each factor is joined to $I$ by a path, using linear paths for the two unipotents and a path in $\mathbb C^\times$ for $a$. If $a=0$, then $c\ne 0$, so left multiplication by $U(1)$ reduces to the previous case, and $U(-1)$ is joined to $I$. Therefore the group is path connected. In its Lie algebra the traceless matrices $H_0=\operatorname{diag}(1,-1)$, $E_{12}$ and $E_{21}$ form a basis. Their brackets $[H_0,E_{12}]=2E_{12}$, $[H_0,E_{21}]=-2E_{21}$, and $[E_{12},E_{21}]=H_0$ show that the derived algebra is the whole algebra. A line invariant under $U(1)$ is an eigenline of $U(1)$ and must be $\ker E_{12}$. Invariance under $L(1)$ requires the distinct line $\ker E_{21}$. There is no full invariant flag.

## Remarks on representations and scope

The scalar $\chi_j(g)$ of $g$ on $V_j/V_{j-1}$ gives a homomorphism $G\to\mathbb C^\times$, because the induced maps on the line multiply. It is holomorphic since it is a diagonal entry in a fixed basis, and $\chi_j(\exp X)=e^{\lambda_j(X)}$. The flag is a filtration by subrepresentations. For example, the standard line of $B_2$ has no invariant complement: the only line preserved by $I+E_{12}$ is $\mathbb C e_1$.

The proof uses the analytic topology and the inverse function theorem on a complex Lie group. The algebraic version of Lie–Kolchin uses Zariski connectedness in its hypotheses. The analytic proof here establishes the result with manifold connectedness in the stated matrix Lie group setting.

For [Chapter 12, P14](12-galois-representations-and-local-langlands.md#lie-kolchin-representation-companion), the transferable background is how a group action gives a tangent action, and how a flag of the latter can yield characters of the former on actual subquotients. The fixed archive contains a local exponential intertwining argument for isometric embeddings of matrix spaces, and fixed Mathlib contains the common-weight result and the exponential closure of block upper triangular matrices. The source search found no direct archive consumer of the solvable connected-group theorem. This is classical background for the representation material in P14. [Source register](../sources/SOURCES.md#ch12-lie-kolchin-sources)
