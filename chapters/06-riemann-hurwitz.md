# Curve covers and the Riemann–Hurwitz formula

## Motivation

A function on a smooth projective curve gives a map to the projective line. The degree tells us how many points to expect in a general fibre. At an exceptional value some of these points merge, and their local orders record how many sheets meet. The Riemann–Hurwitz formula recovers the genus from the degree and these local orders.

In [§6.3.1](06-stepanovs-method-and-multiplicity.md#631-hasseschmidt-higher-derivations-and-curve-function-fields), Stepanov's function-field model uses genus in the dimension of pole spaces and uses orders of vanishing to measure multiplicity. Here we compute genus from a cover over the complex numbers and explain the characteristic-zero function-field comparison. The finite-field applications in Chapter 6 require the appropriate tame or wild algebraic formula. In [Chapter 12](12-galois-representations-and-local-langlands.md#from-a-general-projection-to-a-reduced-origin-fibre), the same count explains why four slopes are exceptional for the residual projection of a cubic. The proof and examples in this companion are classical [Expository] background. [Source register](../sources/SOURCES.md#ch06-riemann-hurwitz-sources)

## A first example

On the sphere, $w=z^m$ for an integer $m\ge 1$ has $m$ distinct preimages over each nonzero finite value. At $0$ all $m$ sheets meet. At infinity use $u=1/z$ and $v=1/w$. The equation becomes $v=u^m$, so all $m$ sheets meet there too. On the remaining chart $m z^{m-1}$ is nonzero at every $z\ne 0$. Each endpoint loses $m-1$ distinct points compared with a generic fibre. The formula below predicts $-2=-2m+2(m-1)$, as required for a sphere covering a sphere. When $m=1$, the two endpoint contributions are zero.

## Definitions

Let $f:X\to Y$ be a nonconstant holomorphic map of compact connected Riemann surfaces. At $p\in X$ let $q=f(p)$ and choose local coordinates $z,w$ vanishing at $p,q$. The **ramification index** or **local degree** $e_p$ is the order of the zero of $w\circ f$ at $p$. A change of either coordinate multiplies the first nonzero Taylor coefficient by a nonzero factor and preserves this order. A point $p$ with $e_p>1$ is a **ramification point**. Its image is a **branch value**. A branch value can have unramified points in its fibre as well.

The **degree** $d$ will be the number of points in a fibre away from all branch values. The next lemmas justify that definition and determine the count at every value. The genus $g(S)$ is the topological genus of the closed orientable surface underlying a compact Riemann surface $S$.

## Local form and degree

**Lemma 1 (local power map) [Expository].** There are coordinates at $p$ and $q$ in which $f$ is $w=z^{e_p}$. In these coordinates $f$ is a local biholomorphism exactly when $e_p=1$.

**Proof.** The Taylor expansion in the original coordinates has the form $w\circ f=z^{e_p}a(z)$ with $a(0)\ne 0$. A constant Taylor expansion would make $f$ constant on a neighbourhood and hence on $X$, by the identity theorem. On a small disk where $a$ has no zeros, a holomorphic logarithm gives a holomorphic $e_p$-th root $b$ of $a$. The new source coordinate $zb(z)$ has derivative $b(0)\ne0$ and is valid by the holomorphic inverse function theorem. In this coordinate the required equation holds, including after shrinking to concentric coordinate disks. The criterion follows from the derivative of the power map. $\square$

**Lemma 2 (finite branching and weighted fibres) [Expository].** The map is onto, every fibre is finite, there are finitely many branch values, and for every $q\in Y$,
$$
\sum_{f(p)=q}e_p=d .
$$

**Proof.** Lemma 1 makes the map open. Its image is compact and hence closed in $Y$, so connectedness gives surjectivity. Each fibre is closed and locally discrete by the local power form. Each point has a neighbourhood with no ramification points other than possibly its centre, again by the power form. The ramification set is closed because the derivative is continuous in local charts. Compactness now gives finiteness of the fibres and of the ramification set, and therefore of its image $B$.

For a particular $q$, take pairwise disjoint coordinate disks around all $p\in f^{-1}(q)$, with the same target coordinate in their power equations. The compact complement of their union has image missing $q$. Choose a smaller target disk $D$ disjoint from that image and small enough that its preimage inside each source disk is exactly the disk cut out by $|z|^{e_p}<\operatorname{radius}(D)$. We can choose the radius with the same preimage description up to and including the boundary and on a slightly larger disk. Over a noncentral point of $D$ there are $e_p$ distinct preimages in that component. In particular the restriction over $Y\setminus B$ is a covering and the ordinary fibre size is locally constant there. A connected surface with finitely many points removed is path connected. Paths joining remaining points can be made to bypass the deleted points by arcs in small coordinate disks around them. Thus a single number $d$ is the fibre size there. Taking $D$ to meet $B$ at most at $q$ proves the displayed sum. $\square$

**Local differential.** For a nonzero meromorphic differential $\eta=a(w)\,dw$ at $q$, Lemma 1 gives
$$
\operatorname{ord}_p(f^*\eta)=e_p\operatorname{ord}_q(\eta)+e_p-1.
$$
Indeed the coefficient of $dz$ is $a(z^{e_p})e_pz^{e_p-1}$. The first term comes from pulling back the coefficient, and the second comes from the derivative. In particular $e_p-1$ is the vanishing order of the pullback of a local coordinate differential. We will prove the global formula by counting cells.

## The Euler count

**Theorem (Riemann–Hurwitz) [Expository].** For $f$ as above,
$$
2g(X)-2=d\bigl(2g(Y)-2\bigr)+\sum_{p\in X}(e_p-1).
$$

**Topological inputs.** We use the classical triangulation theorem for compact surfaces, in its boundary form. A compact surface with boundary has a finite triangulation with the boundary a subcomplex. We use the Euler characteristic of a finite cell decomposition, the alternating sum of its cell counts, and the classification of compact connected orientable surfaces, which gives $\chi(S)=2-2g(S)$ for a closed surface. The complex charts supply the orientation. Teleman's Lecture 7 describes the triangulation and Euler characteristic inputs and the classical counting argument. [Whitehead’s boundary form, Milnor–Stasheff, §20](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/milnstas.pdf#page=236) · [Teleman, §§7.7–7.15, pp. 24–26](https://math.berkeley.edu/~teleman/math/Riemann.pdf)

**Proof.** For each branch value $q$ take a small closed coordinate disk $D_q$ as in Lemma 2, disjoint from the other disks, and set $Y_0=Y\setminus\bigcup_{q\in B}\operatorname{int}(D_q)$. The triangulation of $Y_0$ avoids the branch values. The restriction over $Y_0$ is a $d$-sheeted covering, including along its boundary, since it is the restriction of the covering over $Y\setminus B$.

The covering over each closed simplex of the triangulation is trivial. To see this, fix one point of the simplex and lift paths from it starting at each of its $d$ preimages. The simplex is contractible, so homotopy lifting makes the endpoint independent of the path. These $d$ sections are continuous by local triviality and exhaust the preimage. They give $d$ closed copies of each simplex that meet along lifted faces, since the sheets restrict to sections on those faces. The lifted triangulation has $d$ times as many vertices, edges and triangles as the triangulation of $Y_0$.

Fill in each $D_q$ by adding its centre as a vertex and drawing radial edges in the target coordinate to each boundary vertex. If the boundary has $n_q$ vertices and $n_q$ edges, the new cells in $D_q$ are one vertex, $n_q$ radial edges and $n_q$ sectors. The sectors are disks, bounded by two radial edges and one boundary edge. Over $D_q$, each component of the inverse image is one closed disk with centre $p$ and map $z\mapsto z^{e_p}$. Its boundary covers the target circle $e_p$ times. The radial edges upstairs meet at $p$, and the inverse image of each open sector consists of $e_p$ open sectors in that component, given by the $e_p$ angular intervals mapping to the target interval. Their closures are disks attached along the lifted radial and boundary edges, so together with the lifted exterior triangulation they give a finite cell decomposition of $X$.

Summing these additions over the fibre above $q$ gives $d n_q$ new edges and $d n_q$ new faces since $\sum_{f(p)=q}e_p=d$. The number of new vertices is $\#f^{-1}(q)=d-\sum_{f(p)=q}(e_p-1)$. If $V_S,E_S,F_S$ denote the full cell counts on either surface $S$, we obtain
$$
V_X=d V_Y-\sum_{p\in X}(e_p-1),\qquad E_X=d E_Y,\qquad F_X=d F_Y.
$$
When $B$ is empty the lifting argument already gives all three counts. Taking the alternating sum gives $\chi(X)=d\chi(Y)-\sum_p(e_p-1)$. Inserting the two surface Euler characteristics and multiplying by $-1$ yields the formula. $\square$

## Two-sheeted covers from a squarefree polynomial

Take $P\in\mathbb C[x]$ squarefree of degree $n\ge1$, and start with $y^2=P(x)$. The affine curve is smooth because a singular point would have $y=P(x)=P'(x)=0$. Away from the roots each finite fibre of $x$ has two points, with $x$ a local coordinate by the implicit function theorem. At a root $a$, the equation is $y^2=(x-a)P_1(x)$, where $P_1(a)\ne0$. There $y$ is a local coordinate and $x-a$ has order two. Thus each root contributes one index-two point. The sheets over the complement of the roots are joined by the monodromy around any simple root, which interchanges them by the local power map. This gives connectedness.

Use $u=1/x$ and $A(u)=u^nP(1/u)$, so $A(0)$ is the nonzero leading coefficient. The infinity charts are obtained by using $v=u^{g+1}y$ in each of the following two cases. They are smooth at $u=0$ and glue to the finite chart over $u\ne0$. They give the smooth compact completion, as can also be seen by covering it by the preimages of closed disks in the $x$ and $u$ coordinates. Each such preimage is closed and bounded in its chart by the equation for $y$ or $v$.

- If $n=2g+1$, the equation is $v^2=uA(u)$. There is one point at infinity, with local coordinate $v$ and $\operatorname{ord}(u)=2$. Hence $\operatorname{ord}(x)=-2$ and $\operatorname{ord}(y)=1-2(g+1)=-n$. The ramification sum is $n+1$ and $2g(X)-2=-4+n+1=2g-2$.
- If $n=2g+2$, the equation is $v^2=A(u)$. The two values $v=\pm\sqrt{A(0)}$ give two points at infinity. At each, $u$ is a local coordinate since $2v\ne0$, so neither is ramified. The ramification sum is $n$ and $2g(X)-2=-4+n=2g-2$.

For a cubic with three distinct roots this gives a double cover of $\mathbb P^1$ with three finite branch values and one at infinity. The four contributions give $-4+4=0$, so the smooth projective cubic has genus one. Its single point at infinity gives the marked point of the elliptic curve. For $y^2=x^3-x$ the four branch values of the map $x$ are $-1,0,1,\infty$. The projection used in Chapter 12 is a different degree-two function.

## The four slopes in Chapter 12

Keep the coordinates of the [reduced projection example](12-galois-representations-and-local-langlands.md#from-a-general-projection-to-a-reduced-origin-fibre). Let $E$ be $y^2=x^3-x$, $P_0=(0,0)$ and $O=[0:1:0]$ in homogeneous coordinates $[x:y:z]$. The auxiliary function $t=y+cx$ on the affine chart $z=1$ comes from the pencil $F_c=y+cx$ with denominator $f_0=z$. Its origin fibre always contains $P_0$. The residual projection is $\pi=y/x$, with slope coordinate $s=\pi$.

At $P_0$ the implicit function theorem gives parameter $y$ and the identity $y^2=x(x^2-1)$ gives $\operatorname{ord}_{P_0}x=2$. Thus $\pi$ has a simple pole at $P_0$. At $O$ the cubic infinity chart gives $\operatorname{ord}_O x=-2$ and $\operatorname{ord}_O y=-3$ for the affine functions, so $\pi$ also has a simple pole at $O$. Everywhere else the affine denominator $x$ is nonzero. In particular these are the only poles, $\pi^{-1}(\infty)=\{P_0,O\}$ and both indices are one. Applying Lemma 2 to the fibre at infinity gives $\deg\pi=2$. The relation $s^2=x-1/x$ also gives $[\mathbb C(E):\mathbb C(s)]=2$ directly. The polynomial $x^2-s^2x-1$ has discriminant $s^4+4$, which has simple zeros and is therefore no square in $\mathbb C(s)$.

For any finite $s$, the fibre is described by $y=sx$ and $x^2-s^2x-1=0$. The constant term $-1$ ensures $x\ne0$. With distinct roots the fibre consists of two points and both indices are one by Lemma 2. At a discriminant zero it consists of a single point, with index two by the same lemma. The origin fibre of $t=y+cx$ has $s=-c$ for its residual points. The following table gives the double root $x=c^2/2$ and its $y=-cx$ for each zero of $c^4+4$.

| Bad parameter $c$ | Branch slope $s=-c$ | Residual double point $(x,y)$ |
| --- | --- | --- |
| $1+i$ | $-1-i$ | $(i,1-i)$ |
| $-1-i$ | $1+i$ | $(i,-1+i)$ |
| $1-i$ | $-1+i$ | $(-i,1+i)$ |
| $-1+i$ | $1-i$ | $(-i,-1-i)$ |

Independently, Riemann–Hurwitz gives $0=2(-2)+\sum_p(e_p-1)$. For a cover of degree two, an index-two point is the only point over its branch value. The sum of four therefore counts four distinct branch values. The discriminant identifies those four slopes and Lemma 2 excludes ramification over infinity.

In the $t$-fibre, the factor $x$ in $x(x^2-c^2x-1)$ comes from $P_0$. Its root is simple for every $c$, in agreement with the first-order term $y$ of $t$ there. The remaining factor gives two distinct points exactly when $c^4+4\ne0$. This range includes $c=0$. The four excluded parameters are the negatives of the four branch slopes. The degree-two map $\pi$ compares members of the pencil. For fixed $c$, the pole orders of $y$ and $x$ at $O$ differ, so $t=y+cx$ has a pole of order three there for every $c$. It gives a degree-three map with the single point $O$ of index three over infinity.

## Function fields and the characteristic boundary

**Corollary (algebraically closed constants of characteristic zero) [Expository].** Let $L/K$ be a finite extension of one-variable function fields over an algebraically closed field $k$ of characteristic zero. Use the smooth projective models $X,Y$ of $L,K$ and set $g(X)=\dim_k H^0(X,\Omega^1_{X/k})$ and likewise for $Y$. For a closed point $p$ of $X$ over $q$ of $Y$, let $e_p=\operatorname{ord}_p(f^*t_q)$ for any uniformizer $t_q$ of $Y$ at $q$. Then the displayed Riemann–Hurwitz formula holds with $d=[L:K]$.

**Proof.** The classical curve–function-field correspondence gives the finite map $f:X\to Y$ from $K\subset L$. The extension is separable by characteristic zero. Over $\mathbb C$, analytification gives compact connected Riemann surfaces and a holomorphic map. Smooth local rings and their holomorphic counterparts have canonically isomorphic completions, both power series rings in an algebraic uniformizer, so the order of a pulled-back uniformizer is preserved. A finite morphism between smooth curves is flat because the finite module over a local discrete valuation ring is torsion-free. Its rank is the field degree, and at an unramified fibre each point has length one. Thus the analytic degree equals the field degree. Serre's projective GAGA comparison identifies global algebraic regular one-forms with global holomorphic one-forms. The Hodge decomposition on a compact Riemann surface identifies the dimension of the latter with the topological genus: the two conjugate summands of $H^1(S,\mathbb C)$ have equal dimension, and $\dim H^1(S,\mathbb C)=2g(S)$. These comparisons give the result over $\mathbb C$. [Curve–function-field correspondence](https://stacks.math.columbia.edu/tag/0BY1) · [Serre, GAGA, Théorèmes 1–3](https://www.numdam.org/item/AIF_1956__6__1_0/) · [Freitag, de Rham–Hodge theorem](https://www.mathi.uni-heidelberg.de/~freitag/skripten/riemfl.pdf#page=96)

For general $k$, choose a finitely generated subfield of $k$ over $\mathbb Q$ over which the two smooth projective geometrically connected curves and the finite map are defined. Such a field is obtained by descending their finite presentations and morphism, with the stated properties checked by field extension. Pass to its algebraic closure inside $k$ and embed that closure into $\mathbb C$ by choosing complex images of a finite transcendence basis and extending the embedding algebraically. Over algebraically closed fields, extension preserves all the data of the formula. The generic rank is the rank of the finite flat module, and the dimension of the space of differentials is preserved by coherent cohomology base change over a field. [Flat base change](https://stacks.math.columbia.edu/tag/02KH)

For the indices, the map of line bundles $f^*\Omega^1_{Y/k}\to\Omega^1_{X/k}$ is generically nonzero by separability. Its cokernel has finite support. Field extension takes each supported point, with its residue field equal to the algebraically closed base, to one point, with the same local length. In a local parameter $z$ the coefficient of the differential of a pulled-back parameter $z^{e_p}a(z)$, with $a$ a unit, has order $e_p-1$ in characteristic zero. The local lengths are exactly these orders. Thus the total in the analytic theorem equals the total over $k$. $\square$

**Inseparable control.** Over an algebraically closed field of characteristic $\ell>0$, the relative Frobenius of $\mathbb P^1$, after identifying the twist with $\mathbb P^1$, is $t=x^\ell$. The extension $k(x)/k(t)$ has degree $\ell$ and is purely inseparable. Over every finite value $a$, the unique preimage $b$ satisfies $x^\ell-a=(x-b)^\ell$. Inverse coordinates give the same index $\ell$ at infinity. Thus the differential vanishes identically and the set of points of index greater than one is infinite. A finite sum of the analytic type does not exist.

**Wild separable control.** In positive characteristic over algebraically closed constants, for a finite separable morphism of smooth projective curves the algebraic formula is $2g(X)-2=d(2g(Y)-2)+\sum_p\delta_p$, with the **different exponent** $\delta_p$ at each point. In completed local parameters $z$ at $p$ and $t$ at $q$, write $f^*t=z^{e_p}a(z)$ for a unit $a$. The local different is generated by the coefficient of $dz$ in $d(f^*t)$, by the different formula for smooth curves. The coefficient is
$$
e_pz^{e_p-1}a(z)+z^{e_p}a'(z).
$$
When the characteristic is prime to $e_p$, its order is $e_p-1$. When the characteristic divides $e_p$, the first term vanishes and its order is strictly greater than $e_p-1$. Separability ensures a nonzero differential at the generic point, so the different has finite support. For example $t=x^\ell-x$ has degree $\ell$ and derivative $-1$ on the finite chart. At infinity, $z=1/x$ and the target parameter is $1/t=z^\ell/(1-z^{\ell-1})$. The index is $\ell$, while the derivative is $(\ell-1)z^{2\ell-2}/(1-z^{\ell-1})^2$, of order $2\ell-2$. This is the entire different contribution, giving $-2=-2\ell+(2\ell-2)$ for the two spheres' algebraic models. Using only $e_p-1$ would instead give $-\ell-1$. This distinction matters for the Artin–Schreier genus used in Chapter 6. [Stacks Project, §§49.12 and 53.12](https://stacks.math.columbia.edu/tag/0BWJ) · [Tame and wild terms](https://stacks.math.columbia.edu/tag/0C1B)

**Archive scope.** The fixed sources supply curve function fields and affine charts, normalization in a finite extension, and differential maps for separable field extensions. The cited consumers use these for cohomology pullback, trace comparison and chart compatibility. The P7 count uses its own chain inputs. The local source audit located no full production proof of the compact-surface Euler count at the fixed pin. The textbook proof above supplies that classical step. The source register also credits the independent ATLAS formalization of the local form, finiteness and weighted fibre degree. [Declaration and consumer map](../sources/SOURCES.md#ch06-riemann-hurwitz-sources)
