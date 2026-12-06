# Finite Galois descent for semilinear vector spaces

## Motivation

Suppose a change of scalars from $k$ to $E$ gives a vector space whose coordinates are easier to work with. An automorphism of $E$ over $k$ can then act both on the coefficients and on the coordinate columns. Can we choose columns so that only the coefficients move? Over a finite Galois extension, the answer is yes as soon as those maps form a semilinear action of the Galois group. The vectors fixed by the action are exactly the vectors with base-field coordinates in the resulting basis.

In the [period coefficient argument of §6.4.26](06-stepanovs-method-and-multiplicity.md#semilinear-coordinate-descent), the independent fixed columns are already supplied. Here we start with the action and construct a basis of fixed columns. The related [period comparison in §6.4.25](06-stepanovs-method-and-multiplicity.md#period-ring-full-rank-surjectivity) takes place over a period ring and has its own rank and unit inputs.

## Two quadratic examples

### A shear over the Gaussian rationals

Put $E=\mathbb Q(i)$, $k=\mathbb Q$ and let $s$ be conjugation. The polynomial $X^2+1$ is irreducible over $\mathbb Q$ and has distinct roots $i,-i$ in $E$. Thus $G=\{1,s\}$, and $E^G=\mathbb Q$. On $W=E^2$ take $T_1=\mathrm{id}$ and
$$
T_s(x,y)=(\bar x+2i\bar y,\bar y),\qquad
A_s=\begin{pmatrix}1&2i\\0&1\end{pmatrix}.
$$
This map is additive and $T_s(\lambda v)=\bar\lambda T_s(v)$. Applying it twice gives
$$
T_s^2(x,y)=(x-2iy+2iy,y)=(x,y).
$$
A fixed vector has $y=b$ rational. Writing $x=a+ci$ with $a,c\in\mathbb Q$, the first equation is $a+ci=a-ci+2ib$, so $c=b$. Every fixed vector therefore has a unique expression $a u_1+b u_2$ with
$$
u_1=(1,0),\qquad u_2=(i,1),\qquad
B=\begin{pmatrix}1&i\\0&1\end{pmatrix},\qquad
B^{-1}=\begin{pmatrix}1&-i\\0&1\end{pmatrix}.
$$
The first column is fixed directly. The second goes to $(-i+2i,1)=(i,1)$. The determinant of $B$ is $1$, so the columns are a basis over $E$ as well. The matrix identities are $A_s\bar B=B$ and $B(\bar B)^{-1}=A_s$, since $(\bar B)^{-1}$ has upper-right entry $i$.

Using the fixed basis on the tensor side, define $\Phi(a\otimes v)=av$. Its inverse on an arbitrary column is
$$
\Psi(x,y)=(x-iy)\otimes u_1+y\otimes u_2.
$$
Indeed $\Phi\Psi(x,y)=(x-iy+iy,y)=(x,y)$. For $\lambda\in E$ and $a,b\in k$, the other composition is
$$
\Psi\Phi\bigl(\lambda\otimes(a u_1+b u_2)\bigr)
=(\lambda(a+ib)-i\lambda b)\otimes u_1+\lambda b\otimes u_2
=\lambda\otimes(a u_1+b u_2).
$$
The final equality uses tensor balance over $\mathbb Q$. Pure tensors span, so this computation covers every tensor.

### Swapping coordinates over nine elements

Put $k=\mathbb F_3$ and $E=k[j]$ with $j^2=-1=2$. The squares in $k$ are $0,1$, so $X^2+1$ is irreducible and its two roots $j,-j$ are distinct. The nonidentity automorphism is $s(z)=z^3$. For $z=a+bj$ with $a,b\in k$ it gives $z^3=a-bj$, so the fixed field is $k$. Take $W=E^2$ and let
$$
T_s(x,y)=(s(y),s(x)),\qquad T_1=\mathrm{id},\qquad
A_s=\begin{pmatrix}0&1\\1&0\end{pmatrix}.
$$
The scalar rule follows in both coordinates and $T_s^2(x,y)=(s^2(x),s^2(y))=(x,y)$. A fixed vector has $y=s(x)$, and $x=a+bj$ gives the unique expression $a v_1+b v_2$ with
$$
v_1=(1,1),\qquad v_2=(j,-j),\qquad
B=\begin{pmatrix}1&j\\1&-j\end{pmatrix},\qquad
B^{-1}=\begin{pmatrix}1/2&1/2\\1/(2j)&-1/(2j)\end{pmatrix}.
$$
Frobenius followed by the swap fixes $v_1$, and it sends $(j,-j)$ first to $(-j,j)$ and then back to $(j,-j)$. Here $\det B=-2j=j\ne 0$, and $1/2=2$ in $k$. The swap interchanges the rows of $s(B)$ to give $B$, so $A_s s(B)=B$ and $A_s=B s(B)^{-1}$.

On an arbitrary column put $\Psi(x,y)=p\otimes v_1+q\otimes v_2$ with $p=(x+y)/2$ and $q=(x-y)/(2j)$. Then
$$
\Phi\Psi(x,y)=(p+jq,p-jq)
=\left(\frac{x+y+x-y}{2},\frac{x+y-x+y}{2}\right)=(x,y).
$$
In the other direction, for $\lambda\in E$ and $a,b\in k$, the image of $\lambda\otimes(a v_1+b v_2)$ is $(\lambda(a+bj),\lambda(a-bj))$. The sum of the entries is $2\lambda a$ and the difference is $2j\lambda b$. Dividing gives $p=\lambda a$, $q=\lambda b$, and balancing gives $\Psi\Phi(\lambda\otimes(a v_1+b v_2))=\lambda\otimes(a v_1+b v_2)$. Again this extends by additivity. For instance $(x,y)=(1+j,2)$ gives $p=2j$ and $q=2+2j$, which recover $p+jq=1+j$ and $p-jq=2$.

## Semilinear actions and the scalar-extension map

Let $E/k$ be finite Galois with $G=\operatorname{Gal}(E/k)$. We use the finite Galois facts that $G$ is finite and $E^G=k$. Products $gh$ apply $h$ first. A **semilinear action** on an $E$-vector space $W$ is a family of additive maps $T_g:W\to W$ satisfying
$$
T_g(a w)=g(a)T_g(w),\qquad T_1=\mathrm{id}_W,\qquad T_g T_h=T_{gh}
$$
for all $g,h\in G$, $a\in E$ and $w\in W$. In particular each $T_g$ has inverse $T_{g^{-1}}$. The common fixed space $W^G=\{w:T_g(w)=w\text{ for all }g\in G\}$ is a $k$-vector space because each $g$ fixes $k$.

Write $\Phi_W:E\otimes_k W^G\to W$ for the map $a\otimes b\mapsto ab$. Multiplication is additive in both arguments and balances over $k$ since $(at)b=a(tb)$ for $t\in k$. This defines the map on the tensor product. The $E$-action on the first tensor factor makes $\Phi_W$ $E$-linear. Give the tensor product its standard action $a\otimes b\mapsto g(a)\otimes b$, well defined by the same balance. Then on a pure tensor $T_g\Phi_W(a\otimes b)=g(a)b$, so $\Phi_W$ intertwines the two actions.

## Two lemmas

**Lemma 1 (the orbit sum detects a nonzero vector after scaling).** Set $S(w)=\sum_{g\in G}T_g(w)$. Each $S(w)$ is fixed, and for every $w\ne 0$ there is an $a\in E$ such that $S(aw)\ne 0$. [Paper] [Conrad, Lemmas 2.12–2.13, p. 4](https://kconrad.math.uconn.edu/blurbs/galoistheory/galoisdescent.pdf#page=4)

**Proof.** The group law gives $T_h S(w)=\sum_g T_{hg}(w)=S(w)$ because left multiplication by $h$ permutes $G$. To prove detection, use [Artin independence](11-the-window-bound-vwin.md#114310-cyclic-hilbert-90-and-the-local-norm-index) in its scalar form. If all the sums $S(aw)=\sum_g g(a)T_g(w)$ vanish, apply an $E$-linear functional $f$ with $f(w)\ne 0$, obtained by extending $w$ to a basis and taking its coordinate. The result is the identity $\sum_g f(T_g(w))\,g(a)=0$ for every $a\in E$. The distinct maps $g:E\to E$ are linearly independent over $E$. In particular the coefficient at $g=1$ vanishes, giving $f(w)=0$, a contradiction. This applies in every characteristic. $\square$

**Lemma 2 (independence of fixed vectors).** Every $k$-linearly independent family in $W^G$ is $E$-linearly independent. [Paper] [Conrad, Theorem 2.14, proof on p. 5](https://kconrad.math.uconn.edu/blurbs/galoistheory/galoisdescent.pdf#page=5)

**Proof.** If there is a nontrivial $E$-relation, choose one with the fewest nonzero terms, retaining only those terms. Write it as $\sum_{j=1}^m a_j b_j=0$ and divide by its last coefficient so that $a_m=1$. Applying $T_g$ to the relation replaces each $a_j$ by $g(a_j)$ because each $b_j$ is fixed. Subtract the new relation from the old one. The last coefficient is zero, so minimality forces $a_j=g(a_j)$ for every $j$. This holds for every $g$, hence $a_j\in E^G=k$. The original normalized relation contradicts independence over $k$. $\square$

## The descent theorem

**Theorem.** For every finite Galois extension $E/k$ and every finite-dimensional $E$-space $W$ with a semilinear action of $G=\operatorname{Gal}(E/k)$, the map $\Phi_W$ is a natural $E$-linear isomorphism compatible with $G$. Also $\dim_k W^G=\dim_E W$. [Paper] [Conrad, Theorem 2.14 and proof, pp. 4–6](https://kconrad.math.uconn.edu/blurbs/galoistheory/galoisdescent.pdf#page=4)

**Proof.** Let $U=\operatorname{span}_E W^G$. It is stable under every $T_g$, since a sum of scalar multiples of fixed vectors is taken to the sum with the coefficients acted on by $g$. Consequently the maps $\overline T_g(w+U)=T_g(w)+U$ are well defined on $W/U$. They are additive and semilinear, and the identity and composition laws descend from $W$. The orbit sum on $W/U$ satisfies
$$
\sum_g\overline T_g(w+U)=S(w)+U=0
$$
for every $w$, because $S(w)\in W^G$. If $W/U$ contained a nonzero vector, Lemma 1 on the quotient would give a scalar multiple with nonzero orbit sum. Thus $U=W$.

Set $n=\dim_E W$. The space $W^G$ is finite-dimensional over $k$ since it is contained in the $k$-space $W$ of dimension $[E:k]n$. Choose a $k$-basis $b_1,\dots,b_d$ of $W^G$. It is $E$-independent by Lemma 2. Its $E$-span contains $W^G$, hence equals $U=W$. Therefore $d=n$, and every $w\in W$ can be written uniquely as $\sum_j a_j b_j$ with $a_j\in E$.

Define the $E$-linear map $\Psi_W$ by
$$
\Psi_W\left(\sum_j a_j b_j\right)=\sum_j a_j\otimes b_j.
$$
The uniqueness of coordinates defines $\Psi_W$ everywhere. We have $\Phi_W\Psi_W(w)=w$. For $b=\sum_j t_j b_j$ with $t_j\in k$, one has
$$
\Psi_W\Phi_W(a\otimes b)=\sum_j at_j\otimes b_j
=\sum_j a\otimes t_j b_j=a\otimes b.
$$
By additivity the two compositions are identities on their entire spaces. In dimension zero the basis and all sums are empty, and these identities are the identities of zero spaces. The inverse is intrinsic because an inverse to $\Phi_W$ is unique.

Finally, for any $G$-equivariant $E$-linear $f:W\to W'$, its restriction $f^G$ takes $W^G$ to $(W')^G$. Both $f\Phi_W$ and $\Phi_{W'}(1\otimes f^G)$ send $a\otimes b$ to $a f(b)$. This is naturality. In the other direction, for a finite-dimensional $k$-space $V$ give $E\otimes_k V$ the standard action. A $k$-basis $(v_j)$ extends to the $E$-basis $(1\otimes v_j)$. The fixed tensors are exactly the combinations of these basis vectors with coefficients in $E^G=k$, so $V\to(E\otimes_k V)^G$, $v\mapsto1\otimes v$, is a $k$-linear isomorphism. It commutes with base-field linear maps by its formula on $v$. Thus taking fixed vectors and extending scalars recover the two original spaces and actions. $\square$

## Matrices and the direction of the coboundary

For $n\ge 1$, choose any $E$-basis and write vectors as columns. For each $g$, its images of the basis vectors give the columns of a matrix $A_g$ with $T_g(x)=A_g g(x)$, where $g$ acts entrywise. The map $x\mapsto g(x)$ is bijective, and $T_g$ is bijective, so $A_g\in\mathrm{GL}_n(E)$. Applying $T_g$ to $T_h(x)$ gives $A_g g(A_h)(gh)(x)$. Since $(gh)(x)$ ranges over all columns, the group law is equivalent to
$$
A_1=I,\qquad A_{gh}=A_g\,g(A_h).
$$
Conversely a family satisfying these equations gives the semilinear action by the same formula. These are the $\mathrm{GL}_n$ cocycle equations for the entrywise action.

Let $B$ have the fixed basis vectors of the descent theorem as its columns in the original coordinates. The map $y\mapsto By$ takes fixed-basis coordinates to original coordinates, and $x\mapsto B^{-1}x$ goes back. In any such change of basis the action in the new coordinates is $y\mapsto B^{-1}A_g g(B)\,g(y)$. Because each column of $B$ is fixed, $A_g g(B)=B$, so the new matrix is $I$ and the new action is $y\mapsto g(y)$. In particular
$$
A_g=B\,g(B)^{-1}=C^{-1}g(C),\qquad C=B^{-1}.
$$
The inverse in the last expression reflects the direction of the coordinate map. Conversely, if a single $C\in\mathrm{GL}_n(E)$ satisfies the right-hand formula for all $g$, put $B=C^{-1}$. Then $A_g g(B)=C^{-1}g(C)g(C^{-1})=B$, so its columns are fixed. The formula satisfies the cocycle equation since the adjacent $g(C)$ and $g(C^{-1})$ cancel. The same fixed-space conclusion in dimension zero is already included in the theorem.

## What the group law supplies

Over $\mathbb Q(i)/\mathbb Q$, keep $T_1=\mathrm{id}$ but on the one-dimensional $E$-space $W=E$ set $T_s(z)=2\bar z$. Both maps are additive bijections and satisfy their respective scalar rules. The cocycle identity at $(s,s)$ would require $2s(2)=1$. In fact $T_s^2(z)=4z$. A common fixed vector would satisfy both $T_s(z)=z$ and $4z=z$, hence $z=0$. The scalar-extension map has zero source and nonzero target. Here the orbit sum of $1$ is $3$, and $T_s(3)=6$, so the first step of Lemma 1 also fails. [Expository]

## How the nearby descent arguments differ

**Fixed period coordinates.** For each specified automorphism in [§6.4.26](06-stepanovs-method-and-multiplicity.md#semilinear-coordinate-descent), the A2 lemma takes an additive map, a scalar function, a finite independent family of pointwise fixed columns and a fixed linear combination. It shows that each coordinate is fixed by that scalar function. In the period consumers the columns are taken from the already specified fixed-period space. The fixed-field calculation in the ambient algebraic closure then places the coefficients in $H\cap U$ for the actual field of restriction $H$ and the algebraic unramified field $U$. The finite Galois theorem above quantifies over actions on all of $W$ and furnishes fixed spanning columns. The period comparison in §6.4.25 uses separate hypotheses for spanning over its period ring. [Lean, read] [A2 declaration map](../sources/SOURCES.md#ch06-finite-galois-semilinear-descent-sources)

**Commutative tensor Hilbert 90.** The [Chapter 12 producer](12-galois-representations-and-local-langlands.md#how-norm-one-produces-a-unit-frobenius-coboundary) takes a positive integer $r$, a finite commutative $\mathbb Q_p$-algebra $D$ and a unit $a$ in $A=D\otimes_{\mathbb Q_p}\operatorname{Qr}(p,r)$ of Frobenius norm one. The twisted operator $w\mapsto\sigma(w)a^{-1}$ has period dividing $r$. The published cyclic fixed-span argument is the analogue of the spanning step, and avoiding the finitely many maximal ideals supplies a fixed **unit** $u$ with $a=u^{-1}\sigma(u)$ in $A$. The matrix corollary quantifies over all $\mathrm{GL}_n(E)$ cocycles for a finite Galois group and returns an invertible change of vector-space basis. A fixed vector in the commutative tensor algebra may be a nonunit, so that application's additional unit argument has a separate role.

**Trace descent.** The [Chapter 11 trace retraction](11-normalized-traces-and-idele-class-injectivity.md#definitions-and-the-local-trace-lemma) is defined for each finite extension of number fields, including non-Galois extensions. It divides the trace by the degree and is a left inverse on the given diagonal adèle embedding. It sends a principal generator upstairs to a generator downstairs when the extension of the given downstairs idèle is principal. The same companion's fixed-idèle theorem adds a Galois hypothesis and compares fixed units of the given adèle ring with the image of the downstairs units. Here the action on $W$ is arbitrary subject to the semilinear action laws. Its unnormalized orbit sum provides fixed vectors after varying the input scalar. There is no division by $|G|$. For instance in characteristic $3$, the natural action of the order-three group of $\mathbb F_{27}/\mathbb F_3$ gives $S(1)=0$, while Lemma 1 still guarantees some $a$ with $S(a)\ne 0$.

**Trace-dual coordinates over finite fields.** The archive's finite-field descent takes a generator $s$ of the scalar Galois group, an $s$-semilinear operator $T$ with $T^{[E:k]}=1$, and a $k$-basis $(e_i)$ of $E$ with trace dual $(d_i)$. It proves that tuples of $T$-fixed vectors map bijectively onto $W$ by $(w_i)\mapsto\sum_i e_i w_i$, with inverse coordinates $\sum_j T^j(d_i w)$ for $0\le j<[E:k]$. The field basis indexes the coordinates in this formula. Our tensor inverse uses a basis of the fixed vector space and takes the whole finite Galois group as input. Conrad also describes the trace-dual formula on p. 6. [Lean, read] [Finite-field trace and dual bases](05-finite-field-normal-bases.md#the-trace-dual-of-a-normal-basis-expository) · [Archive source register](../sources/SOURCES.md#ch05-finite-field-normal-basis)

**Speiser's spanning step in the archive.** A2 also produces a fixed span for a finite family of distinct coefficient embeddings in a larger field. Its hypotheses include stability of the specified subspace and pointwise fixation on that space by elements inducing the identity embedding. The proof uses Artin independence to isolate the identity embedding by a linear combination of evaluation vectors. For an action of $\operatorname{Gal}(E/k)$ on $W$, the scalar embeddings are the distinct automorphisms of $E$, and that identity condition is $T_1=\mathrm{id}$. The span clause of the theorem above is the resulting finite-field-extension specialization. Lemma 2 and the tensor identities give the rest of the comparison. [Lean, read] [Proof-body locations](../sources/SOURCES.md#ch06-finite-galois-semilinear-descent-sources)

The descent theorem and its proof are classical. This companion gives the tensor and matrix coordinate calculations in the two models and the group-law counterexample. The original period and tensor-algebra correspondences have their own proof-body readings. [Declaration map and evidence status](../sources/SOURCES.md#ch06-finite-galois-semilinear-descent-sources)
