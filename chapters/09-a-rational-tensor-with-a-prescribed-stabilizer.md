# A rational tensor with a prescribed stabilizer

## Motivation

A tensor gives polynomial equations for the matrices that fix it. In the ClassFin argument we need to go in the other direction. Starting with a subgroup $\Gamma$ of the determinant-one matrices, we want a rational tensor tuple $t$ whose stabilizer inside $\mathrm{SL}$ is exactly $\Gamma$. We also need the orbit of that very tuple to be closed in its coordinate space. The stabilizer describes the fiber over $t$. Closedness controls all the values of the orbit map, including limits.

The construction uses the full matrix-entry ring. An invariant polynomial has the same value at $Y$ and $gY$ for $g\in\Gamma$. A fixed tensor row gives such functions because acting on the row by $gY$ means acting first by $g$ and then by $Y$. Collect enough rational fixed rows to express every invariant through their coordinates. The same list can then detect the fiber over the identity and describe the full determinant-one image.

## Examples

### The diagonal torus in $\mathrm{SL}_2$ [Expository]

Write $e_1,e_2$ for the two standard rows and $Y=\begin{pmatrix}a&b\\c&d\end{pmatrix}$, with $ad-bc=1$. Use two degree-two blocks, $t=(e_1\otimes e_2,e_2\otimes e_1)$. Both are fixed by $\operatorname{diag}(s,s^{-1})$, because the two slot scalars multiply to $1$. In the slot order $11,12,21,22$ the action is
$$
t\cdot Y=((ac,ad,bc,bd),(ac,bc,ad,bd)).
$$
If $Y$ fixes $t$, then $ad=1$ and $ac=bd=0$. Since $a$ and $d$ are nonzero, $c=b=0$. Thus the torus is the exact stabilizer.

Arrange the two blocks as $2$-by-$2$ arrays $M,N$, with the two output slots indexing rows and columns. The orbit has equations
$$
N=M^{\mathsf T},\qquad \det M=0,\qquad M_{12}-M_{21}=1.
$$
Indeed $M=(a,b)^{\mathsf T}(c,d)$, giving the transpose relation and the determinant condition, and the last equation is $ad-bc=1$. Conversely the last equation makes $M$ nonzero. Choose a nonzero column. The determinant condition makes every column a multiple of it, so write $M=u v^{\mathsf T}$ with column vectors $u,v$. Use $u^{\mathsf T}$ and $v^{\mathsf T}$ as the rows of $Y$. The last equation gives $\det Y=1$, and this one $Y$ produces both blocks. The equations therefore cut out the orbit itself. All four products between the two rows occur. These are the degree-two generators of the torus invariants, as can be seen by pairing first-row and second-row factors in each weight-zero monomial.

### The central subgroup in $\mathrm{SL}_2$ [Expository]

For $\Gamma=\{I,-I\}$, take all four ordered input rows $e_i\otimes e_j$, with $i,j\in\{1,2\}$, as four degree-two blocks. Add a degree-zero block with value $1$. The degree-two blocks are fixed by $-I$ because each slot contributes one minus sign. The degree-zero block is fixed by every matrix.

For the block $(i,j)$ and the output slots $(k,l)$, the value is $Y_{ik}Y_{jl}$. Reindex these sixteen coordinates as $S_{pq}$, where $p=(i,k)$ and $q=(j,l)$, each in the order $11,12,21,22$. If $x=(a,b,c,d)^{\mathsf T}$, then $S=xx^{\mathsf T}$. The value at the identity is $x_0x_0^{\mathsf T}$ for $x_0=(1,0,0,1)^{\mathsf T}$. Equality gives $a^2=1$ and, from the first column, $ab=ac=0$ and $ad=1$. Hence $b=c=0$ and $d=a$, so the stabilizer is precisely $\{I,-I\}$.

With $z$ denoting the degree-zero coordinate, the orbit equations are
$$
z=1,\qquad S_{pq}=S_{qp},\qquad
\text{all two-by-two minors of }S\text{ vanish},\qquad
S_{11,22}-S_{12,21}=1.
$$
The equations hold for $S=xx^{\mathsf T}$ with $ad-bc=1$. Conversely, a matrix satisfying them is nonzero and has rank one. Write $S=uv^{\mathsf T}$ with $u,v$ nonzero. Symmetry makes the column space of $S$ equal to that of its transpose, so $v=\lambda u$ for some $\lambda\ne 0$. Choose a complex square root $\mu$ of $\lambda$ and set $x=\mu u$. Reshaping $x$ into the entries of $Y$ gives a single matrix producing all the coordinates, and the last equation gives $\det Y=1$. The two square roots give the same tensor value. The sixteen coordinates include every quadratic monomial in the four entries, with duplicates from symmetry. Every even monomial is a product of quadratics, so these coordinates generate the invariants for the common sign action. The scalar block adds the equation $z=1$ to the image and leaves the stabilizer and the other orbit coordinates unchanged.

## Definitions and hypotheses

Let $I$ be a finite index set, with decidable equality in Lean. Write $M=\operatorname{Mat}_I(\mathbb C)$, $G=\{Y\in M:\det Y=1\}$, and $A=\mathbb C[X_{ij}:i,j\in I]$. Use $1$ for the identity matrix when evaluating a polynomial at the identity. For a matrix $Y$ and a polynomial $f$, write $f(Y)$ for entrywise evaluation.

The archive's **IsPre** requires that $\Gamma$ contain $1$, be closed under multiplication and adjugation, consist of determinant-one matrices, and be stable under entrywise application of every field automorphism of $\mathbb C$. The determinant condition identifies the adjugate with the inverse. **IsQGroup** adds the requirement that a complex matrix belong to $\Gamma$ if it satisfies all rational polynomials vanishing on $\Gamma$. **SS** requires every $\Gamma$-stable complex subspace of the defining column module $\mathbb C^I$ to have a $\Gamma$-stable complementary subspace.

The left pullback $L_g$ on $A$ satisfies $(L_gf)(Y)=f(gY)$. Let $A^\Gamma$ consist of the polynomials fixed under these pullbacks, equivalently those whose values agree on $gY$ and $Y$ for all $g\in\Gamma$ and all $Y\in M$. The supplied complex-linear **Reynolds operator** $\mathcal R:A\to A$ has the four fields of **IsReynolds**. Its outputs are invariant, it fixes invariants, it satisfies $\mathcal R(af)=a\mathcal R(f)$ for invariant $a$, and it preserves every complex subspace stable under all $L_g$. The archive obtains this witness from **IsPre** and **SS**. [Reynolds construction](09-reynolds-from-complements.md) · [Compact model](13-compact-reynolds-model.md)

For $n\ge 0$ use $I^n$ for the maps from $\operatorname{Fin}(n)$ to $I$. For a square matrix $Y$ over a commutative ring define $T_n(Y)_{ab}=\prod_{j\in\operatorname{Fin}(n)}Y_{a(j),b(j)}$, with $a,b\in I^n$. For $m$ blocks and a degree function $d$ on $\operatorname{Fin}(m)$, set
$$
K=\{(i,b):i\in\operatorname{Fin}(m),\ b\in I^{d(i)}\}.
$$
This disjoint union is the archive's **TIdx**. The tuple is a coordinate function $t:K\to\mathbb Q$, with row $t_i=(t_{i,a})_{a\in I^{d(i)}}$ in block $i$. Thus two rows of the same degree have distinct slots. After coefficient extension we use $t_{\mathbb C}$ for the complex tuple. The right action on each row is multiplication by $T_{d(i)}(Y)$. In degree zero the only index is the empty map and the product is $1$. The orbit $\operatorname{orb}(t_{\mathbb C})$ is the set of tuples $t_{\mathbb C}\cdot Y$ for $Y\in G$.

## Lemmas

**Finite fixed-row supply [Lean, read].** Under **IsPre** and **SS** there is a finite set of degree-tagged rational rows $(n,q)$ with $qT_n(g)=q$ over $\mathbb C$ for every $g\in\Gamma$. The evaluation of every $f\in A^\Gamma$ belongs to the complex algebra of functions on $M$ generated by all the coordinates of $qT_n(Y)$ for these rows.

Here is how the existing supplies meet. Hilbert finiteness with the Reynolds witness gives finitely many homogeneous invariant generators. In degree $n$, the named A2 homogeneous decomposition expresses each generator's evaluation as $\sum_{b\in I^n}(l_bT_n(Y))_b$ for complex fixed rows $l_b$. Rational descent spans each fixed-row space by rational fixed rows using the automorphism clause of **IsPre**. Each $l_b$ uses a finite linear combination. Collect the tagged rows over the finite output sets and the finite family of homogeneous generators. Constants, sums and products then express evaluations of all invariants through those coordinates. This uses the earlier proofs of rational descent and Hilbert generation and the homogeneous decomposition through its stated interface. [Rational rows and finite unions](09-rational-descent-of-invariant-spaces.md#from-fixed-rows-to-generators) · [Hilbert finiteness and its consumer](13-hilbert-finiteness-of-invariants.md#how-classfin-uses-the-generators) · [Homogeneous fixed-row decomposition](09-homogeneous-invariants-as-fixed-tensors.md#the-fixed-row-theorem-expository)

**Coordinate transport [Expository].** Given any rational tuple $t$ with index set $K$, let
$$
\Phi_{i,b}(X)=\sum_{a\in I^{d(i)}}t_{i,a}\prod_{j\in\operatorname{Fin}(d(i))}X_{a(j),b(j)}
\qquad ((i,b)\in K).
$$
Then over any commutative $\mathbb Q$-algebra $B$, evaluation uses the coefficient map $\mathbb Q\to B$ and gives $\Phi_{i,b}(Y)=(t_B\cdot Y)_{i,b}$. Also $v\cdot 1=v$ and $v\cdot(gY)=(v\cdot g)\cdot Y$ for any tuple $v$ over $B$.

**Proof.** The coordinate formula is the row-by-matrix product. For multiplication, expand each factor $(gY)_{a(j),b(j)}$ as a sum over the intermediate index at slot $j$. Distributing the product gives the sum over all intermediate maps $\operatorname{Fin}(d(i))\to I$. This is the formula for $T_{d(i)}(g)T_{d(i)}(Y)$. For $1$ the product is $1$ exactly when the two index maps coincide, and $0$ otherwise. These identities include the empty product. [A2 coordinate and action declarations](../sources/SOURCES.md#ch09-prescribed-tensor-stabilizer-sources)

**Separation and closed image [Expository, from Chapter 13].** Under **IsQGroup** and **IsReynolds**, for $Y\in G$ outside $\Gamma$ there is $f\in A^\Gamma$ with $f(1)=0$ and $f(Y)=1$. The separation proof uses the disjoint left orbits $\Gamma$ and $\Gamma Y$, with right translation by $Y^{-1}$ to compare their vanishing ideals and the Reynolds stability property to keep each ideal. Also, if a finite family of left invariants indexed by $K$ generates $A^\Gamma$, its evaluation image on $G$ is closed. More precisely, the image is the common zero set of the relations among the generators, with one additional equation $D(z)=1$ for a polynomial $D$ representing the determinant in those generators. This uses the same matrix lift for all coordinates and uses the fact that $\det g=1$ for all $g\in\Gamma$. [Coset separation](13-separating-a-matrix-coset-by-invariants.md#proof-of-separation) · [Determinant-one image](13-closed-images-of-generating-invariants.md#the-determinant-one-image-theorem)

## The theorem and proof

**Theorem [Expository].** Suppose $\Gamma$ satisfies **IsQGroup** and **SS**. There exist $m\ge 0$, degrees $d(i)\ge 0$ for $i\in\operatorname{Fin}(m)$, and a single rational tuple $t:K\to\mathbb Q$ for which
$$
\{Y\in G:t_{\mathbb C}\cdot Y=t_{\mathbb C}\}=\Gamma,\qquad
\operatorname{orb}(t_{\mathbb C})\text{ is closed in }\mathbb C^K.
$$
Here closedness is in the usual complex topology. The proof supplies polynomial equations for the orbit as well.

**Proof.** Take the Reynolds witness from **IsPre** and **SS**, using the **IsPre** fields of **IsQGroup**. Enumerate the finite fixed-row supply as $(d(i),t_i)$ for $i\in\operatorname{Fin}(m)$. Keep every output coordinate of each row. For $g\in\Gamma$ the blockwise fixedness gives $t_{\mathbb C}\cdot g=t_{\mathbb C}$. By the generation property in the algebra of functions, for each $f\in A^\Gamma$ there is a polynomial $P$ in variables indexed by $K$ with
$$
f(Y)=P(t_{\mathbb C}\cdot Y)\qquad\text{for every }Y\in M.
$$
Indeed an expression built from the coordinate functions and complex scalars by sums and products gives $P$ by replacing each coordinate function by its variable. The identity holds simultaneously on all matrices.

Let $\phi_k\in A$ be $\Phi_k$ with coefficients extended to $\mathbb C$. For $g\in\Gamma$ and any $Y\in M$, the action law gives $t_{\mathbb C}\cdot(gY)=(t_{\mathbb C}\cdot g)\cdot Y=t_{\mathbb C}\cdot Y$. Taking coordinate $k$ proves that $\phi_k$ is left invariant. Conversely, for $f\in A^\Gamma$ take $P$ as above. Evaluating $P((\phi_k)_{k\in K})$ at an arbitrary assignment of the entry variables gives $P(t_{\mathbb C}\cdot Y)$, because evaluation commutes with polynomial substitution. Every assignment is the entry list of one matrix $Y$. The two polynomials $f$ and $P((\phi_k)_{k\in K})$ thus agree on the entire affine entry space over the infinite field $\mathbb C$. Polynomial extensionality gives their equality in $A$. This proves generation in the polynomial ring, the hypothesis used by the closed-image theorem.

Now let $Y\in G$ fix $t_{\mathbb C}$. If $Y$ lay outside $\Gamma$, separation would give an invariant $f$ with unequal values at $1$ and $Y$. But generation gives
$$
f(1)=P(t_{\mathbb C}\cdot 1)=P(t_{\mathbb C})=P(t_{\mathbb C}\cdot Y)=f(Y).
$$
So $Y$ belongs to $\Gamma$. The fixedness of the chosen rows gives the reverse inclusion.

Finally apply the closed-image theorem with $\mathcal R$, $\det g=1$ for $g\in\Gamma$, and the generating family $(\phi_k)_{k\in K}$. Its image on $G$ is exactly the orbit. For each $Y\in G$, the point $(\phi_k(Y))_{k\in K}$ equals $t_{\mathbb C}\cdot Y$ coordinate by coordinate, and the determinant-one matrix witnessing membership is the same in both descriptions. Thus this orbit is closed. $\square$

The matrix substitution and both branches follow the completed proof in the closed-image companion and the pinned A2 body. [From invariant coordinates to the tensor orbit](13-closed-images-of-generating-invariants.md#from-invariant-coordinates-to-the-tensor-orbit) · [Formal production and consumption](../sources/SOURCES.md#ch09-prescribed-tensor-stabilizer-sources)

## Remarks

**Shortening the tuple [Expository].** Fixedness by $\Gamma$ only gives inclusion in the stabilizer. For the torus, the single alternating row $e_1\otimes e_2-e_2\otimes e_1$ transforms by the determinant, so its stabilizer in $\mathrm{SL}_2$ is all of $\mathrm{SL}_2$. For a deletion example, take the trivial subgroup and the two degree-one rows $e_1,e_2$, which together supply all four entry variables. Deleting $e_2$ leaves $e_1$ fixed by the lower unipotent matrices $\begin{pmatrix}1&0\\c&1\end{pmatrix}$, losing separation from the identity.

Even retaining the exact stabilizer can leave a nonclosed image. Start with the generating tuple $(e_1,e_2,w)$ for the trivial subgroup, where $w=e_1\otimes e_2+e_2\otimes e_1$. Its first two blocks recover every matrix entry. Delete the row $e_2$. A matrix fixing $e_1$ in $\mathrm{SL}_2$ has the lower unipotent form above. It sends $w$ to $w+2c\,e_1\otimes e_1$, so fixing both forces $c=0$. Yet $\operatorname{diag}(s,s^{-1})$ sends the shortened tuple to $(s e_1,w)$, tending to $(0,w)$ as $s$ tends to zero. An invertible matrix always sends $e_1$ to a nonzero row, so the limit lies outside the orbit. Here the deleted block removes the full generation hypothesis even though the fiber over the original tuple still detects the group.

**The ClassFin consumer [Lean, read].** At lines 34–39 of *ClassFinitenessCompletelyReducible.lean*, *cf_of_ss* takes $m,d,t$, fixedness, the stabilizer implication and closedness from the public wrapper. It obtains the rational coordinate polynomials for the same $t$ via the uniform $\mathbb Q$-algebra formula. Each $\Phi_k-t_k$ vanishes on $\Gamma$, so it vanishes on the archive's rational-equation points over the adelic algebra $B$. This gives fixedness over $B$ at lines 49–63. The closed orbit feeds the separate finite-integral-classes theorem after choosing a denominator. Later, if two rational representatives $h,h'$ have equal tensor values, the right action gives $t\cdot(h\,\operatorname{adj}(h'))=t$. The determinant-one and scalar-extension identities let the stabilizer implication place that product in $\Gamma$ over $\mathbb C$, and a separate rational-point comparison then puts it in $\operatorname{pts}(\Gamma,\mathbb Q)$. The remaining adelic steps use their own hypotheses, including **AdelicPair**. [Exact call sites](../sources/SOURCES.md#ch09-prescribed-tensor-stabilizer-sources)

**Classical context and scope.** Brion's affine invariant quotient theorem gives surjectivity and the separation of disjoint closed stable sets for reductive actions. The present construction uses the archive's matrix hypotheses and an explicit type of rational tensor representation. The new examples and textbook proof are [Expository]. The cited A2 calls are [Lean, read]. Kernel replay and dependency reachability have separate records. The adelic conclusion, more general stabilizer-existence statements and the deeper RH inputs retain their own proof and verification status. [Brion, Theorem 1.24, printed pp. 8–9](https://www.numdam.org/item/CCIRM_2010__1_1_1_0/) · [Verification record](../sources/SOURCES.md#ch09-prescribed-tensor-stabilizer-sources)
