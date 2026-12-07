# Diagonal Cartan subalgebras and the roots of sl(n)

**Chapter 12 companion · P14 representation-theory background.** The matrix proofs and worked examples are classical hand proofs [Expository]. The fixed-source comparison at the end has its own tags. [Chapter 12](12-galois-representations-and-local-langlands.md) · [Source map](../sources/diagonal-cartan-source-map.md)

## Motivation

An operator that is diagonal in one basis makes eigenvectors easy to find. The same diagonal matrix also acts on *operators* by commutator. On an entry in row $i$ and column $j$, it acts by the difference of two diagonal entries. As the diagonal varies, each difference becomes a linear functional. These are the roots of the adjoint action.

The [Cartan trace criteria](12-cartan-trace-criteria.md) and the [simple-ideal decomposition](13-orthogonal-ideals-and-semisimplicity.md) explain how the Killing form detects structure. Here we can start with a particular subalgebra and calculate its entire adjoint decomposition. The [finite-dimensional rank-one companion](12-sl2-clebsch-gordan.md) explains why the two opposite matrix units and their bracket constitute a familiar local configuration.

## First example

Let $D=\operatorname{diag}(2,0,-2)$ in $\mathfrak{sl}_3(\mathbb C)$ and write $E_{ij}$ for the matrix with one in position $(i,j)$ and zero elsewhere. Then $[D,E_{12}]=2E_{12}$ and $[D,E_{23}]=2E_{23}$. One diagonal matrix has given the same eigenvalue to two different root lines. The trace-zero matrix $D'=\operatorname{diag}(1,-1,0)$ separates them, with eigenvalues $2$ and $-1$. This is why the decomposition uses *simultaneous* eigenspaces for the entire diagonal subalgebra.

## Definitions

Fix $n\ge2$, put $G=\mathrm{SL}_n(\mathbb C)$, and let $\mathfrak g=\mathfrak{sl}_n(\mathbb C)$ be the trace-zero subspace with bracket $[X,Y]=XY-YX$. Cyclicity of trace gives closure under this bracket. Put
$$
\mathfrak h=\{\operatorname{diag}(d_1,\ldots,d_n):\textstyle\sum_i d_i=0\},
\qquad
T=\{\operatorname{diag}(t_1,\ldots,t_n):t_i\in\mathbb C^\times,\ \textstyle\prod_i t_i=1\}.
$$
Differentiating the determinant condition at the identity identifies $\operatorname{Lie}(T)$ with $\mathfrak h$. Conversely every $D\in\mathfrak h$ is the derivative at zero of $\exp(zD)\in T$. Let $\varepsilon_i(D)=d_i$.

A Cartan subalgebra, in the nilpotent and self-normalizing convention, is a nilpotent Lie subalgebra $\mathfrak a$ with $N_{\mathfrak g}(\mathfrak a)=\mathfrak a$, where $N_{\mathfrak g}(\mathfrak a)=\{X:[X,\mathfrak a]\subseteq\mathfrak a\}$. Nilpotence here concerns iterated internal brackets. For the adjoint action $\operatorname{ad}D(X)=[D,X]$ of $\mathfrak h$, the weight space for $\lambda\in\mathfrak h^*$ is
$$
\mathfrak g_\lambda=\{X\in\mathfrak g:[D,X]=\lambda(D)X\ \text{for every }D\in\mathfrak h\}.
$$
A root is a nonzero weight with $\mathfrak g_\lambda\ne0$. The zero weight is part of the decomposition. For a root $\alpha$, the coroot $\alpha^\vee$ in this model is the element of $[\mathfrak g_\alpha,\mathfrak g_{-\alpha}]$ with $\alpha(\alpha^\vee)=2$. We will verify that this prescription is well defined.

## The diagonal Cartan and its weights

**Lemma 1.** The subalgebra $\mathfrak h$ is abelian and self-normalizing. The full simultaneous weight decomposition of its adjoint action is
$$
\mathfrak g=\mathfrak h\oplus\bigoplus_{i\ne j}\mathbb C E_{ij},
\qquad
\mathfrak g_0=\mathfrak h,\qquad
\mathfrak g_{\alpha_{ij}}=\mathbb C E_{ij},\qquad
\alpha_{ij}=\varepsilon_i-\varepsilon_j.
$$

**Proof.** Diagonal matrices commute, so $\mathfrak h$ is abelian and hence nilpotent. For every $X$ and diagonal $D$ one has
$$
[D,X]_{ij}=(d_i-d_j)X_{ij}.
$$
If $X$ normalizes $\mathfrak h$, the off-diagonal entries of each such bracket vanish. Taking $D=E_{ii}-E_{jj}$ forces $2X_{ij}=0$ for each $i\ne j$. Thus $X$ is diagonal, and its trace is already zero. The reverse inclusion holds by commutativity. The same equation gives the centralizer $\mathfrak g_0=\mathfrak h$.

The coordinate vectors of the $\alpha_{ij}$ are $e_i-e_j$ in the real sum-zero hyperplane. Restriction of linear functionals with sum-zero coefficient vector to $\mathfrak h$ is injective. Indeed the annihilator of that diagonal hyperplane in $(\mathbb C^n)^*$ consists of multiples of the all-ones vector, and the coefficient sum of a constant vector is $n$ times its constant. Thus the $\alpha_{ij}$ are distinct and nonzero. An off-diagonal entry of a simultaneous eigenvector can be nonzero only if its associated functional equals the weight. A nonzero diagonal entry requires weight zero. Conversely every displayed summand has the stated weight, and splitting any matrix into its diagonal and individual entries gives a unique sum. This proves completeness for the same adjoint action used in the normalizer calculation. It also makes $\mathfrak h$ toral, since every $\operatorname{ad}D$ is diagonalizable. $\square$

## Brackets, coroots and simple roots

**Lemma 2.** Matrix multiplication yields
$$
[E_{ij},E_{kl}]=\delta_{jk}E_{il}-\delta_{li}E_{kj}.
$$
For opposite roots this is $H_{ij}=E_{ii}-E_{jj}$. If $j=k$ and $i\ne l$, the bracket is $E_{il}$. If $l=i$ and $k\ne j$, it is $-E_{kj}$. If neither equality holds, it vanishes.

**Proof.** Acting on the standard basis gives $E_{ij}E_{kl}=\delta_{jk}E_{il}$, and reversing the product gives the second term. The two equalities $j=k$ and $l=i$ hold together exactly for opposite roots. Jacobi gives the weight rule $[D,[X,Y]]=(\alpha+\beta)(D)[X,Y]$ for $X\in\mathfrak g_\alpha$ and $Y\in\mathfrak g_\beta$. The product formula decides the bracket including its coefficient, also when $\alpha+\beta=0$. $\square$

**Theorem 3.** The coroot of $\alpha_{ij}$ is $H_{ij}$. The root reflection on $\mathfrak h^*$ is
$$
s_{ij}(\lambda)=\lambda-\lambda(H_{ij})\alpha_{ij}.
$$
It exchanges the $i$th and $j$th coordinates in the sum-zero realization and acts on roots by $s_{ij}(\alpha_{kl})=\alpha_{\sigma(k)\sigma(l)}$, where $\sigma=(i\,j)$.

**Proof.** The opposite-root bracket line is $\mathbb C H_{ij}$ and $\alpha_{ij}(H_{ij})=2$. In particular $[H_{ij},E_{ij}]=2E_{ij}$ and $[H_{ij},E_{ji}]=-2E_{ji}$. This determines the coroot with the stated normalization. The map on $\mathfrak h$ dual to $s_{ij}$ subtracts $(d_i-d_j)H_{ij}$ from $D$, exchanging $d_i$ and $d_j$. This proves the formula on roots. On the real sum-zero hyperplane the standard dot product gives $\|\alpha_{ij}\|^2=2$, and $\lambda(H_{ij})$ equals the dot product of the corresponding coefficient vectors. Thus this is the orthogonal reflection with normal vector $e_i-e_j$. $\square$

**Corollary 4.** These roots give a reduced crystallographic root system of type $A_{n-1}$. Choose a real diagonal with $d_1>\cdots>d_n$ and trace zero. Its positive roots are exactly the $\alpha_{ij}$ with $i<j$, and its simple roots are
$$
a_i=\alpha_{i,i+1}\qquad(1\le i<n).
$$

**Proof.** The vectors $a_i$ are a basis of the real sum-zero hyperplane. In $\sum c_i(e_i-e_{i+1})=0$, the first coordinate forces $c_1=0$ and the successive coordinates force all $c_i=0$. The root set is finite, spans, and contains no zero. Its vectors all have squared length two, so the only scalar multiples of a root in the set are itself and its negative. The reflection permutes the roots, and the Cartan integers are
$$
\alpha_{kl}(H_{ij})=\delta_{ki}-\delta_{kj}-\delta_{li}+\delta_{lj}\in\mathbb Z.
$$
The sign of $d_i-d_j$ gives the positive roots. For $i<j$ one has $\alpha_{ij}=a_i+\cdots+a_{j-1}$. A positive root spanning more than one interval step splits as $\alpha_{i,i+1}+\alpha_{i+1,j}$. A single basis vector cannot be a sum of two nonzero vectors having nonnegative integer simple-root coordinates. Hence exactly the $a_i$ are simple. The Cartan matrix $(a_j(H_{i,i+1}))_{i,j}$ has $2$ on the diagonal, $-1$ immediately off the diagonal and $0$ elsewhere. This is the chain of type $A_{n-1}$, with the single vertex when $n=2$. Adjacent simple roots have nonzero inner product, so they must all lie in the same part of any orthogonal decomposition of the root system. As they span, the system is irreducible. $\square$

## The actual Weyl group of the diagonal torus

**Theorem 5.** The normalizer $N_G(T)=\{g\in G:gTg^{-1}=T\}$ consists of the determinant-one monomial matrices. Its action on the coordinate lines gives $N_G(T)/T\simeq S_n$, via the exact sequence
$$
1\longrightarrow T\longrightarrow N_G(T)\xrightarrow{\ \pi\ } S_n\longrightarrow1.
$$
The induced action on the roots is the reflection action from Theorem 3.

**Proof.** Choose distinct $d_i$ with sum zero and take them real, so $\operatorname{diag}(\exp(d_1),\ldots,\exp(d_n))\in T$ has distinct eigenvalues. The common eigenlines for $T$ are therefore exactly the coordinate lines. If $g$ normalizes $T$, then $t(gv)=g(g^{-1}tg)v$ for every $t\in T$. Thus $g$ sends each coordinate line to a common eigenline, and invertibility makes the map of lines a permutation. This means there is one nonzero entry in every column and row. Conversely such a matrix sends $e_i$ to $c_i e_{\sigma(i)}$ with $c_i\ne0$. It conjugates a diagonal matrix by permuting its diagonal entries, preserving their product. Applying the same fact to its inverse gives $gTg^{-1}=T$.

The permutation map is multiplicative and its kernel consists of the determinant-one diagonals. For any $\sigma$ write $P_\sigma e_i=e_{\sigma(i)}$ and multiply $P_\sigma$ on the right by $\operatorname{diag}(\operatorname{sgn}\sigma,1,\ldots,1)$. The determinant is one and the permutation is still $\sigma$. This proves surjectivity. Conjugation by $g$ sends $D$ to the permuted diagonal and $E_{ij}$ to $(c_i/c_j)E_{\sigma(i)\sigma(j)}$. Hence the quotient acts on weights by $\lambda(D)\mapsto\lambda(g^{-1}Dg)$ and on roots by relabeling. The transpositions are the root reflections and generate $S_n$. The action is faithful because fixing every oriented difference fixes every ordered pair of distinct indices. $\square$

The centralizer of $T$ in $G$ is $T$: a commuting matrix preserves the distinct eigenlines of the diagonal element used above. Any torus containing $T$ commutes with it, so $T$ is maximal.

**Lattice form of the root datum.** The character lattice $X^*(T)$ is $\mathbb Z^n/\mathbb Z(1,\ldots,1)$, with $(m_i)$ giving $\prod t_i^{m_i}$. The cocharacter lattice $X_*(T)$ is the sum-zero sublattice of $\mathbb Z^n$, with $(u_i)$ giving $z\mapsto\operatorname{diag}(z^{u_i})$. Indeed $t_1,\ldots,t_{n-1}$ are independent coordinates and $t_n=(\prod_{i<n}t_i)^{-1}$. The units of the Laurent polynomial ring in the independent coordinates are constants times monomials: order exponent vectors lexicographically and compare the lowest and highest exponents in a product equal to one. A character takes value one at the identity, so its constant is one. The one-variable version applied to each coordinate of a cocharacter gives the second lattice. The pairing is $\sum m_i u_i$, the exponent of the composition. On $E_{ij}$ the group character is $t_i/t_j$ and the coroot cocharacter has $z$ in position $i$ and $z^{-1}$ in position $j$. Their derivatives are the roots and coroots computed above. The same permutation formulas give the integral reflections on both lattices, with roots and coroots spanning their real spaces. Together with the simple roots and corresponding simple coroots this specifies the based root datum for this $G$ and $T$.

## Worked calculations

### Six roots in rank two

In $\mathfrak{sl}_3$ write $a=\alpha_{12}$, $b=\alpha_{23}$ and $c=\alpha_{13}=a+b$. The six roots are $a,b,c,-a,-b,-c$, with $a,b,c$ positive. The table lists every nonzero bracket between distinct root basis vectors up to reversing the order. In each row the first two columns are the two arguments. Equal arguments have zero bracket.

| First | Second | Bracket |
|---|---|---|
| $E_{12}$ | $E_{23}$ | $E_{13}$ |
| $E_{21}$ | $E_{32}$ | $-E_{31}$ |
| $E_{12}$ | $E_{21}$ | $H_{12}$ |
| $E_{23}$ | $E_{32}$ | $H_{23}$ |
| $E_{13}$ | $E_{31}$ | $H_{13}=H_{12}+H_{23}$ |
| $E_{12}$ | $E_{31}$ | $-E_{32}$ |
| $E_{23}$ | $E_{31}$ | $E_{21}$ |
| $E_{13}$ | $E_{21}$ | $-E_{23}$ |
| $E_{13}$ | $E_{32}$ | $E_{12}$ |

For instance $E_{12}E_{31}=0$ and $E_{31}E_{12}=E_{32}$. The two index tests of Lemma 2 give precisely the nine rows above. The reflections are as follows. Their values on the three negative roots follow by negating the entries.

| Reflection | $a$ | $b$ | $c$ |
|---|---|---|---|
| $s_{12}$ | $-a$ | $c$ | $b$ |
| $s_{23}$ | $c$ | $-b$ | $a$ |
| $s_{13}$ | $-b$ | $-a$ | $-c$ |

The trace pairing $B(X,Y)=\operatorname{tr}(XY)$ gives $B(E_{ij},E_{kl})=\delta_{jk}\delta_{il}$ and $B(\mathfrak h,E_{ij})=0$. Thus only opposite root lines pair nontrivially. For the Killing normalization, let $L_X$ and $R_X$ denote left and right multiplication on all matrices. The traces of $L_X L_Y$ and $R_X R_Y$ are each $n\operatorname{tr}(XY)$, by summing their diagonal coefficients on matrix units. The mixed traces are both $\operatorname{tr}X\operatorname{tr}Y$, since $L_XR_Y$ has diagonal coefficient $X_{ii}Y_{jj}$ on $E_{ij}$. The commutator action on $M_n/\mathfrak g$ is zero, so the trace of $(L_X-R_X)(L_Y-R_Y)$ on $M_n$ agrees with its trace on $\mathfrak g$. Hence
$$
\kappa(X,Y)=2n\operatorname{tr}(XY)\qquad(X,Y\in\mathfrak g).
$$
For $n=3$ the Killing pairings on the opposite pairs are $6$, and the matrix on $H_{12},H_{23}$ is $\begin{pmatrix}12&-6\\-6&12\end{pmatrix}$. This is bilinear orthogonality. Each individual root line pairs to zero with itself.

### A non-adjacent root string in rank three

In $\mathfrak{sl}_4$ take the non-simple root $\alpha=\alpha_{13}$ and $\beta=\alpha_{34}$. Then $\beta+\alpha=\alpha_{14}$ and $[E_{13},E_{34}]=E_{14}$. The vector $\beta+k\alpha$ has coefficient tuple $(k,0,1-k,-1)$. The only integers for which this is a root are $k=0,1$. At the endpoints,
$$
[E_{31},E_{34}]=0,\qquad [E_{13},E_{14}]=0,\qquad [E_{31},E_{14}]=E_{34}.
$$
Thus the string has $(p,q)=(0,1)$ in the convention $-p\le k\le q$, and $\beta(H_{13})=-1=p-q$.

This also instantiates [Chapter 9's finite root strings and central shifts, Lemma 2](09-heights-slopes-and-near-orthogonality.md#9423-the-prv-extremal-component-and-the-highest-weight-graph). For the compact coordinate block $\{1,3\}$ use the matrix-unit operators $\operatorname{ad}E_{ij}$ on $\mathfrak{sl}_4$, allowing diagonal units in $\mathfrak{gl}_4$ to act by commutator too. Give indices 1 and 3 one sign and indices 2 and 4 the other sign, and take the full $\mathfrak{sl}_4$ as the finite stable module. The block on $\{1,3\}$ preserves $\langle E_{14},E_{34}\rangle$. For the Hilbert–Schmidt inner product the adjoint of $\operatorname{ad}E_{ij}$ is $\operatorname{ad}E_{ji}$, by cyclicity of trace. The top vector $E_{14}$ is killed by both compact raising operators $\operatorname{ad}E_{13}$ and $\operatorname{ad}E_{24}$, and its full diagonal label is $(1,0,0,-1)$. For the lemma’s second family one can take the one-dimensional trivial action with weight zero. The lemma supplies the nonnegative integral gap $\Lambda_1-\Lambda_3=1$ for that block. The explicit products above identify the actual bottom and top and reverse the nonzero step.

### A quotient without a section in rank one

For $n=2$ every lift of the nontrivial permutation is of the form
$$
w_u=\begin{pmatrix}0&u\\-u^{-1}&0\end{pmatrix},\qquad u\in\mathbb C^\times .
$$
Multiplication gives $w_u^2=-I$. A group section $S_2\to N_G(T)$ would send the nonidentity element to a lift whose square is $I$, which is impossible. The determinant correction in Theorem 5 supplies a representative in each coset. This example shows why a choice of representatives alone gives no splitting theorem.

## Scope and sources

**Characteristic matters.** The Killing calculation using $M_n/\mathfrak g$ works over a field of any characteristic. When the characteristic divides $n$, $I_n$ is trace zero, belongs to the center and lies in the diagonal subalgebra, while $2n\operatorname{tr}(XY)$ is identically zero. Over $\mathbb F_2$ in size two, the entire trace-zero diagonal is $\mathbb F_2 I_2$. It commutes with every trace-zero matrix, so its Lie normalizer is all of $\mathfrak{sl}_2(\mathbb F_2)$ and the entire adjoint action of the diagonal has weight zero. Also $[E_{12},E_{21}]=I_2$ is nonzero and central. Over $\mathbb F_3$ in size three, $I_3=H_{12}+2H_{23}$ is central and $\kappa$ is zero even though $\operatorname{tr}(E_{12}E_{21})=1$. The separate trace form and the Killing form can therefore behave differently at this boundary.

**Classification scope.** The proofs determine the roots, coroots, positive system, simple system, lattices and Weyl action for the given complex matrix pair $(\mathfrak{sl}_n,\mathfrak h)$ and its torus in $\mathrm{SL}_n$. General Cartan existence and conjugacy, construction of the reduced root system of an arbitrary complex semisimple Lie algebra, classification of reduced irreducible root systems, and the theorem recovering complex semisimple Lie algebras from their reduced root systems are separate theorems. In particular computing this chain does not classify which chains or other diagrams can occur for arbitrary semisimple Lie algebras.

**Printed comparison [Paper].** Etingof's MIT notes, Examples 19.9 and 19.14, give the diagonal Cartan and matrix-unit roots. Examples 21.4, 21.12 and 21.18 identify the transpositions and the positive and simple roots. The original pages and their exact pagination are recorded in the source map. [Printed pages and source map](../sources/diagonal-cartan-source-map.md)

**Fixed Lean comparison.** The adjacent source map follows the trace-zero Lie algebra and matrix-unit bracket, the nilpotent self-normalizer definition, generalized weight and root spaces, opposite-root pairings and the abstract reflection construction in the pinned Mathlib. On the A2 side the code uses the index weights of matrix-unit *operators*. Their shift is a concrete use of the same difference of diagonal coordinates. The direct A2 consumers identified there are local highest-weight arguments. [Source map](../sources/diagonal-cartan-source-map.md)

**[Open] Reading boundary.** The source map records the scope of the search for a formal producer of this particular diagonal Cartan, type-$A$ matrix identification and normalizer quotient, and the limits of the local declaration reads. This chapter is background for P14. [Source map](../sources/diagonal-cartan-source-map.md) · [Proof map](../notes/proof-map.md)
