# The weighted undirected matrix-tree theorem

A finite linear algebra companion to Chapter 5. [Chapter 5, §5.2.1](05-the-square-root-barrier-core-gm.md#toy-finite-fourier-projection) · [Sources and declaration map](../sources/SOURCES.md#chapter-5-weighted-matrix-tree)

## Motivation [Expository]

A weighted graph gives two finite calculations. One lists every spanning tree and multiplies the weights of its edges. The other forms a matrix with one row and one column per vertex. Why should a determinant of that matrix recover the tree sum? The key is to factor the matrix through the edges. A rectangular determinant identity then asks for exactly the right number of edges, and each resulting incidence minor tests whether those edges form a tree. The result is the classical weighted form of Kirchhoff’s matrix-tree theorem. [Wagner, §I, Theorems 4–5](https://www.math.uwaterloo.ca/~dgwagner/Networks.pdf#page=7) · [Lyons–Peres, p. 121](https://rdlyons.pages.iu.edu/prbtree/book.pdf)

## Three hand calculations [Expository]

### A triangle with three rational weights

Put $a=1/2$, $b=2/3$ and $c=3/4$ on edges $12$, $23$ and $31$. The three trees have weights $ab=1/3$, $ac=3/8$ and $bc=1/2$. Their sum is $29/24$.

Direct the edges $1\to2$, $2\to3$, $3\to1$, with a minus sign at the tail. Delete row $3$ from the incidence matrix. The two surviving rows and the resulting principal submatrix are
$$
B_3=\begin{pmatrix}-1&0&1\\1&-1&0\end{pmatrix},
\qquad
L^{(3)}=B_3\operatorname{diag}(a,b,c)B_3^T
=\begin{pmatrix}5/4&-1/2\\-1/2&7/6\end{pmatrix}.
$$
The determinant is $35/24-1/4=29/24$. In the column order written above the two-column minors for column pairs $(1,2)$, $(1,3)$ and $(2,3)$ are $1,-1,1$, respectively.

### A four-vertex path and the cycle obtained by closing it

Give the path $1-2-3-4$ the weights $a,b,c$ just used. For the cycle add edge $41$ with weight $d=5/6$. The path has one spanning tree, of weight $abc=1/4$. A spanning tree of the cycle omits exactly one edge and every such omission is allowed. Its weight sum is
$$
abc+d(ab+ac+bc)=\frac14+\frac56\cdot\frac{29}{24}=\frac{181}{144}.
$$
In either case delete vertex $4$. The principal submatrix has the form
$$
\begin{pmatrix}
x&-1/2&0\\
-1/2&7/6&-2/3\\
0&-2/3&17/12
\end{pmatrix},
$$
where $x=1/2$ for the path and $x=4/3$ for the cycle. Row expansion gives $x(119/72-4/9)-17/48=x(29/24)-17/48$. At the two values of $x$ this is $1/4$ and $181/144$. An edge to the deleted vertex still contributes to the surviving diagonal. This accounts for the change by $d$.

## Definitions and conventions [Expository]

Let $G=(V,E)$ be a finite simple undirected graph with $n=\lvert V\rvert\ge 1$. Its edges are unordered pairs of distinct vertices. A spanning tree is a connected, acyclic subgraph with vertex set $V$. We identify it with its edge set $T\subseteq E$. Write $w_e\ge 0$ for the real weight of edge $e$ and $\tau_w(G)=\sum_T\prod_{e\in T}w_e$. A sum over no trees is zero. A tree with no edges has weight one.

Choose an order of the vertices and edges and pick a tail $t(e)$ and head $h(e)$ for each edge. If $\mathbf e_v$ is the coordinate vector at vertex $v$, the signed incidence matrix $B$ has column $b_e=\mathbf e_{h(e)}-\mathbf e_{t(e)}$. Set $W=\operatorname{diag}(w_e)$ and
$$
L=BWB^T=\sum_{e\in E} w_e b_e b_e^T.
$$
Each edge $uv$ contributes $w_{uv}$ to the two endpoint diagonals and $-w_{uv}$ to entries $(u,v)$ and $(v,u)$. Thus
$$
(Lx)_v=\sum_{u:\,uv\in E}w_{uv}(x_v-x_u),
\qquad
x^TLx=\sum_{uv\in E} w_{uv}(x_v-x_u)^2
$$
for real $x$. Each undirected edge appears once in the quadratic form. These formulas follow by multiplying a single column term and summing over $E$. They give $L\mathbf 1=0$ and symmetry. Reversing an orientation replaces $b_e$ by $-b_e$ and leaves its outer product unchanged.

For any $r\in V$, write $B_r$ for $B$ with row $r$ removed and $L^{(r)}$ for the submatrix of $L$ with both row and column $r$ removed. Entrywise restriction gives $L^{(r)}=B_rWB_r^T$. The corresponding principal cofactor is $\det L^{(r)}$ because the cofactor sign is positive. The determinant of the empty square matrix is one.

## Lemma 1. Cauchy–Binet for a rectangular product [Expository]

Let $A$ be $k\times m$ and $D$ be $m\times k$. With every $k$-element subset $S$ of the middle index set taken in increasing order,
$$
\det(AD)=\sum_{\lvert S\rvert=k}\det A_{:,S}\det D_{S,:}.
$$
Here $A_{:,S}$ keeps the columns in $S$ and $D_{S,:}$ keeps the rows in $S$.

**Proof.** The $j$th column of $AD$ is the sum of columns $A_{:,i}$ with coefficients $D_{ij}$. Expand in all $k$ columns by multilinearity. The term indexed by $(i_1,\ldots,i_k)$ has coefficient $\prod_{j=1}^k D_{i_jj}$ and determinant with columns $A_{:,i_j}$ in slot $j$. Repeated indices give equal columns and hence zero. For a given $S=\{s_1<\cdots<s_k\}$, the distinct lists are $i_j=s_{\sigma(j)}$ with $\sigma$ a permutation. The determinant acquires the sign of $\sigma$. Summing the signed coefficients over these lists gives the Leibniz formula for $\det D_{S,:}$. For $m<k$ no list survives. For $k=0$ the unique empty list gives one. [Wagner, Theorem 4 and proof, pp. 7, 10–11](https://www.math.uwaterloo.ca/~dgwagner/Networks.pdf#page=7)

## Lemma 2. A reduced incidence minor detects a tree [Expository]

For $S\subseteq E$ with $\lvert S\rvert=n-1$, let $B_{r,S}$ keep the columns of $B_r$ in $S$. If $(V,S)$ is a tree then $\det B_{r,S}\in\{-1,1\}$. If $(V,S)$ has a cycle or is disconnected then $\det B_{r,S}=0$.

**Proof for a tree.** A tree on at least two vertices has two distinct leaves. Indeed, both endpoints of a longest simple path have degree one. A further neighbor outside the path would extend it and a further neighbor on the path would create a cycle. Choose a leaf $\ell\ne r$. Removing it and its unique incident edge leaves a tree, since a path between any two remaining vertices cannot use a leaf as an interior vertex. Starting from the singleton, this also proves that a tree on $n$ vertices has $n-1$ edges. The row at $\ell$ in the reduced incidence matrix has a single nonzero entry, equal to $+1$ or $-1$. Expansion along that row deletes exactly the row and edge just removed, giving the smaller reduced incidence determinant up to sign. At the singleton the determinant is one, so induction gives the claim.

**Proof for a cycle.** Traverse a cycle once and give each of its columns coefficient $+1$ if its chosen direction agrees with the traversal and $-1$ otherwise. The sum of the resulting full incidence columns telescopes. Restriction to the rows other than $r$ preserves the zero sum. This nontrivial column dependence makes the determinant zero.

**Proof for a disconnected subgraph.** Take a component $C$ of $(V,S)$ that omits $r$. Sum the rows of $B_{r,S}$ indexed by $C$. An edge of $S$ has both endpoints inside $C$ or both outside. In the first case its two entries cancel and in the second case its contribution is zero. This is a nontrivial row dependence, since $C$ is nonempty. These cases exhaust the graphs under consideration. [Wagner, Proposition 3 and the unweighted proof, pp. 5–8](https://www.math.uwaterloo.ca/~dgwagner/Networks.pdf#page=6)

## Theorem 3. The weighted cofactor formula [Expository]

For every $r\in V$,
$$
\det L^{(r)}=\tau_w(G)=\sum_{T\text{ spanning tree of }G}\prod_{e\in T} w_e.
$$

**Proof.** Apply Lemma 1 to $B_rW$ and $B_r^T$. Restriction of the first factor scales column $e$ by $w_e$. Restriction of the second factor gives $B_{r,S}^T$, with exactly the same order of $S$. Transposition preserves determinant, so
$$
\det L^{(r)}
=\sum_{\substack{S\subseteq E\\\lvert S\rvert=n-1}}
\left(\prod_{e\in S}w_e\right)(\det B_{r,S})^2.
$$
Lemma 2 makes the squared factor one on each tree and zero on all other subsets. Every tree occurs once, with no choice of root or ordering on the right. Thus changing the deleted vertex leaves the determinant unchanged. Reversing an edge changes only the sign of the corresponding column and potentially the sign of an incidence minor. Its square is unchanged, in agreement with the orientation invariance of $L$ itself. A common permutation of retained rows and columns also preserves the principal determinant. [Wagner, Theorem 5, pp. 8–9](https://www.math.uwaterloo.ca/~dgwagner/Networks.pdf#page=8)

## Corollary 4. The product of the nonzero eigenvalues [Expository]

Let $G_+=(V,\{e:w_e>0\})$. If $G_+$ is connected, list the eigenvalues of $L$ with multiplicity as $0,\lambda_2,\ldots,\lambda_n$. Then $\lambda_j>0$ for $j\ge 2$ and
$$
\tau_w(G)=\frac1n\prod_{j=2}^n\lambda_j.
$$

**Proof.** The energy formula shows that if $Lx=0$, then $x$ has equal values at both endpoints of each positive edge, hence is constant on every component of $G_+$. Conversely those equalities make $Lx=0$ by the coordinate formula. The real spectral theorem now gives one zero eigenvalue in the connected case and all remaining eigenvalues strictly positive.

Compare the coefficient of $t$ in $\det(L+tI_n)$. By multilinearity the terms of degree one choose the column $t\mathbf e_r$ in exactly one slot. Expansion down that column gives $t\det L^{(r)}$ with positive sign. Thus the coefficient is $\sum_{r\in V}\det L^{(r)}=n\tau_w(G)$. In an orthonormal eigenbasis the determinant is $t\prod_{j=2}^n(t+\lambda_j)$, whose coefficient of $t$ is the product in the formula. This explains the factor $1/n$. [Pinned Mathlib’s general principal-minor coefficient identity](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/Matrix/Charpoly/Coeff.lean#L400-L472)

## Corollary 5. Cayley’s complete-graph count [Expository]

Give each edge of $K_n$ weight one. For $n\ge 2$, its Laplacian is $nI_n-J_n$, where $J_k$ is the $k\times k$ all-ones matrix. After deleting a row and the same column, the matrix is $nI_{n-1}-J_{n-1}$. On the constant vector of length $n-1$ it acts by $n-(n-1)=1$. On the sum-zero subspace of dimension $n-2$ it acts by $n$. These complementary subspaces give determinant $1\cdot n^{n-2}$. Theorem 3 counts each labelled spanning tree with weight one, proving the classical Cayley formula. For $n=1$ there is one tree, by the empty determinant and product convention. [Lyons–Peres, Corollary 4.5 and historical note, pp. 104, 121](https://rdlyons.pages.iu.edu/prbtree/book.pdf)

## The cycle in the finite Fourier basis [Expository]

Take the vertices of $C_n$ to be $\mathbb Z/n\mathbb Z$, $n\ge 3$, and give each edge the same positive weight $s$. The Laplacian acts by
$$
(Lf)(x)=s\bigl(2f(x)-f(x+1)-f(x-1)\bigr).
$$
This is the difference-matrix calculation of the published Fourier companion, with counting kernel taking value $2s$ at $0$, value $-s$ at each of $1$ and $-1$, and zero elsewhere. In detail, let $\zeta=\exp(2\pi i/n)$. On the character column $x\mapsto n^{-1/2}\zeta^{kx}$, the two shifts act by $\zeta^k$ and $\zeta^{-k}$. These columns form an orthonormal basis, giving the eigenvalue
$$
\lambda(k)=s(2-\zeta^k-\zeta^{-k})
=s(1-\zeta^k)(1-\zeta^{-k}).
$$
Orthogonality uses the counting inner product, so no extra $1/n$ enters the eigenvalues. Evaluating $(z^n-1)/(z-1)=\prod_{k=1}^{n-1}(z-\zeta^k)$ at $z=1$ yields $\prod_{k=1}^{n-1}(1-\zeta^k)=n$. Inverting the roots permutes the factors, so the nonzero eigenvalue product is $n^2s^{n-1}$. Dividing by $n$ gives $ns^{n-1}$, precisely the $n$ ways to omit one edge. With $n=4$ and $s=1$ the eigenvalues are $0,2,4,2$ and the tree sum is $4$. Equal weights here supply the translation symmetry used by the calculation. [Finite Bochner representation and the circulant Gram spectrum](FINITE_ABELIAN_BOCHNER_AND_GRAM_SPECTRUM_TEXTBOOK_EN.md#lemma-character-columns-diagonalize-the-difference-matrix-expository)

## Boundary cases and source notes

- **Zero weights and disconnected support.** Any tree containing a zero edge contributes zero. Deleting all such edges leaves $L$ unchanged and retains precisely the positive contributions. If $G_+$ is disconnected, the tree sum and every principal cofactor are zero. The kernel has one dimension per component of $G_+$, so the expression using only the nonzero eigenvalues divided by $n$ requires the connectivity hypothesis.
- **Singleton and self-loops.** On one vertex the sole tree is empty and $L=[0]$. Both the cofactor and the empty eigenvalue product divided by $1$ give one. The theorem assumes distinct endpoints. It also applies to a loopless multigraph with separately indexed parallel edges. Use one column per edge, sum all edge contributions at each entry, and count two distinct parallel edges as a cycle of length two. The leaf proof then counts incident edges with multiplicity, since an extra edge to the neighboring path vertex would form a two-edge cycle. The other proofs already sum over edge indices. If a loop is allowed beyond this setting and represented by $\mathbf e_v-\mathbf e_v=0$, it contributes zero to $BWB^T$ and belongs to no spanning tree.
- **A three-vertex cross-check from directed trees.** Replace each triangle edge of weight $a,b,c$ by two opposite arcs, each with half the edge weight. The three-candidate directed enumeration in the cited source has three terms per root. At the symmetric parameter value $1/2$ those terms give $(ab+ac+bc)/4=29/96$ for each root. For each undirected tree, its two edges have exactly one directed arrangement pointing toward the chosen root, which accounts for the factor $1/4$. This cross-check uses only the finite enumeration. [Source map and provenance](../sources/SOURCES.md#chapter-5-weighted-matrix-tree)
- **Formal comparison.** The pinned Mathlib source supplies finite sum interchange, determinant algebra and the unweighted graph Laplacian. Its incidence matrix named `SimpleGraph.incMatrix` uses unsigned $0$–$1$ entries. The signed incidence argument, weighted cofactor theorem and spectral deductions here are classical textbook proofs [Expository]. The archive also has rectangular Cauchy–Binet proofs and uses them for principal-minor, Plücker and period-integral calculations. The source map identifies the bodies and their direct calls [Lean, read]. [Source map](../sources/SOURCES.md#chapter-5-weighted-matrix-tree)
