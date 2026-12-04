# The Markov chain tree theorem

**Chapter 12 · P14 probability companion · [Expository] · 60–120 minutes**

## Motivation

Given a finite transition matrix $P$, the equation $\pi P=\pi$ characterizes a stationary law. To compute the law, we can solve a linear system, or we can add products of transition probabilities along directed trees. The tree formula explains why each state gets positive stationary mass when the transition graph is strongly connected. It also lets us compute stationary probability flows even when the chain is nonreversible.

We use the row convention of the [finite Markov chain companion](07-finite-markov-chains.md). The [weighted matrix-tree theorem in Chapter 5](05-weighted-matrix-tree.md) gives a cofactor formula for symmetric edge weights. Here the matrix is $I-P$, and the deleted vertex determines the direction of the trees counted by its principal cofactor.

## A three-state chain by hand

In the order $1,2,3$, take
$$
P=\frac1{10}\begin{pmatrix}5&4&1\\2&5&3\\4&1&5\end{pmatrix}.
$$
An arrow $i\to j$ carries the weight in row $i$, column $j$. To build a tree rooted at $j$, choose one arrow out of each of the other two vertices. Both arrows can go directly to $j$, or one can go through the other nonroot vertex. The fourth choice makes a two-cycle. The root has no outgoing arrow, and a self-loop can never lead a nonroot vertex to the root.

| Root | First tree and weight | Second tree and weight | Third tree and weight | Sum |
| --- | --- | --- | --- | --- |
| $1$ | $2\to1$, $3\to1$ · $8/100$ | $2\to1$, $3\to2$ · $2/100$ | $2\to3$, $3\to1$ · $12/100$ | $22/100$ |
| $2$ | $1\to2$, $3\to2$ · $4/100$ | $1\to2$, $3\to1$ · $16/100$ | $1\to3$, $3\to2$ · $1/100$ | $21/100$ |
| $3$ | $1\to3$, $2\to3$ · $3/100$ | $1\to2$, $2\to3$ · $12/100$ | $2\to1$, $1\to3$ · $2/100$ | $17/100$ |

For an independent determinant calculation, $10(I-P)$ has diagonal $5,5,5$ and off-diagonal entries $-10P_{ij}$. Its three principal minors of size two are $25-3=22$, $25-4=21$ and $25-8=17$ in root order. Thus each cofactor of $I-P$ agrees with the tree sum in its row of the table.

Dividing by the sum of the tree weights gives $\pi=(22,21,17)/60$. At stationarity the probability of traversing $i\to j$ in one step is $F_{ij}=\pi_i P_{ij}$. The flow matrix, including the mass that stays put, is
$$
F=\frac1{600}\begin{pmatrix}110&88&22\\42&105&63\\68&17&85\end{pmatrix}.
$$
Its row sums and its column sums are both $(220,210,170)/600$, which directly verifies stationarity. Detailed balance would require $F_{12}=F_{21}$. The difference is $46/600=23/300$, and the same net current runs along $2\to3$ and $3\to1$. This is a nonreversible chain with nonzero holding probabilities.

## Definitions and conventions

Let $V$ be a nonempty finite set of size $n$. Write $P_{ij}\ge0$ for the probability of moving from $i$ to $j$, with $\sum_jP_{ij}=1$. A law is a probability row $\mu$, so its next law is $\mu P$. Observables are columns, and $P\mathbf 1=\mathbf 1$ for the column of ones. A stationary law is a probability row satisfying $\pi P=\pi$. If laws are represented as columns, the same equation is $P^{\mathsf T}\pi^{\mathsf T}=\pi^{\mathsf T}$.

The positive transition graph has an arrow $i\to k$ when $P_{ik}>0$. Irreducibility means that each vertex can reach each other vertex along positive arrows. We allow a path of length zero from a vertex to itself. A **spanning in-tree rooted at $j$** contains all the vertices and has one outgoing arrow at each $i\ne j$, none at $j$, and a directed path to $j$ from each vertex. The selected arrow at $i\ne j$ determines the next vertex on that path. Such a tree has $n-1$ arrows.

Let $\mathcal T_j$ be the family of these trees in the positive transition graph. Put
$$
w(T)=\prod_{(i\to k)\in T} P_{ik},
\qquad
\tau_j=\sum_{T\in\mathcal T_j}w(T).
$$
An empty sum is zero and an empty product is one. One could allow zero-weight arrows as well, since trees containing them would have weight zero.

Write $L=I-P$ and $L^{(j)}$ for the matrix obtained by deleting row and column $j$. Its determinant is the principal cofactor, with positive sign. The empty determinant is one. The rows of $L$ sum to zero. If the transition convention uses the transpose matrix, the associated zero-sum matrix is $L^{\mathsf T}$, which has zero column sums. Its principal minors agree with those of $L$ by transposition, and with the same transition arrows they still count trees directed toward the root.

## Lemma 1. The directed principal-cofactor identity

For every finite row-stochastic $P$ and every $j\in V$,
$$
\det L^{(j)}=\tau_j.
$$

**Proof.** Put $U=V\setminus\{j\}$. For $k\in U$, let $e_k^{\mathsf T}$ be the $k$th coordinate row on $U$, and set $e_j^{\mathsf T}=0$ in this row space. Since $1-P_{ii}=\sum_{k\ne i}P_{ik}$, row $i\in U$ of $L^{(j)}$ is
$$
\sum_{k\ne i}P_{ik}(e_i^{\mathsf T}-e_k^{\mathsf T}).
$$
The self-loop weight $P_{ii}$ has cancelled. An arrow $i\to j$ still contributes $P_{ij}e_i^{\mathsf T}$ after restriction to $U$.

By multilinearity in the rows, the determinant is a sum over choices of one positive arrow $i\to f(i)$ with $f(i)\ne i$ for each $i\in U$. Such a choice contributes $\prod_{i\in U}P_{i,f(i)}$ times the determinant of the matrix with row $i$ equal to $e_i^{\mathsf T}-e_{f(i)}^{\mathsf T}$.

If the chosen arrows contain a directed cycle, its vertices belong to $U$. The corresponding rows sum to zero by telescoping around the cycle. The determinant of that choice is zero. Otherwise, following arrows from any vertex must reach $j$. On a finite set, continuing indefinitely would repeat a vertex and would create a cycle. These choices are exactly the in-trees. Order $U$ by increasing number of chosen arrows needed to reach $j$. The row and column order changes by the same permutation, so the determinant is unchanged. In row $i$ the diagonal entry is $1$, and any remaining nonzero entry is a $-1$ in a column earlier than $i$. The matrix is unit lower triangular and has determinant one. This leaves exactly the tree sum, with the all-empty choice contributing one when $n=1$. [Classical directed matrix-tree and stationary-law references](../sources/SOURCES.md#ch12-markov-chain-tree-sources)

## Lemma 2. Reachability gives a positive tree weight

If every vertex can reach $j$ along positive arrows, then $\tau_j>0$.

**Proof.** For each vertex let $d(i)$ be the minimum length of such a path from $i$ to $j$, with $d(j)=0$. For $i\ne j$, select the first arrow $i\to k$ of a shortest path. The rest of the path is shortest from $k$, since a shorter replacement would shorten the original path. Thus $d(k)=d(i)-1$. Following selected arrows reaches $j$ in exactly $d(i)$ steps. The selected graph is a spanning in-tree and its weight is positive. All weights in the sum are nonnegative, so this tree forces $\tau_j>0$. This includes the one-state case with the empty tree. Conversely, a positive tree sum supplies a tree and therefore reachability from every vertex.

## Theorem 3. The stationary law from in-trees

For every finite irreducible row-stochastic $P$, the row $\tau=(\tau_j)_{j\in V}$ satisfies
$$
\sum_{i\in V}\tau_i P_{ij}=\tau_j
\qquad (j\in V).
$$
The unique stationary law has every coordinate positive and is given by
$$
\pi_j=\frac{\tau_j}{\sum_{k\in V}\tau_k}.
$$

**Proof.** From $L\mathbf 1=0$ we get $\det L=0$ and $\operatorname{rank}L\le n-1$. By Lemmas 1 and 2 the principal minor of size $n-1$ at every root is positive. Thus $\operatorname{rank}L=n-1$ and the right nullspace is exactly the span of $\mathbf 1$.

Let $C_{ij}$ be the signed cofactor of entry $(i,j)$ of $L$, and set $A=\operatorname{adj}L$, so $A_{ij}=C_{ji}$. The product entry $(LA)_{ij}$ is $\sum_k L_{ik} C_{jk}$. For $i=j$ it is $\det L$ by row expansion. For $i\ne j$ it is the determinant obtained by replacing row $j$ by row $i$. The cofactors in the expansion of that replaced row are unchanged, and the duplicate row makes the determinant zero. Expanding in a column gives $AL=\det(L)I$ by the same argument with columns: $(AL)_{ij}=\sum_k C_{ki}L_{kj}$ is the determinant with column $i$ replaced by column $j$. So $LA=AL=0$.

Each column $j$ of $A$ is a constant column since it lies in the right nullspace of $L$. Its value is the diagonal entry $A_{jj}=\det L^{(j)}=\tau_j$. Hence $A=\mathbf 1\tau$. Now $AL=0$ says $\tau L=0$, which gives the displayed stationarity identity with exactly the indicated indices. Lemma 2 makes the normalizing sum positive. Finally the left nullspace has dimension one because $L$ and its transpose have the same rank. Every stationary row lies in this space, and total mass one fixes its unique multiple of $\tau$. The proof also applies at $n=1$, where $L=[0]$ and $\operatorname{adj}L=[1]$. [Cofactor comparison and classical references](../sources/SOURCES.md#ch12-markov-chain-tree-sources)

## Stationarity, positivity, and convergence

**A period-two chain.** For $P=\begin{pmatrix}0&1\\1&0\end{pmatrix}$, each root has just one tree, the arrow from the other vertex with weight one. The theorem gives the unique stationary law $(1/2,1/2)$. The chain returns to either state exactly at even positive times. From the first state the laws alternate between $(1,0)$ and $(0,1)$, since $P^{2m}=I$ and $P^{2m+1}=P$. The unique stationary law is preserved at every step when used as the initial law. Ordinary convergence from every start requires aperiodicity in addition to irreducibility, as proved in the [finite Markov chain companion](07-finite-markov-chains.md#when-ordinary-powers-converge).

**Two closed classes.** In state order $t,a,b$ take
$$
Q=\begin{pmatrix}1/2&1/4&1/4\\0&1&0\\0&0&1\end{pmatrix}.
$$
The singleton classes $\{a\}$ and $\{b\}$ are closed. Neither can reach the other or reach $t$, so every spanning in-tree sum is zero. For a stationary row $\mu$ the $t$ coordinate obeys $\mu_t=\mu_t/2$ and hence is zero. Conversely, every $(0,s,1-s)$ with $0\le s\le1$ is stationary. Stationary laws exist, none is strictly positive on all three states, and there are infinitely many. From $t$ the step-$m$ law is $(2^{-m},(1-2^{-m})/2,(1-2^{-m})/2)$, by summing the weights $2^{-k}/4$ for $0\le k<m$ at each absorbing state. It converges to $(0,1/2,1/2)$. Starts at $a$ and $b$ stay at their respective point masses. Thus each start has a limit, with the limiting stationary law depending on the start. The [closed-class theorem](07-finite-markov-chains.md#absorption-and-the-cesàro-projection) describes this dependence in general.

## Notes on the two tree formulas

**Symmetric weights.** Suppose $P_{ik}=P_{ki}$ for $i\ne k$. Each undirected spanning tree of the positive support has exactly one orientation toward a specified root, with the same weight for every root. In this case $I-P$ is the weighted undirected Laplacian with weights $P_{ik}$ on unordered edges, so the cofactor in Lemma 1 agrees with the published Chapter 5 formula. The proof here works by row expansion for the directed weights.

**The published three-candidate specialization.** In the three-candidate Rank Centrality source, equation (1) uses off-diagonal transition weights $Q_{ik}/D$ for one common $D$. Each in-tree has two arrows, so its published three-term sums $T_j$ in equation (2) give $\tau_j=T_j/D^2$. The common factor cancels in the normalization. This is the original three-state expression at its stated scope. [Finite-source provenance](../sources/SOURCES.md#ch12-markov-chain-tree-sources)

**Source status.** The directed cofactor identity, the positivity argument and the Markov chain tree theorem above are classical textbook proofs [Expository]. The source record identifies the pinned finite matrix, graph and cofactor declarations and their actual calls. [Sources and declaration map](../sources/SOURCES.md#ch12-markov-chain-tree-sources)
