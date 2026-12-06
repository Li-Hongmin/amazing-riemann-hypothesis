# Finite-orbit Hecke operators and Cartan spans

> **Status.** The numbered results and examples below are complete paper proofs [Expository]. The indicated A2 definitions, local proof bodies and calls have been read [Lean, read]. The inherited inputs are identified in the [source register](../sources/SOURCES.md#ch09-finite-orbit-hecke-sources). Independent review of this lesson and a fresh Lean kernel replay are pending [Open].

## From a fixed vector to an operator

The Hecke calculation in [Chapter 7](07-chains-of-theta-lifts.md#7431-spherical-transfer-at-a-split-place) starts by summing translates of a fixed vector over finitely many cosets. Before computing any eigenvalues, we can ask why the same sum defines an operator and how two such sums compose. In the three-point permutation representation of $S_3$, the sum sends each point to the other two. Applying it twice gives two returns and one path to each of the other points. These path counts are already the coefficients of a Hecke product.

### The permutation module and the double-coset basis

Let $G$ be a group and $K$ a subgroup. Write $X=G/K$ for the left cosets $xK$, with $G$ acting on the left. Give $X$ the discrete topology and put $V=C_c(X)=\mathbb C^{(X)}$. A basis vector $\delta_{xK}$ takes value $1$ at $xK$ and $0$ elsewhere. The action on functions is
$$
(\lambda(a)f)(xK)=f(a^{-1}xK),\qquad \lambda(a)\delta_{xK}=\delta_{axK}.
$$
Set $\delta=\delta_K$ and $H=\operatorname{End}_G(V)$, the algebra of complex-linear maps commuting with every $\lambda(a)$. Products are compositions, so $AB$ applies $B$ first. For $g\in G$ define
$$
O_g=K\cdot(gK)=\{kgK:k\in K\},\qquad D_g=KgK.
$$
The orbits in $X$ correspond bijectively to the double cosets in $G$, since $hK\in O_g$ means exactly that $h=k g k'$ for some $k,k'\in K$. We call $(G,K)$ a Hecke pair if every $O_g$ is finite. For a topological group and compact open $K$, the quotient is discrete and the continuous orbit map $K\to X$ has compact image, hence finite image.

**Theorem 1 (Evaluation and basis).** Evaluation at $\delta$ is a linear isomorphism $H\to V^K$. The characteristic functions of the finite $K$-orbits form a basis of $V^K$. Thus for a Hecke pair, $H$ has one basis vector $T(g)$ per double coset, characterized by
$$
T(g)\delta=\sum_{y\in O_g}\delta_y.
$$

*Proof.* The vector $\delta$ is fixed by $K$, so $A\delta$ is fixed by $K$ for $A\in H$. The vectors $\lambda(x)\delta=\delta_{xK}$ span $V$, and equivariance forces $A\delta_{xK}=\lambda(x)A\delta$. This proves injectivity, including the zero test $A\delta=0\Rightarrow A=0$.

Conversely, given $v\in V^K$, prescribe $A_v\delta_{xK}=\lambda(x)v$. Replacing $x$ by $xk$ for $k\in K$ leaves $\lambda(x)v$ unchanged, and each image has finite support. The rule extends linearly to $V$. On a basis vector, $A_v\lambda(a)$ and $\lambda(a)A_v$ both give $\lambda(ax)v$. The resulting map belongs to $H$ and sends $\delta$ to $v$. The two constructions are linear and inverse.

A function fixed by $K$ is constant on each $K$-orbit. Every orbit on which a finitely supported function has nonzero value is finite, and only finitely many such orbits meet its support. The function is the sum of their indicators weighted by their constant values. The indicators are independent by disjointness. Lift them through evaluation to obtain the asserted basis. $\square$

The faithful test in the A2 basis declaration is evaluation at $\delta$. The family $g\mapsto T(g)$ repeats whenever $g$ ranges through the same double coset.

### Augmentation and a product supported on one double coset

**Definition.** For a Hecke pair put $q(g)=|O_g|$, viewed as a complex scalar, and let $\epsilon(f)=\sum_{xK\in X} f(xK)$. The coset $gK$ belongs to $O_g$, so $q(g)$ is a positive integer and is nonzero in $\mathbb C$. Translation permutes the cosets and preserves $\epsilon$. In particular $\epsilon(T(g)\delta)=q(g)$. For every $A\in H$ one has $\epsilon(Af)=\epsilon(A\delta)\epsilon(f)$, by checking on $\delta_{xK}=\lambda(x)\delta$ and extending linearly. Consequently $A\mapsto\epsilon(A\delta)$ is a unital algebra character.

**Theorem 2 (Single double coset).** Suppose $g,h,u\in G$ satisfy
$$
\forall k\in K\quad \exists a,b\in K\quad hkg=aub.
$$
Then
$$
T(g)T(h)=\frac{q(g)q(h)}{q(u)}T(u).
$$
Writing $R(g)=q(g)^{-1}T(g)$ gives $R(g)R(h)=R(u)$ under the same hypothesis. Both families are constant on double cosets and $T(1)=R(1)=1_H$.

*Proof.* Choose $x_y\in G$ with $x_yK=y$ for each $y\in O_h$. Commutation with left translation gives
$$
T(g)T(h)\delta=\sum_{y\in O_h}\lambda(x_y)T(g)\delta
              =\sum_{y\in O_h}\sum_{z\in O_g}\delta_{x_y z},
$$
where $x_y z$ denotes the left action on the coset $z$. If $y=k_1hK$ and $z=k_3gK$, then $x_y=k_1 h k_2$ with $k_2\in K$. Thus $x_y z=k_1 h(k_2k_3)gK$. The first application, $T(h)$, supplies the translates, and $T(g)$ acts on each translate by equivariance. This puts the $h$ on the left of the $g$ in the group word.

In general the support of this vector is precisely the image of $D_hD_g$ in $X$. Every summand has its index in that image. Conversely, a coset in the image has the form $k_1hkgK$. For $y=k_1hK$ with $x_y=k_1hk_2$, take $z=k_2^{-1}kgK$ in the sum. All summands have coefficient $1$, so no index cancels. The hypothesis of the theorem says $D_hD_g\subseteq D_u$. The product is nonempty and stable under left and right multiplication by $K$, so in this case $D_hD_g=D_u$.

Since $T(g)T(h)\in H$, its value at $\delta$ is $K$-fixed. A $K$-fixed vector supported in $O_u$ is a scalar $m$ times its indicator. Evaluation at $\delta$ now gives $T(g)T(h)=m T(u)$. Its augmentation is $m q(u)$. The displayed sum has $q(h)$ translates of an orbit vector of augmentation $q(g)$, hence $m q(u)=q(g)q(h)$. Divide by $q(u)$ to get the coefficient and by $q(g)q(h)$ to get the formula for $R$. For double-coset invariance, $O_{kgk'}=O_g$ for $k,k'\in K$, so the cardinalities and the images of $\delta$ agree. Finally $O_1=\{K\}$, so $q(1)=1$ and evaluation identifies $T(1)$ with the identity. $\square$

### The Cartan-type spanning theorem

Let $d,l$ be nonnegative integers. The A2 hypothesis <code>IsCartan K d l</code> has two lists $(c_i)_{i\in\mathrm{Fin}(d)}$, $(t_j)_{j\in\mathrm{Fin}(l)}$, where $\mathrm{Fin}(n)=\{0,\dots,n-1\}$ and $\mathrm{Fin}(0)$ is empty. Write $S$ for the submonoid generated by the $t_j$, including the empty word. It requires all four of the following.

1. For all $i$ and $k\in G$, $k\in K$ if and only if $c_i k c_i^{-1}\in K$.
2. The $t_j$ commute pairwise in $G$.
3. Every $g\in G$ can be written $k c_i s c_j k'$ with $s\in S$ and $k,k'\in K$.
4. For all $s,s'\in S$ and $k\in K$, there are $a,b\in K$ with $sks'=a(ss')b$.

The first requirement normalizes $K$ in both directions. It makes each $O_{c_i}$ a singleton since $kc_iK=c_i(c_i^{-1}kc_i)K=c_iK$. The operator $R(c_i)$ is a unit with inverse $R(c_i^{-1})$ by Theorem 2, since $c_i K c_i^{-1}=c_i^{-1}Kc_i=K$. Membership in the normalizer permits the $c_i$ to act noncentrally. The algebra in the middle of the following formula is commutative.

**Theorem 3 (Cartan span).** For a Hecke pair satisfying the four requirements, the unital complex subalgebra $B$ of $H$ generated by the $R(t_j)$ is commutative, and
$$
H=\sum_{i,j\in\mathrm{Fin}(d)} R(c_j)\,B\,R(c_i).
$$
This is a sum of complex subspaces, with at most $d^2$ summands.

*Proof.* By requirement 4 and Theorem 2, $R(s')R(s)=R(ss')$ for $s,s'\in S$. Taking $s,s'$ from the generators and using requirement 2 proves that the generators of $B$ commute. Their finite products and finite complex linear combinations then commute. For every $s\in S$ one has $R(s)\in B$. Express $s$ as a word, use the identity for the empty word and reverse the order of the factors in $R$ by the preceding product law.

For each $k\in K$,
$$
c_i k s=(c_i k c_i^{-1})(c_i s),\qquad
(c_i s)k c_j=(c_i s c_j)(c_j^{-1}k c_j).
$$
Both conjugates belong to $K$. Apply Theorem 2 first to $h=c_i$, $g=s$ and then to $h=c_i s$, $g=c_j$. This gives
$$
R(c_i s c_j)=R(c_j)R(s)R(c_i).
$$
For the decomposition in requirement 3 remove the outer $K$-factors by double-coset invariance. Then $T(g)=q(g)R(g)$ belongs to the stated sum. The basis spans $H$ by Theorem 1. The reverse inclusion holds because all three factors lie in $H$. $\square$

The finite indices count the two outer lists and the generators in the middle. The subspaces can have infinite dimension and their sum can have dependencies. For a test of commutativity, take $G=S_3$ and $K=\{1\}$. The four requirements hold with all six elements as the $c_i$ and with an empty middle list, taking $s=c_j=1$ and $c_i=g$ in the decomposition. Then $R(g)\delta_x=\delta_{xg}$ and $R(g)R(h)=R(hg)$. The transpositions $(12)$ and $(23)$ give distinct products in the two orders even on $\delta$. Thus the span theorem permits a noncommutative $H$.

## Two calculations by hand

### Three points for the subgroup generated by (12) in S3

Compose permutations from right to left. Let $a=(13)$, $b=(23)$ and $k=(12)$. The stabilizer of $3$ is $K=\{1,k\}$. The coset $xK$ is identified with the point $x(3)$. In the order $3,1,2$ the three cosets are
$$
K=\{1,k\},\qquad aK=\{a,(123)\},\qquad bK=\{b,(132)\}.
$$
The action of $k$ fixes $K$ and swaps $aK$ and $bK$, so the double cosets are $D_1=K$ and $D_a=K a K=\{a,b,(123),(132)\}$. The corresponding orbit sizes are $1$ and $2$. In the ordered basis $(e_3,e_1,e_2)$ of point indicators, the group generators act by
$$
\lambda(k)=\begin{pmatrix}1&0&0\\0&0&1\\0&1&0\end{pmatrix},
\qquad
\lambda(a)=\begin{pmatrix}0&1&0\\1&0&0\\0&0&1\end{pmatrix}.
$$
The fixed vectors for $K$ are the linear combinations of $e_3$ and $e_1+e_2$. For $T=T(a)$, the first column is $T e_3=e_1+e_2$. Translating this column by $a$ gives $T e_1=e_3+e_2$, and translating it by $b$ gives $T e_2=e_1+e_3$. The two basis matrices and the square are
$$
T(1)=\begin{pmatrix}1&0&0\\0&1&0\\0&0&1\end{pmatrix},\qquad
T=\begin{pmatrix}0&1&1\\1&0&1\\1&1&0\end{pmatrix},\qquad
T^2=\begin{pmatrix}2&1&1\\1&2&1\\1&1&2\end{pmatrix}=2T(1)+T.
$$
For example $T^2e_3=(e_3+e_2)+(e_1+e_3)=2e_3+e_1+e_2$. The other columns are $e_3+2e_1+e_2$ and $e_3+e_1+2e_2$. Multiplication by $T(1)$ fixes both basis matrices. The augmentations satisfy $2^2=2\cdot1+2$, and normalization gives $R(a)^2=\tfrac12 R(1)+\tfrac12 R(a)$.

**Failure of the single-double-coset premise.** With $g=h=a$, the middle element $1\in K$ gives $a1a=1\in D_1$, while $k\in K$ gives $aka=b\in D_a$. There is no common $u$ for these two elements. The product $D_aD_a$ touches both double cosets, in agreement with the two terms in the matrix square.

### The integer translation module

Take the additive group $G=\mathbb Z$ and $K=\{0\}$. Every coset, orbit and double coset is a singleton. All $f\in V$ are uniquely finite sums $\sum_m f(m)\delta_m$, and all are fixed by $K$. For the shift $U=T(1)$, where $1$ now denotes the additive integer generator, the basis rule reads
$$
T(n)\delta_m=\lambda(m)\delta_n=\delta_{m+n},\qquad
(T(n)f)(r)=f(r-n).
$$
Here $q(n)=1$, $R(n)=T(n)$, the algebra identity is $T(0)$, and $U^{-1}=T(-1)$. Composing two shifts sends $\delta_m$ to $\delta_{m+h+g}$. The middle group element can only be $0$, and the product always has one coset. Thus $T(n)=U^n$ for all integers $n$. For instance, if $f=2\delta_{-1}-3\delta_2$ then $Uf=2\delta_0-3\delta_3$ and $U^{-2}Uf=2\delta_{-2}-3\delta_1$. The augmentation throughout is $-1$.

The map $\mathbb C[u,u^{-1}]\to H$ sending $u$ to $U$ is an algebra isomorphism. Every element is a finite linear combination of shifts by Theorem 1, and $\sum_n a_n U^n$ applied to $\delta_0$ is $\sum_n a_n\delta_n$, so zero output forces every $a_n=0$. For example the two factors $2U^{-1}-3U^2$ and $1+U$ multiply to $2U^{-1}+2-3U^2-3U^3$. For the precise Cartan hypotheses take $d=1$, $c_0=0$ and $l=2$, $(t_0,t_1)=(1,-1)$. These generate $\mathbb Z$ as a monoid, normalization is automatic and the fourth requirement is $s+0+s'=s+s'$. The middle algebra is all of $H$. Using just $+1$ gives the polynomial subalgebra $\mathbb C[U]$, and its values on $\delta_0$ are supported in the nonnegative integers, so it cannot produce $U^{-1}$.

## Fixed vectors and the archive's uses

**Fixed-vector formula [Expository].** Let $\sigma$ be a complex representation of $G$ on $W$ and $v\in W^K$. There is a unique equivariant linear map $\Phi_v:V\to W$ with $\Phi_v(\delta)=v$. On each basis vector it must be $\Phi_v(\delta_{xK})=\sigma(x)v$. This is well-defined because $K$ fixes $v$, and equivariance follows on the basis. For $A\in H$ the vector $v\cdot A=\Phi_v(A\delta)$ is again fixed by $K$. Uniqueness gives $\Phi_{v\cdot A}=\Phi_v\circ A$, so $(v\cdot A)\cdot B=v\cdot(AB)$. In this right action the basis operator gives
$$
v\cdot T(g)=\sum_{xK\in O_g}\sigma(x)v,\qquad v\cdot R(g)=q(g)^{-1}\sum_{xK\in O_g}\sigma(x)v.
$$
If $E$ is an averaging projection with image $W^K$ and $E\sigma(k)=E$ for $k\in K$, then each summand in the normalized sum maps under $E$ to $E\sigma(g)v$. The normalized sum is already fixed and hence is equal to $E\sigma(g)v$.

**Chapter 7 [Expository].** With $K$ compact open and Haar measure giving $K$ volume one, each left coset $xK$ in $D_g$ contributes one copy of $\sigma(x)v$ to the action of the characteristic function of $D_g$. This is the unnormalized sum used in the lattice-neighbor computation in [§7.4.3.1](07-chains-of-theta-lifts.md#7431-spherical-transfer-at-a-split-place). Division by $q(g)$ here gives an average, while the half-modulus and Satake eigenvalue conventions are those of that section. This gives the opposite-algebra convention for the action of the orbit operators on fixed vectors. For the classical convolution and its action on fixed vectors see Casselman, §2.2, pp. 23–24. [Casselman's notes](https://personal.math.ubc.ca/~cass/research/pdf/p-adic-book.pdf)

**A2 declarations and Chapter 9 [Lean, read].** Theorem 1 spells out the construction in <code>HeckeOperatorsSpanAndFaithful.lean:33–215</code>. Theorem 2 follows <code>HeckeAlgebraStatement.lean:72–194</code>, where the source works with a family $T:G\to H$ satisfying the specified orbit evaluation and the zero test. In <code>InhabitedFinite.lean:15–35,74–75</code>, <code>StHecke</code> quantifies over every group $G$ of type <code>Type</code>, subgroup $K$, and $d,l:\mathbb N$, and assumes <code>IsHeckePair K</code> and <code>IsCartan K d l</code>. Its conclusion is <code>IsBern (Hk K) d l</code>, with two $\mathrm{Fin}(d)$-indexed outer lists and one commuting $\mathrm{Fin}(l)$-indexed list. The construction in <code>HeckeAlgebraStatement.lean:198–247</code> uses the same list $R(c_i)$ for both sides. See the full file prefixes and hash in the [source register](../sources/SOURCES.md#ch09-finite-orbit-hecke-sources).

### How the local polynomial identity uses the span

There are two actual archive calls. <code>TransferStatementBis.lean:129–181</code> takes the orbit evaluation from <code>hecke_operators_span_and_faithful</code>, averages by the orbit cardinality, and uses reversed products for successive compressions. <code>FinalB.lean:49–56</code> passes <code>HeckeAlgebraTheorem</code> to <code>locPI_of</code>, with the spanning assertion used in <code>InhabitedFinite.lean:129–135</code> as the input to the bound supplied by <code>StSimple</code>. More explicitly, the spanning theorem puts the algebra in the class to which the inherited simple-module bound applies. With bound $C$, A2 takes $M=C^2+1$. Each value of the alternating standard polynomial of degree $M$ is detected by a finite-dimensional model closed under adjoints. The inherited identity for such models kills that value, so the standard polynomial vanishes in $H$. Compressing the operators by $E$ on the fixed space reverses the order of the corresponding Hecke word. Reversing all words reindexes the permutations in the alternating sum and multiplies it by the sign of the reversal, so it still vanishes. The rightmost $E$ puts an arbitrary input in the fixed space. This explains the two algebra inputs in the same local identity.

The polynomial identity these calls assemble feeds the fixed-space admissibility and tensor-product statements in <code>AdmissibleOf.lean:18–41,53–70</code>. The [Chapter 9 parent chapter](09-heights-slopes-and-near-orthogonality.md) links to this algebra as operator background. The chapter's archimedean period and norm operators have their own inputs.
