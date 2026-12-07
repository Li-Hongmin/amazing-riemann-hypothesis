# Gelfand–Tsetlin characters and the unitary Weyl formula

A dimension tells us how many vectors a representation has. A character tells us how a group element acts on that space, through the trace of its operator. On the diagonal torus of $U(n)$, the trace is a sum of monomials in the eigenvalues. The coefficient of each monomial is the dimension of the corresponding weight space. This extra information matters when the trace is multiplied by another function before integration. The dimension formula only supplies its value at the identity.

This companion belongs to the [Chapter 9 P9/P10 reading path](../notes/outline.md#ch09-weyl-character). We use the semistandard basis and polynomial model from [§9.4.22](09-heights-slopes-and-near-orthogonality.md#9422-the-polynomial-model-behind-compact-weyl-dimensions), the existence and comparison results from [§9.4.14](09-heights-slopes-and-near-orthogonality.md#9414-constructing-a-compact-k-type-from-an-integral-dominant-label) and [§9.4.15](09-heights-slopes-and-near-orthogonality.md#9415-the-unitary-identification-of-two-compact-k-types), and the measure normalization from the [Weyl integration companion](13-weyl-integration-on-unitary-groups.md). The bracket tags below apply to the archive comparisons. The mathematical arguments in the chapter are written out over the indicated inputs.

## Two traces to calculate

**Example 1.** For the $U(2)$ label $(2,-1)$, the normalized polynomial model has shape $(3,0)$ and determinant power $-1$. Its basis is $X_{11}^3,X_{11}^2X_{21},X_{11}X_{21}^2,X_{21}^3$. At $\operatorname{diag}(x,y)$ the twist multiplies every basis eigenvalue by $(xy)^{-1}$. Thus its four weights are $(2,-1),(1,0),(0,1),(-1,2)$, each of multiplicity one. The same list comes from choosing the singleton row $a=-1,0,1,2$ below $(2,-1)$. The exponent pair is $(a,1-a)$. We obtain
$$
\chi(x,y)=x^2/y+x+y+y^2/x.
$$
With descending alternant exponents $(3,-1)$, multiplying by $x-y$ gives
$$
(x-y)\chi(x,y)=x^3y^{-1}-y^3x^{-1}.
$$
Indeed $(x^4-y^4)=(x-y)(x^3+x^2y+xy^2+y^3)$. At $x=y=u$ with $u\ne 0$, the four terms are all $u$ and the limit of the quotient is $4u$. The central scalar is $u^{2-1}=u$.

**Example 2.** For the $U(3)$ label $(1,0,-1)$, the middle row $(b,c)$ can be $(1,0),(1,-1),(0,0),(0,-1)$, and the singleton $a$ runs from $c$ through $b$. The successive row-sum differences give the weight $(a,b+c-a,-b-c)$. The four choices contribute as follows.

- $(1,0)$ gives $(0,1,-1)$ and $(1,0,-1)$ for $a=0,1$.
- $(1,-1)$ gives $(-1,1,0),(0,0,0),(1,-1,0)$ for $a=-1,0,1$.
- $(0,0)$ gives $(0,0,0)$ for $a=0$.
- $(0,-1)$ gives $(-1,0,1)$ and $(0,-1,1)$ for $a=-1,0$.

There are eight paths. Six nonzero weights each occur once and the zero weight occurs twice. The normalized shape is $(2,1,0)$. Write $M_{ab}=X_{a1}X_{b2}-X_{b1}X_{a2}$ for $a<b$. The eight basis polynomials of §9.4.22 have the following weights after the twist by $(xyz)^{-1}$:
$$
\begin{aligned}
 X_{11}M_{12}&:(1,0,-1),& X_{21}M_{12}&:(0,1,-1),& X_{31}M_{12}&:(0,0,0),\\
 X_{11}M_{13}&:(1,-1,0),& X_{21}M_{13}&:(0,0,0),& X_{31}M_{13}&:(0,-1,1),\\
 X_{21}M_{23}&:(-1,1,0),& X_{31}M_{23}&:(-1,0,1).
\end{aligned}
$$
For instance the two zero-weight vectors have row degree $(1,1,1)$ before twisting. They remain linearly independent. A full GT path is one basis index. The multiplicity of a specified weight counts the paths *having that weight*. The middle-row choice alone does not determine a weight.

In variables $x,y,z$, the sum is $2+x/y+y/x+x/z+z/x+y/z+z/y$. The numerator has exponents $(3,1,-1)$. Factoring $x^{-1},y^{-1},z^{-1}$ from its three rows leaves the Vandermonde on $x^2,y^2,z^2$, in descending powers. It equals $(x^2-y^2)(x^2-z^2)(y^2-z^2)$. Consequently the Laurent polynomial is also
$$
\chi(x,y,z)=\frac{(x+y)(x+z)(y+z)}{xyz}.
$$
If two eigenvalues tend to $u$ and the third tends to $v$, with $uv\ne 0$, the quotient tends to $4+2u/v+2v/u$. The expression is symmetric, so this covers all three double collisions. If all tend to $u\ne 0$, the limit is $8$ for every approach through distinct eigenvalues. The center acts trivially because the label sums to zero. The two calculations above use the inherited basis and will be instances of the general proof.

## Finite interlacing and the weighted basis

An **integral dominant weight** is a weakly decreasing tuple $\lambda=(\lambda_1,\ldots,\lambda_n)$ of integers. Let $|\lambda|=\sum_i\lambda_i$, a signed sum. For a tuple of length $n+1$, define the finite set
$$
I(\lambda)=\{\mu\in\mathbb Z^n:\lambda_{j+1}\le\mu_j\le\lambda_j\text{ for }1\le j\le n\}.
$$
Each $\mu$ is dominant since $\mu_j\ge\lambda_{j+1}\ge\mu_{j+1}$. An interlacing path is a chain of such rows down to the empty row. Its exponent in variable $x_a$ is the sum of its row of length $a$ minus the sum of its row of length $a-1$. The recursion
$$
G_0=1,\qquad G_{n+1}(\lambda;x,y)
=\sum_{\mu\in I(\lambda)}G_n(\mu;x)y^{|\lambda|-|\mu|}
$$
therefore produces the Laurent polynomial obtained by summing the weight monomial over all paths. This is A2's `gtChar`, with `wsum` and `interl`. The variables in the signed formula range over nonzero field elements when evaluated. For rank one there is exactly one choice of an empty row and $G_1((m);x)=x^m$. For the zero label at every rank there is just the chain of zero rows and $G_n(0;x)=1$. [Lean, read] [Declaration map](../sources/gt-weyl-character-source-map.md#interlacing-and-alternants)

Let $\nu$ be a nonnegative dominant tuple. The polynomial model $W_\nu$ of §9.4.22 uses the square array $X=(X_{aj})$. Its polynomials have column multidegree $\nu$ and are invariant under additions of an earlier column to a later column. The inherited basis $b_f$ is indexed by arrays of nonnegative integers $f_{aj}$ with column sums $\nu_j$ and
$$
\sum_{b\le a}f_{b,j+1}\le\sum_{b<a}f_{bj}\qquad (j<n).
\tag{1}
$$
The index $f_{aj}$ counts entries $a$ in row $j$ of the Young diagram. Arrange the entries in each row in weakly increasing order. If the lower row has $k$ entries at most $a$, the upper row must have at least $k$ entries less than $a$ for the columns above them to be strict. Conversely, apply (1) with $a$ equal to the entry at a given position of the lower row. At least that many entries of the upper row are less than $a$, so the entry above it is strictly smaller. Each $b_f$ is homogeneous of degree $r_a(f)=\sum_j f_{aj}$ in row $a$ of the variable matrix. The action for an integral dominant $\lambda$ uses $d=\lambda_n$ for $n>0$ and $d=0$ for $n=0$. Put $\nu=\lambda-d\mathbf 1$. In the model the action is
$$
(\rho_\lambda(g)P)(X)=\det(g)^d P(g^{\mathsf T}X).
\tag{2}
$$
Here $\mathsf T$ denotes transpose. Substituting successively gives $\rho_\lambda(g)\rho_\lambda(h)=\rho_\lambda(gh)$, since $h^{\mathsf T}g^{\mathsf T}=(gh)^{\mathsf T}$. For a diagonal $g$, the substitution scales row $a$ by $x_a$. Formula (2) holds for every invertible $g$, including negative determinant powers. [Lean, read] [Declaration map](../sources/gt-weyl-character-source-map.md#the-weighted-square-model)

**Lemma (weighted deletion).** The sum of $\prod_a x_a^{r_a(f)}$ over the indices of $W_\nu$ equals $G_n(\nu;x)$. In these coordinates the equality is polynomial, and the variables may be zero.

**Proof.** Recall the deletion bijection used for counting in §9.4.22. For a shape $\nu$ of length $n+1$, (1) implies $f_{aj}=0$ for $a<j$. To see the induction, for $j+1$ and $a\le j$ the right hand side of (1) sums only $b<j$, which vanish in column $j$. Deleting the last row and column of the variable-exponent array leaves its top-left square $g$. Set $\mu_j=\sum_{a\le n}g_{aj}$. The cutoff $a=n+1$ in (1) says $\nu_{j+1}\le\mu_j$, and deletion of nonnegative entries gives $\mu_j\le\nu_j$. At smaller cutoffs the inequalities for the square are inherited.

Conversely, for $\mu\in I(\nu)$ take an index of shape $\mu$. Adjoin zeros in the last column above its last entry. Add last-row entries $\nu_j-\mu_j$ for $j\le n$ and $\nu_{n+1}$ in the corner. The lower inequality $\nu_{j+1}\le\mu_j$ verifies the last cutoff. At smaller cutoffs the inequalities inside the smaller square already hold, and the new last-column left hand side is zero. Column sums and the forced zeros uniquely recover the deleted entries. This is the inherited bijection, now with its weights: each of the first $n$ row sums is preserved, and the new row sum is $|\nu|-|\mu|$ by subtraction of total sizes. Thus each term in the sum for the large square is the term for the small square times $y^{|\nu|-|\mu|}$. The empty square contributes one. Induction proves the lemma, with all exponents nonnegative throughout. [Lean, read] [Declaration map](../sources/gt-weyl-character-source-map.md#the-weighted-square-model)

**Lemma (uniform shift).** For any integer $c$ and nonzero variables,
$$
G_n(\lambda+c\mathbf 1;x)=(x_1\cdots x_n)^c G_n(\lambda;x).
$$

**Proof.** Add $c$ to each entry of every row of the path, leaving the empty row empty. This is a bijection, with inverse the shift by $-c$. In each successive row-sum difference the contribution of the shift is $ac-(a-1)c=c$. Hence every monomial gets the same factor. In rank zero the empty product is one. [Lean, read] [Declaration map](../sources/gt-weyl-character-source-map.md#the-weighted-square-model)

**Theorem (square-model trace).** For $g=\operatorname{diag}(x)$ invertible, the trace of (2) is $G_n(\lambda;x)$.

**Proof.** By row homogeneity the model operator is diagonal on the finite basis $b_f$ with eigenvalue $(\prod_a x_a)^d\prod_a x_a^{r_a(f)}$. Linear extension from the basis gives the endomorphism of the model, since on that basis it agrees with (2). Sum the diagonal entries, use weighted deletion at $\nu$, and then use the shift from $\nu$ to $\lambda$. The argument also proves that the coefficient of a particular weight monomial is the corresponding weight-space dimension. One can read this directly from the eigenbasis and the independence of distinct torus monomials as functions of independent phases. Indeed integrating a monomial against the conjugate of another over each circle gives zero whenever some pair of exponents differs. [Lean, read] for the trace and [Expository] for the coefficient interpretation. [Declaration map](../sources/gt-weyl-character-source-map.md#the-weighted-square-model)

## The alternant without division

For an integer sequence $\alpha$ let $A_n(\alpha;x)=\det(x_i^{\alpha_j})_{i,j=1}^n$, and set
$$
\delta_n=(n-1,n-2,\ldots,0),\qquad
\Delta_n(x)=\prod_{1\le i<j\le n}(x_i-x_j).
$$
The descending-power Vandermonde determinant is $A_n(\delta_n;x)=\Delta_n(x)$. For example, as a polynomial in $x_1$ it has the roots $x_2,\ldots,x_n$ and leading coefficient the descending-power determinant on the other variables. Applying this over the fraction field of the other variables and then applying induction proves the equality over the integer polynomial ring. All empty determinants and empty products here are one. The shift $\delta_n$ counts the indices to the right of a given index. It differs from the half sum of positive roots by a constant tuple, which would contribute the same common factor to numerator and denominator wherever that notation is defined.

**Lemma (alternant branching).** Write $(x,y)=(x_1,\ldots,x_n,y)$. For dominant $\lambda$ of length $n+1$,
$$
A_{n+1}(\lambda+\delta_{n+1};x,y)
=\prod_{i=1}^n(x_i-y)
\sum_{\mu\in I(\lambda)} A_n(\mu+\delta_n;x)\,y^{|\lambda|-|\mu|}.
\tag{3}
$$

**Proof.** Work in the integer Laurent polynomial ring in $x_1,\ldots,x_n,y$. Put $a_j=\lambda_j+n+1-j$ and let $C_j$ denote the original column of powers with exponent $a_j$. Replace each $C_j$ for $j\le n$ by $C_j-y^{a_j-a_{j+1}}C_{j+1}$, using the original columns, and keep the last column. Right multiplication by the corresponding lower unitriangular matrix preserves the determinant. The last entries in the changed columns are zero. Only the last cofactor contributes in expansion along that row, with positive sign and last entry $y^{\lambda_{n+1}}$.

For row $i$ and column $j\le n$, let $e=n-j$, $b=\lambda_j$ and $c=\lambda_{j+1}$. The entry above the last row becomes
$$
x_i^{b+1+e}-y^{b-c+1}x_i^{c+e}
=(x_i-y)\sum_{m=c}^{b}x_i^{m+e}y^{b-m}.
$$
Multiplying out the right hand side gives a finite telescoping sum with precisely the two displayed endpoints. This argument uses powers in a Laurent ring and works with equal variables at evaluation. Pull the factors $x_i-y$ from the rows of the minor. Its $j$-th column is a sum of columns indexed by $m\in[c,b]\cap\mathbb Z$. Multilinearity selects one integer $\mu_j$ from each interval, exactly an element of $I(\lambda)$. For that term the determinant on the $x$ variables is $A_n(\mu+\delta_n;x)$, and all the $y$ factors have exponent
$$
\lambda_{n+1}+\sum_{j=1}^n(\lambda_j-\mu_j)=|\lambda|-|\mu|.
$$
This proves (3), with the same cofactor calculation valid when the smaller minor is empty. [Lean, read] [Declaration map](../sources/gt-weyl-character-source-map.md#interlacing-and-alternants)

**Theorem (unitary Weyl identity in Laurent polynomials).** For every integral dominant $\lambda$,
$$
\Delta_n(x)G_n(\lambda;x)=A_n(\lambda+\delta_n;x).
\tag{4}
$$

**Proof.** The empty case has both sides one. Split $\Delta_{n+1}(x,y)$ as $\Delta_n(x)\prod_i(x_i-y)$. Multiply the defining recursion by this product and use the induction hypothesis for every dominant $\mu$ in the finite sum. The resulting expression is exactly (3). The proof uses the multivariable weights at each step. Taking $x_i=1$ in the original trace formula gives the dimension, whereas specializing (4) alone at all ones gives $0=0$ when $n\ge 2$. [Lean, read] [Declaration map](../sources/gt-weyl-character-source-map.md#interlacing-and-alternants)

**Repeated eigenvalues.** The finite Laurent sum defines the character on all of $(\mathbb C^\times)^n$. On tuples of distinct entries it is the quotient of the two alternants. For nonnegative $\lambda$ the sum is an ordinary polynomial by weighted deletion. For arbitrary $\lambda$, $\big(\prod_i x_i\big)^{-d}G_n(\lambda;x)=G_n(\nu;x)$ is polynomial on all of $\mathbb C^n$. Its values at a repeated nonzero entry, multiplied back by the determinant power, give the unique continuous extension of the quotient there, since distinct-entry tuples are dense. The extension is supplied by the finite sum. On a collision (4) still holds, but its two sides alone cannot recover the trace. If negative powers occur, the untwisted polynomial extension does not prescribe a value for the original character at a singular matrix. Rank one and the zero label yield respectively $x^m$ and $1$ without any regularity condition beyond nonzero entries in the signed formula.

## From the model to the actual compact type

Let $\epsilon$ be a Boolean signature on the indices, and $J_\epsilon$ the diagonal with entries $+1$ on the true indices and $-1$ on the false indices. In the archive `KG ε` consists, in its matrix realization `toMK`, of unitary matrices commuting with $J_\epsilon$. The commutation relation forces the cross-block entries to vanish because their two diagonal signs differ. Conversely a pair of unitary matrices on the two sets of indices gives such a matrix. Ordering the indices *within* each set in their original order identifies this group with $U(p)\times U(q)$. Its complexified compact Lie algebra consists of the two complex square matrix blocks. The root systems of the nontrivial blocks are of type A. The archive folder name `SymplecticTraces` locates the files, while these definitions specify the group.

A `KType ε Λ` is a finite-dimensional unitary group representation $T$ on $V_T$ with an irreducibility field, derivative data, and a specified unit highest vector of label $\Lambda$. The derivative conditions are along real compact directions, extended complex-linearly on the compact blocks. On diagonal matrix units the highest vector has eigenvalues $\Lambda_a$, and the positive matrix units within each block kill it. Write $\tau_T(k)$ for the group operator and $\chi_T(k)=\operatorname{tr}\tau_T(k)$, the definition `kChar`. For an integral block-dominant $\lambda$, use $\Lambda$ given by its real cast.

**Lemma (transport of the single-block trace).** If $\epsilon$ is all true and $\mathrm{toMK}(k)=\operatorname{diag}(x)$, then $\chi_T(k)=G_n(\lambda;x)$.

**Proof.** Regard $V_T$ as the top stable submodule of the matrix-on-compact group model. The conversion `KType.exists_rep` identifies the matrix action on the group with the given operator $\tau_T(k)$. Use the linear model isomorphism `model_equiv` inherited from the polynomial model construction. The integer tuple returned by this isomorphism equals $\lambda$ coordinatewise because their real casts both give $\Lambda$. Identifying the top submodule with $V_T$ gives a linear equivalence $E:V_T\longrightarrow W_\nu$ satisfying $E\tau_T(k)v=\rho_\lambda(g)Ev$, where $g$ is the same matrix viewed as a general linear group element. Thus $\rho_\lambda(g)=E\tau_T(k)E^{-1}$. In the basis transported by $E$ the matrices of the two operators coincide. The square-model theorem gives the desired trace. The group operator enters by this conjugacy, even if the only action requested is on a diagonal element. [Lean, read] [Declaration map](../sources/gt-weyl-character-source-map.md#transport-to-actual-compact-types)

**Lemma (product of the two compact traces).** Let $b$ range over the two signs. Denote their ordered inclusions by $\operatorname{blk}_b$, their sizes by $n_b$, and the restricted labels and variables by $\lambda_b$ and $x_b$. For the given actual $T$,
$$
\chi_T(\operatorname{diag}(x))=
G_p(\lambda_+;x_+)\,G_q(\lambda_-;x_-).
\tag{5}
$$

**Proof.** Block dominance and integrality give single-block types $T_+$ and $T_-$ with the designated labels, by [§9.4.14](09-heights-slopes-and-near-orthogonality.md#9414-constructing-a-compact-k-type-from-an-integral-dominant-label). Use their tensor product $R$ on the product group, with the operator $\tau_+(k_+)\otimes\tau_-(k_-)$ for every $k$. The derivative on the compact Lie algebra has the two summands $d\tau_+(X_+)\otimes I$ and $I\otimes d\tau_-(X_-)$. This follows by differentiating the tensor action on the exponential curves at zero, where both factors are the identity, and extending complex-linearly on the two blocks. The tensor $w_+\otimes w_-$ of the unit highest vectors is nonzero with the original label. Each diagonal unit acts on its own factor and each positive same-block unit kills the tensor.

To see why the archive comparison applies to the *entire* tensor space, let $v$ be any nonzero simultaneous eigenvector of the diagonal units killed by all positive within-block units. Expand $v=\sum_j v_j\otimes e_j$ in a basis $(e_j)$ of the second space. Testing the first-block equations in each coefficient shows that each nonzero $v_j$ is a highest vector in $T_+$. By the inherited highest-line property for an irreducible compact type, it is a scalar multiple of $w_+$. Now $v=w_+\otimes v'$, and testing the second-block equations forces $v'$ to be a multiple of $w_-$. This argument includes a rank-zero block, whose irreducible unitary space for the trivial group has dimension one.

Complete reducibility for finite-dimensional unitary representations follows by taking invariant orthogonal complements. The archive's decomposition of a compact representation also gives a highest vector in each irreducible piece. In this product group the underlying highest-vector reason is that a commuting family of unitary torus operators has a common eigenbasis, with each eigencharacter a product of integral powers. At the Lie algebra level a positive matrix unit in a block sends weight $\eta$ to weight $\eta+\mathbf e_a-\mathbf e_b$, or annihilates it, by the diagonal commutator relation. Maximize a strictly decreasing linear functional on the finite weight set, for example $\sum_a(n-a)\eta_a$. All the positive matrix units kill a maximizing vector. Thus every nonzero irreducible summand supplies a highest vector. Here all such vectors lie on the same line and two different orthogonal summands cannot contain nonzero multiples of the same vector. The tensor representation therefore has a single summand, carrying the same label as $T$. The same-label isometry of [§9.4.15](09-heights-slopes-and-near-orthogonality.md#9415-the-unitary-identification-of-two-compact-k-types) intertwines the group operators. The trace is unchanged by conjugation, and the trace of a tensor operator is the product of traces, by summing its diagonal entries in any product basis. This proves the product identity for all $k$ in terms of the two actual single-block traces. For diagonal $k$ the two projections are diagonal with variables $x_b$. Apply the single-block lemma to each. [Lean, read] for the comparison and trace assembly, with compact decomposition and the highest-line theorem taken as inputs in the archive reading. [Declaration map](../sources/gt-weyl-character-source-map.md#transport-to-actual-compact-types)

**Theorem (Weyl formula for the signed compact group).** Define
$$
\begin{aligned}
\Delta_\epsilon(x)&=\prod_{i<j,\ \epsilon_i=\epsilon_j}(x_i-x_j),\\
r_\epsilon(i)&=\#\{j>i:\epsilon_j=\epsilon_i\},\\
A_\epsilon(\alpha;x)&=\sum_{\sigma:\,\epsilon\circ\sigma=\epsilon}
 \operatorname{sgn}(\sigma)\prod_i x_{\sigma(i)}^{\alpha_i},
\end{aligned}
$$
where $\sigma$ runs over permutations of the full index set. Then the group trace satisfies
$$
\Delta_\epsilon(x)\,\chi_T(k)=A_\epsilon(\lambda+r_\epsilon;x),
\qquad \mathrm{toMK}(k)=\operatorname{diag}(x).
\tag{6}
$$

**Proof.** Split the pairs in the denominator by sign. The restriction of $r_\epsilon$ to a block of size $m$, in its increasing index order, is $(m-1,\ldots,0)$. Each sign-preserving permutation restricts to two independent permutations, and every such pair extends uniquely. The sign of the full permutation is the product of their signs. For instance, reordering to put the two sets together conjugates the permutation to a direct sum and sign is invariant under conjugation. The monomial in the alternating sum splits too. Thus $A_\epsilon$ is exactly the product of the two block alternants, with variables as rows and exponents as columns. Applying (4) in both blocks to (5) proves (6). Empty blocks contribute one. The diagonal entries of $k$ are nonzero since $k$ is unitary. The regularity condition for a quotient is distinctness within each block. When a block has a repeated eigenvalue its finite GT sum still gives the trace in (5).

For example, use signature $(+,-,+)$ and label $(2,9,-1)$. The plus block has the label of Example 1 and the other block is a circle of weight $9$. The full diagonal trace is $x_2^9G_2((2,-1);x_1,x_3)$ and the denominator is $x_1-x_3$. If the two plus variables tend to $u
e 0$, the trace tends to $4u x_2^9$. Equality of $x_2$ with either plus variable leaves the corresponding denominator factors unchanged.

Each block of a general $k$ can be unitarily diagonalized. The pair of diagonalizing matrices lies in the same product group, and trace is invariant under its conjugation. Hence (5) computes the character on every group element via the eigenvalues of its own blocks. Equation (6) on the diagonal is the archive statement `WeylStatement`. The extension by block diagonalization is the corresponding elementary group argument. [Lean, read] and [Expository] respectively. [Declaration map](../sources/gt-weyl-character-source-map.md#transport-to-actual-compact-types)

## The hypotheses and the neighboring formulas

**Integrality concerns the group.** At rank one the real Lie algebra $i\mathbb R$ admits the one-dimensional skew-Hermitian differential $it\mapsto it/2$. Its representation on the covering line sends $t$ to $e^{it/2}$. The kernel of the covering map $t\mapsto e^{it}$ contains $2\pi$, which acts by $-1$. There is no such group representation of $U(1)$. For the torus in any rank, varying each angle by $2\pi$ in turn forces each weight coordinate to be integral. A central shift by a noninteger can leave every simple-root difference unchanged and still fail this test. For example $\lambda=(3/2,1/2)$ gives the Lie algebra differential of the defining $U(2)$ representation plus half the trace times identity on $\mathfrak u(2)$, and the first diagonal period acts by $-I$. Its restriction to the trace-zero algebra is the defining differential.

**Dominance concerns the chosen positive roots.** Delete dominance at rank two and take $\lambda=(0,2)$. There is no integer in the interval $[2,0]$, so the literal GT recursion gives zero. The shifted powers are $(1,2)$ and the determinant is $xy^2-yx^2=-xy(x-y)$. Where $x\ne y$ its quotient is $-xy$, which evaluates to $-1$ by Laurent extension at the identity. A nonzero representation cannot have that dimension. This checks both the interlacing hypothesis and the difference between an arbitrary signed alternant and a character attached to a highest weight. Dominance is weak and within each signature block. For example a product of circle factors imposes no ordering between its two coordinates.

**Dimension and integration.** The trace at identity is the inherited Weyl dimension. Conversely, the trace in (5) depends on all the monomials, including their multiplicities. For a continuous class function on $U(n)$, the [Weyl integration companion](13-weyl-integration-on-unitary-groups.md) uses normalized torus measure and the density $|\Delta_n(x)|^2/n!$. It therefore supplies an integration rule for products involving these characters. The density gives a measure and (5) gives pointwise values, even on the collision set. In the archive consumer `stKData_of`, the actual torus trace identity enters a separate comparison via `hTor` after transporting the type and its trace, as documented in the source map. [Lean, read] at the call site.

The classical compact-group Weyl formula is stated on the regular torus in Knapp, second edition, Theorem 5.113, p. 338. The analytically integral highest-weight correspondence is Theorem 5.110, pp. 335–336. The present proof uses the descending integer shift and weighted interlacing to exhibit the Laurent value at each collision. The Gelfand–Tsetlin pattern basis and diagonal weight formula are also described in Molev, Theorems 2.1 and 2.3, manuscript pp. 8–9. [Knapp](https://www.math.stonybrook.edu/~aknapp/download/Beyond2-clickable.pdf) · [Molev](https://arxiv.org/abs/math/0211289)

The [declaration map](../sources/gt-weyl-character-source-map.md) records the pinned A2 proof ranges, inherited and unread inputs, local consumers, and verification scope. This chapter contributes a textbook proof and calculation of classical statements for the archive's models. Fresh Lean kernel replay and declaration-level reachability from `Main.lean` remain [Open] in this reading.
