# Verma modules and highest weights for sl(n)

In the defining representation of $\mathfrak{sl}_3(\mathbb C)$, the highest vector $u_1$ is killed by every strictly upper triangular matrix. Apply $E_{21}$ to obtain $u_2$, then $E_{32}$ to obtain $u_3$. This last vector also equals $E_{31}u_1$ since $[E_{32},E_{21}]=E_{31}$ and $E_{32}u_1=0$. Does $E_{21}^2u_1=0$ follow from the equations at the top? The Lie brackets identify certain differences of lowering paths, but they leave every power of a fixed lower unit independent in the universal construction. The defining representation is recovered by taking the unique simple quotient. The same construction describes all finite-dimensional simple modules in every rank.

This is representation-theory background for [Chapter 12](12-galois-representations-and-local-langlands.md#124-lemmas-and-proofs). We use the [type-A root decomposition](12-diagonal-cartan-and-type-a-roots.md), the [ordered monomial theorem](09-ordered-monomials-and-pbw.md), and the three-operator identity from the [rank-one companion](12-sl2-clebsch-gordan.md). The Verma construction and simple quotient are classical [Paper], in Knapp, printed pp. 285–287, and Etingof, printed pp. 134–136. Our parameter is the actual weight of the generating vector. [Knapp, §V.3](https://www.math.stonybrook.edu/~aknapp/download/Beyond2-clickable.pdf#page=303) · [Etingof, Lecture 25](https://ocw.mit.edu/courses/18-745-lie-groups-and-lie-algebras-i-fall-2020/mit18_745_f20_lec_full.pdf#page=132)

## The module defined by a highest weight

Work over $\mathbb C$ with $n\ge2$. In $\mathfrak g=\mathfrak{sl}_n$ let $\mathfrak h$ consist of the trace-zero diagonals, and $\mathfrak n_+$ and $\mathfrak n_-$ of the strictly upper and lower triangles. Then
$$
\mathfrak g=\mathfrak n_-\oplus\mathfrak h\oplus\mathfrak n_+,\qquad
\mathfrak b=\mathfrak h\oplus\mathfrak n_+ .
$$
Write $\varepsilon_i(\operatorname{diag}(t_1,\ldots,t_n))=t_i$. For $i<j$ set $\alpha_{ij}=\varepsilon_i-\varepsilon_j$, and put $\alpha_i=\alpha_{i,i+1}$, $H_i=E_{ii}-E_{i+1,i+1}$. The $H_i$ form a basis of $\mathfrak h$. The $\alpha_i$ are independent. Indeed, if the tuple $(c_1,c_2-c_1,\ldots,c_{n-1}-c_{n-2},-c_{n-1})$ of $\sum_i c_i\alpha_i$ vanishes on the trace-zero diagonals, it is constant by evaluation on $H_i$. Its zero sum forces that constant to vanish, and partial sums recover $c_i=0$. Each positive root is $\alpha_{ij}=\sum_{i\le k<j}\alpha_k$. Write $Q_+=\sum_i\mathbb Z_{\ge0}\alpha_i$, and $\mu\preceq\lambda$ if $\lambda-\mu\in Q_+$. Independence gives antisymmetry. The height of $\sum_i b_i\alpha_i\in Q_+$ is $\sum_i b_i$.

A **weight vector** of weight $\mu\in\mathfrak h^\vee$ is a nonzero vector $v$ with $Hv=\mu(H)v$ for all $H\in\mathfrak h$. Write $V_\mu$ for the space of solutions including zero. A weight vector killed by $\mathfrak n_+$ is a **highest vector**. It suffices to check $e_i=E_{i,i+1}$ because the brackets $[E_{i,j-1},E_{j-1,j}]=E_{ij}$ generate the remaining upper units. The $f_i=E_{i+1,i}$ likewise generate the lower ones.

For any $\lambda\in\mathfrak h^\vee$, let $\mathbb C_\lambda$ be the one-dimensional $\mathfrak b$-module on which $H$ acts by $\lambda(H)$ and $\mathfrak n_+$ acts by zero. A commutator in $\mathfrak b$ is strictly upper triangular, so the scalars define a Lie action and hence a left $U(\mathfrak b)$-action. The **Verma module** is
$$
M(\lambda)=U(\mathfrak g)\otimes_{U(\mathfrak b)}\mathbb C_\lambda,\qquad v_\lambda=1\otimes1.
$$
Use right multiplication on $U(\mathfrak g)$ for the balancing relation $ub\otimes z=u\otimes bz$, where $b\in U(\mathfrak b)$. The left $U(\mathfrak g)$-action is multiplication on the first factor and respects this relation. In particular $Hv_\lambda=\lambda(H)v_\lambda$ and $\mathfrak n_+v_\lambda=0$. Every $u\otimes z$ is $zu v_\lambda$.

**Theorem 1 (PBW basis and weights).** Choose an order of the pairs $i<j$. For each tuple $\mathbf m=(m_{ij})_{i<j}$ of nonnegative integers set $F^{\mathbf m}=\prod_{i<j}E_{ji}^{m_{ij}}$, in the chosen order. The vectors $F^{\mathbf m}v_\lambda$ form a basis of weights $\lambda-\sum_{i<j}m_{ij}\alpha_{ij}$. The module is the algebraic direct sum of its weight spaces. Each space is finite-dimensional, the top is $\mathbb C v_\lambda$, and every weight in $\lambda-Q_+$ occurs. [Expository]

*Proof.* Order a basis of $\mathfrak g$ by taking the lower units first, then a basis of $\mathfrak b$. PBW for the three algebras $\mathfrak g,\mathfrak b,\mathfrak n_-$ identifies the two smaller enveloping algebras with subalgebras of $U(\mathfrak g)$ because each of their ordered monomials maps to a distinct member of the larger PBW basis. Multiplication carries tensor products of their basis elements to the full PBW basis. Thus $U(\mathfrak n_-)\otimes_\mathbb C U(\mathfrak b)\longrightarrow U(\mathfrak g)$ is an isomorphism, compatible with the left $U(\mathfrak n_-)$ and right $U(\mathfrak b)$ actions. In particular the right module is $\bigoplus_{\mathbf m}F^{\mathbf m} U(\mathfrak b)$. If $u=\sum_{\mathbf m}F^{\mathbf m}b_{\mathbf m}$, send $u\otimes z$ to the finitely supported family $(b_{\mathbf m}z)_{\mathbf m}$, using the scalar action on $z$. The map is balanced by associativity of that action. The inverse sends $(z_{\mathbf m})_{\mathbf m}$ to $\sum_{\mathbf m}F^{\mathbf m}\otimes z_{\mathbf m}$. This proves independence and spanning, including $v_\lambda\ne0$.

The bracket gives $HE_{ji}=E_{ji}H-\alpha_{ij}(H)E_{ji}$. Commuting $H$ through a word adds the shifts and leaves $\lambda(H)$ at its right end. The resulting eigenbasis splits into joint weight spaces, since in each eigen-equation the basis coefficients compare separately. A nonempty word has positive height drop. At height drop $d$, the sum $\sum_{i<j}(j-i)m_{ij}=d$ bounds each exponent by $d$, proving finiteness and the top-line assertion. Given $\sum_i b_i\alpha_i$, use the exponents $m_{i,i+1}=b_i$ alone to see that the corresponding weight occurs.

For $\mathfrak{sl}_3$ put $F_{12}=E_{21},F_{13}=E_{31},F_{23}=E_{32}$ in this order. At $\lambda-a\alpha_1-b\alpha_2$ with $a,b\ge0$, the basis consists of $F_{12}^{a-k}F_{13}^kF_{23}^{b-k}v_\lambda$ for $0\le k\le\min(a,b)$. This solves $m_{12}+m_{13}=a$ and $m_{23}+m_{13}=b$. At $a=b=1$ there are two basis vectors. In the defining quotient the word $F_{12}F_{23}$ kills $u_1$ and $F_{13}$ gives $u_3$.

**Lemma 2 (universal map).** For a highest vector $v$ of weight $\lambda$ in $V$, there is a unique module map $M(\lambda)\to V$ sending $v_\lambda$ to $v$. Its image is $U(\mathfrak g)v$. [Expository]

*Proof.* The scalar $U(\mathfrak b)$-actions on $\mathbb C_\lambda$ and on $\mathbb C v$ agree, since they agree on the Lie generators. The bilinear map $(u,z)\mapsto z u v$ is balanced, as $(ub)(zv)=u((bz)v)$. It descends to the tensor product and commutes with left multiplication. The cyclic generator determines every value and generates the asserted image.

## The unique simple quotient

**Lemma 3 (extracting a component).** In a module that is the direct sum of its joint weight spaces, an $\mathfrak h$-stable subspace contains the weight components of each of its vectors. [Expository]

*Proof.* Write a vector $x$ in the subspace as a finite sum $\sum_\nu x_\nu$. Choose $H\in\mathfrak h$ separating the finitely many weights in its support. Each pair forbids one proper hyperplane, and their finite union is proper since the product of their defining nonzero linear polynomials is nonzero over the infinite field $\mathbb C$. For $\mu$ in the support apply the operator polynomial
$$
p_\mu(H)=\prod_{\nu\ne\mu}\frac{H-\nu(H)1}{\mu(H)-\nu(H)} .
$$
The result is $x_\mu$ and lies in the subspace by stability. The argument uses only the support of the given vector.

**Theorem 4 (unique simple quotient).** The sum $J(\lambda)$ of all proper submodules of $M(\lambda)$ is proper and is its unique maximal proper submodule. Its quotient $L(\lambda)$ is simple, with highest weight $\lambda$, top line $\mathbb C\overline v_\lambda$, and weights in $\lambda-Q_+$. Every simple module generated by a highest vector of weight $\lambda$ is isomorphic to $L(\lambda)$. [Expository]

*Proof.* A proper submodule cannot contain the cyclic generator. If one of its vectors had a nonzero top component, Lemma 3 would put a nonzero multiple of the generator in the submodule. Thus every proper submodule lies inside $\bigoplus_{\mu\ne\lambda}M(\lambda)_\mu$. Their sum still misses the top because its vectors are finite sums of such vectors. It contains every proper submodule, so the submodule correspondence makes the quotient simple. Lemma 3 gives a weight decomposition of the kernel, so passage to the quotient preserves the decomposition and the full top line. Lemma 2 gives a surjection onto any simple module generated by a highest vector of weight $\lambda$. Its kernel is maximal proper and hence equals $J(\lambda)$.

Any highest vector of $L(\lambda)$ of weight $\mu$ also generates by simplicity. The map from $M(\mu)$ gives $\lambda\preceq\mu$ by the weight bound. The existing weight bound gives $\mu\preceq\lambda$, so $\lambda=\mu$ and the vector lies on the top line. Isomorphisms preserve these equations, so distinct labels give nonisomorphic modules.

Cyclicity matters. In $L(\lambda)\oplus L(\lambda)$ a vector in the first top line still satisfies the highest equations, but the two proper summands add to the whole module.

## Which simple quotients are finite-dimensional?

Define $\omega_i\in\mathfrak h^\vee$ by $\omega_i(H_j)=\delta_{ij}$. Explicitly $\omega_i=\varepsilon_1+\cdots+\varepsilon_i$ on $\mathfrak h$. A weight $\lambda$ is **dominant integral** if each $m_i=\lambda(H_i)$ is a nonnegative integer, or equivalently if $\lambda=\sum_i m_i\omega_i$ with $m_i\in\mathbb Z_{\ge0}$.

**Theorem 5 (finite-dimensional simple modules).** The nonzero finite-dimensional simple $\mathfrak{sl}_n(\mathbb C)$-modules are the $L(\lambda)$ for unique dominant integral labels $\lambda$. [Expository]

*Necessity.* In any nonzero finite-dimensional module the commuting operators $H_i$ have a common eigenvector. Take a nonzero eigenspace of the first operator. It is preserved by the other operators, so repeat inside it with each remaining operator. There are only finitely many joint eigenvalue tuples since each coordinate is in a finite spectrum. Choose a maximal weight $\lambda$ for $\preceq$. The diagonal bracket shows that a nonzero $E_{ij}v$ for $i<j$ would have weight $\lambda+\alpha_{ij}$, contradicting maximality. Hence $v$ is a highest vector. When the module is simple it generates.

For each simple root, apply the [rank-one identity](12-sl2-clebsch-gordan.md#the-highest-weight-chain) to $e_i,f_i,H_i$. With $m=\lambda(H_i)$ it gives, for $k\ge1$,
$$
H_i f_i^k v=(m-2k)f_i^k v,\qquad
e_i f_i^k v=k(m-k+1)f_i^{k-1}v.
$$
The first equation also holds at $k=0$. If all $f_i^k v$ were nonzero, they would be independent by their distinct eigenvalues. At the first zero $f_i^{r+1}v=0$, apply $e_i$ to get $(r+1)(m-r)f_i^r v=0$. The preceding vector is nonzero and the field has characteristic zero, hence $m=r\ge0$. Theorem 4 identifies the module and proves uniqueness.

*Sufficiency.* Use the [integral dominant existence model of Chapter 9](09-heights-slopes-and-near-orthogonality.md#9414-constructing-a-compact-k-type-from-an-integral-dominant-label) for the single compact block $U(n)$. For a weakly decreasing integer tuple $p$ it gives a nonzero finite-dimensional irreducible compact representation $\tau$ with complex-linear derived action $D$ of $\mathfrak{gl}_n(\mathbb C)$ and a vector $w\ne0$ with
$$
D(E_{aa})w=p_a w,\qquad D(E_{ab})w=0\quad(a<b).
$$
Its finite dimension comes from its bounded-degree polynomial model. Set $p_n=0$ and $p_a=\sum_{i=a}^{n-1}m_i$ for $a<n$. Then $p_a-p_{a+1}=m_a\ge0$, and $D(H_i)w=m_i w$. The restricted action therefore has $w$ as a highest vector of weight $\lambda$.

The derived action of $\mathfrak{gl}_n$ is irreducible. A stable subspace is stable under $D(X)$ for skew-Hermitian $X$, hence under $\exp D(X)=\tau(\exp X)$. This identity follows by differentiating the one-parameter group law and solving the constant-coefficient operator equation. Every unitary matrix has a skew-Hermitian logarithm by unitary diagonalization and choice of arguments, so the subspace is group-stable. Since $I_n$ is central, the nonzero eigenspace of $D(I_n)$ through $w$ is $\mathfrak{gl}_n$-stable. Thus $D(I_n)=(\sum_a p_a)I_V$ on the whole model. Every matrix is its trace-zero part plus a scalar matrix, so an $\mathfrak{sl}_n$-stable subspace is also $\mathfrak{gl}_n$-stable. Therefore the restriction is simple. Lemma 2 and Theorem 4 identify it with $L(\lambda)$.

**The diagonal dictionary.** On the diagonal compact torus the character of an integer tuple $p$ is $\prod_a z_a^{p_a}$. Differentiating $z_a=\exp(is t_a)$ at $s=0$ gives $i\sum_a p_a t_a$. Complex-linearly extending the differential gives $\sum_a p_at_a$ on the diagonal matrix with entries $t_a$, first for real entries and then for complex ones. Restriction to $\mathfrak h$ remembers exactly the successive differences, since the $H_i$ form a basis. Two integer tuples give the same restricted weight exactly when $p'=p+c(1,\ldots,1)$ for $c\in\mathbb Z$. Multiplying a $\mathrm{GL}_n$ action by $\det^c$ shifts the torus tuple by this amount. Its derivative shifts the action by $c\,\operatorname{tr}(Z)I_V$, from $\det(I_n+tZ)=1+t\operatorname{tr}(Z)+O(t^2)$. The formula holds for negative $c$ by differentiating the inverse. Hence the twist preserves the trace-zero Lie action and changes the scalar for $I_n$ by $nc$. The normalized integer tuple with $p_n=0$ can have nonzero sum. One can instead represent the same Lie weight by subtracting the average of its coordinates.

By the inherited [Weyl complete reducibility theorem](12-weyl-complete-reducibility.md), these simple modules are the summands of any finite-dimensional module. For a given $\lambda$, the space in $V_\lambda$ killed by $\mathfrak n_+$ has dimension the multiplicity of $L(\lambda)$. Both sets of equations split across the direct sum, and Theorem 4 contributes one line from each matching summand and zero from all others. This extends the highest-vector kernel calculation in the [Clebsch–Gordan companion](12-sl2-clebsch-gordan.md). [Expository]

## Two complete calculations in rank two

Use $(H_1,H_2)$ as weight coordinates. On the defining module, $u_1,u_2,u_3$ have weights $(1,0),(-1,1),(0,-1)$, respectively. Thus $\alpha_1=(2,-1)$ and $\alpha_2=(-1,2)$.

**The defining module.** The entry-matrix action gives the following simple lowering table.

| Vector | Weight | $f_1$ | $f_2$ |
|---|---|---|---|
| $u_1$ | $(1,0)$ | $u_2$ | $0$ |
| $u_2$ | $(-1,1)$ | $0$ | $u_3$ |
| $u_3$ | $(0,-1)$ | $0$ | $0$ |

The raising maps have $e_1u_2=u_1$ and $e_2u_3=u_2$ as their only nonzero entries. Their common kernel is $\mathbb C u_1$. A nonzero submodule has a highest vector by the finite joint-weight argument, so it contains $u_1$. The table then gives all three coordinate vectors, proving simplicity and dimension $3$. This is $L(\omega_1)$ with full diagonal highest tuple $(1,0,0)$. The simple strings from the top have one and zero lowering steps respectively.

**The symmetric square.** In the symmetric algebra on the defining module write $x_i$ for $u_i$ and take the degree-two homogeneous polynomials. The Leibniz rule makes $E_{ij}$ act as $x_i\partial/\partial x_j$. The commutator of two derivations is a derivation and agrees with the matrix bracket on each generator $x_i$, so this is a Lie action. Diagonal weights add.

| Vector | Weight | $f_1=x_2\partial/\partial x_1$ | $f_2=x_3\partial/\partial x_2$ |
|---|---|---|---|
| $x_1^2$ | $(2,0)$ | $2x_1x_2$ | $0$ |
| $x_1x_2$ | $(0,1)$ | $x_2^2$ | $x_1x_3$ |
| $x_2^2$ | $(-2,2)$ | $0$ | $2x_2x_3$ |
| $x_1x_3$ | $(1,-1)$ | $x_2x_3$ | $0$ |
| $x_2x_3$ | $(-1,0)$ | $0$ | $x_3^2$ |
| $x_3^2$ | $(0,-2)$ | $0$ | $0$ |

For instance, $f_2 f_1^2 x_1^2=4x_2x_3$ and $f_1 f_2 f_1 x_1^2=2x_2x_3$. The same destination weight can carry different path coefficients. The equation $x_1\partial P/\partial x_2=0$ removes all $x_2$ dependence since multiplication by $x_1$ is injective and the field has characteristic zero. The equation $x_2\partial P/\partial x_3=0$ removes $x_3$ dependence. Thus the raising kernel in degree two is $\mathbb C x_1^2$. Every nonzero submodule contains this line by the same highest-vector argument. The table reaches all six monomials, independent by the definition of the polynomial algebra. This gives simplicity and dimension $6$, highest weight $2\omega_1$ and full diagonal tuple $(2,0,0)$. At the top, $f_1^2 x_1^2=2x_2^2$, $f_1^3 x_1^2=0$, and $f_2 x_1^2=0$. The simple strings from the top have two and zero steps, despite the nonzero $f_2$ actions further down.

## When descent cannot stop

Take $\lambda=\tfrac12\omega_1$ for $\mathfrak{sl}_3$. Every $f_1^kv_\lambda$ is a PBW basis vector of $M(\lambda)$. The string also stays nonzero in $L(\lambda)$. A first zero $f_1^{r+1}\overline v_\lambda=0$ would imply $(r+1)(\tfrac12-r) f_1^r\overline v_\lambda=0$, an impossibility. The surviving vectors have distinct $H_1$ eigenvalues $\tfrac12-2k$, so the simple quotient is infinite-dimensional. This works whenever a simple coroot coordinate lies outside $\mathbb Z_{\ge0}$. The integral weight $-\omega_1$ supplies the same failure on dropping dominance alone. Even at a dominant integral weight, $M(\lambda)$ itself is infinite-dimensional for $n\ge2$ by the independent powers of a single lower unit.

## Reading the fixed Lean comparisons

The [invariant flags companion](09-tensor-characteristic-identities.md) opens the two coordinate step identities and the generated-filtration argument used by `verma_product_identity`.

The closest Borel comparison is in the Harish-Chandra centre files. For the full matrix algebra, <code>vermaIdeal</code> imposes the upper-unit and diagonal eigenvalue relations as a left ideal. The coordinate map <code>vermaCoord</code> uses the fixed matrix PBW basis to kill words containing positive roots and to evaluate the diagonal factors at the chosen tuple. It annihilates the ideal and recovers each pure lower word through <code>LowMeet.recover</code>. The weight-span producer applies this reduction at <code>rhoVec n</code> to elements of fixed adjoint weight. [Lean, read]

A2 also has an actual induced PBW argument. <code>pbw_induced</code> studies a matrix algebra induced from a block-diagonal action. It controls homogeneous symbols modulo lower word degree, and the theta record consumes that result. The Borel module above uses the upper triangular action on a single line and obtains an ordered basis of lower units. [Lean, read] for the block-diagonal comparison.

The weight calculation has a counterpart in the archive's full matrix-operator language. <code>v2rep_shift</code> converts a diagonal bracket to a shift of an integer tuple. <code>v2rep_comp_mem</code> extracts a component by eliminating competing tuples, and <code>v2rep_exists_hwv</code> uses a largest height in a finite stable space already spanned by joint weights. <code>highest_weight_dominant_pair</code> spends the pinned primitive-vector lemma when the diagonal difference operator is nonzero. [Lean, read]

For compact types, <code>KType.weight_le</code> uses a span of lowering words and turns a matching word into a sum of positive roots. Its direct consumer <code>wt_cdom</code> extends a weight from an initial block to the full type and proves that the root sum restricts to that block. The producer <code>kType_exists_of_dom</code> supplies the prescribed compact type, for instance in the Laplace construction <code>closed_irreducible_lowest_type_data</code>. [Lean, read] The [compact highest line](09-heights-slopes-and-near-orthogonality.md#9410-the-highest-weight-line-of-a-compact-k-type) and [Pieri branching](09-heights-slopes-and-near-orthogonality.md#9421-compact-pieri-branching-and-the-tensor-step) have their own proofs in Chapter 9.

The archive's <code>verma_cone</code> starts from a supplied cyclic **lowest** vector and bounds weights and the extremal line in selected tensor eigenspaces. The consumer <code>lowestKType_tensor_lift</code> uses it with <code>verma_product_identity</code> in a compact tensor step. [Lean, read] The induced module, its independent basis, its unique simple quotient, and the classification above are classical hand proofs [Expository]. A fixed general Verma producer with this theorem chain is [Open] in the scope searched. The [declaration and literature record](../sources/SOURCES.md#ch12-verma-sources) specifies source locations and reading boundaries.
