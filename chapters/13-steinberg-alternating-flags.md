# 13.4.37 The Steinberg character from alternating flags

> **[Expository]** Classical finite-group character theory over every finite field. The archive reading records the induction and pairing inputs in Chapter 13. The alternating-flag proof below is a textbook companion.

## Motivation

The action on complete flags gives a large permutation representation. Forgetting parts of a flag gives smaller permutation representations. A complete flag in a three-dimensional vector space, for example, has a line inside a plane. One can remember both subspaces, remember either one, or forget both. Taking these four characters with signs $+,-,-,+$ gives an irreducible character. The aim is to explain why the corresponding alternating sum works in every dimension.

The starting point is the relative-position pairing for arbitrary inflated data in [§13.4.17](13-greens-theorem-and-the-literature-layer.md#13417-mackey-orthogonality-for-cuspidal-induction). For trivial inducing characters each double coset contributes one. The alternating sum lets us control all of those contributions together, including the split positions. The rank-two decomposition in [§13.4.26](13-greens-theorem-and-the-literature-layer.md#13426-unique-polynomial-labels-and-squarefree-harishchandra-series) is the first nontrivial instance.

## Worked examples

### Two dimensions over $\mathbb F_2$

The three lines in $\mathbb F_2^2$ are its three nonzero vectors, viewed as one-dimensional subspaces. An invertible linear map fixing all three fixes a basis. The action is therefore faithful, and the order $(4-1)(4-2)=6$ makes it an isomorphism with $S_3$. The identity fixes all three lines. A transposition, represented by $1+E_{12}$, fixes its kernel line for $g-1$ and exchanges the other two. A three-cycle, represented by $\begin{pmatrix}0&1\\1&1\end{pmatrix}$, fixes none. Let $L$ denote the permutation character on lines. Forgetting the line gives a point with character $\mathbf 1$.

| Class | Size | $L$ | $L-\mathbf 1$ |
| --- | ---: | ---: | ---: |
| Identity | 1 | 3 | 2 |
| Transposition | 3 | 1 | 0 |
| Three-cycle | 2 | 0 | $-1$ |

The degree is $3-1=2$ and the self-pairing is $(1\cdot 2^2+3\cdot 0^2+2\cdot(-1)^2)/6=1$. The constants and the sum-zero subspace split the permutation representation, with $L-\mathbf 1$ the character of the latter. This recovers the existing Chapter 13 example. The cuspidal sign character has values $(1,-1,1)$ in the same order and pairs to zero with $L-\mathbf 1$, since $(2-2)/6=0$.

### Three dimensions over $\mathbb F_2$

Write $L,M,F$ for the permutation characters on lines, planes, and incident line-plane flags. There are seven lines from the seven nonzero vectors and seven planes from the kernels of the seven nonzero linear forms. Each plane has three lines, so there are $21$ flags. The alternating function is $F-L-M+\mathbf 1$, of degree $21-7-7+1=8$.

Here is a class calculation from the invariant subspaces. The possible characteristic polynomials of invertible matrices in dimension three are $(X+1)^3$, $(X+1)(X^2+X+1)$, and the two irreducible cubics $X^3+X+1$, $X^3+X^2+1$. The cubics are the monic cubics of constant term one without a root in $\mathbb F_2$. The first characteristic polynomial gives the three nilpotent Jordan types of $N=g-1$. The quadratic times linear case gives the direct sum of its two primary spaces. Each irreducible cubic gives a single companion-matrix class.

- **Transvection.** A nonzero rank-one $N$ with $N^2=0$ is specified by its image line $A$ and kernel plane $H\supset A$. The map from the one-dimensional quotient by $H$ to $A$ is unique and nonzero. There are $7\cdot 3=21$ such elements. The fixed lines are the three lines of $H$. A stable plane either lies in $H$ or contains $A$, and these conditions give exactly the three planes through $A$. The plane $H$ contributes three fixed flags. Each of the other two meets $H$ in $A$ and contributes one. This gives $F(g)=5$.
- **Single unipotent block of size three.** The only fixed line is $\ker N$, and the only stable plane is $\ker N^2$. A vector outside $\ker N^2$ generates the full three-dimensional space under $N$ and cannot belong to a stable plane. In a basis adapted to a chosen full flag, a strictly upper triangular $N$ has $N^2\ne0$ precisely when both entries immediately above the diagonal are $1$. The top right entry is free. The unique stable flag therefore counts each of the $21\cdot 2=42$ elements once.
- **Linear plus irreducible quadratic.** Projection onto each primary space is a polynomial in $g$, by the coprimality of the factors. Every stable subspace splits into its intersections with the two spaces. Thus the only stable line and plane are the two complementary summands, giving zero fixed incident flags. There are seven choices of the line and four complementary planes for each line, since complements are graphs of maps from a fixed complementary plane into the line. The action on the plane has two possibilities, the two three-cycles in the rank-two example. The count is $7\cdot4\cdot2=56$.
- **Irreducible cubic.** No proper nonzero subspace is stable. For either polynomial the commutant consists of multiplication maps in $\mathbb F_8$, since a vector generating the cyclic module determines any commuting endomorphism. Its invertible part has order seven. Each class therefore has size $168/7=24$, where $168=(8-1)(8-2)(8-4)$.

| Type | Size | $L$ | $M$ | $F$ | $F-L-M+\mathbf 1$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| Identity | 1 | 7 | 7 | 21 | 8 |
| Transvection | 21 | 3 | 3 | 5 | 0 |
| Linear plus irreducible quadratic | 56 | 1 | 1 | 0 | $-1$ |
| Single unipotent block of size three | 42 | 1 | 1 | 1 | 0 |
| First irreducible cubic | 24 | 0 | 0 | 0 | 1 |
| Second irreducible cubic | 24 | 0 | 0 | 0 | 1 |

The sizes sum to $168$, and the class-weighted self-pairing is $(64+56+24+24)/168=1$. These computations give a class-by-class check independent of the general permutation cancellation.

## Definitions and theorem

Take $n\ge1$, $G=\mathrm{GL}_n(\mathbb F_q)$, $W=S_n$, and $S=\{s_i=(i,i+1):1\le i<n\}$. Let $E_i$ be the span of the first $i$ coordinate vectors. For $J\subseteq S$, retain $E_i$ when $s_i\notin J$ and include the endpoints $0,E_n$. The stabilizer of this flag is $P_J$. Thus $P_\varnothing=B$ is the upper triangular group and $P_S=G$ stabilizes the flag with only endpoints. Write $W_J=\langle J\rangle$. The retained dimensions cut the ordered coordinate indices into consecutive blocks, and $W_J$ permutes the entries within each block independently.

Let $\pi_J=\operatorname{Ind}_{P_J}^G\mathbf 1$ denote the character of the induced module. Concretely, a coset $gP_J$ gives the translate of the standard flag. The map is bijective because every flag of the given dimensions admits an adapted basis and its stabilizer is $P_J$. The vectors $g\otimes 1$ indexed by the cosets give a basis of $\mathbb C[G]\otimes_{\mathbb C[P_J]}\mathbb C$. The trace counts fixed basis vectors, so $\pi_J(g)$ counts the flags of this type stabilized by $g$.

Use the pairing
$$
\langle f,h\rangle_G=\frac{1}{|G|}\sum_{g\in G}\overline{f(g)}h(g).
$$
A complex representation of a finite group has roots of unity as eigenvalues at every element, so $\overline{\chi(g)}=\chi(g^{-1})$ for its character and for every integer linear combination of characters.

**Theorem.** The function
$$
\mathrm{St}=\sum_{J\subseteq S}(-1)^{|J|}\pi_J
$$
is the character of a complex irreducible representation of degree $q^{n(n-1)/2}$.

A virtual character is an integer linear combination of characters. Separate the even and odd subsets in the formula. On each side the sum is the character of the direct sum of the indicated permutation modules, with the empty direct sum allowed. Their difference proves virtuality immediately. Complete reducibility of each direct sum gives an expansion $\mathrm{St}=\sum_\rho m_\rho\rho$ with integer coefficients on the distinct irreducible characters. To select its sign we will need both its degree and its self-pairing.

## Lemmas on relative position and flag counts

**Pairing the flag characters.** For $J,K\subseteq S$ one has
$$
\langle\pi_J,\pi_K\rangle_G=|P_J\mathbin{\setminus} G/P_K|
=|W_J\mathbin{\setminus} W/W_K|.
$$

For the first equality use the relative-position pairing in §13.4.17 with both inducing representations trivial. In its convention the subgroup at $x\in P_K\mathbin{\setminus} G/P_J$ is $H_x=P_J\cap x^{-1}P_Kx$, and the summand is the average of $1$ on $H_x$, hence $1$. Inversion gives the displayed order of the parabolics. Equivalently the product of the two fixed-flag counts counts fixed pairs. Summing over the group and dividing by $|G|$ counts the orbits on pairs, since each orbit contributes its size times the size of a stabilizer divided by $|G|$. Fixing the first flag identifies these orbits with $P_J$-orbits on $G/P_K$.

For the second equality, take the two partial flags with block index intervals $I_a$ for $J$ and $T_b$ for $K$. The relative-position matrix of §13.4.17 has entries given by second differences of intersection dimensions. It indexes the pair orbits by nonnegative integer matrices with row sums $|I_a|$ and column sums $|T_b|$. A permutation matrix for $w$ sends $e_j$ to $e_{w(j)}$. The relative-position matrix for the standard $J$-flag and the translate by $w$ of the standard $K$-flag thus has entries
$$
m_{ab}=\#\{j\in T_b:w(j)\in I_a\}.
$$
Indeed the cumulative dimensions count indices in the union of the first $b$ column intervals sent into the first $a$ row intervals. Left and right multiplication by the indicated Young subgroups preserve these counts. To recover the double coset from the matrix, suppose $w,v$ give the same counts. In each $T_b$, match the $v$-positions sent to $I_a$ bijectively to the corresponding $w$-positions. The combined matching is $k\in W_K$ and $wk(j)$ and $v(j)$ lie in the same $I_a$ for every $j$. The permutation $v(wk)^{-1}$ then lies in $W_J$. Every allowed matrix comes from a permutation by partitioning each $T_b$ and $I_a$ into pieces of the prescribed sizes and matching corresponding pieces. This proves the double-coset identification via the actual permutation representatives.

**Representatives increasing in both directions.** A double coset $W_JwW_K$ has one representative $u$ increasing on every $T_b$ with $u^{-1}$ increasing on every $I_a$.

To construct it from $m$, split each $T_b$ into consecutive pieces of sizes $m_{1b},m_{2b},\ldots$ in order of the target rows. Split each $I_a$ into consecutive pieces of sizes $m_{a1},m_{a2},\ldots$ in order of the source columns. Send the positions of one piece to the corresponding target piece in increasing order. Within each $T_b$, the images ascend first within a row and then from row to row. The inverse ascends by the same argument within each $I_a$. If a representative has these two properties, the increasing condition forces the consecutive source pieces, and the inverse condition forces the target pieces. Within each piece increasing order forces the matching.

For a permutation $w$ define
$$
D_R(w)=\{s_i:w(i)>w(i+1)\},\qquad D_L(w)=D_R(w^{-1}).
$$
The representative criterion is therefore $J\subseteq S\setminus D_L(w)$ and $K\subseteq S\setminus D_R(w)$.

**Counting flags with inversion weights.** Write $\ell(w)$ for the number of pairs $i<j$ with $w(i)>w(j)$, and let $W^J$ consist of permutations with no right descents in $J$. Then
$$
[G:P_J]=\sum_{w\in W^J}q^{\ell(w)}.
$$

For a positive integer $d$, let $A_d(q)=\prod_{i=1}^d(q^i-1)$ and let $A_0(q)=1$. Choosing successive independent columns gives $|\mathrm{GL}_d(\mathbb F_q)|=\prod_{i=0}^{d-1}(q^d-q^i)=q^{d(d-1)/2}A_d(q)$. If the consecutive block sizes of $P_J$ are $d_1,\ldots,d_r$, the block upper triangular matrices have arbitrary blocks above the diagonal and invertible diagonal blocks. Thus
$$
|P_J|=q^{\sum_{a<b}d_a d_b}\prod_a|\mathrm{GL}_{d_a}(\mathbb F_q)|
=q^{n(n-1)/2}\prod_a A_{d_a}(q).
$$
Here the exponent counts pairs of coordinate indices in different blocks and pairs in a common block. In particular $[G:P_J]=A_n(q)/\prod_a A_{d_a}(q)$.

Each $w\in W$ uniquely factors as $w=u v$ with $u\in W^J$ and $v\in W_J$. Sort the images within each domain block to obtain $u$, and use the uniquely determined within-block permutation $v$ to recover the original order. The cross-block inversion count depends only on the two sets of images and is unchanged by this operation, and the within-block inversions of $uv$ are exactly those of $v$ since $u$ is increasing there. Therefore $\ell(uv)=\ell(u)+\ell(v)$. In a permutation of $d$ letters, inserting the largest letter into a permutation of $d-1$ contributes each number of inversions from $0$ to $d-1$ exactly once. Starting with the empty permutation, this proves
$$
\sum_{v\in S_d}q^{\ell(v)}=\prod_{i=1}^d(1+q+\cdots+q^{i-1})
=\frac{A_d(q)}{(q-1)^d}.
$$
For $W_J$ the inversion polynomial is the product for the blocks, because every value stays in its own block. The factorization of $W$ gives the quotient of the polynomial for $S_n$ by that for $W_J$. All denominators are positive at the given $q$. The factors $(q-1)^n$ cancel, yielding exactly the flag index.

## Proof of the theorem

For a finite set $A$, write $c(A)=\sum_{H\subseteq A}(-1)^{|H|}$. If $A$ is empty only $H=\varnothing$ contributes, giving $1$. Otherwise fix an element $a\in A$. The subsets lacking $a$ are paired with the subsets obtained by adjoining $a$, and each pair has opposite signs. Thus $c(A)=0$.

**The self-pairing.** The coefficients are real, so expanding both arguments and inserting the relative-position formula gives
$$
\langle\mathrm{St},\mathrm{St}\rangle_G
=\sum_{J,K\subseteq S}(-1)^{|J|+|K|}|W_J\mathbin{\setminus} W/W_K|
=\sum_{w\in W}c(S\setminus D_L(w))\,c(S\setminus D_R(w)).
$$
In the second equality, count each double coset using its unique increasing representative, then exchange the finite sums. The allowed $J$ and $K$ for a given $w$ form two independent subset sums. The right sum can be nonzero only when every adjacent position is a descent. This forces $w=w_0$, with $w_0(i)=n+1-i$. Its inverse is itself, hence both factors for $w_0$ are one. This proves that the double alternating combination is exactly $1$.

**The degree.** At the identity every flag is fixed. Now exchange the sums in the weighted flag formula:
$$
\mathrm{St}(1)
=\sum_{J\subseteq S}(-1)^{|J|}[G:P_J]
=\sum_{w\in W}q^{\ell(w)}c(S\setminus D_R(w))
=q^{n(n-1)/2}.
$$
For each $w$ the weight is independent of $J$. Only $w_0$ survives, and every one of its $n(n-1)/2$ pairs is inverted. This proves the alternating $q$-flag identity with the same sign convention as the character formula.

**Selecting the sign.** By the orthogonality of irreducible characters, the integer coefficients from virtuality satisfy $\sum_\rho m_\rho^2=1$. Exactly one of them is $1$ or $-1$ and the rest vanish. The identity value of an irreducible character is the positive dimension of its module. Since the computed $\mathrm{St}(1)$ is positive, the single coefficient is $1$. This proves irreducibility and characterhood together.

**The empty simple set at $n=1$.** Here $S=\varnothing$, $W=S_1=\{1\}$, and $P_\varnothing=B=G$. The one flag has only endpoints, so there is one summand and $\mathrm{St}=\mathbf 1$. Its degree is $q^0=1$ and its self-pairing is $1$. The identity permutation is also the reversal, with no descents and no inversions.

## Notes and boundary checks

**Where the principal series enters.** Keeping the second argument equal to $\pi_K$ and summing over $J$ gives $\langle\mathrm{St},\pi_K\rangle_G$ by the same representative rule. The $J$ sum is $c(S\setminus D_L(w))$, which forces $w=w_0$. That permutation is allowed on the right only if $K=\varnothing$. Thus $\mathrm{St}$ occurs exactly once in $\operatorname{Ind}_B^G\mathbf1$ and has zero multiplicity in the trivial induction from any strictly larger standard parabolic. In particular, for $n>1$ Frobenius reciprocity gives a one-dimensional space of $B$-fixed vectors. Such vectors are fixed by the unipotent radical of any proper standard parabolic, which is contained in $B$. Hence $\mathrm{St}$ is noncuspidal for $n>1$. The Green cuspidals belong to the different situation where these proper radical invariant spaces vanish. At $n=1$ that vanishing condition is vacuous and the Steinberg character is the trivial cuspidal. In the monic label convention of §13.4.26, whenever that theorem applies, the repeated trivial rank-one support gives $(X-1)^n$. Two distinct constituents can share a support label, as the rank-two example there shows.

**Why the hypotheses matter.** The negative $-\mathrm{St}$ has the same self-pairing and a negative degree. Thus norm one for a virtual character needs the sign test. Even positive degree and norm one for a general complex class function are insufficient. On $\mathrm{GL}_2(\mathbb F_2)$ the class function $(\sqrt{6},0,0)$ has those properties, but a character has integral degree. Finally, the pure flag permutation character $\pi_\varnothing$ in rank two has self-pairing $2$, as computed in §13.4.17. Both relative positions contribute, illustrating the role of the subtraction.

**Reading and attribution.** The textbook proof uses the arbitrary-data pairing from §13.4.17, its relative-position matrices, and ordinary finite-group character theory. It applies the same induction and orthogonality conventions as the mother chapter. The cuspidal vanishing argument, Green degree theorem, central idempotents, and support classification remain in their original chapters. The signed norm criterion already appears in [§13.4.10](13-greens-theorem-and-the-literature-layer.md#13410-from-a-norm-one-virtual-character-to-a-positive-irreducible-character). The source ledger records the actual A2 producers and callers. [Source ledger](../sources/SOURCES.md#ch13-steinberg-flags-sources)

**Classical sources.** Robert Steinberg constructs the representation for the projective special linear group and gives its degree and characteristic-zero irreducibility in *Prime Power Representations of Finite Linear Groups*, *Canadian Journal of Mathematics* **8** (1956), 580–591, Theorem 2, p. 584, and Theorem 4(i), (iii), p. 585. The degree is the order of a Sylow subgroup in the defining characteristic. For $G$ the strictly upper triangular entries of the unitriangular subgroup give its Sylow order as $q^{n(n-1)/2}$. For the finite-group character tools see Jean-Pierre Serre, *Linear Representations of Finite Groups*, GTM 42, Springer (1977), §§2.3–2.4, pp. 15–17, and §§7.3–7.4, Propositions 22–23, pp. 58–59. [Steinberg](https://doi.org/10.4153/CJM-1956-063-3) · [Serre](https://math.mcgill.ca/darmon/courses/23-24/algebra4/Serre.pdf)

Curtis, Iwahori and Kilmoyer identify the Steinberg character in the principal series and compute its degree from the longest Weyl element in *Hecke algebras and characters of parabolic type of finite groups with $(B,N)$-pairs*, *Publ. Math. IHÉS* **40** (1971), 81–116, Example (4.6)(b), p. 95. They also record the alternating parabolic character identity on the Weyl-group side and identify Curtis's 1966 paper as the antecedent. [Curtis–Iwahori–Kilmoyer](https://www.numdam.org/articles/10.1007/BF02684695/)
