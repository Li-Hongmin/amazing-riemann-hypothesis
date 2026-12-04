# 13.4.41 Clifford decomposition and induction from the inertia group

[Chapter 13](13-greens-theorem-and-the-literature-layer.md) · [Sources and declaration map](../sources/SOURCES.md#chapter-13-clifford-decomposition-and-inertia-group-induction)

## Motivation

[Expository] In the monomial-basis argument, an abelian normal subgroup acts by characters, and the group transports the corresponding weight spaces. For an arbitrary normal subgroup the transported object is the sum of **all** copies of one irreducible representation. Such a copy can itself have dimension greater than one, and the subgroup which preserves the sum can act irreducibly on it even when the sum contains several copies. We will recover an irreducible representation from this whole subspace and prove the inverse construction. The monomial-basis argument and its trace application are developed in [§13.4.5.1](13-greens-theorem-and-the-literature-layer.md#13451-monomial-bases-for-abbyp-groups-and-the-trace-comparison).

## Two restrictions by hand

### The standard three-dimensional representation of S4

Let $N=\{1,a,b,c\}$ with $a=(12)(34)$, $b=(13)(24)$ and $c=(14)(23)$. The three double transpositions are closed under conjugation and $ab=c$, so $N$ is a normal Klein four group. On $\mathbb C^4$ use $g e_i=e_{g(i)}$, and take the sum-zero subspace $V$. Its three pairwise orthogonal vectors
$$
v_a=(1,1,-1,-1),\qquad v_b=(1,-1,1,-1),\qquad v_c=(1,-1,-1,1)
$$
form a basis. A double transposition fixes the vector bearing its own label and negates the other two. Thus the restriction is the sum of three distinct nontrivial characters, given by this table.

| Line | $1$ | $a$ | $b$ | $c$ |
| --- | --- | --- | --- | --- |
| $\mathbb C v_a$ | $1$ | $1$ | $-1$ | $-1$ |
| $\mathbb C v_b$ | $1$ | $-1$ | $1$ | $-1$ |
| $\mathbb C v_c$ | $1$ | $-1$ | $-1$ | $1$ |

Write $\tau_a,\tau_b,\tau_c$ for these characters. Every $N$-invariant subspace is a sum of some of the three lines. Indeed, $(1+\rho(a))/2$ projects to $\mathbb C v_a$, and the analogous operators for $b,c$ give the other lines. The permutations $(23)$ and $(24)$ carry $v_a$ to $v_b$ and $v_c$, respectively, so the three lines are permuted transitively and the only $S_4$-submodules are $0$ and $V$.

The stabilizer $I_a$ of $\tau_a$ is the centralizer of $a$, since the kernel of $\tau_a$ is $\{1,a\}$. Equivalently it preserves the unordered pair of blocks $\{\{1,2\},\{3,4\}\}$, so it has order $2\cdot2\cdot2=8$. With $r=(1324)$ and $s=(12)$ it is the dihedral group $\langle r,s\rangle$, since $r^2=a$, $srs=r^{-1}$ and $s\notin\langle r\rangle$. Its action $\lambda_a$ on $\mathbb C v_a$ is $+1$ for permutations preserving both blocks and $-1$ for permutations interchanging them. In particular $\lambda_a(r)=-1$, $\lambda_a(s)=1$, and $\lambda_a|_N=\tau_a$. The groups $I_b,I_c$ and their line representations are conjugates via $(23),(24)$. The three-cycle $g=(234)$ sends $v_a$ to $v_b$, while $g^{-1}$ sends $v_a$ to $v_c$. In the character convention below, $(g\cdot\tau_a)(b)=\tau_a(a)=1$.

The three representatives $1,(23),(24)$ give the three left cosets of $I_a$. In $\mathbb C[S_4]\otimes_{\mathbb C[I_a]}\mathbb C_{\lambda_a}$ the corresponding basis vectors $t\otimes1$ map to $t v_a$. For $gt=t'i$ with $i\in I_a$, the action sends $t\otimes1$ to $\lambda_a(i)t'\otimes1$, and sends $tv_a$ to $\lambda_a(i)t'v_a$. This gives the induced model explicitly. The degree is $3=3\cdot1\cdot1$, with the factors counting the orbit, the multiplicity, and the type dimension.

**Control on induction.** With the same $I_a$, inducing its trivial character gives the permutation representation on the three cosets. The sum of the three coset basis vectors spans an invariant line, and the sum-zero plane is an invariant complement. The inertia subgroup alone does not guarantee irreducibility for an arbitrary input. The input must lie over the selected type $\tau_a$.

### The center of the quaternion group

Put $G=Q_8=\{\pm1,\pm\mathbf i,\pm\mathbf j,\pm\mathbf k\}$ and $N=Z(G)=\{1,-1\}$. With $\mathrm i^2=-1$ in $\mathbb C$, define
$$
\rho(\mathbf i)=
\begin{pmatrix}\mathrm i&0\\0&-\mathrm i\end{pmatrix},\qquad
\rho(\mathbf j)=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\qquad
\rho(\mathbf k)=\rho(\mathbf i)\rho(\mathbf j).
$$
The first two matrices square to $-1_V$ and anticommute, giving the quaternion relations and $\rho(-1)=-1_V$. A stable line for $\rho(\mathbf i)$ would be a coordinate axis, and $\rho(\mathbf j)$ interchanges the axes. Hence $V=\mathbb C^2$ is irreducible. Its restriction to $N$ is $\tau\oplus\tau$ for the sign character $\tau(-1)=-1$. The orbit of $\tau$ has one element, $I=Q_8$, and $W=V$. Induction from $I=G$ returns $W$, while $2=1\cdot2\cdot1$. Orbit length counts distinct types and multiplicity counts copies inside one type.

**Control on extension.** This $\tau$ is fixed by all of $Q_8$. Yet $[\mathbf i,\mathbf j]=\mathbf i\mathbf j\mathbf i^{-1}\mathbf j^{-1}=-1$, so every one-dimensional representation of $Q_8$ sends $-1$ to $1$. No extension of $\tau$ of its original dimension exists. A coordinate line is one copy of $\tau$ as an $N$-module and fails to be an $I$-module. The full component $W$ is the required $I$-module.

## Definitions and canonical subspaces

[Expository] Let $G$ be finite, let $N\triangleleft G$, and work with finite-dimensional complex representations. Write $\operatorname{Irr}(N)$ for the set of isomorphism classes of irreducible $N$-modules. For a representative $(T,\tau)$ define $g\cdot\tau$ on $T$ by
$$
(g\cdot\tau)(n)=\tau(g^{-1}ng).
$$
Normality makes this meaningful, twisting by an automorphism preserves irreducibility, and $g\cdot(h\cdot\tau)=(gh)\cdot\tau$. Elements of $N$ act trivially on the classes since $\tau(n_0)$ intertwines $n_0\cdot\tau$ with $\tau$. The **inertia group** is
$$
I=I_G(\tau)=\{g\in G:g\cdot[\tau]=[\tau]\}.
$$
It contains $N$. The **$\tau$-isotypic component** $M[\tau]$ of an $N$-module $M$ is the sum of all its irreducible submodules isomorphic to $T$. A module is **$\tau$-isotypic** if it is a direct sum of copies of $T$. An irreducible module for a group containing $N$ **lies over $\tau$** when its restriction to $N$ contains a copy of $T$.

**Lemma 1 (canonical components).** Every $N$-module $M$ is the direct sum of its isotypic components. Every $N$-submodule $U\subseteq M$ satisfies
$$
U[\tau]=U\cap M[\tau],\qquad U=\bigoplus_{[\tau]\in\operatorname{Irr}(N)}(U\cap M[\tau]).
$$
The multiplicity of $T$ in $M$ is $\dim_{\mathbb C}\operatorname{Hom}_N(T,M)$.

*Proof.* For any $N$-submodule choose a linear projection onto it and average the conjugates of that projection over $N$. The average has image in the submodule and is the identity there, so it is an equivariant projection. Its kernel gives an invariant complement. Iterating in finite dimension decomposes $M$ into irreducibles. Group the summands by type. Any irreducible submodule of type $\tau$ has zero projection to each summand of a different type, because a nonzero homomorphism between irreducibles is an isomorphism by its kernel and image. Therefore the grouped summand of type $\tau$ is precisely $M[\tau]$. Apply the same reasoning in $U$ to obtain a decomposition whose summands lie in the corresponding components of $M$. Uniqueness of the sum in $M$ gives the intersection formula. Finally $\operatorname{End}_N(T)=\mathbb C$ because a complex endomorphism has an eigenvalue and its eigenspace is $N$-stable if the endomorphism is equivariant. Computing the Hom space on the irreducible direct sum gives the multiplicity. $\square$

**Lemma 2 (transport).** If $M$ is a $G$-module and $g\in G$, then
$$
\rho(g)M[\tau]=M[g\cdot\tau].
$$

*Proof.* For $x\in M$, the identity $\rho(n)\rho(g)x=\rho(g)\rho(g^{-1}ng)x$ identifies the representation on each transported irreducible subspace with its twist by $g$. This gives inclusion for the sum of all copies. Apply the inclusion with $g^{-1}$ to get equality. In particular $\rho(g)M[\tau]$ has the same dimension as $M[\tau]$, and conjugation preserves the dimension of the type. $\square$

## Clifford decomposition and correspondence

[Expository] **Theorem.** In a nonzero irreducible $G$-module $V$, the types of $\operatorname{Res}_N^G V$ form one $G$-orbit and occur with the same positive multiplicity $m$. Fix a type $\tau$ in this orbit, let $I=I_G(\tau)$, and put $W=V[\tau]$ with its restricted $I$-action. Then $W$ is irreducible over $I$ and
$$
V\cong \operatorname{Ind}_I^G W,\qquad
\dim_{\mathbb C}V=[G:I]\dim_{\mathbb C}W=[G:I]m\dim_{\mathbb C}T .
$$
For any fixed $\tau\in\operatorname{Irr}(N)$, induction gives a bijection from the isomorphism classes of irreducible $I$-modules lying over $\tau$ to the isomorphism classes of irreducible $G$-modules lying over $\tau$, with inverse $V\mapsto V[\tau]$. The source consists exactly of irreducible $I$-modules with $\tau$-isotypic restriction to $N$. On the target, lying over $\tau$ is equivalent to having the orbit of $\tau$ as the set of restriction types.

### One orbit and a common multiplicity

By Lemma 2 the sum of the components in any orbit is $G$-stable. A nonzero such sum must be all of $V$. Components in the orbit have equal dimension, and their types have equal degree, so each has the same multiplicity $m$ by Lemma 1. The map $gI\mapsto g\cdot[\tau]$ is a bijection of the left cosets with the orbit. Thus each summand in the character identity below is indexed once. In particular, for a set $R$ of representatives of these cosets containing $1$,
$$
V=\bigoplus_{t\in R}\rho(t)W,\qquad \chi_V|_N=m\sum_{t\in R}\chi_{t\cdot\tau}.
$$

### The full component is irreducible and induces back

The stabilizer of the subspace $W$ is $I$ by Lemma 2 and the directness of the sum. If $0\ne U\subseteq W$ is an $I$-submodule, the subspace $\bigoplus_{t\in R}\rho(t)U$ is $G$-stable. In fact, $gt=t'i$ with $t'\in R$, $i\in I$, and $\rho(g)\rho(t)U=\rho(t')U$. This sum is nonzero, hence is $V$. Its intersection with $W$ is $U$, so $U=W$.

Define induction by $\operatorname{Ind}_I^G W=\mathbb C[G]\otimes_{\mathbb C[I]}W$, with $G$ acting by left multiplication on $\mathbb C[G]$. The map $g\otimes w\mapsto \rho(g)w$ is balanced over $\mathbb C[I]$ and $G$-equivariant. The decomposition $\mathbb C[G]=\bigoplus_{t\in R}t\mathbb C[I]$ as right modules makes the source the direct sum of the copies $t\otimes W$. The map identifies these with the distinct components $\rho(t)W$ and thus is an isomorphism. Counting the components and using $\dim W=m\dim T$ gives the degree formula.

### Induction back from the inertia group is irreducible

Let $X$ be an irreducible $I$-module with $X|_N$ a sum of $m>0$ copies of $T$. The induced $Y=\mathbb C[G]\otimes_{\mathbb C[I]}X$ has the vector-space decomposition $\bigoplus_{t\in R}(t\otimes X)$. Since $nt=t(t^{-1}nt)$ with $t^{-1}nt\in N\subseteq I$, the $N$-action in the $t$-summand is the twist by $t$ of the action on $X$. These types are distinct for distinct cosets. Consequently the $t$-summands are exactly the isotypic components, and $Y[\tau]=1\otimes X$ as an $I$-module.

Let $L\subseteq Y$ be a nonzero $G$-submodule. By Lemma 1 it meets some $t$-component nontrivially. Acting by $t^{-1}$ gives $L\cap(1\otimes X)\ne0$. This intersection is $I$-stable and equals $1\otimes X$ by irreducibility. Its $G$-translates span $Y$, proving $L=Y$. For an irreducible $I$-module lying over $\tau$, the one-orbit result applied to $N\triangleleft I$ makes its restriction $\tau$-isotypic because $I$ fixes $[\tau]$. The constructions above recover each side up to isomorphism. An isomorphism of $G$-modules carries the full $\tau$-component to the full $\tau$-component by Lemma 1. This gives the claimed bijection. $\square$

## Remarks and a higher-dimensional type

1. **A nonabelian normal subgroup.** Let $N=Q_8\times Q_8$ and $G=N\rtimes\langle s\rangle$, where $s$ has order two and interchanges the factors. Let $\sigma$ be the two-dimensional quaternion representation above, and take $\tau(x,y)=\sigma(x)$. It is irreducible on $N$ since the first factor acts irreducibly. Its conjugate under $s$ is $\sigma(y)$, which is inequivalent because $(-1,1)$ acts by $-1$ on the first type and $+1$ on the second. Hence $I=N$. With representatives $1,s$, the induced action on $\mathbb C^2\oplus\mathbb C^2$ is $(x,y)(u,v)=(\sigma(x)u,\sigma(y)v)$ and $s(u,v)=(v,u)$. The operator $(1-\rho((-1,1)))/2$ projects onto the first summand, and its complementary projection gives the second. Each summand is irreducible under $N$ and $s$ swaps them, so the induced representation is irreducible. The formula reads $4=2\cdot1\cdot2$.
2. **Relation to the monomial calculation.** In the $D_8$ example the scalar field is enlarged from $\mathbb F_3$ to $\mathbb F_9$ to split the two eigenvalues of the rotation. The transported lines there give a monomial basis, used in the trace-lift argument. Here the orbit argument transports entire isotypic components over $\mathbb C$. Their internal dimension is visible either through multiplicity, as for $Q_8$, or through the degree of the type, as for the two-factor example. [§13.4.5.1](13-greens-theorem-and-the-literature-layer.md#13451-monomial-bases-for-abbyp-groups-and-the-trace-comparison)
3. **Classical sources.** Clifford's 1937 Annals paper treats restriction in Theorems 1–2 (printed pp. 534–537), induction from the block stabilizer on p. 538, and the determination in both directions in §5 (pp. 544–545). In his title, the representation induced *in* the normal subgroup means restriction in today's terminology. Serre's *Linear Representations of Finite Groups*, translated by Leonard L. Scott (Springer, 1977), gives the canonical decomposition in §2.6, Theorem 8, pp. 21–22, the subspace model of induction in §7.1, p. 55, and the transitive transport and forward induction in §8.1, Proposition 24, p. 61. Proposition 25 on p. 62 treats the split abelian case. The proof here constructs both inverse operations for a fixed arbitrary irreducible type. [Bibliographic details](../sources/SOURCES.md#chapter-13-clifford-decomposition-and-inertia-group-induction)

## The archived restriction theorem

[Lean, read] The declaration `UpperTheory.V.AlgebraTools.clifford` says that an irreducible finite-dimensional representation over a field restricts to a semisimple representation of a normal subgroup. The statement allows an arbitrary group and field. Its conclusion is `Representation.IsSemisimpleRepresentation (ρ.comp N.subtype)`. The conclusion supplies semisimplicity, and the classical theorem above supplies the orbit, multiplicity and induction assertions.

- **Transport on the restriction lattice.** In `Clifford.lean:12–22`, `cliffTr ρ N g W` uses the preimage under $\rho(g)$, which equals $\rho(g^{-1})W$. Closure under $N$ uses $\rho(gng^{-1})\rho(g)=\rho(g)\rho(n)$ and normality. This is inverse transport relative to Lemma 2. At lines 24–31, `cliffTr_mul` computes the composite of preimages for $gh=1$. At lines 33–41, `cliffIso` uses these inverse maps and their monotonicity to give an order automorphism.
- **Production of semisimplicity.** At lines 51–57, the proof passes to the module over the monoid algebra $K[N]$, where semisimplicity amounts to the supremum of the simple submodules being the whole module. It identifies simple submodules with atoms. At lines 58–72, it transports the order automorphism across the subrepresentation–submodule equivalence. The automorphism and its inverse preserve atoms, so it fixes their supremum. Invariance under preimage gives stability under $\rho(g)$. At lines 73–101, irreducibility over $G$ makes this subrepresentation zero or all of $V$. A zero supremum is impossible because finite dimension gives well-founded strict descent of subspaces, and the nonzero top of the restricted lattice contains an atom.
- **Direct consumer.** In `TwistOfRed.lean:168–169`, `twistOfRed` passes this semisimplicity result to the private `exists_proj`. Reducibility of the restriction gives a nonzero proper restricted subrepresentation, and the complemented lattice supplies its stable complement. The resulting projection commutes with $N$ and has nonzero proper kernel (lines 95–141). It enters the $N$-commuting endomorphism space at line 182. Conjugation on this space is trivial on $N$. Under the extra quotient hypotheses, `exists_char` gives the nontrivial self-twist character and an eigenoperator at line 241. The kernel argument turns that operator into the returned isomorphism at lines 250–262.
- **Next call.** At `GaloisRepresentationIrreduciblePrimeDimension.lean:54–55`, `UpperTheory.galois_representation_irreducible_prime_dimension` applies `twistOfRed` to the normal range of a group homomorphism under the assumption of reducible restriction. The quotient index and the representation dimension give two coprime exponents annihilating the character (lines 59–77), contradicting its nontriviality. This is the recorded consumer chain. The scope here is the local source reading and the classical companion proof. [Paths, versions, and reading scope](../sources/SOURCES.md#chapter-13-clifford-decomposition-and-inertia-group-induction)
