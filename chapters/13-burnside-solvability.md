<a id="ch13-burnside-solvability"></a>

# 13.4.40 Burnside’s solvability theorem

**[Expository]** Let $p$ and $q$ be distinct primes and $a,b\ge 0$. Every finite group of order $p^a q^b$ is solvable.

## Motivation

The isotypic projectors of [§13.4.15](13-greens-theorem-and-the-literature-layer.md#13415-central-idempotent-orthogonality-zidemorthogonal_holds-and-the-representation-level-bridge-to-pmgreencuspidal) act by $0$ or $1$ on simple modules. The same Schur argument makes every class sum act by a scalar. The class sums have an additional feature. They multiply with integer coefficients in their own basis, so their scalars are algebraic integers. That restriction, combined with character orthogonality, can force a proper normal subgroup to exist. Chapter 7’s [Burnside density theorem](07-chains-of-theta-lifts.md#7437-exterior-tensor-classification-on-a-block-levi) concerns irreducible algebras of matrices over $\mathbb C$.

## Two groups by hand

The first calculation uses the symmetric-group model of the class algebra already computed in Example 13.55 of the mother chapter. Here it also gives a solvable normal series and tests the arithmetic criterion.

For the examples, write $\mathbf 1$ for the unit of the group algebra, identify a class with its sum when writing products of class sums, and write $\omega_\chi$ for the scalar of a class sum on the irreducible representation with character $\chi$. The trace determines this scalar as the class size times the character value divided by the degree. The proof of that formula and its arithmetic consequences follow the examples.

### The symmetric group on three letters

In $S_3$ the identity has class length $1$. The transposition $t=(12)$ has centralizer $\{1,t\}$, and the three-cycle $r=(123)$ has centralizer $\langle r\rangle$ of order $3$. The lengths are thus $1,3,2$. Denote the transposition and three-cycle sums by $T,R$. On the permutation representation on three letters the trace counts fixed letters, giving $(3,1,0)$. Removing the invariant line spanned by $(1,1,1)$ gives the two-dimensional sum-zero representation with row $(2,0,-1)$. Its squared character norm is $(4+3\cdot 0+2\cdot 1)/6=1$, so it is irreducible. Together with the trivial and sign characters, the squared degrees add to $6$, exhausting the irreducibles by the regular representation calculation below.

| Character | Degree | Values at $1,t,r$ | Scalars on $\mathbf 1,T,R$ |
| --- | ---: | --- | --- |
| Trivial | 1 | $(1,1,1)$ | $(1,3,2)$ |
| Sign | 1 | $(1,-1,1)$ | $(1,-3,2)$ |
| Sum-zero | 2 | $(2,0,-1)$ | $(1,0,-1)$ |

Squaring $T$ gives three identity terms and six products of distinct transpositions. The latter split equally between $r$ and $r^{-1}$ by conjugation. In $TR$, each transposition occurs twice, since for either three-cycle the required first factor is a transposition. Squaring $R=r+r^{-1}$ gives two identity terms and one of each three-cycle. Thus
$$
T^2=3\mathbf 1+3R,\qquad TR=2T,\qquad R^2=2\mathbf 1+R.
$$
At $t$ the two-dimensional row gives the coprime zero branch since $\gcd(3,2)=1$. At $r$ the sign row has normalized value $1$ and kernel $A_3$, whereas the degree-two row has normalized value $-1/2$ and integral class scalar $-1$. The latter calculation shows why the coprimality condition is needed. In the regular-character identity at $t$, the sign row cancels the trivial row by $1-1+2\cdot 0=0$. The normal series $\{1\}\triangleleft A_3\triangleleft S_3$ has quotients $C_3,C_2$, in that order.

### The alternating group on four letters

In $A_4$ the three double transpositions and the identity form the normal Klein four subgroup $K$. They are closed under products, and conjugation preserves cycle type. The centralizer of $d=(12)(34)$ in $S_4$ has order $8$, since a commuting permutation can swap the two orbits and independently swap the two letters in each. It contains an odd permutation $(12)$, so its even part has order $4$ and is $K$. The class of $d$ has length $3$. The centralizer of $u=(123)$ in $S_4$ fixes the remaining letter and is $\langle u\rangle$, which lies in $A_4$. Its class in $A_4$ has length $4$. The quotient $A_4/K$ is cyclic of order $3$. The two nonidentity cosets are conjugacy-invariant and each has four elements, so they are the two three-cycle classes of $u$ and $u^{-1}$. The class lengths are $1,3,4,4$.

Let $D,U,V$ be the sums of the double transpositions, $uK$, and $u^{-1}K$, and let $\zeta$ be a primitive cube root of unity. The quotient supplies three linear characters by sending $uK$ to $1,\zeta,\zeta^2$, respectively. The permutation action on four letters has traces $(4,0,1,1)$ by fixed-letter counts. Removing the constant line gives the three-dimensional row $(3,-1,0,0)$, of squared norm $(9+3)/12=1$. The four irreducible degrees have squared sum $1+1+1+9=12$, so the table is complete.

| Character | Degree | Values at $1,d,u,u^{-1}$ | Scalars on $\mathbf 1,D,U,V$ |
| --- | ---: | --- | --- |
| Trivial | 1 | $(1,1,1,1)$ | $(1,3,4,4)$ |
| Quotient character | 1 | $(1,1,\zeta,\zeta^2)$ | $(1,3,4\zeta,4\zeta^2)$ |
| Conjugate quotient character | 1 | $(1,1,\zeta^2,\zeta)$ | $(1,3,4\zeta^2,4\zeta)$ |
| Sum-zero | 3 | $(3,-1,0,0)$ | $(1,-1,0,0)$ |

Put $L=\mathbf 1+D$. For the sums of any two cosets of $K$, each element of the product coset occurs four times. Indeed, each of the four choices of the first factor determines exactly one second factor in its prescribed coset. This gives $L^2=4L$, $LU=4U$, $LV=4V$, $U^2=4V$, $UV=4L$, and $V^2=4U$. Consequently
$$
D^2=3\mathbf 1+2D,\qquad DU=3U,\qquad DV=3V,\qquad
U^2=4V,\qquad UV=4(\mathbf 1+D),\qquad V^2=4U.
$$
Here $u$ has the coprime zero branch in degree three and the root-of-unity branch in the two nontrivial quotient characters. Those characters have kernel $K$. At $u$ the regular-character sum is $1+\zeta+\zeta^2+3\cdot 0=0$. At $d$ the normalized degree-three value is $-1/3$ while its class scalar is $-1$. The normal series $\{1\}\triangleleft K\triangleleft A_4$ has abelian quotients $C_2\times C_2$ and $C_3$. If cyclic prime-order factors are desired, insert $\langle d\rangle\triangleleft K$.

## Class sums and their scalars

**Definitions.** Write $g^G=\{hgh^{-1}:h\in G\}$ for a conjugacy class and $C_G(g)=\{h\in G:hg=gh\}$ for its centralizer. Orbit–stabilizer for conjugation gives $|g^G|=[G:C_G(g)]$. For a class $C$ put $K_C=\sum_{x\in C}x$ in the integral group algebra $\mathbb Z[G]$, the free $\mathbb Z$-module on the elements of $G$ with multiplication extending the group law. An algebraic integer is a complex root of a monic polynomial in $\mathbb Z[X]$.

We use two elementary arithmetic facts. Algebraic integers form a subring. Indeed, for finitely many algebraic integers $\alpha_i$, monic equations reduce each exponent in $\mathbb Z[\alpha_1,\ldots,\alpha_s]$ to below the degree of its equation. This gives a finitely generated torsion-free abelian group, hence a finite free $\mathbb Z$-module. Multiplication by any of its elements has a monic characteristic polynomial annihilating the operator by Cayley–Hamilton. Applying the equation to $1$ shows that every element of the ring is integral. Also, a rational algebraic integer is in $\mathbb Z$. If a reduced fraction $c/d$ with $d>0$ satisfies a monic equation of degree $n$, then clearing denominators gives $d\mid c^n$ and therefore $d=1$. These are the elementary arithmetic inputs also used in [§13.4.5.2](13-greens-theorem-and-the-literature-layer.md#13452-integer-descent-of-algebraic-integer-relations-and-integrality-of-virtual-character-pairings).

**Lemma 1 (integral class scalars).** Let $\chi$ be an irreducible complex character of degree $d=\chi(1)$ and let $g\in C$. The group-algebra action of $K_C$ on its irreducible representation is scalar with value
$$
\omega_\chi(K_C)=\frac{|C|\chi(g)}{d}.
$$
This scalar is an algebraic integer.

**Proof.** An element $\sum_x a_x x$ commutes with each basis group element precisely when its coefficients are invariant under conjugation. Hence the $K_C$ are an integral basis of the center, and the identity class supplies its unit. The coefficient of $z$ in $K_C K_D$ is
$$
\#\{(x,y)\in C\times D:xy=z\}.
$$
Simultaneous conjugation of $x,y$ bijects this set with the corresponding set for $hzh^{-1}$. Thus for each class $E$ this count is a constant $n_{CD}^E\in\mathbb Z_{\ge 0}$ and $K_C K_D=\sum_E n_{CD}^E K_E$. The coefficient is the count for one $z\in E$. The count of all pairs landing anywhere in $E$ is $|E|n_{CD}^E$.

The action of a central element commutes with the representation and hence is scalar by Schur’s lemma. Taking traces gives $d\omega_\chi(K_C)=|C|\chi(g)$. Multiplication by $K_C$ on the integral center has matrix with entries $n_{CD}^E$ in the class basis. Its monic characteristic polynomial $P_C(X)\in\mathbb Z[X]$ annihilates the multiplication operator. Evaluate the operator identity at $\mathbf 1$ to get $P_C(K_C)=0$ in $\mathbb Z[G]$. The representation extends to an algebra action, so $P_C(\omega_\chi(K_C))I=0$ on the nonzero irreducible space. This gives the required monic equation. $\square$

**Lemma 2 (ordinary and normalized values).** If $g$ has order $m$, then any ordinary complex character value $\chi(g)$ is a sum of $d=\chi(1)$ roots of $X^m-1$ counted with multiplicity. In particular it is an algebraic integer. If $\chi$ is irreducible and $\gcd(|g^G|,d)=1$, then $\chi(g)/d$ is an algebraic integer.

**Proof.** The action matrix satisfies $\rho(g)^m=I$. Its minimal polynomial divides $X^m-1$, which has distinct complex roots. The matrix is diagonalizable with the claimed eigenvalues, and its trace is their sum. A representation with kernel may have $\rho(g)$ of smaller order, which still gives the same equation and the same eigenvalue bound. For the second claim write $c=|g^G|$ and take $u,v\in\mathbb Z$ with $uc+vd=1$. Then
$$
\frac{\chi(g)}{d}=u\,\omega_\chi(K_{g^G})+v\,\chi(g)
$$
is integral by Lemma 1 and the subring property. $\square$

## All conjugates and the scalar criterion

**Lemma 3 (Kronecker’s lemma in the closed unit disk).** If an algebraic integer $z$ has $|\sigma(z)|\le 1$ for every embedding $\sigma:\mathbb Q(z)\hookrightarrow\mathbb C$, then $z=0$ or $z$ is a root of unity.

**Proof.** Take a finite Galois extension $F/\mathbb Q$ in $\mathbb C$ containing $z$, for example a splitting field for its minimal polynomial. Write $h=|\operatorname{Gal}(F/\mathbb Q)|$. For each $n\ge 1$ the polynomial
$$
P_n(X)=\prod_{\tau\in\operatorname{Gal}(F/\mathbb Q)}(X-\tau(z)^n)
$$
is fixed by the Galois group, which permutes the factors. The coefficients are rational and integral, so they are rational integers. The coefficient of $X^{h-j}$ has absolute value at most $\binom{h}{j}$ by the embedding bound on each term. Only finitely many such polynomials exist. Each $z^n$ is a root of one of them, so the set of powers is finite. If $z\ne 0$, an equality $z^m=z^n$ with $m>n$ yields $z^{m-n}=1$. $\square$

**Lemma 4 (the coprime scalar criterion).** Under the hypotheses of the second part of Lemma 2, either $\chi(g)=0$ or $\rho(g)$ is a scalar matrix with a root of unity as its scalar.

**Proof.** Use the eigenvalues $\lambda_1,\ldots,\lambda_d$ in Lemma 2 and the splitting field $F=\mathbb Q(\zeta_m)$ of $X^m-1$, where $\zeta_m$ is a primitive $m$th root of unity. Every embedding of $\mathbb Q(\chi(g)/d)$ into $\mathbb C$ extends to an embedding of $F$ into $\mathbb C$. Indeed, $F$ is obtained by adjoining $\zeta_m$, and choosing a root of its transported minimal polynomial extends the embedding. The extension sends each $\lambda_i$ to a root of $X^m-1$ and fixes the rational integer $d$. Therefore for **every** such embedding,
$$
\left|\sigma\left(\frac{\chi(g)}{d}\right)\right|
=\left|\frac{1}{d}\sum_{i=1}^d \sigma(\lambda_i)\right|\le 1,
$$
where $\sigma$ on the right denotes the extension. Lemmas 2 and 3 give zero or a root of unity. In the latter case the average has absolute value one. Let $\mu=\chi(g)/d$. Each $\operatorname{Re}(\overline\mu\lambda_i)\le 1$, and their average equals $1$. Hence each is $1$, so $\lambda_i=\mu$ for every $i$. Diagonalizability gives $\rho(g)=\mu I$. Conversely, a scalar finite-order action on a nonzero space always has nonzero trace. $\square$

## From a class length to a normal subgroup

**Lemma 5 (regular character identity).** For $g\ne 1$,
$$
0=\sum_{\chi\in\operatorname{Irr}(G)} \chi(1)\chi(g)
=1+\sum_{\chi\in\operatorname{Irr}(G),\,\chi\ne 1_G}\chi(1)\chi(g).
$$

**Proof.** In the left regular representation, $g$ permutes the basis $G$ by left multiplication. Its trace is $|G|$ at $1$ and $0$ elsewhere. By Maschke’s theorem the representation is completely reducible. The multiplicity of each irreducible $\chi$ is its normalized inner product with the regular character by [character orthogonality](13-greens-theorem-and-the-literature-layer.md#13415-central-idempotent-orthogonality-zidemorthogonal_holds-and-the-representation-level-bridge-to-pmgreencuspidal). Evaluating that sum at its sole supported term gives $\chi(1)$. The identity follows at $g\ne 1$. At $g=1$ it gives the squared-degree sum used in the examples. $\square$

**Proposition (prime-power class length).** If some conjugacy class has length $\ell^k$ for a prime $\ell$ and $k\ge 1$, then the finite group has a nontrivial proper normal subgroup. In particular, a nonabelian finite simple group has no class of such length.

**Proof.** Choose $g$ in the class, so $g\ne 1$ and $g\notin Z(G)$. If all nontrivial irreducibles with $\ell\nmid\chi(1)$ vanished at $g$, Lemma 5 would give $0=1+\ell A$ with $A$ an algebraic integer. Indeed, every surviving summand is $\ell$ times $(\chi(1)/\ell)\chi(g)$, which is integral by Lemma 2. But $-1/\ell$ is a rational noninteger. Thus some $\chi\ne 1_G$ has $\ell\nmid\chi(1)$ and $\chi(g)\ne 0$. Its degree is coprime to $\ell^k$, so Lemma 4 makes $\rho(g)$ scalar.

Let $N=\ker\rho$. It is proper because the irreducible character is nontrivial. The image $gN$ is central in $G/N$ because $\rho(g)$ commutes with every $\rho(h)$ and $\rho$ is injective on the quotient. More explicitly, every commutator $hgh^{-1}g^{-1}$ lies in $N$. Since $g$ is noncentral in $G$, at least one such commutator is nonidentity. Hence $N$ is the required nontrivial proper normal subgroup. This argument includes one-dimensional characters and scalar images equal to the identity. $\square$

## From Sylow centers to solvability

**Definition.** A finite group is solvable if it has a series $\{1\}=G_0\triangleleft G_1\triangleleft\cdots\triangleleft G_n=G$ with each $G_i$ normal in $G_{i+1}$ and all successive quotients abelian. This is equivalent to termination of the derived series. In one direction each commutator subgroup in a term of the series is contained in the term below it. Iterating gives $G^{(j)}\le G_{n-j}$. In the other direction the reversed derived series has abelian quotients. If $N\triangleleft G$ and both $N$ and $G/N$ have such a series, take preimages of the quotient’s series and attach them above the series of $N$. Preimages preserve normality at each step, and the isomorphism theorem identifies the successive quotients above $N$ with those in $G/N$.

**Theorem (Burnside).** For distinct primes $p,q$ and integers $a,b\ge 0$, every finite group $G$ of order $p^a q^b$ is solvable.

**Proof.** Induct on $|G|$ for the fixed pair $p,q$. The trivial group has the empty series, and any nontrivial abelian group has the one-step series. For a nonabelian $G$, take a Sylow subgroup $P$ for a prime with positive exponent, say $p$ after relabelling if needed. A nontrivial finite $p$-group has nontrivial center. Its conjugation class equation expresses $|P|-|Z(P)|$ as a sum of indices of proper subgroups, all divisible by $p$. Thus $p$ divides $|Z(P)|$, which is positive.

Choose $1\ne g\in Z(P)$. Since $P\le C_G(g)$, the index $[G:C_G(g)]$ divides $[G:P]=q^b$. If the index is $1$, then $g$ is central in $G$ and $\langle g\rangle$ is nontrivial and normal. It is proper because $G$ is nonabelian. If the index is greater than $1$, it is a positive power of $q$ and the proposition supplies a nontrivial proper normal subgroup $N$. In the central case take $N=\langle g\rangle$. Both $N$ and $G/N$ have smaller order, and both orders divide $p^a q^b$. By induction they are solvable, so the series construction gives solvability of $G$. When only one exponent is positive we choose its Sylow subgroup, which is all of $G$, and the index is necessarily $1$. When both exponents vanish the trivial case applies. $\square$

## Scope and checks

**Three primes.** In $A_5$ the nonidentity cycle types are double transpositions, three-cycles and five-cycles. For a double transposition its even centralizer again has order $4$, since a commuting permutation fixes its unique fixed letter. The $S_5$ centralizer of a three-cycle has order $6$, generated by the cycle and the swap of its two fixed letters. Its even part has order $3$. The centralizer of a five-cycle is its cyclic group of order $5$, entirely even. Thus the nonidentity class sizes are $15,20,12$ for these types, with two classes of length $12$ since there are $4!=24$ five-cycles. There are $5\cdot 3=15$ double transpositions by choosing their fixed letter and a pairing of the others, and $\binom{5}{3}\cdot 2=20$ three-cycles. The full list is $1,15,20,12,12$. None of the lengths greater than one is a prime power. A normal subgroup must be a union of classes containing $1$. The only possible proper divisors of $60$ at least $13$ are $15,20,30$. Adding one nonidentity class to $1$ gives $13,16,21$. Adding two gives $25,28,33,36$. Adding three or more gives at least $40$. Thus $A_5$ is simple, and its 20-element class already shows it is nonabelian. Its commutator subgroup is then all of $A_5$, so it is nonsolvable. Its order $2^2\cdot3\cdot5$ shows the two-prime bound is sharp. In particular the identity class of length $1$ cannot serve as the prime-power class in the proposition.

**The embedding hypothesis.** The algebraic integer $(\sqrt 5-1)/2$ satisfies $X^2+X-1=0$ and lies strictly inside the unit disk at the indicated embedding. Its other conjugate $(-\sqrt 5-1)/2$ has modulus greater than one. The indicated value is nonzero and has modulus strictly below one, so it is neither zero nor a root of unity. Lemma 4 depends on the separate bound at every embedding.

**Historical sources [Paper].** Burnside’s original article has two routes. Theorem III on p. 392 states solvability, and the February 9 addition on the same page proves the more general class-length obstruction and returns to Sylow centers. The class-sum determinant and normalized-character argument appear in §1, pp. 388–389. Serre develops the integral central scalar in §6.5, Propositions 15–16 and Corollary 1, p. 52, then presents the class-length argument in Exercises 6.6–6.10, p. 53, and solvability in Exercise 8.6, p. 65. His exercise finds a class using the class equation modulo a prime. The proof here uses the Sylow-center route of Burnside’s addition. [Burnside (1904)](https://doi.org/10.1112/plms/s2-1.1.388) · [Serre (1977)](https://math.mcgill.ca/darmon/courses/23-24/algebra4/Serre.pdf)

## Lean source reading

**[Lean, read]** In Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`, `Representation.char_orthonormal` uses the dimension of the intertwiner space. The categorical `FDRep.scalar_product_char_eq_finrank_equivariant` averages the Hom character and identifies the fixed vectors with the equivariant maps. The group-algebra coefficient formula `MonoidAlgebra.coeff_mul` and basis product `MonoidAlgebra.single_mul_single` are the general convolution rules. `Matrix.isIntegral` supplies the monic characteristic polynomial of a matrix over its base ring, and `IsIntegral.sum` closes finite sums of integral elements. The integer class-center basis, its application to ordinary normalized values, the Kronecker argument and the solvability conclusion above are the classical specialization. [Character.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RepresentationTheory/Character.lean#L115-L142) · [Defs.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/MonoidAlgebra/Defs.lean#L492-L550) · [Minpoly.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/Matrix/Charpoly/Minpoly.lean#L44-L48)

**[Lean, read]** The pinned `NumberField.Embeddings.pow_eq_one_of_norm_le_one` takes a nonzero algebraic integer and a bound over every embedding of its number field. It puts all powers in the finite set from `finite_of_norm_le` and cancels the smaller repeated power. Mathlib’s Mahler-measure theorem calls this declaration after adjoining the given root to $\mathbb Q$. Lemma 3 supplies its own proof with a Galois product. [Embeddings.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/NumberField/InfinitePlace/Embeddings.lean#L94-L143) · [MahlerMeasure.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/MahlerMeasure.lean#L183-L208)

**[Lean, read]** In the A2 archive (SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`), `schur_scalar` in `src/Formalism/PadicSubsetSums/StableGradedCounts/IRRCentralIdempotent.lean:27–59` reindexes a sum with class-function coefficients and applies irreducibility to an eigenspace. `centralIdemAct` in `src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CentralIdempotentAction.lean:17–64` applies it to the inverse-character-weighted sum and uses orthogonality at line 49. `zIdem_act` consumes this result in `CentralIdempotentProperties.lean:22–26`. In `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CharacterDecompositionAndClassFunctionExpansion.lean:53–64`, `CharDec.ip_char_nat` gets the pairing of genuine characters as a Hom dimension. Its direct consumer `char_decomp` uses the resulting natural multiplicity to replicate an irreducible at lines 204–220. This is the archive’s existing character-decomposition interface. The Burnside proof is independent classical background. [Mother chapter](13-greens-theorem-and-the-literature-layer.md) · [Source ledger](../sources/SOURCES.md#ch13-burnside-solvability-sources) · [Contributions](../CONTRIBUTIONS.md#ch13-burnside-solvability-contribution)
