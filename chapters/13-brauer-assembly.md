# Monomial characters and the integral assembly in Brauer induction

## Motivation

The [Artin cyclic induction companion](13-artin-cyclic-induction.md) reconstructs a rational-valued character from cyclic coset permutation characters with rational coefficients. A denominator is harmless when the aim is to recover a class function over $\mathbb Q$. It matters when the aim is to prove that an additive invariant of a representation is an integer. If $d\chi$ is an integral combination of characters with integral conductors, this gives integrality of $d\,a(\chi)$. The conductor $a(\chi)$ can still have a denominator dividing $d$.

Two steps explain how Brauer induction overcomes this problem. The first produces one-dimensional inducing data inside elementary subgroups. The second assembles an integral expression for the trivial character from multiples that avoid each prime in turn. A projection formula then transfers the expression to any ordinary character. The prime-by-prime existence input will be stated at its exact archival boundary. [Chapter 13](13-greens-theorem-and-the-literature-layer.md) · [Outline](../notes/outline.md#ch13-brauer-assembly) · [Declaration map](../sources/brauer-assembly-source-map.md)

## First calculations by hand

If $H\le G$ and $\lambda:H\to\mathbb C^\times$ is a linear character, the space of the induced representation has one line for each left coset $xH$. In the basis $x\otimes 1$ of $\mathbb C[G]\otimes_{\mathbb C[H]}\mathbb C_\lambda$, the action of $g$ permutes these lines. When $gxH=xH$, the diagonal entry is $\lambda(x^{-1}gx)$. The entry is independent of the representative since a linear character is invariant under conjugation by $H$. Thus
$$
(\operatorname{Ind}_H^G\lambda)(g)
=\sum_{\substack{xH\in G/H\\gxH=xH}}\lambda(x^{-1}gx).
$$
The same trace formula works for a higher-dimensional character: each fixed line is replaced by a copy of the inducing space and its scalar by the trace on that copy.

### The quaternion plane

Use the notation of the Artin companion. Write $Q_8=\langle a,b\rangle$, with $a^2=b^2=z=-1$ and $b^{-1}ab=a^{-1}$. Put $A=\langle a\rangle$ and let $\lambda(a)=\mathrm i$. The two cosets have representatives $1,b$. Since $A$ is normal of index two, an element outside $A$ swaps the cosets and contributes zero. For $a^j$ the two contributions are $\mathrm i^j$ and $\mathrm i^{-j}$. Hence, in the class order $1,z,a,b,ab$, the induced trace is $(2,-2,0,0,0)$. At $1$ the two terms are $1+1$, at $z$ they are $-1-1$, and at $a$ they are $\mathrm i-\mathrm i$. The class sizes are $1,1,2,2,2$, so the squared character norm is $(4+4)/8=1$.

The inducing lines can also be seen in the matrices. With $e_1=1\otimes 1$ and $e_2=b\otimes 1$, the action of $a$ has eigenvalues $\mathrm i,-\mathrm i$ on $e_1,e_2$, and $be_1=e_2$, $be_2=-e_1$. Since $a$ has distinct eigenvalues, an invariant line would be one of these eigenlines, but $b$ exchanges them. This identifies the same irreducible quaternion plane used in the [Artin calculation](13-artin-cyclic-induction.md#recovering-the-two-expansions). Its cyclic permutation expansion there has half-integral coefficients. Here one nontrivial inducing character suffices with coefficient $1$.

### An integral subtraction on three letters

Let $G=S_3$, $r=(123)$, $t=(12)$, $A=\langle r\rangle$, and $T=\langle t\rangle$. Use class representatives $1,t,r$ of sizes $1,3,2$. Take $\omega(r)=\exp(2\pi\mathrm i/3)$ on $A$, and let $\varepsilon(t)=-1$ on $T$.

For $U=\operatorname{Ind}_A^G\omega$, the coset representatives $1,t$ give $U(1)=2$. The transposition exchanges the cosets, so $U(t)=0$. The two fixed cosets at $r$ contribute $\omega(r)+\omega(r)^{-1}=-1$. The squared norm is $(4+2)/6=1$. The three-letter permutation character minus the trivial line has the same three values, so $U$ is the standard plane.

Write $B_+=\operatorname{Ind}_T^G 1_T$ and $B_-=\operatorname{Ind}_T^G\varepsilon$. Cosets correspond to the three letters because $T$ stabilizes $3$. At the identity all three contributions are $1$ in either case. At $t$ only the coset of $1$ is fixed, contributing $1$ for $B_+$ and $-1$ for $B_-$. At $r$ the sum is empty. This gives $B_+=(3,1,0)$ and $B_-=(3,-1,0)$. On the three classes, the differences with $U$ are respectively $(1,1,1)$ and $(1,-1,1)$. Thus
$$
1_G=B_+-U,\qquad \operatorname{sgn}=B_--U.
$$
Here $T$ and $A$ are elementary, and both formulas use an integer coefficient $-1$ in front of a nontrivial linear induction. In the first formula the degrees are $3-2=1$. Every induction from a line of a proper subgroup has degree greater than $1$, so a sum with nonnegative integer coefficients cannot give $1_G$. Multiplying the first identity by the sign gives the second: the sign on $T$ is $\varepsilon$, and on $A$ it is trivial. In the fixed-coset formula this replaces $B_+$ by $B_-$ and leaves $U$ unchanged. The three irreducibles $1_G,\operatorname{sgn},U$ exhaust $S_3$ by the sum of squared degrees $1+1+4=6$. They are all monomial, using $G$ itself for the two linear characters. The center of $S_3$ is trivial, so this group is an example where monomiality holds beyond the nilpotent case.

## Definitions

A **monomial character** is $\operatorname{Ind}_H^G\lambda$ for a subgroup $H$ and a linear character $\lambda$ of $H$. Such an induced character can be reducible, as $B_+$ shows. The character ring $R(G)$ consists of virtual characters, the finite integral combinations of ordinary complex characters. Pointwise multiplication corresponds to tensor product on ordinary characters, and restriction sends an ordinary character to an ordinary character. We use complete reducibility and the ordinary character inner product to identify multiplicities. For characters, the archive's bilinear pairing uses $\psi(g^{-1})=\overline{\psi(g)}$ in the second slot.

Write $Z_0(G)=1$ and let $Z_{j+1}(G)$ be the inverse image of $Z(G/Z_j(G))$. A group is nilpotent if this upper central series reaches $G$. Its subgroups inherit nilpotence. For $T\le G$, induction on $j$ gives $T\cap Z_j(G)\le Z_j(T)$, since the commutator of any $x\in T\cap Z_{j+1}(G)$ with an element of $T$ lies in $T\cap Z_j(G)$. A quotient of a nilpotent group is nilpotent by the same commutator test applied to the images of the central series.

For a prime $p$, a **$p$-elementary subgroup** has the form $C\times P$ internally, with $C$ cyclic of order prime to $p$ and $P$ a finite $p$-group. Equivalently $H=CP$ with $C,P\le H$ satisfying those conditions and commuting elementwise. Indeed $C\cap P=1$ by coprime orders and multiplication is a surjective homomorphism from the direct product. A subgroup is **elementary** if it is $p$-elementary for at least one prime. If $\mathcal E$ is a family of subgroups of $G$, set
$$
S_{\mathcal E}(G)=
\sum_{\substack{H\in\mathcal E\\\lambda:H\to\mathbb C^\times}}
   \mathbb Z\,\operatorname{Ind}_H^G\lambda
\ \subseteq R(G).
$$
Sums here mean finite linear combinations. Write $S_p(G)$ for the family of $p$-elementary subgroups and $S(G)$ for the family of all elementary subgroups. These are the integer spans denoted by `spanZ (IsElementaryAt p)` and `spanZ IsElementary` in the archive.

## Lemma 1. A commuting image on a normal subgroup

Suppose $\rho:G\to M$ is a homomorphism to a monoid, $G$ is nilpotent, and $\rho(G)$ is nonabelian. Then there is a normal subgroup $A\le G$ for which $\rho(A)$ is abelian and contains an element that fails to commute with $\rho(G)$.

**Proof.** The image $D=\rho(G)$ is a group of units, because $\rho(g^{-1})$ inverts $\rho(g)$. It is a nilpotent quotient of $G$. The quotient $D/Z(D)$ is a nontrivial nilpotent group, so it has a nontrivial center. In fact the first nontrivial term of any upper central series reaching a nontrivial group is its center. Choose $d\in D$ whose coset is nonidentity and central in this quotient. Then $B=\langle d,Z(D)\rangle$ is abelian since its generators commute. It is normal since it is the inverse image of the central cyclic subgroup generated by $dZ(D)$. The subgroup $A=\rho^{-1}(B)$ has the required image, with $d$ as the noncentral element. $\square$

The commuting condition is on the image. In the pinned proof, $S=\rho^{-1}(Z(D))$ is the comap of the centralizer of the full image in the units of $M$. The proof finds $z\notin S$ whose commutators all lie in $S$, using the upper central series of $G$ directly, and takes $A=\langle z,S\rangle$. This is the preimage construction above written in $G$. [Lean, read] [Declaration map](../sources/brauer-assembly-source-map.md#monomiality-and-inertia)

## Lemma 2. Scalar action and the stabilizer of a weight

Let $V$ be an irreducible complex $G$-module and let $A\triangleleft G$ have commuting image in $\operatorname{GL}(V)$. The restriction decomposes into simultaneous weight spaces $V_\lambda$, where $av=\lambda(a)v$ for $a\in A$ and $v\in V_\lambda$. Choose a nonzero such space and put
$$
T=\{g\in G:\lambda(g^{-1}ag)=\lambda(a)\text{ for all }a\in A\}.
$$
Then $V_\lambda$ is irreducible for $T$ and $V$ is induced from this $T$-module. If $T=G$, every $a\in A$ acts on $V$ by the scalar $\lambda(a)$.

**Proof.** Each operator from $A$ has finite order and is diagonalizable over $\mathbb C$. A finite family of commuting diagonalizable operators is simultaneously diagonalizable: split into eigenspaces for one operator, restrict the remaining operators to these stable spaces, and continue. The restriction of a diagonalizable operator to an invariant subspace is diagonalizable since its minimal polynomial divides a product of distinct linear factors. On any common eigenspace the eigenvalues multiply under the group operation, giving a homomorphism to $\mathbb C^\times$.

For $v\in V_\lambda$, the equality $a(gv)=g((g^{-1}ag)v)$ sends $V_\lambda$ to the weight $\lambda^g(a)=\lambda(g^{-1}ag)$. Applying $g^{-1}$ gives equality with that weight space. The sum of the orbit of $V_\lambda$ is a nonzero $G$-submodule, so it is all of $V$. The distinct weights are indexed by the left cosets of $T$, and their sum is direct. Indeed $xV_\lambda=yV_\lambda$ exactly when $y^{-1}x$ stabilizes $V_\lambda$. This is the linear-weight case of the [Clifford correspondence](13-clifford-correspondence.md#clifford-decomposition-and-correspondence).

If $W$ is a nonzero $T$-submodule of $V_\lambda$, the sum of its translates over the same cosets is again $G$-stable: for $g\in G$ and a representative $x$, write $gx=yt$ with $t\in T$, so $gxW=yW$. This sum is direct, and in the original weight space its intersection is precisely $W$. Irreducibility of $V$ makes the sum equal to $V$, so $W=V_\lambda$. The map $x\otimes v\mapsto xv$ from the induced module to $V$ is compatible with the tensor relation and with the group action. On coset summands it is the direct-sum isomorphism just established. If $T=G$, the orbit has one weight space, which is all of $V$. $\square$

The last assertion also holds whenever a linear constituent of a normal subgroup is $G$-invariant, without requiring simultaneous diagonalization of the whole restriction. Its nonzero weight space is already $G$-stable by the same formula. This is the scalar argument used by `apply_eq_smul_of_forall_conj`. The archive produces the inertia character by reciprocity and degree comparison. The weight-space proof above gives the same induction step in the case needed here. [Lean, read] [Declaration map](../sources/brauer-assembly-source-map.md#monomiality-and-inertia)

## Theorem 3. Monomiality for finite nilpotent groups

**[Expository]** Let $G$ be finite nilpotent and $\chi$ an irreducible complex character. There exist $H\le G$ and a linear character $\lambda$ of $H$ such that $\chi=\operatorname{Ind}_H^G\lambda$.

**Proof.** Induct on $|G|$ and choose an irreducible representation $V$ affording $\chi$. If the whole image commutes, simultaneous diagonalization gives a common invariant line, so irreducibility makes $V$ one-dimensional. Take $H=G$ and $\lambda=\chi$. This also handles the trivial group.

Otherwise apply Lemma 1 and choose a nonzero weight space of $A$ as in Lemma 2. If its inertia group $T$ were $G$, the scalar conclusion would force all of $\rho(A)$ to commute with $\rho(G)$, contrary to the choice of $A$. Thus $T<G$, and $V$ is induced from the irreducible $T$-module $V_\lambda$. The finite group $T$ is nilpotent by the subgroup property, and $|T|<|G|$. By induction on the order, the character of $V_\lambda$ comes from a linear character $\mu$ of a subgroup $H\le T$. Induction is transitive. In the module model the map
$$
\mathbb C[G]\otimes_{\mathbb C[T]}
  \bigl(\mathbb C[T]\otimes_{\mathbb C[H]}\mathbb C_\mu\bigr)
\ \longrightarrow\ \mathbb C[G]\otimes_{\mathbb C[H]}\mathbb C_\mu,
\qquad x\otimes(y\otimes v)\longmapsto xy\otimes v
$$
respects both tensor relations. Its inverse sends $x\otimes v$ to $x\otimes(1\otimes v)$, which respects the $H$-relation by moving the element of $H$ across the two tensor products. The two maps are equivariant and inverse on pure tensors. Taking traces gives the assertion. $\square$

The archive runs strong induction on `Nat.card G`. Its linear constituent is selected through a nonzero character pairing and a nonzero intertwiner into the restriction. Injectivity on that irreducible source transfers commutation to it. The `T = ⊤` branch uses scalar action to contradict the noncentral witness, and the proper branch transports the inducing character from a subgroup of $T$ to its image in $G$. [Lean, read] [Declaration map](../sources/brauer-assembly-source-map.md#monomiality-and-inertia)

### Corollary. Elementary subgroups and their subgroups

A finite $p$-group is nilpotent. For a nontrivial $p$-group the class equation counts the noncentral conjugacy classes in multiples of $p$, so its center has order divisible by $p$. Apply this to the successive central quotients until the upper central series reaches the group. In $C\times P$, the product of the central group $C$ with the upper central series of $P$ gives a central series after adjoining the initial term $1$. The commutator test puts its successive terms inside the corresponding upper central terms. Thus every elementary subgroup is nilpotent, and Theorem 3 yields the claimed linear induction for each of its irreducibles.

For later use, let $L\le C\times P$. If $cy\in L$, with $c\in C$ and $y\in P$, choose an integer $k$ congruent to $1$ modulo the order of $c$ and to $0$ modulo the order of $y$. Coprimality makes this possible, including the case where one order is $1$. Then $(cy)^k=c\in L$, so $y=c^{-1}(cy)\in L$ as well. Consequently $L=(L\cap C)\times(L\cap P)$ and is $p$-elementary at the same prime. The archive proves nilpotence through the central subgroup $C$ and the $p$-group quotient. It uses the power argument to show subgroup closure. [Lean, read] [Declaration map](../sources/brauer-assembly-source-map.md#elementary-subgroups-and-multiplication)

## Lemma 4. Multiplication preserves the integer span

**[Expository]** Suppose $\mathcal E$ is closed under taking subgroups and all irreducibles of each $H\in\mathcal E$ are monomial as characters of $H$. If $\chi$ is an ordinary character of $G$ and $f\in S_{\mathcal E}(G)$, then $\chi f\in S_{\mathcal E}(G)$.

**Proof.** For a generator $\operatorname{Ind}_H^G\lambda$, the fixed-coset formula gives
$$
\chi\,\operatorname{Ind}_H^G\lambda
=\operatorname{Ind}_H^G\bigl(\chi|_H\,\lambda\bigr).
$$
For each fixed coset of $g$ the product inside the trace has a factor $\chi(x^{-1}gx)=\chi(g)$, which can be pulled out. Now $\chi|_H\,\lambda$ is the character of the restricted representation tensored with the line of $\lambda$. Decompose it as $\sum_j n_j\psi_j$ with irreducible $\psi_j$ and multiplicities $n_j\in\mathbb Z_{\ge 0}$. Write $\psi_j=\operatorname{Ind}_{L_j}^H\mu_j$ by the hypothesis on $H$. Transitivity gives
$$
\operatorname{Ind}_H^G\bigl(\chi|_H\,\lambda\bigr)
=\sum_j n_j\operatorname{Ind}_{L_j}^G\mu_j.
$$
Every $L_j$ belongs to $\mathcal E$ by subgroup closure. Pointwise multiplication distributes over finite integral linear combinations, so the result holds for $f$. By integer linearity in $\chi$, it also holds for virtual characters. In particular $S(G)$ and $S_p(G)$ are ideals in $R(G)$. $\square$

## Theorem 5. Assembling the unit from prime-to-$p$ multiples

**[Expository]** Suppose that for every prime $p$ there is an integer $m_p$ with $p\nmid m_p$ and $m_p1_G\in S(G)$. Then $1_G\in S(G)$ and every ordinary character of $G$ belongs to $S(G)$.

**Proof.** Let $I=\{n\in\mathbb Z:n1_G\in S(G)\}$. It is an ideal of $\mathbb Z$ by additivity and integer scalar multiplication. It contains a nonzero integer, for example $m_2$, and therefore has a least positive member $d$. For $n\in I$, divide $n$ by $d$ with remainder $0\le r<d$. The remainder lies in $I$, so minimality forces $r=0$. This proves $I=d\mathbb Z$. If $d>1$, some prime $p$ divides $d$. Then every member of $I$, including $m_p$, is divisible by $p$, a contradiction. It follows that $d=1$.

This argument gives a finite assembly. Start with a nonzero positive multiple $m$ in $I$ and choose $m_p$ for the finitely many primes dividing $m$. The gcd of $m$ and these $m_p$ is $1$. Repeated Bézout identities write $1$ as a finite integer combination of them, including the case $m=1$. Substitution gives the integral expansion of $1_G$. Lemma 4 now places $\chi\cdot1_G=\chi$ in the same span. $\square$

### The prime-local input in the archive

**[Lean]** In `GroundTheory.LocalField.exists_smul_one_mem_spanZ`, fix a finite group $G$, a natural prime $p$ (the typeclass `Fact p.Prime`), and $\zeta\in\mathbb C$ of multiplicative order $|G|$ (the hypothesis `IsPrimitiveRoot ζ (Nat.card G)`). Assume that for **every** $p$-elementary $H\le G$ and every irreducible complex character $\psi$ of $H$, there exist $L\le H$ and $\mu:L\to\mathbb C^\times$ with $\psi=\operatorname{Ind}_L^H\mu$. The conclusion is
$$
\exists m\in\mathbb N,\qquad p\nmid m
   \quad\text{and}\quad (m:\mathbb Z)\,1_G\in S_p(G).
$$
The corollary to Theorem 3 supplies the monomiality hypothesis. The archive chooses the complex exponential primitive root, invokes the prime-local theorem, and uses $S_p(G)\subseteq S(G)$ in `one_mem_spanZ_of_mono`. Its comap under $n\mapsto n1_G$ is the ideal $I$ in Theorem 5. The proof takes a principal generator, excludes every prime divisor of its absolute value, then handles the two signs of the generator. The actual final call `mem_spanZ_of_mono` multiplies `one_mem_spanZ_of_mono` by the ordinary character using `mul_mem_spanZ`. [Lean, read] [Declaration map](../sources/brauer-assembly-source-map.md#prime-local-supply-and-assembly)

The prime-local statement and its immediate proof body were read. The body takes $m=|G|/p^{v_p(|G|)}$, uses the function `brauerFun` with integer values prime to $p$, and raises it to the Euler totient of $p^{v_p(|G|)}$ to make its values $1$ modulo that prime power. It uses a cyclotomic-coefficient span and then descends to the integer span by integral character pairings. The entry point and the named dependencies in this step are recorded in the declaration map. The textbook proof of Theorem 5 takes the prime-local existence assertion as an input. The archive also has a parallel induced-unit argument with different subgroup and coefficient bookkeeping for [the Green virtual-character test](13-greens-theorem-and-the-literature-layer.md#1345-why-lifted-power-sums-are-virtual-characters).

## Remarks

**Where the nilpotence hypothesis matters.** Take $G=A_5$ acting on five letters. The sum-zero subspace of dimension four in the permutation space has trace equal to the number of fixed letters minus one. The counts are as follows. The identity contributes trace $4$. The $15$ double transpositions fix one letter and give $0$, the $20$ three-cycles fix two and give $1$, and the $24$ five-cycles fix none and give $-1$ on both five-cycle classes. These counts follow respectively by choosing the fixed letter and a pairing of the other four, choosing a triple and one of its two orientations, and ordering a cycle starting with a fixed first letter. The squared character norm is
$$
(4^2+15\cdot 0^2+20\cdot 1^2+24\cdot(-1)^2)/60=1.
$$
It is therefore irreducible. If it were induced from a line its inducing subgroup would have index $4$ and order $15$. In a group of order $15$, the Sylow counts force both Sylow subgroups to be normal: $n_5\mid 3$, $n_5\equiv1\bmod 5$, and $n_3\mid5$, $n_3\equiv1\bmod 3$. The two normal subgroups centralize each other because their commutators lie in their trivial intersection. Their product contains an element of order $15$. The listed cycle types exclude such an element in $A_5$. There is no subgroup of order $15$, so this irreducible is nonmonomial. The normal-subgroup step of Lemma 1 is the point in the proof that used nilpotence. The example also explains the role of a virtual combination: writing a nonmonomial irreducible as a sum of monomial characters with nonnegative integer coefficients would contradict irreducibility.

**What changed from Artin induction.** The previous chapter uses a basis of trivial characters induced from cyclic subgroups for a rational-valued class-function space with generator invariance. It identifies the rational coordinates and a uniform denominator. The broader complex-character Artin statement permits nontrivial characters of cyclic subgroups and still uses rational coefficients. Here the generators come from arbitrary linear characters of elementary subgroups. The conditional assembly gives integer coefficients for arbitrary complex characters, and it gives a spanning statement. The two hand calculations show why both the inducing character and the coefficient ring matter. [Artin cyclic induction companion](13-artin-cyclic-induction.md) · [Serre, *Linear Representations of Finite Groups*, §9.2 and §10.5](https://math.mcgill.ca/darmon/courses/23-24/algebra4/Serre.pdf)

**Why the Artin conductor uses this identity.** For local fields in a finite Galois extension $L/K$, take $G=\operatorname{Gal}(L/K)$ and $M=L^H$ for an inducing subgroup $H$. The archive identifies $H$ with $\operatorname{Gal}(L/M)$ and evaluates the conductor on $\operatorname{Ind}_H^G\lambda$. The resulting induction formula for a line is
$$
a_{L/K}(\operatorname{Ind}_H^G\lambda)
=f(M/K)\bigl(d(M/K)+a_{L/M}(\lambda)\bigr),
$$
where $f(M/K)$ is the residue degree and $d(M/K)$ the different exponent. The one-dimensional theorem supplies $a_{L/M}(\lambda)\in\mathbb Z_{\ge 0}$. Then the conductor pairing is additive and integer-linear in the character. The integral span therefore gives an integer conductor for any ordinary character. Its nonnegativity comes separately from the fixed-space codimension formula. The actual call is `ArtinConductorBrauer.lean:181–187`; the local value is used for the global Artin conductor exponent in `GroundTheory/GlobalFields/Artin/Conductor.lean:125–135`. The existing conductor companion explains the fixed-field discriminant case. Serre gives the classical general reduction in *Local Fields*, Ch. VI, §2, printed p. 102. [Artin conductors and discriminants](11-artin-conductor-discriminant.md) · [Declaration map](../sources/brauer-assembly-source-map.md#conductor-consumers)

**Reading scope.** The hand proofs and examples are classical exposition. The pinned source record gives [Lean, read] for the listed local bodies and [Lean] for named inputs beyond the stated reading depth. Fresh kernel replay, an independent mathematical audit, and declaration-level reachability from `Main` are [Open] for this delivery. [Sources](../sources/SOURCES.md#ch13-brauer-assembly-sources)
