# 15.4.3.19 Why the abstract reciprocity map is multiplicative {#abstract-reciprocity-multiplicativity}

[§15.4.3.20](15-profinite-integer-division.md#profinite-integer-division-and-relative-degree) proves the compatible-coordinate division underlying the relative degree and positive-power cancellation used below.

The Sylow isomorphism and the transfer square use the same group homomorphism from a finite quotient to a norm quotient. Its formula starts with a positive-degree Frobenius lift and a prime in an auxiliary fixed group. Two lifts and their product generally have three different auxiliary groups. To multiply their classes, one needs to identify the ratio of the three norms as a norm from the **original** lower group.

For a first example, take the unramified cubic extension of $\mathbb F_3((z))$. Arithmetic Frobenius $F$ fixes $z$. For $F^2,F,F^3$, choose the auxiliary primes $z,-z,z$ in degrees $2,1,3$. Their norms to the base are $z^2,-z,z^3$. The ratio of the product of the first two to the third is $-1=N_{\mathbb F_{27}((z))/\mathbb F_3((z))}(-1)$. The norm classes multiply even though the chosen elements of the base field differ. We will construct the counterpart of this norm witness for arbitrary lifts, including when the quotient of the acting group is nonabelian.

## Datum, lifts and the norm quotient

**Definitions.** [Lean, read] Let $G$ be a compact, totally disconnected topological group and let $A$ be a commutative multiplicative group with a $G$-action by group automorphisms. Assume `IsDiscreteModule G A`, meaning that each element has open stabilizer. For a subgroup $U$, write $A^U$ for its fixed group. For finite-index $V\le U$, define
$$
N_{U,V}(a)=\prod_{uV\in U/V}u\cdot a,\qquad a\in A^V .
$$
The index set consists of left cosets. Changing a representative preserves its factor, and left multiplication permutes the factors, so the result lies in $A^U$. In a tower $W\le V\le U$, multiplying representatives for the two quotients lists each coset in $U/W$ once. This gives $N_{U,V}N_{V,W}=N_{U,W}$.

Retain the entire `ClassFieldData` $D$. We write degree and valuation additively, using $\widehat{\mathbb Z}$ for Lean's `Multiplicative ℤ̂`. The datum consists of a continuous surjective $d:G\to\widehat{\mathbb Z}$ and a homomorphism $v:A^G\to\widehat{\mathbb Z}$. Its image contains $\mathbb Z$, and for every positive $m$ and $a\in A^G$ there are $j\in\mathbb Z$ and $b\in A^G$ with $v(a)=j+m v(b)$. For each open $U$, put $f_U=[\widehat{\mathbb Z}:d(U)]$. The image of $vN_{G,U}$ is $f_U v(A^G)$. In particular, the normalized valuation $v_U$ satisfies $f_U v_U(a)=v(N_{G,U}a)$ and has image $v(A^G)$. Multiplication by a positive integer is injective on $\widehat{\mathbb Z}$. Thus $v_U$ is a homomorphism with a well-defined valuation-one class of elements, called primes, and valuation-zero subgroup, called units.

Retain `ClassFieldAxiom G A` for every open normal pair $V\triangleleft U$ with $V\le U$ and $U/V$ cyclic. Put
$$
T_{U,V}=A^U/N_{U,V}(A^V),\qquad
I_{U,V}=\langle (u\cdot a)/a : u\in U,\ a\in A^V\rangle .
$$
The two assertions are $\operatorname{Nat.card}(T_{U,V})=[U:V]$ and $\operatorname{Nat.card}(\ker N_{U,V}/I_{U,V})=1$. The augmentation subgroup lies in the norm kernel by invariance of the product under the action. Both positive cardinalities here imply finiteness. These axioms concern all eligible pairs, so they can be used on auxiliary pairs as well as input pairs.

Fix open $L\triangleleft K$, with $L\le K$, and write $I=\ker d$, $J=L\cap I$, $B=K\cap I$, $T=T_{K,L}$. The finite group $K/L$ can be nonabelian. A `FrobeniusLift K` is $(\sigma,n)$ with $\sigma\in K$, $n\in\mathbb N_{>0}$, and $d(\sigma)=nf_K$. The product of $s=(\sigma,n)$ and $t=(\tau,m)$ is $(\sigma\tau,n+m)$. Its auxiliary open subgroup is defined in the same way as for any lift $s$:
$$
S_s=\overline{\langle\sigma\rangle J},\qquad S_s\le K,\qquad
S_s\cap I=J,\qquad d(S_s)=nf_K\widehat{\mathbb Z}.
$$
Normality makes $J$ stable under $K$. To see why the closure has the stated kernel, choose an open normal $U\subseteq L$ in $G$ and let $h$ be the order of $\sigma$ modulo $U$. If $y$ in the closure has degree zero, approximate $y$ by $\sigma^k j$ in the neighborhood $y(U\cap d^{-1}(hnf_K\widehat{\mathbb Z}))$. Its degree forces $h\mid k$, so $\sigma^k\in U$ and $y\in L\cap I$. The degree image is closed by compactness and is the closure of the integer multiples of $nf_K$. It is open, and $J$ has finite index in $B$, so $S_s$ is closed of finite index in $K$, hence open. Discreteness also gives the fixed-group test $y\in A^{S_s}$ exactly when $y\in A^J$ and $\sigma\cdot y=y$: the stabilizer, being an open subgroup, is closed.

In additive notation the two valuation identities are
$$
v_U(N_{U,V}a)=[d(U):d(V)]v_V(a),\qquad
v_V(a)=[U\cap I:V\cap I]v_U(a)\quad(a\in A^U).
$$
The first follows from norm transitivity and cancellation of $f_U$. For the second, $N_{U,V}a=a^{[U:V]}$ and $[U:V]=[d(U):d(V)][U\cap I:V\cap I]$. Consequently the valuations belonging to two auxiliary subgroups agree on their common fixed elements. Restrict both to the intersection of the subgroups, where the two relative inertia-kernel indices are one.

**Theorem (multiplicativity and descent).** [Lean, read] For every datum, action and open normal pair as above, set
$$
R(s)=[N_{K,S_s}(\pi_s)]\in T,\qquad v_{S_s}(\pi_s)=1 .
$$
This is the archive's `D.recFrob L hLK s`. For every two positive-degree lifts in $K$,
$$
R(s\,t)=R(s)R(t).
$$
Every class in $K/L$ has a positive-degree lift, and its value $R(s)$ is independent of the lift. These values define the unique homomorphism $r_{K,L}:K/L\to T$ with the displayed representative formula. Precomposing with $K\to K/L$ gives `recHom`, and the descended map is `reciprocity`.

The prime independence used here is the one in the transfer section. For primes in the same auxiliary group, the ratio has valuation zero, and its norm to $K$ lies in $N_{K,L}(A^L)$. The relevant group is $L\cap S_s$, which contains $S_s\cap I$ and so gives an unramified step below $S_s$. Surjectivity of its unit norm and norm transitivity give the assertion. This is the scope of `norm_mem_range_of_mem_units` and `mk_norm_eq_recFrob`. Lift independence modulo $L$ uses the multiplication proved below.

## Degree one and the three auxiliary primes

**Lemma (norms along the degree blocks).** Let $\phi\in K$ have degree $f_K$ and set $N_I=N_{B,J}$. If $v$ is a lift of degree $m>0$, then on $A^{S_v}$,
$$
N_{K,S_v}(y)=\prod_{i=0}^{m-1}\phi^i\cdot N_I(y).
$$
Indeed the coset bijection is $(i,bJ)\mapsto\phi^i bS_v$ for $0\le i<m$. For $k\in K$, recover $i$ as the residue of $d(k)/f_K$ modulo $m$. Choose $u\in S_v$ of degree $d(k)-if_K$ and take $b=\phi^{-i}ku^{-1}\in B$. Another $u$ gives the same $bJ$. Conversely equal cosets have the same residue, then $b^{-1}b'\in B\cap S_v=J$. This proves the formula by reindexing the product. Since $K$ normalizes $B$ and $J$, $N_I$ is $K$-equivariant by conjugating its coset representatives.

**Proof of the degree-one case.** Write $s=(\sigma,n)$, $t=(\phi,1)$, $u=(\sigma\phi,n+1)$ and choose $\pi_1,\pi_2,\pi_3$ of valuation one in $A^{S_s},A^{S_t},A^{S_u}$, respectively. Put
$$
P_1=\prod_{i=0}^{n-1}\phi^i\cdot\pi_1,\qquad
P_3=\prod_{i=0}^{n}\phi^i\cdot\pi_3,\qquad
x=\frac{P_1(\phi^n\cdot\pi_2)}{P_3},\qquad a=\frac{\pi_1}{\pi_3}.
$$
All factors are in $A^J$. Write $N_1,N_2,N_3$ for the three auxiliary norms to $K$. By the degree-block formula and equivariance, $N_1=N_I(P_1)$ and $N_3=N_I(P_3)$. The single block gives $N_2=N_I(\pi_2)$, and $N_2\in A^K$, so $N_I(\phi^n\cdot\pi_2)=N_2$. Thus in $A$,
$$
N_I(x)=N_1N_2/N_3=:M\in A^K,\qquad v_K(M)=n+1-(n+1)=0.
$$
Valuation zero alone need not make $M$ a norm from $L$ in a ramified situation. The next steps produce that norm.

**One open group for the comparison.** [§15.4.3.21](15-discrete-action-common-normal-level.md#discrete-action-common-normal-level) explains the simultaneous fixedness and the quotient used to choose the power. The intersection of $L$ with the three prime stabilizers is an open neighborhood of the identity. Choose an open normal subgroup $U$ of $G$ inside it. If $D_0=\operatorname{ord}_{G/U}(\phi)$ then $D_0>0$ and $\psi=\phi^{D_0}$ belongs to $L$ and fixes all three primes. Set $g=[K:L]>0$, $P=S_{(\psi,D_0)}$ and $P'=S_{(\psi^g,gD_0)}$, both for the original $L\le K$. The power $\psi$ fixes every $\phi^i$-translate of the primes. The fixed-group test puts the three primes, $x$ and $a$ in $A^P$. The valuation comparison gives $v_P(a)=1-1=0$. The degree-block formula for $P$ gives $N_{K,P}x=M^{D_0}$, since every $\phi^i$ fixes $M$. The norm valuation identity now gives $D_0v_P(x)=0$, hence $v_P(x)=0$.

**The ordered identity.** Put $\delta=\phi^n\sigma^{-1}\in B$. Since $\sigma$ fixes $\pi_1$ and $\sigma\phi$ fixes $\pi_3$, we have $\delta\cdot\pi_1=\phi^n\cdot\pi_1$ and $\delta\cdot\pi_3=\phi^{n+1}\cdot\pi_3$. Since $\phi$ fixes $\pi_2$, that factor cancels in $(\phi\cdot x)/x$. In each consecutive product $\prod_{i=0}^{k-1}\phi^i\cdot y$, division of its $\phi$-translate by the product leaves $(\phi^k\cdot y)/y$. Applying this to $P_1$ and $P_3$ gives
$$
\frac{\phi\cdot x}{x}
=\frac{(\phi^n\cdot\pi_1)/\pi_1}{(\phi^{n+1}\cdot\pi_3)/\pi_3}
=\frac{\delta\cdot a}{a}.
$$

**The key norm step.** [Lean, read] We expand `exists_norm_eq_norm_inf_ker` here. The groups satisfy $P'\le P\le L$, and $P'\cap I=P\cap I=J$. In particular $P'$ contains $P\cap I$. The degree map identifies $P/P'$ with the cyclic group of order $g$, with representatives $\psi^i$ for $0\le i<g$. Indeed degree identifies the quotient with $d(P)/d(P')$ because the kernels agree. The two cyclic class-field inputs enter on this pair as follows.

- **Tate zero supplies both norm preimages.** Reduction of $v_P$ modulo $g$ gives a surjective map $T_{P,P'}\to\mathbb Z/g\mathbb Z$. The norm valuation formula makes it well defined and the valuation image contains all integers. The cardinality axiom makes this map bijective. Any unit in $A^P$ is therefore a norm from $A^{P'}$, and its norm preimage has valuation zero by the same valuation identity. Apply this to obtain units $X,C\in A^{P'}$ with $N_{P,P'}X=x$, $N_{P,P'}C=a$. This is `units_eq_map_norm`.
- **Tate negative one supplies the coboundary.** First, $\phi$ and $\delta$ act on $A^{P'}$. They preserve $A^J$. The powers of $\psi$ commute with $\phi$ in $K$, and with $\delta$ on $A^J$: for $i\in\mathbb Z$, the commutator $\delta^{-1}\psi^{-i}\delta\psi^i$ belongs to $L\cap I$. This follows from $\psi\in L$, normality of $L$ and the degree map. The fixed-group test for $\psi^g$ proves stability of $A^{P'}$. In the norm product over $\psi^i$, the same commutations give
$$
y=\frac{(\phi\cdot X)/X}{(\delta\cdot C)/C}\in A^{P'},\qquad
N_{P,P'}y=\frac{(\phi\cdot x)/x}{(\delta\cdot a)/a}=1.
$$
The second axiom puts $y$ in the augmentation subgroup. Since $\psi$ generates $P/P'$, the augmentation is the image of the homomorphism $b\mapsto(\psi\cdot b)/b$: each generator from a power of $\psi$ telescopes to a value of this homomorphism, and every such value is a generator. A preimage $b$ can be made a unit by dividing by an element of $A^P$ with the same $v_{P'}$-value. The valuation images coincide and restriction has inertia-kernel index one. This is `exists_units_eq_smul_div`. We obtain $y=(\psi\cdot b)/b$, with $b\in A^{P'}$.

Now put
$$
C_b=\prod_{j=0}^{D_0-1}\phi^j\cdot b,\qquad X'=X/C_b,\qquad w=N_I(X').
$$
The telescoping formula gives $(\phi\cdot C_b)/C_b=(\psi\cdot b)/b$, so $(\phi\cdot X')/X'=(\delta\cdot C)/C$. Since $\delta\in B$, the inertia norm of this last ratio is one. By equivariance $\phi\cdot w=w$, and $w$ is already fixed by $B$. It follows that $w\in A^K$. In detail, the open subgroup $K\cap\operatorname{Stab}(w)$ contains $B$ and $\phi$. Its quotient in $K$ is identified by degree with a quotient of $f_K\widehat{\mathbb Z}$, and the image of $\phi$ topologically generates $f_K\widehat{\mathbb Z}$. Thus the closed subgroup is all of $K$.

The norm witness in $A^L$ is
$$
e=w\,N_{L,P'}b .
$$
Because $w\in A^K$ and the norms are transitive, $N_{K,L}e=w^g N_{K,P'}b$. To verify that this is $N_I(x)$, expand $x=N_{P,P'}X=\prod_{i=0}^{g-1}\psi^i\cdot(X'C_b)$. Taking $N_I$ gives
$$
N_I(x)=w^g\prod_{i=0}^{g-1}\prod_{j=0}^{D_0-1}
            \phi^{D_0i+j}\cdot N_I(b)
       =w^gN_{K,P'}b .
$$
The indices $D_0i+j$ run once from $0$ through $gD_0-1$. The last equality is the degree-block norm for $P'$. Hence $N_1N_2/N_3=N_{K,L}e$ in $A^K$. The quotient identifies $[N_3]$ with $[N_1][N_2]$. Equivalently, any equality of these classes gives a preimage of their ratio by the definition of the quotient. The proof supplies one without requiring the ratio itself to be one.

## All positive degrees and passage to the finite group

**Proof of the general case.** Choose one $\phi_0\in K$ of degree $f_K$ using the surjective relative degree $d/f_K$, and denote its degree-one lift by $p$. Induct on the positive degree $m$ of the **second** lift, with the assertion quantified over both lifts. When $m=1$, use that second lift itself in the degree-one proof. For $m\ge2$, write $t=(\tau,m)$ and take $t'=(\tau\phi_0^{-1},m-1)$. This is a lift because $m-1>0$ and its degree is $(m-1)f_K$. The product $t'p$ has element $\tau$, and $(st')p$ has element $\sigma\tau$. The auxiliary group, and therefore $R$, depends on the element of the lift. In this order,
$$
R(st)=R((st')p)=R(st')R(p)=R(s)R(t')R(p)=R(s)R(t'p)=R(s)R(t).
$$
Both rightmost degree-one factors are the same $p$. Only associativity is used to cancel $\phi_0^{-1}\phi_0$ in $K$.

**Proof of descent and recovery.** For any $k\in K$, write $d(k)=f_Kw$, $w\in\widehat{\mathbb Z}$, and put $f=[d(K):d(L)]>0$. If $j$ is the least nonnegative residue of $w$ modulo $f$, then $m=j+f>0$. The degree $f_K(m-w)$ lies in $d(L)$, so choose $\rho\in L$ of that degree. Then $(k\rho,m)$ is a lift of $kL$. This also works at the identity, where the construction uses degree $f$.

For the same-coset comparison, the old norm-transitivity fact `recFrob_eq_one_of_mem` says that a positive lift in $L$ has value one: its auxiliary subgroup is contained in $L$. If $s=(\sigma,n)$ and $t=(\tau,m)$ lift the same coset and $n=m$, then $\sigma^{-1}\tau\in J$ and the two generated closed subgroups coincide. If $m>n$, the element $\sigma^{-1}\tau\in L$ has degree $(m-n)f_K$, so it is a positive lift $v_0$. Its value is one, and the multiplication just proved gives $R(t)=R(sv_0)=R(s)$. If $n>m$, exchange the roles. This recovers `recFrob_eq_of_mem` at precisely the scope used by the transfer section.

Choose a lift $\ell(k)$ of every $kL$ and set $h(k)=R(\ell(k))$. The lift $\ell(k_1k_2)$ and the product $\ell(k_1)\ell(k_2)$ lie in the same coset. Multiplicativity and same-coset independence give $h(k_1k_2)=h(k_1)h(k_2)$, with $h(1)=1$ from the fact for lifts in $L$. The entire subgroup $L$ lies in the kernel. Thus $h$ is `recHom` and descends through $K\to K/L$ by `QuotientGroup.lift`. Evaluating on the image of **any** original positive lift recovers $R(s)$ by same-coset independence, and then evaluating with any auxiliary prime recovers $[N_{K,S_s}(\pi_s)]$ by prime independence. Surjectivity of $K\to K/L$ and the explicit lift construction prove uniqueness and exhaust the inputs. This is the same map as `reciprocity_mk_eq_norm` and requires no representative in $A^K$ that is compatible with all products.

<a id="reciprocity-multiplicativity-hand-calculations"></a>

## Two unramified hand calculations

[Expository] Work over $F=\mathbb F_3((z))$. Inside one separable closure write $E_j=\mathbb F_{3^j}((z))$ and $U_j=\operatorname{Gal}(F^{\mathrm{sep}}/E_j)=d^{-1}(j\widehat{\mathbb Z})$. Use $K=U_1$, $L=U_d$ for the extension of degree $d$, and the archived local class-field datum on the multiplicative group of the separable closure. In this example the integer subscript $d$ denotes the extension degree. Let $\phi$ lift arithmetic Frobenius on the coefficients. Its $j$th power has degree $j$, and the associated subgroup is $U_j$ because $J=I$ and its degree image is $j\widehat{\mathbb Z}$. The fixed-group and norm dictionary identifies $A^{U_j}$ with $E_j^\times$ and $N_{K,U_j}$ with the field norm. Thus for any base element $z\eta$ with $\eta$ a unit, using it as a prime in $E_j$ gives the product of $j$ equal factors, $(z\eta)^j$.

The unit norm is onto for each unramified pair and $N_{E_d/F}(z)=z^d$. Therefore the original quotient $F^\times/N_{E_d/F}(E_d^\times)$ has coordinate $v_F\bmod d$. This identification goes both ways: a norm has valuation divisible by $d$, and $z^{dk}u$ is $N_{E_d/F}(z^k\widetilde u)$ for a unit preimage $\widetilde u$ of $u$. The inverse coordinate sends $j\bmod d$ to $[z^j]$, and the inverse of reciprocity in these examples sends it to $\bar\phi^j$. Auxiliary groups are subgroups of the absolute group, so the auxiliary fields can lie outside the fixed $E_d$. [Milne v4.03, III Proposition 1.2, printed p. 98](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=107)

**Cubic extension.** Use $d=3$, $\epsilon=-1$, and primes $\pi^{(1)}=-z$ and $\pi^{(j)}=z$ for $j\ge2$. Here $\eta=\epsilon^3=-1=N_{E_3/F}(\epsilon)$. The bar denotes the image in $U_1/U_3$.

| Lift | Auxiliary field | Chosen prime | Norm to $F$ | Quotient coordinate |
|---|---|---|---|---:|
| $\phi$ | $E_1$ | $-z$ | $-z$ | 1 |
| $\phi^2$ | $E_2$ | $z$ | $z^2$ | 2 |
| $\phi^3$ | $E_3$ | $z$ | $z^3$ | 0 |
| $\phi^4$ | $E_4$ | $z$ | $z^4$ | 1 |
| $\phi^5$ | $E_5$ | $z$ | $z^5$ | 2 |
| $\phi^6$ | $E_6$ | $z$ | $z^6$ | 0 |

Take $s=\phi^2$, $t=\phi^4$. The descent in the induction is $\phi^4\mapsto\phi^3\mapsto\phi^2\mapsto\phi$, each time multiplying by $\phi^{-1}$ on the right. The base has degrees $(2,1)$ and product $\phi^3$. At each successor step we append $\phi$ on the right to both the previous product lift and the previous right lift.

| Right degree $m$ | Left product $s\phi^m$ | Left coordinate | Right product of classes $R(s)R(\phi^m)$ |
|---:|---|---:|---|
| 1 | $\phi^2\phi=\phi^3$ | 0 | $2+1=0\bmod 3$ |
| 2 | $\phi^3\phi=\phi^4$ | 1 | $2+2=1\bmod 3$ |
| 3 | $\phi^4\phi=\phi^5$ | 2 | $2+0=2\bmod 3$ |
| 4 | $\phi^5\phi=\phi^6$ | 0 | $2+1=0\bmod 3$ |

Here is the actual degree-one norm ratio for every appended pair, including the right side of the induction. For $\phi^n,\phi$, $n\ge2$, the raw norm product is $z^n(-z)=-z^{n+1}$, the product lift has norm $z^{n+1}$, and the ratio is $-1=N_{E_3/F}(-1)$. For $n=1$ the ratio is $(-z)^2/z^2=1=N_{E_3/F}(1)$. This covers left exponents $2,3,4,5$ and right exponents $1,2,3$. The final product has raw equality $z^2z^4=z^6$, while intermediate degree-one steps can have unequal representatives. For instance $\phi$ and $\phi^4$ both represent $\bar\phi$, with raw ratio $z^4/(-z)=-z^3=N_{E_3/F}(-z)$.

**Quartic extension.** Use $d=4$, $\epsilon=1+z$ and $\eta=\epsilon^4=1+z+z^3+z^4$ in characteristic three. Its norm witness is $N_{E_4/F}(\epsilon)=\eta$. Choose $\pi^{(1)}=z\eta$ and $\pi^{(j)}=z$ for $j\ge2$.

| Lift | Auxiliary field | Chosen prime | Norm to $F$ | Quotient coordinate |
|---|---|---|---|---:|
| $\phi$ | $E_1$ | $z\eta$ | $z\eta$ | 1 |
| $\phi^2$ | $E_2$ | $z$ | $z^2$ | 2 |
| $\phi^3$ | $E_3$ | $z$ | $z^3$ | 3 |
| $\phi^4$ | $E_4$ | $z$ | $z^4$ | 0 |
| $\phi^5$ | $E_5$ | $z$ | $z^5$ | 1 |
| $\phi^6$ | $E_6$ | $z$ | $z^6$ | 2 |
| $\phi^7$ | $E_7$ | $z$ | $z^7$ | 3 |
| $\phi^8$ | $E_8$ | $z$ | $z^8$ | 0 |

Take $s=\phi^3$, $t=\phi^5$. Peel on the right in degrees $5,4,3,2$ to reach the base $(3,1)$, then append $\phi$ successively on both sides.

| Right degree $m$ | Left product $s\phi^m$ | Left coordinate | Right product of classes $R(s)R(\phi^m)$ |
|---:|---|---:|---|
| 1 | $\phi^3\phi=\phi^4$ | 0 | $3+1=0\bmod 4$ |
| 2 | $\phi^4\phi=\phi^5$ | 1 | $3+2=1\bmod 4$ |
| 3 | $\phi^5\phi=\phi^6$ | 2 | $3+3=2\bmod 4$ |
| 4 | $\phi^6\phi=\phi^7$ | 3 | $3+0=3\bmod 4$ |
| 5 | $\phi^7\phi=\phi^8$ | 0 | $3+1=0\bmod 4$ |

For $n\ge2$ the raw norm product for $\phi^n,\phi$ is $z^{n+1}\eta$, and the product lift has raw norm $z^{n+1}$. The ratio is $\eta=N_{E_4/F}(\epsilon)$. For $n=1$ the ratio is $\eta^2=N_{E_4/F}(\epsilon^2)$. These are all comparisons with exponents $3,4,5,6,7$ on the left and $1,2,3,4$ on the right. The final raw norms multiply as $z^3z^5=z^8$. The positive lifts $\phi$ and $\phi^5$ of $\bar\phi$ give raw ratio $z^5/(z\eta)=N_{E_4/F}(z/\epsilon)$.

**The key step evaluated in both towers.** One may take $U=L$, $D_0=d$, $P=L=U_d$, $P'=U_{d^2}$. Every chosen prime is in $F$, $\delta=1$ for $s=\phi^n$, and $B=J=I$, so $N_I$ is the identity. For $n\ge2$, the two consecutive products are $z^n$ and $z^{n+1}$. Thus $x=\eta$, $a=1$, and we take $X=\epsilon$, $C=1$. For $n=1$ the products are $z\eta$ and $z^2$, giving $x=\eta^2$, $a=\eta$, and we take $X=\epsilon^2$, $C=\epsilon$. These give the needed norms since $N_{E_{d^2}/E_d}$ is the $d$th power on base elements. All these choices have valuation zero and are fixed by $\phi$. In both cases $y=b=C_b=1$, $w=X$, and the witness $e$ in $E_d^\times$ is $X$. Its norm is the ratio shown for each induction step. This also computes the positive identity lifts $\phi^3$ and $\phi^4$ in their respective towers.

## Order, abelianization and exact hypothesis tests

**A nonabelian local quotient.** [Expository] Let $F_0=\mathbb F_5((z))$ and $E=\mathbb F_{25}((\alpha))$ with $\alpha^3=z$. A primitive cube root $\zeta$ belongs to $\mathbb F_{25}$ because $3\mid 24$. The extension has degree six: the constant extension has degree two and $X^3-z$ is Eisenstein over it. The automorphism $c$ sends $\alpha$ to $\zeta\alpha$ and fixes the coefficient field. The automorphism $p$ fixes $\alpha$ and takes fifth powers on the coefficients. They have orders $3,2$ and $pcp^{-1}=c^{-1}$, which follows by applying both sides to $\alpha$ and the coefficients. They give six distinct automorphisms, so $E/F_0$ is Galois and the quotient $K/L$ of absolute groups is $S_3$. Choose a degree-one lift $\phi$ of $p$ by correcting the degree inside $L$, using that $p$ has relative degree $1\bmod 2$. In right-to-left permutation notation identify $c=(123)$ and $p=(23)$.

The commutator $pcp^{-1}c^{-1}=c$ generates the order-three subgroup. The ordered products $pc$ and $cp$ are $(13)$ and $(12)$, respectively. Conjugation by $c$ changes $p$ to $(13)$, and all three transpositions have the same class in $Q^{\mathrm{ab}}\simeq C_2$. This is exactly what an abelian target records. In fact all norms from $E$ have even order since the residue degree is two. The image of the lift $\phi$ is the class of a norm of order one, so $r_{K,L}(p)$ is nontrivial. The cited Sylow result identifies the entire target with $Q^{\mathrm{ab}}$ by this same map. For a noncommuting induction step choose a degree-three lift $\tau$ of $cp$, whose coset has degree $1\bmod 2$. The degree-two lift $\tau\phi^{-1}$ projects to $c$, while left removal gives a lift of $pcp^{-1}=c^{-1}$. Appending $p$ on the right after the wrong removal gives $c^{-1}p\ne cp$. Thus equality up to abelianization cannot justify reordering the elements used to build the auxiliary subgroups.

**The original quotient and raw elements.** In the two unramified examples the original quotient is of multiplicative field elements by norms. Equivalently, only in this unramified calculation, pass to fractional ideals by $a\mapsto(a)$ and divide the infinite cyclic group of fractional ideals of $F$ by the ideal norms. This produces the same residue coordinate because all units are norms and the norm of the prime ideal of $E_d$ is $(z)^d$. The ordinary ideal class group of this discrete valuation ring is trivial. The abstract proof uses the original fixed-group norm quotient throughout. In particular $z^2(-z)\ne z^3$ and $z^3(z\eta)\ne z^4$ as elements even though their respective norm classes coincide.

**Deleting the valuation-one requirement.** Keep the full cubic setup and the lifts $\phi,\phi,\phi^2$. Replace **only** the product prime by $z^2\in E_2^\times$. The first two choices give $(-z)^2=z^2$ of residue $2$, while $N_{E_2/F}(z^2)=z^4$ has residue $1$. This falsifies the representative multiplication statement with this one requirement removed. The ordinary field norm itself continues to be multiplicative.

**Deleting positive degree from the lift.** In the full cubic local setup allow the identity of $K$ with degree zero. Its generated closed subgroup becomes $I$, which has infinite index in $K$ and is not open, since $d(K)=\widehat{\mathbb Z}$. Hence the original auxiliary open subgroup and its finite-index norm to $K$ cannot be constructed from this lift. The identity in $K/L$ does have the legitimate degree-three representative used above.

**Deleting the class-field axiom from the arbitrary-prime formula.** Take the additive profinite group $G=K=\widehat{\mathbb Z}$ with $d$ the identity, $L=2\widehat{\mathbb Z}$, and $A=\langle z\rangle\times\langle b\rangle$ with $b^2=1$, $b\ne1$, and trivial action. Set $v(z^i b^j)=i$ in $\widehat{\mathbb Z}$. All stabilizers are open. The valuation image is $\mathbb Z$, so the integer decomposition in $D$ holds with $i$ itself and the identity element. For the open subgroup $m\widehat{\mathbb Z}$ the norm to $G$ is the $m$th power, so the norm valuation image is $m\mathbb Z=f_{m\widehat{\mathbb Z}}v(A)$. Thus the entire datum and the action conditions hold. At $K/L$, $T=A/A^2$ has order four and the negative Tate group has order two, violating exactly the separate bundled class-field assumption. In degree one the auxiliary subgroup is $K$, and the two primes $z$ and $zb$ have distinct classes because $b\notin A^2$. No choice of $R$ can obey the formula for both. More explicitly, choosing $z$ at auxiliary degrees one and two and $zb$ at degree three gives quotient values $[z],[z^2],[z^3b]$, so the arbitrary-prime multiplication for degrees one and two also fails.

## Connection to the original consumers

[Chapter 15](15-two-proofs-side-by-side.md#abstract-reciprocity-multiplicativity) · [Sylow isomorphism](15-two-proofs-side-by-side.md#abstract-reciprocity-sylow) · [Transfer square](15-two-proofs-side-by-side.md#reciprocity-transfer-naturality) · [Fixed declarations](../sources/SOURCES.md#chapter-15-abstract-reciprocity-multiplicativity)

[Lean, read] The transfer theorem uses the recovered representative formula for one positive lift and for each conjugate-power return. Its product lies in the same Tate quotient at the lower stage. The map there is the factorization of the original `reciprocity` through the abelianization, because the target is commutative. The Sylow proof uses precisely this transfer square for its kernel detection, and uses the same stage homomorphism on the norm side for surjectivity. The inverse maps on the abelianized stages come from the already established Sylow equivalence. At a local field they transport along the fixed-unit equivalence and the field-norm dictionary. See `FunctorialityTransfer.lean:289,294–302`, `Isomorphism.lean:53–91,93–112,216–229` and `LocalReciprocityFinite.lean:49–126`.

[Paper] Milne's *Class Field Theory*, v4.03 (6 August 2020), I Theorem 1.1, printed p. 20, gives the arithmetic Frobenius convention for the local Artin map. III Proposition 1.2, p. 98, gives the unramified unit norm, and III Theorem 3.1 and Lemma 3.2, p. 107, give the local abelianized isomorphism and state the comparison squares in the Artin direction. The group-to-norm formula here uses the inverse convention and follows the fixed A2 production proofs. [Printed p. 20](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=29) · [Printed p. 98](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=107) · [Printed p. 107](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=116)

[Open] Scope of verification: author-level source reading and mathematical reconstruction of the stated abstract theorem. The local arithmetic suppliers, including the full local class-field datum and axiom, enter at their cited interfaces. Independent mathematical review of this section, fixed-version kernel replay and compiled Main-cone reachability are pending.
