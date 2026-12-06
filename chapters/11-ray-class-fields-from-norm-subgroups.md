# Ray class fields from norm subgroups

*Chapter 11 companion. Living draft. The proofs below use the named global class field theorems. The source reading is at the cited declaration boundaries. Independent review and Lean kernel replay are pending.*

## 1. Motivation

The archive's proof of Kronecker–Weber first places a finite abelian extension inside a ray class field. The [Kronecker–Weber companion](11-kronecker-weber.md) already proves the subsequent cyclotomic containment and gives a separate local-to-global proof of Kronecker–Weber. Here the question is what makes the first containment possible, over any number field.

Idèle class norms contain the information needed to answer it. A class field with a small norm subgroup has many distinct Artin classes and can be a large extension. The construction has three steps. The norm subgroup of a finite abelian extension is open. An open subgroup contains the image of a modulus congruence subgroup. Containment of these subgroups then gives the field inclusion in the opposite direction.

## 2. A first example at 5

The ideal $(19)$ of $\mathbb Z$ has two generators, $19$ and $-19$. The first is positive and is $-1\bmod 5$. The second is $1\bmod 5$ and is negative. For the finite modulus $(5)$, the second generator makes $(19)$ a principal ray ideal. If the real place also belongs to the modulus, neither generator qualifies. Thus the same prime represents the identity in one ray class group and a nontrivial class in the other. We will calculate both fields and show why $19$ splits completely in the smaller one.

## 3. Definitions and the two ray quotients

Let $K$ be a number field, $\mathcal O_K$ its ring of integers, and $\Omega$ a chosen algebraic closure of $K$. We compare fields as intermediate fields of $K\subseteq\Omega$. A finite abelian extension here means a finite-dimensional, Galois extension with abelian Galois group. The Lean statements about subfields permit an algebraically closed $K$-field $\Omega$ as ambient field, with the subfields still required to be finite-dimensional.

Write $J_K=\mathbb A_K^\times$ for the idèle group and $q_K:J_K\to C_K=J_K/K^\times$ for its quotient by the diagonal copy of $K^\times$. The finite idèles are the restricted product of $K_v^\times$ with respect to $\mathcal O_v^\times$, where $K_v$ and $\mathcal O_v$ are the completion and its valuation ring at the finite place $v$. In the topology, basic products restrict finitely many coordinates and have $\mathcal O_v^\times$ at the remaining finite places. The infinite components are an ordinary finite product. For a finite extension $L/K$, put
$$
N(L)=N_{L/K}(C_L)\subseteq C_K.
$$
The idèle norm at a place of $K$ multiplies the local norms over that place. The diagonal field norm sends principal idèles to principal idèles, so the norm descends to classes. We use the [idèle norm and its local components](11-the-window-bound-vwin.md#11436-the-idelic-norm-as-a-restricted-product-from-local-norms-to-one-idele) from Chapter 11.

A **modulus** $\mathfrak m=(\mathfrak m_0,S)$ consists of a nonzero integral ideal and a set of real places. Write $\mathfrak m_0=\prod_v\mathfrak p_v^{n_v}$. At a finite place put
$$
U_v(0)=\mathcal O_v^\times,\qquad U_v(n)=1+\mathfrak p_v^n\mathcal O_v\quad(n\ge 1).
$$
At a real place put $U_w(\mathfrak m)=\mathbb R_{>0}$ for $w\in S$ and $\mathbb R^\times$ otherwise. At complex places put $U_w(\mathfrak m)=\mathbb C^\times$. Define
$$
U_{\mathfrak m}=\prod_{v\ {\rm finite}}U_v(n_v)\times\prod_{w\mid\infty}U_w(\mathfrak m),
\qquad H_{\mathfrak m}=q_K(U_{\mathfrak m}).
$$
In the archive these are the idèle congruence subgroup and its image. $H_{\mathfrak m}$ is a subgroup of $C_K$. The **ray class group** is $C_K/H_{\mathfrak m}=J_K/(K^\times U_{\mathfrak m})$. The zero exponent means all finite *units* at that place. Dropping a real place from $S$ allows both signs at its coordinate.

The ideal description uses the group $I_{\mathfrak m}$ of nonzero fractional ideals whose valuations are zero at $v\mid\mathfrak m_0$. Its principal ray subgroup $P_{\mathfrak m}$ consists of $(a)$ for $a\in K^\times$ with $a\in U_v(n_v)$ at those finite places and $w(a)>0$ for $w\in S$. The ideal ray class group is $\mathrm{Cl}_{\mathfrak m}=I_{\mathfrak m}/P_{\mathfrak m}$. In particular, the modulus with $\mathfrak m_0=\mathcal O_K$ and $S=\varnothing$ recovers the ordinary class group by the explicit maps in the [modulus-one companion](11-ray-class-modulus-one.md).

**Lemma 1 (ideal representatives and finite index).** The ideal construction gives an isomorphism $C_K/H_{\mathfrak m}\simeq\mathrm{Cl}_{\mathfrak m}$. This is a finite group. For $v\nmid\mathfrak m_0$, an idèle with a uniformizer at $v$ and $1$ everywhere else represents $[\mathfrak p_v]$.

**Proof.** Use the subgroup $B$ of idèles satisfying the specified finite congruences at $v\mid\mathfrak m_0$ and positivity at $w\in S$. At the other finite places, $B$ allows arbitrary valuations. Given any idèle $x$, weak approximation supplies $a\in K^\times$ such that $ax\in B$. Indeed, impose open conditions on $a$ near $x_v^{-1}$ at the places of the modulus. Their product contains the inverse-coordinate tuple. If the modulus specifies no places, take $a=1$. Hence $B\to J_K/(K^\times U_{\mathfrak m})$ is onto.

Send $b\in B$ to $\prod_v\mathfrak p_v^{\operatorname{ord}_v(b_v)}$. This maps onto $I_{\mathfrak m}$ by choosing uniformizer powers at the finitely many places occurring in an ideal, all outside $\mathfrak m_0$. Its kernel is $U_{\mathfrak m}$. The diagonals in $B$ are exactly the eligible generators of $P_{\mathfrak m}$. More explicitly, if the ideal of $b$ is $(a)$ with $a$ eligible, $a^{-1}b$ has all finite valuations zero and belongs to $B$, hence is in $U_{\mathfrak m}$. Conversely, if $b=au$ with $u\in U_{\mathfrak m}$, then $a\in B$ and the ideal of $b$ is the eligible principal ideal $(a)$. Thus the two maps out of $B$ have the same kernel after passage to the respective quotients. The uniformizer statement follows by taking its ideal.

For finiteness, the image of $I_{\mathfrak m}$ in the ordinary class group is finite. The kernel of the induced map from $\mathrm{Cl}_{\mathfrak m}$ is represented by principal ideals $(a)$ with $a$ a local unit at each $v\mid\mathfrak m_0$. These generators form a group. Take the homomorphism that records their reductions in the finite groups $(\mathcal O_v/\mathfrak p_v^{n_v}\mathcal O_v)^\times$ and signs at $S$. Its kernel consists of the eligible generators. Thus the group of principal classes in $\mathrm{Cl}_{\mathfrak m}$ is a quotient of its finite image. Both the kernel and image of the map to the ordinary class group are finite. $\square$

**Archive reading.** The subgroup $B$ is the archive's **idelesOneMod**, distinct from the **congruenceSubgroup** $U_{\mathfrak m}$. The common-kernel proof is in *IdealRayClass.lean:171–228* and the representative formula in *:230–239*. The archive proves finiteness through the all-real quotient and its known finiteness, then takes the quotient for a smaller set $S$. The finite-index proof in *RayClass.lean:102–116* uses that route. [Source dictionary](../sources/SOURCES.md#ch11-ray-norm-sources)

## 4. Open subgroups contain congruence subgroups

**Lemma 2 (the basis for open subgroups).** Each $H_{\mathfrak m}$ is open. Every open subgroup of $C_K$ contains some $H_{\mathfrak m}$ with $S$ equal to the set of all real places.

**Proof.** At finite places the $U_v(n)$ are open subgroups, and those with $n\ge 1$ form a basis at $1$ by the discrete valuation topology. Their product with unit factors off the finite support of $\mathfrak m_0$ is open in the restricted product. At infinity every allowed group is open. The projection $q_K$ is open since the preimage of $q_K(V)$ for an open $V\subseteq J_K$ is the union of its translates by $K^\times$. Hence $H_{\mathfrak m}$ is open.

Let $D$ be an open subgroup of $J_K$. Pull it back along the inclusion of the finite idèles (with infinite components $1$). In that open neighborhood of the finite identity, choose a basic product. Take a sufficiently deep $U_v(n_v)$ at each of its finitely many restricted places and take $n_v=0$ elsewhere. These depths determine $\mathfrak m_0$. An open subgroup is also closed because its complement is a union of open cosets. Therefore $D$ contains every connected subset through $1$, in particular each positive real and each complex coordinate subgroup. Take all real places into $S$. Multiplying the finite-level subgroup with these infinite factors gives $U_{\mathfrak m}\subseteq D$. For an open subgroup of $C_K$ take its preimage as $D$ and then pass to images.

The cofinality concerns open subgroups. General neighborhoods can impose bounds on the size of archimedean coordinates. For instance the idèlic absolute value descends to a continuous $C_K\to\mathbb R_{>0}$ by the product formula. Every $H_{\mathfrak m}$ contains the image of a positive real scaling at a single archimedean place (a positive scaling in $\mathbb C^\times$ at a complex place). The preimage of $(1/2,2)$ under the absolute value contains none of the $H_{\mathfrak m}$. $\square$

**Archive reading.** *Conductor.lean:111–148* goes through the product of local units inside the finite restricted product. It takes finitely many neighborhood constraints from that product and uses a positive local depth at each. *OpenSubgroup.lean:62–88* packages those depths by a finite prime-power product and multiplies the finite part by the infinite coordinate factors. The positive real factor is connected via the exponential map, and the complex unit group here is the connected group $\mathbb C^\times$. Lines 90–95 pull an open subgroup back by $q_K$ and use the image/preimage subgroup adjunction. Lines 103–106 give openness of the image. [Source dictionary](../sources/SOURCES.md#ch11-ray-norm-sources)

## 5. Reciprocity, construction, and the exact inclusion

We use two classical theorems in idèle class form, with the following normalization and hypotheses.

- **Global Artin reciprocity.** For every finite abelian $E/K$, the Artin map $\operatorname{rec}_{E/K}:C_K\to\mathrm{Gal}(E/K)$ is continuous with discrete target and surjective, with kernel $N(E)$. It commutes with restriction in abelian towers. At a finite place the image of the coordinate unit group is inertia. At an unramified finite place a uniformizer gives arithmetic Frobenius, acting by $t\mapsto t^{|\mathcal O_K/\mathfrak p_v|}$ on the residue field. A single-coordinate idèle maps by the local Artin symbol. At a real place the local map sends $-1$ to complex conjugation, with value $1$ if the place stays real. These local compatibility statements also use local reciprocity. [Milne, *Class Field Theory*, I §§1–2 and V §§3–5](https://www.jmilne.org/math/CourseNotes/CFT.pdf)
- **Global existence, in its norm realization form.** For each open finite-index subgroup $H\le C_K$, there is a finite abelian $E/K$ with $N(E)=H$. Embed $E$ in $\Omega$. Norm groups are invariant under $K$-isomorphism, since such an isomorphism identifies all local components and their norms. The norm-order lemma below gives uniqueness in $\Omega$. [Milne, *Class Field Theory*, V Theorem 5.5](https://www.jmilne.org/math/CourseNotes/CFT.pdf)

**Lemma 3 (openness and norm order).** For a finite abelian $L/K$, $N(L)$ is open and has index $[L:K]$ in $C_K$. If $L_1,L_2$ are finite abelian subextensions of $\Omega/K$, then
$$
L_1\subseteq L_2\quad\Longleftrightarrow\quad N(L_2)\subseteq N(L_1).
$$

**Proof.** The kernel is the preimage of the open singleton $\{1\}$ in the discrete Galois group. The index is the order of that group by surjectivity. If $L_1\subseteq L_2$, the idèle class norm for $L_2/K$ factors through $C_{L_1}$ by the tower law. This gives the inclusion of norm groups.

For the converse, set $M=L_1L_2\subseteq\Omega$. This is finite Galois. Restriction embeds $\mathrm{Gal}(M/K)$ in $\mathrm{Gal}(L_1/K)\times\mathrm{Gal}(L_2/K)$ because the two fields generate $M$. Thus $M/K$ is abelian. Put $G_i=\mathrm{Gal}(M/L_i)$ and $\rho=\operatorname{rec}_{M/K}$. Restriction compatibility and the kernel formula give
$$
N(L_i)=\{c\in C_K:\rho(c)|_{L_i}=1\}=\rho^{-1}(G_i).
$$
If $N(L_2)\subseteq N(L_1)$, choose, for each $\sigma\in G_2$, a class $c$ with $\rho(c)=\sigma$, using surjectivity. Then $c\in N(L_2)\subseteq N(L_1)$, so $\sigma\in G_1$. By finite Galois correspondence $G_2\subseteq G_1$ gives $M^{G_1}=L_1\subseteq M^{G_2}=L_2$. $\square$

**Theorem 4 (ray class field and containment).** Under the two class field inputs above, for each modulus $\mathfrak m$ there is a unique finite abelian $K_{\mathfrak m}\subseteq\Omega$ with
$$
N(K_{\mathfrak m})=H_{\mathfrak m}.
$$
The Artin map induces $\mathrm{Cl}_{\mathfrak m}\simeq\mathrm{Gal}(K_{\mathfrak m}/K)$ and $[K_{\mathfrak m}:K]=|\mathrm{Cl}_{\mathfrak m}|$. For every finite abelian $L/K$ inside $\Omega$ and every modulus $\mathfrak m$ one has
$$
L\subseteq K_{\mathfrak m}
\quad\Longleftrightarrow\quad H_{\mathfrak m}\subseteq N(L)
\quad\Longleftrightarrow\quad \operatorname{rec}_{L/K}(q_K(U_{\mathfrak m}))=\{1\}.
$$
In particular, some modulus with all real places included satisfies $L\subseteq K_{\mathfrak m}$.

**Proof.** Lemmas 1 and 2 make $H_{\mathfrak m}$ open of finite index, so existence supplies $K_{\mathfrak m}$. Two candidates with the same norm group are equal by applying Lemma 3 in both directions. Reciprocity identifies the Galois group with $C_K/H_{\mathfrak m}$, and Lemma 1 identifies that quotient with the ideal ray class group. The first equivalence is Lemma 3 with $L_1=L$, $L_2=K_{\mathfrak m}$. The second is the kernel formula. Finally $N(L)$ is open by Lemma 3. Lemma 2 chooses $\mathfrak m$ with all real places and $H_{\mathfrak m}\subseteq N(L)$, and the first equivalence gives the desired field inclusion. $\square$

**Proposition 5 (the prime label and the sign test).** For $v\nmid\mathfrak m_0$, the extension $K_{\mathfrak m}/K$ is unramified at $v$ and the Artin isomorphism sends $[\mathfrak p_v]$ to arithmetic Frobenius. The prime splits completely exactly when $[\mathfrak p_v]=1$, and its residue degree is the order of that class. Every real place outside $S$ splits in $K_{\mathfrak m}$.

**Proof.** At $v\nmid\mathfrak m_0$, insert a local unit at $v$ and $1$ elsewhere. The resulting idèle lies in $U_{\mathfrak m}$, so reciprocity kills its class. The local unit image is inertia. Inserting a uniformizer instead gives the class of $\mathfrak p_v$ by Lemma 1 and gives arithmetic Frobenius by reciprocity. In an unramified Galois extension the decomposition group is cyclic generated by Frobenius and its order is the residue degree. At a real place outside $S$ the idèle with $-1$ there and $1$ elsewhere belongs to $U_{\mathfrak m}$, so complex conjugation acts trivially. $\square$

## 6. Hand calculation at 5, with and without the real place

Over $\mathbb Q$ let $\mathfrak m_- = ((5),\varnothing)$ and $\mathfrak m_+ = ((5),\{\infty\})$. Let $G=(\mathbb Z/5\mathbb Z)^\times=\{1,2,4,3\}$ in the order of successive powers of $2$. Every fractional ideal prime to $5$ has a unique **positive** generator $r=a/b$, with $a,b>0$ coprime to $5$. Sending $(r)$ to $\overline a\,\overline b^{-1}$ is multiplicative and surjective onto $G$. For $\mathfrak m_+$ the kernel is exactly the principal ray because $r$ is the only positive generator. For $\mathfrak m_-$ either $r$ or $-r$ qualifies if and only if the residue of $r$ belongs to $\{1,4\}$. Therefore
$$
\mathrm{Cl}_{\mathfrak m_+}\simeq G\simeq C_4,\qquad
\mathrm{Cl}_{\mathfrak m_-}\simeq G/\{1,4\}\simeq C_2.
$$
The natural map of ray class groups is the quotient by the order-two subgroup. Theorem 4 gives degrees $4$ and $2$.

For an explicit norm test on $C_{\mathbb Q}$, normalize an idèle $x$ by dividing it by the positive rational $r_x=\prod_p p^{\operatorname{ord}_p(x_p)}$. All finite components $y_p=x_p/r_x$ are units. If one starts with an equivalent idèle $a x$ for $a\in\mathbb Q^\times$, this normalization changes $y$ by the common sign of $a$. Let $s$ be the sign of $y_\infty$. The rule
$$
\theta([x])=(s\,\overline y_5)^{-1}\in G
$$
is consequently a well-defined homomorphism. It takes a prime idèle at $p\ne5$ to $p\bmod 5$, since the normalization makes its $5$-component $1/p$. Its kernel consists exactly of $H_{\mathfrak m_+}$. Indeed, $\theta([x])=1$ means $sy_5\equiv 1\bmod 5$, and the representative $sy$ then satisfies both the finite and positive-real conditions. Conversely any representative in $U_{\mathfrak m_+}$ has $\theta=1$. For $H_{\mathfrak m_-}$ either global sign is available, so the subgroup is $\theta^{-1}(\{1,4\})$. In particular the class of the idèle with sign $-1$ at infinity and $1$ at all finite places has $\theta=4$. It witnesses
$$
N(K_{\mathfrak m_+})=H_{\mathfrak m_+}\ \subsetneq\
H_{\mathfrak m_-}=N(K_{\mathfrak m_-}),
\qquad
K_{\mathfrak m_-}\subsetneq K_{\mathfrak m_+}.
$$
It also witnesses why $K_{\mathfrak m_+}$ cannot be contained in the finite-only ray class field at $(5)$.

Fix a primitive fifth root $\zeta$ in the chosen closure of $\mathbb Q$. Lemma 10(3) of the Kronecker–Weber companion places $K_{\mathfrak m_+}$ in $\mathbb Q(\zeta)$. The polynomial $\Phi_5(X+1)=X^4+5X^3+10X^2+10X+5$ is Eisenstein at $5$. The degrees therefore give equality. [Ray-field containment over $\mathbb Q$](11-kronecker-weber.md#global-kroneckerweber-conductor-descent-and-the-archives-fwembed-chain) The unique quadratic subfield of this cyclic quartic field is the fixed field of complex conjugation. For $t=\zeta+\zeta^{-1}$, the relation $1+\zeta+\zeta^2+\zeta^3+\zeta^4=0$ gives $t^2+t-1=0$. Thus
$$
K_{\mathfrak m_+}=\mathbb Q(\zeta),\qquad K_{\mathfrak m_-}=\mathbb Q(t)=\mathbb Q(\sqrt 5).
$$
The two fields also illustrate the real test. The real place splits in the quadratic field. In the quartic field it becomes complex and the nontrivial real local symbol is the involution of the cyclic group.

The finite places $p\ne5$ are unramified. In the table, $(f,g)$ gives residue degree and number of primes above $p$, with $g=[K_{\mathfrak m}: \mathbb Q]/f$. Compute $f$ by taking the order of $p$ in the indicated group. For example, $2^2\equiv -1\bmod 5$ and $2^4\equiv1\bmod 5$, so $2$ has order $4$ in $G$ and order $2$ modulo $\{1,4\}$.

| $p\bmod 5$ | Example | With the real place $(f,g)$ | Without the real place $(f,g)$ |
|---|---:|---:|---:|
| $1$ | $11$ | $(1,4)$ | $(1,2)$ |
| $4$ | $19$ | $(2,2)$ | $(1,2)$ |
| $2$ | $2$ | $(4,1)$ | $(2,1)$ |
| $3$ | $3$ | $(4,1)$ | $(2,1)$ |

Complete splitting is $p\equiv1\bmod5$ with the real place and $p\equiv\pm1\bmod5$ without it. At $5$ the prime-class test is outside its domain. The local Eisenstein polynomials $\Phi_5(X+1)$ and $X^2-5$ give total ramification in the two fields, respectively: a root of a monic Eisenstein polynomial of degree $d$ over $\mathbb Q_5$ has valuation $1/d$ in the base normalization, forcing ramification index $d$. The identifications agree with the classical rational ray class examples. [Milne, *Class Field Theory*, V Example 3.10](https://www.jmilne.org/math/CourseNotes/CFT.pdf)

<a id="ray-field-s3-test"></a>

## 7. Why abelian matters: a Galois $S_3$ example

The companion proves the norm-image equality used here and computes the prime classes at $2$ and $5$ for the same splitting field. [Norm limitation and the original cubic](11-norm-limitation-and-abelianization.md#the-ray-field-cubic)

Take $M$ to be the splitting field of $X^3-X-1$ over $\mathbb Q$. The only candidate rational roots are $1$ and $-1$, and the polynomial takes value $-1$ at both. The discriminant is $-4(-1)^3-27(-1)^2=-23$. The transitive subgroup of $S_3$ for this irreducible cubic contains an odd permutation because the discriminant is nonsquare. It is consequently $S_3$. The commutator subgroup is $A_3$ and its fixed field is $E=\mathbb Q(\sqrt{-23})$, since the square root of the discriminant is the product of the root differences and transforms by the sign character. [The earlier use of this cubic](11-kronecker-weber.md#worked-examples-and-counter-controls-expository)

Use the **classical norm limitation theorem** in its finite Galois, idèle class form. For a finite Galois extension its idèle class norm image equals that of its maximal abelian subextension. Here it gives $N(M)=N(E)$. In particular this is an open subgroup of index $2$ by reciprocity for $E$. For a specific choice, take $\mathfrak m=((23),\{\infty\})$. The integer $(1+\sqrt{-23})/2$ satisfies $X^2-X+6=0$, of discriminant $-23$, so $E$ is unramified at every finite prime except possibly $23$. Its local Artin map kills the finite unit factors at all those unramified primes. At $23$ each element of $1+23\mathbb Z_{23}$ is a square by Hensel's lemma at $1$ applied to $X^2-u$ for such a unit $u$. The local map to the group of order $2$ kills these squares. At infinity positive reals are complex norms. The local compatibility of reciprocity gives $H_{\mathfrak m}\subseteq N(E)=N(M)$: the coordinate factors are killed, and finite products of allowed single-coordinate idèles are dense in $U_{\mathfrak m}$, so continuity kills the entire subgroup. Yet $M$ lies in no ray class field. Every intermediate field of an abelian Galois extension is Galois with abelian group over the base, while $\mathrm{Gal}(M/\mathbb Q)=S_3$. In the norm-order test, take $L_1=M$ and $L_2=E$. The norm inclusion even holds with equality, but the claimed field inclusion would be $M\subseteq E$. The forward implication from field inclusion, which uses just the norm tower law, still applies to finite extensions. [Milne, *Class Field Theory*, VIII Theorem 4.8](https://www.jmilne.org/math/CourseNotes/CFT.pdf) [Archive statement](../sources/SOURCES.md#ch11-ray-norm-sources)

One can see the lost information at $2$. Modulo $2$, $X^3+X+1$ has no root and hence is irreducible. The cubic has odd discriminant, so $2$ is unramified in the splitting field and Frobenius permutes the three roots as a $3$-cycle. It restricts to the identity on $E$, so $2$ splits completely in $E$ and has residue degree $3$ in $M$. The same norm subgroup thus cannot distinguish these splitting behaviors. For this unramified prime a uniformizer class belongs to $N(E)$, and hence also belongs to $N(M)$ by norm limitation.

## 8. Reading the proof in the archive

In the dictionary, paths are relative to *lean/src/GroundTheory/GlobalFields/*. The pin is the A2 joined *lean.tar.gz*, SHA-256 **9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc**. The tags apply to the bodies or interface wrappers named in each row. [Full source dictionary and attribution](../sources/SOURCES.md#ch11-ray-norm-sources)

| A2 declaration | Place in the proof |
|---|---|
| **Modulus.normSubgroup**, **rayClassFieldSubfield**, **rayClassField**, **finiteDimensional_rayClassField**, **isAbelianGalois_rayClassField** [Lean, read] | *ClassFieldConsequences/RayClassField.lean:24–26,75–87*. Package the congruence image with openness and finite index. Apply the inverse of **normGroupOrderIso** to its value in the order dual, then project the intermediate field and its two hypotheses. |
| **Modulus.range_ideleClassNorm_rayClassField** [Lean, read] | *RayClassField.lean:89–94*. Apply the order isomorphism to its inverse and take the underlying subgroup. This is the equality $N(K_{\mathfrak m})=H_{\mathfrak m}$. |
| **isOpen_range_ideleClassNorm** [Lean, read] | *ExistenceTheorem/ExistsIsAbelianGaloisRangeIdeleClassNormEqOfFini.lean:133–136*. Rewrite the norm image as the reciprocity kernel and use the preimage of the open singleton. |
| **range_ideleClassNorm_le_range_iff** [Lean, read] | *ExistsIsAbelianGaloisRangeIdeleClassNormEqOfFini.lean:149–171*. Transport both norm groups to subfields of the compositum by norm invariance under isomorphism. Rewrite them as preimages of fixing groups, remove the preimages by surjectivity, and reverse the fixing-group order. The reverse direction in Lean builds the scalar tower and factors the norm. |
| **Modulus.rayClassGroupGalEquiv**, **rayClassArtinEquiv** and their representative formulas [Lean, read] | *RayClassField.lean:96–116*. Go from ideal class to idèle ray class by the inverse ideal equivalence, identify that class with the quotient of $C_K$ by the norm image, and apply **reciprocityMapEquiv**. |
| **Modulus.rayClassArtinEquiv_primeClass**, **splitsCompletely_rayClassField_iff** [Lean, read] | *RayClassField.lean:118–151*. The local units are in the kernel by the norm equality. Put a uniformizer at the chosen finite place, use its ideal representative and the local arithmetic-Frobenius interface, then test identity through the equivalence. |
| **GroundTheory.Global.exists_le_rayClassField** [Lean, read] | *RayClassField.lean:155–163*. Use openness at :159, obtain the congruence subgroup containment at :158, then apply the norm-to-field implication at :160 and rewrite the ray norm range at :161. The all-real assertion returned at :158 is discarded by the code because its conclusion asks only for a modulus. |

**Remark on the deep inputs.** The equivalence that reverses norm order is proved from reciprocities in a finite compositum. Existence is what makes the norm-group map onto all open finite-index subgroups. The inverse used in the definition of the ray class field relies on this surjectivity. In the archive, *ExistsIsAbelianGaloisRangeIdeleClassNormEqOfFini.lean:103–124* supplies existence before *:175–184* embeds the field into the ambient closure. The global kernel proof uses the idèle-symbol kernel and global surjectivity in the reciprocity chain. These deeper proofs remain named [Lean] inputs. The nine-line assembly at *RayClassField.lean:155–163* is the final application of that machinery to containment. The two existing textbook consumers are [Kronecker–Weber](11-kronecker-weber.md) and [the Hilbert class field at modulus one](11-ray-class-modulus-one.md#hilbert-field-and-artin-consumers).
