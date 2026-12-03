<a id="profinite-integer-division-and-relative-degree"></a>

# 15.4.3.20 Dividing profinite integers and normalizing relative degree

The multiplication proof in [§15.4.3.19](15-abstract-reciprocity-multiplicativity.md#abstract-reciprocity-multiplicativity) chooses a Frobenius element of relative degree one. It also recovers a unit from a positive power of its valuation. Both steps use the same arithmetic. Division by the inertia degree must produce a compatible family of residue classes, even though multiplication by that degree can lose information in each finite residue ring.

## Two calculations

Suppose $x$ is the family of residues of $102$ and we want to divide by $6$. At modulus $6$, the equation $6y_6=x_6=0$ permits every residue for $y_6$. At modulus $36$, $x_{36}=30$. Solving $6y\equiv30\pmod{36}$ gives $y\equiv5\pmod{6}$. The higher modulus gives exactly the missing coordinate.

| Target modulus $m$ | Read $6m$ | Representative of $x_{6m}$ | Divide by $6$ to get $y_m$ |
|---:|---:|---:|---:|
| 2 | 12 | 6 | 1 |
| 3 | 18 | 12 | 2 |
| 4 | 24 | 6 | 1 |
| 6 | 36 | 30 | 5 |
| 12 | 72 | 30 | 5 |
| 24 | 144 | 102 | 17 |

For instance, $17$ reduces to $5$ modulo $12$ and to $1$ modulo $4$, while $5$ reduces to $5$ modulo $6$, $2$ modulo $3$ and $1$ modulo $2$. For every positive $m$, the representative read at $6m$ is $6$ times the least nonnegative residue of $17$ modulo $m$. All the rows extend to the compatible family of residues of $17$.

For a prime power, take $n=8=2^3$ and $x$ the family of residues of $152$. The equation $8y_8=x_8=0$ again allows every residue modulo $8$. The representative $24$ at modulus $64$ gives $y_8=3$.

| Target modulus $m$ | Read $8m$ | Representative of $x_{8m}$ | Divide by $8$ to get $y_m$ |
|---:|---:|---:|---:|
| 2 | 16 | 8 | 1 |
| 4 | 32 | 24 | 3 |
| 8 | 64 | 24 | 3 |
| 16 | 128 | 24 | 3 |
| 24 | 192 | 152 | 19 |
| 48 | 384 | 152 | 19 |

Here $19$ reduces to $19$ modulo $24$, $3$ modulo $16$ and $3$ modulo $8$. The residue $3$ reduces to $3$ modulo $4$ and $1$ modulo $2$. The full family is the family of residues of $19$, since the remainder of $8\cdot19$ modulo $8m$ is $8$ times the remainder of $19$ modulo $m$. This includes moduli away from the pure powers of $2$. In general, multiplication by $n$ on $\mathbb Z/m\mathbb Z$ is injective exactly when $\gcd(n,m)=1$. For coprime $n,m$, Bézout gives the inverse. If $g=\gcd(n,m)>1$, the class of $m/g$ is nonzero and is killed by $n$.

## Definition and change of modulus

For $m\mid k$ write $\rho_{m,k}\colon\mathbb Z/k\mathbb Z\to\mathbb Z/m\mathbb Z$ for reduction. The A2 ring $\widehat{\mathbb Z}$ is the subring of $\prod_{m\ge1}\mathbb Z/m\mathbb Z$ consisting of all families $x=(x_m)$ with $\rho_{m,k}(x_k)=x_m$ whenever $m\mid k$. Write $\pi_m(x)=x_m$. Give each factor the discrete topology and the ring the induced product topology. An integer denotes its diagonal family of residues. This embedding is injective because a nonzero integer has a nonzero residue modulo any integer larger than its absolute value. The compatibility equations are closed conditions, so the ring is compact Hausdorff as a closed subspace of a product of finite discrete spaces. Addition and multiplication are coordinatewise and continuous. [A2 coordinate model](../sources/SOURCES.md#chapter-15-profinite-integer-division)

**Lemma (change of modulus).** For positive $n,m$, multiplication of representatives gives an additive bijection
$\mathbb Z/m\mathbb Z\to\ker(\rho_{n,nm})$ inside $\mathbb Z/(nm)\mathbb Z$, sending $[b]_m$ to $[nb]_{nm}$.

**Proof.** Changing $b$ by a multiple of $m$ changes $nb$ by a multiple of $nm$. The target lies in the kernel, and any representative of a kernel element is a multiple of $n$. If $nb\equiv nc\pmod{nm}$ then $nm\mid n(b-c)$, so $m\mid b-c$ by cancellation in the integers. The inverse divides a representative by $n$ and reduces modulo $m$.

## The division theorem

**Theorem.** For every $n\ge1$, the additive map $[n]\colon\widehat{\mathbb Z}\to\widehat{\mathbb Z}$, $y\mapsto ny$, is injective and
$$
[n](\widehat{\mathbb Z})=n\widehat{\mathbb Z}=\ker\pi_n.
$$
This image is an open and closed subgroup, and $[n]$ onto that image is an isomorphism of topological groups. The original projection induces
$$
\widehat{\mathbb Z}/n\widehat{\mathbb Z}\ \simeq\ \mathbb Z/n\mathbb Z
$$
as topological groups and as rings. For $x\in\ker\pi_n$, if $r_m$ is the least nonnegative representative of $x_{nm}$, then the unique quotient $y=x/n$ has $y_m=[r_m/n]_m$ for every $m\ge1$.

**Proof.** To prove injectivity, let $ny=0$. At coordinate $nm$, an integer representative $b$ of $y_{nm}$ satisfies $nm\mid nb$. Hence $m\mid b$. Compatibility gives $y_m=0$, for every $m$. Applying this to a difference proves injectivity.

If $x=ny$, then $x_n=0$. Conversely, suppose $x_n=0$. Since $n\mid nm$, compatibility gives $n\mid r_m$. Write $r_m=nq_m$. When $m\mid k$, comparison at $nm$ gives $r_k\equiv r_m\pmod{nm}$, hence $q_k\equiv q_m\pmod m$. Therefore the classes $[q_m]_m$ define a member $y$ of the original subring. Division of any other representative of $x_{nm}$ changes $q_m$ by a multiple of $m$, as in the lemma. Reduction from $nm$ to $m$ gives $x_m=[r_m]_m=n y_m$. Thus $ny=x$. The formula also recovers each coordinate from any solution. At level $nm$, a representative $b$ of a solution's coordinate satisfies $nb\equiv r_m\pmod{nm}$, so its reduction modulo $m$ equals $[q_m]_m$.

The kernel is clopen because $\pi_n$ is continuous with discrete target. Each residue mod $n$ comes from its diagonal integer representative, so $\pi_n$ is surjective. The induced map on cosets is well-defined and injective by the kernel equality, and is surjective. The image $n\widehat{\mathbb Z}$ is an ideal by coordinatewise multiplication, which gives the ring statement. The quotient is discrete because the cosets are open. The formula for $y_m$ factors through the continuous coordinate $x_{nm}$ and a map between finite discrete spaces. Every coordinate of the inverse is continuous, so the inverse into the subspace of compatible families is continuous. Multiplication by $n$ is continuous by its coordinatewise formula.

**Finite-index consequence.** If $H$ is an additive subgroup of finite index $h$ in $\widehat{\mathbb Z}$, then $H=h\widehat{\mathbb Z}$. Indeed, $\widehat{\mathbb Z}/H$ has order $h$, so every element is killed by $h$ and $h\widehat{\mathbb Z}\subseteq H$. Both subgroups have index $h$, giving equality. For an ordinary integer $a$ and a positive integer $n$, $a\in n\widehat{\mathbb Z}$ exactly when $n\mid a$ in $\mathbb Z$, because the criterion is $[a]_n=0$. [A2 division, torsion freeness and index](../sources/SOURCES.md#chapter-15-profinite-integer-division)

## The inertia degree as a divisor

Write $B=\operatorname{Multiplicative}(\widehat{\mathbb Z})$ for the **additive** group of the same ring written multiplicatively. If $z=\operatorname{ofAdd}(x)$, then $z^n=\operatorname{ofAdd}(nx)$ and $1_B=\operatorname{ofAdd}(0)$. The element $\operatorname{ofAdd}(1)$ corresponds to the diagonal integer one. The power map $P_n$ on $B$ is therefore a topological group isomorphism onto its image for $n>0$.

Use the original `ClassFieldData` $D$. The compact topological group $G$ acts by automorphisms on the commutative multiplicative group $A$, and $d=D.\mathrm{deg}\colon G\to B$ is a continuous surjective homomorphism. For an open subgroup $K\le G$, let $f_K=[B:d(K)]$. Compactness gives finite index for $K$ in $G$. The surjection on coset sets from $G/K$ to $B/d(K)$ shows $f_K>0$ and finite. This uses cosets even when $K$ is nonnormal. The finite-index consequence identifies $d(K)=P_{f_K}(B)$. This is `mem_map_deg_iff` for the image of the original $K$ under the original $d$.

**Relative degree.** With $d|_K$ considered as a map into this image, define $d_K=P_{f_K}^{-1}\circ d|_K$. It is a continuous homomorphism. It is onto $B$ because $d|_K$ is onto $P_{f_K}(B)$. Its kernel inside $K$ is $K\cap\ker d$, and the identity $d_K(\sigma)^{f_K}=d(\sigma)$ for every $\sigma\in K$ determines it uniquely. A2 implements it as `D.relDeg K` by choosing a root and cancelling positive powers to prove the homomorphism laws and the equality criterion. For continuity the archive uses the closed embedding given by a continuous injection from a compact space to a Hausdorff space, then checks that the composite with the power map is the continuous restriction of $d$.

For open $L\le K$, put $f_{K,L}=[d(K):d(L)]$ and $e_{K,L}=[K\cap\ker d:L\cap\ker d]$. These are `relInertiaDegree` and `relRamificationIndex` for $d,K,L$. Index multiplication gives $f_L=f_{K,L}f_K$, so $f_{K,L}>0$. Pulling $d(L)=P_{f_L}(B)$ back through $P_{f_K}$ gives
$$
d_K(L)=P_{f_{K,L}}(B).
$$
In the source this is the image of `L.subgroupOf K` under `D.relDeg K`. Its index in $B$ is $f_{K,L}$. The identity $[K:L]=e_{K,L}f_{K,L}$ follows by inserting $L(K\cap\ker d)$ between $L$ and $K$. This is a subgroup since $K\cap\ker d$ is normal in $K$. Its index in $K$ is $[d(K):d(L)]$, and the index of $L$ in it counts cosets by $L\cap\ker d$ in $K\cap\ker d$. These index and image statements apply to any nested open subgroups.

**Valuation on fixed elements.** Write $A^K$ for the original `fixedModule A K`, $v=D.\mathrm{val}\colon A^G\to B$ and $N_{G,K}\colon A^K\to A^G$ for the finite coset norm. The datum's named hypothesis `range_val_comp_norm` states
$$
(v\circ N_{G,K})(A^K)=P_{f_K}(v(A^G)).
$$
It supplies a root *in the specified subgroup* $v(A^G)$ for each norm value. Define $v_K=P_{f_K}^{-1}\circ v\circ N_{G,K}$. It is the unique homomorphism with $v_K(a)^{f_K}=v(N_{G,K}a)$, and its range is exactly $v(A^G)$ by applying the inverse to both sides of the hypothesis. A2 chooses the root in `exists_valuation` and uses the same power cancellation in `valuation`, `valuation_eq_iff` and `range_valuation`. The archive's `units` subgroup is $\ker v_K$, the elements of valuation $1_B$.

For any topology on $A^K$, $v_K$ is continuous exactly when $v\circ N_{G,K}$ is continuous. One implication composes with $P_{f_K}$ and the other with its continuous inverse on the image, using the subspace topology. In the discrete topology on the abstract coefficient group the fixed subgroup is discrete and continuity is automatic. For a different topology, continuity of the norm and of the base valuation suffices. `ClassFieldData` supplies `continuous_deg` and gives $v$ as an algebraic homomorphism. The criterion for $v_K$ is the textbook consequence of the division theorem.

**Norm and restriction.** For open $L\le K$, norm transitivity gives
$$
v_K(N_{K,L}a)=v_L(a)^{f_{K,L}}\qquad(a\in A^L).
$$
Raising both sides to $f_K$ gives the same base valuation of $N_{G,L}a$, and cancellation applies. The image of this composite is the $f_{K,L}$-power image of $v(A^G)$, equivalently of $v_K(A^K)$. If $a\in A^K$, its restriction to $A^L$ satisfies
$$
v_L(a)=v_K(a)^{e_{K,L}}.
$$
Indeed, $N_{K,L}a=a^{[K:L]}$ because $a$ is $K$-fixed. The norm identity then gives equality of the two $f_{K,L}$-th powers, and $f_{K,L}>0$ allows cancellation. These comparisons use the existing norm transitivity and norm on fixed elements. [A2 degree and valuation declarations](../sources/SOURCES.md#chapter-15-profinite-integer-division)

## How reciprocity uses the arithmetic

- In `ReciprocityMap.lean:19–44`, for $\tau\in K$ take $w=\operatorname{toAdd}(d_K(\tau))$ and $F=f_{K,L}$. The least representative of $\pi_F(w)$ plus $F$ gives a positive integer $m$. Now $m-w=Fz$ for a unique $z$. Since $d(L)=P_{f_L}(B)$, choose $\rho\in L$ with $d(\rho)=\operatorname{ofAdd}(f_Lz)$. Then $\tau\rho$ is in the original coset and has additive degree $f_Kw+f_Lz=f_Km$. This gives the positive representative used by the existing quotient construction.
- `Frobenius.lean:11–43,105–148,152–217` uses the multiples subgroups for density of integer casts, the degree image of a Frobenius closure and its openness. In the inertia-kernel comparison a finite quotient gives an order $t$ of the chosen Frobenius element. Taking the degree neighborhood to be the multiples of $tN$ for positive degree $N$ yields $tN\mid kN$ for the approximating power $k$. Ordinary integer divisibility then gives $t\mid k$. `Reciprocity.lean:58–92` uses those closure results for the original auxiliary open subgroup and uses power cancellation to give the lift relative degree one there. Normality of $L$ inside $K$ supplies the normalizer condition for this auxiliary subgroup.
- In `Multiplicative.lean:317–325`, surjectivity of $d_K$ provides $\varphi\in K$ with $d_K(\varphi)=\operatorname{ofAdd}(1)$ and $d(\varphi)=\operatorname{ofAdd}(f_K)$. In lines 275–277 the norm comparison gives an $s_1.\mathrm{deg}$-th power equal to one, so the valuation itself equals one. The transfer proof uses `valuation_of_mem` at `FunctorialityTransfer.lean:282` on the same conjugate auxiliary prime. The Sylow comparison uses the established reciprocity and transfer maps.
- In the field specialization, `LocalArtinBaseChange.lean:101–131` invokes `relDeg_eq_iff` to identify the same relative degree with the unramified degree over the intermediate field. It uses `valuation_pow`, the field norm dictionary, `ord_norm` and positive cancellation to identify the same valuation with the embedded integer order. With the usual field topology transported from the intermediate field’s multiplicative group, that integer order is locally constant. Each fibre is a coset of the open subgroup of valuation-ring units, and the diagonal cast from the discrete integers is continuous. These field inputs and the cyclic class-field axioms have their own source scopes. [Declarations and exact calls](../sources/SOURCES.md#chapter-15-profinite-integer-division)

## Where cancellation stops

For $n=0$, the map is constant with image $\{0\}$ and kernel all of $\widehat{\mathbb Z}$. The inverse system indexes only positive moduli. The image is closed and fails to be open. A neighborhood of zero contains the zero-coordinate conditions for some finite list of moduli, and their positive least common multiple is a nonzero diagonal integer in that neighborhood. Every family solves $0y=0$, and a nonzero right-hand side has no solution. Negative nonzero integer coefficients reduce to positive ones by negation.

For a general coefficient $a\in\widehat{\mathbb Z}$, multiplication by $a$ is cancellable exactly when, for every prime $p$, some coordinate $a_{p^j}$ with $j\ge1$ is nonzero. To see sufficiency, fix $p$ and take the least such $j$. At every modulus $p^r$ with $r\ge j$, a representative of $a_{p^r}$ has exact $p$-adic order $j-1$ by reduction to modulus $p^j$. If $ab=0$, use $r=s+j-1$ to deduce that $p^s$ divides the representative of $b_{p^r}$. Hence $b_{p^s}=0$ for every $s\ge1$. The Chinese remainder theorem at each finite modulus gives $b=0$. Conversely, suppose $a_{p^j}=0$ at all powers of some prime $p$. Define $b_m$ for $m=p^k u$, $p\nmid u$, by $b_m\equiv1\pmod{p^k}$ and $b_m\equiv0\pmod u$. The conditions modulo one are vacuous. The Chinese remainder theorem and reduction make these coordinates compatible. Then $b_p=1$, and every coordinate of $ab$ is zero. With $p=2$, this family $b$ and $1-b$ have zero product, and $b_2=1$, $(1-b)_3=1$. Both are nonzero and neither is a diagonal integer, since their respective residues vanish at all $3$-powers and all $2$-powers.

A cancellable general coefficient can even have an image that fails to be open. For each modulus $m$, prescribe $a_m\equiv p\pmod{p^k}$ for each prime-power factor $p^k$ of $m$. These prescriptions are compatible by reduction and the Chinese remainder theorem. They give $a_{p^2}\ne0$ for every $p$, so multiplication by $a$ is injective. Every element of its image has zero coordinate at every prime $p$. Each basic neighborhood of zero contains the diagonal least common multiple of its finitely many moduli, which is nonzero at any prime outside those moduli. Thus the image contains no neighborhood of zero. The projection-kernel and openness conclusions above are for positive ordinary integer coefficients.

[Paper] Milne's *Class Field Theory*, v4.03, Appendix A, printed p. 55, gives the inverse limit of the finite residue rings over divisibility. I Theorem 1.1(a), printed p. 20, gives the arithmetic Frobenius normalization for the local Artin map. The coordinate division proof and the abstract norm and degree arguments here follow the fixed A2 declarations. [Inverse limits, p. 55](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=64) · [Local Artin normalization, p. 20](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=29)

[Lean, read] Local author-level source reading covers the specified A2 production bodies at joined SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc` and their direct pinned Mathlib supplies at `0df444a360eaa60ab8c11dca51a86af692955474`, with scope by declaration in the source register. [Expository] The induced quotient, inverse on the image, two residue calculations, and boundary examples are textbook derivations. [Open] Independent review of this section and fixed-toolchain Lean kernel replay. [Source register](../sources/SOURCES.md#chapter-15-profinite-integer-division)
