# Compact adelic support and denominators

## Motivation

The [finite-fixing argument](12-denominator-bounds-and-finite-fixing-elements.md) needs a single away-from-$p$ denominator bound for the coordinates of an algebra element and for the inverse of its similitude multiplier. Its test function constrains conjugated adelic group elements. To extract arithmetic information, we first put the two quantities into compact sets in the topologies used by the source. The resulting bounds concern the finite primes that occur in those adèles. [Chapter 12](12-galois-representations-and-local-langlands.md#why-regular-fixed-line-counts-become-marked-pair-sums)

## Two worked examples

**[Expository] Two compact open boxes at $p=2$.** In the finite adèles away from $2$, let
$$
B_1=3^{-2}\mathbb Z_3\times 5^{-1}\mathbb Z_5
      \times\prod_{\ell\ne 2,3,5}\mathbb Z_\ell,\qquad
B_2=3^{-1}\mathbb Z_3\times 7^{-1}\mathbb Z_7
      \times\prod_{\ell\ne 2,3,7}\mathbb Z_\ell.
$$
Each enlarged local ball is a scalar multiple of a compact open valuation ring. The restricted-product topology induces the displayed product topology on each box, so both boxes and their union are compact and open. For a rational point of $B_1$, the exponent of $3$ in the reduced denominator is at most $2$, the exponent of $5$ at most $1$, and all other odd exponents vanish. In $B_2$ the only allowed odd exponents occur at $3$ and $7$, both at most $1$. The two rational intersections under the diagonal embedding are $45^{-1}\mathbb Z[1/2]$ and $21^{-1}\mathbb Z[1/2]$.

Multiplication by $45$ makes the whole first box integral at every odd prime. Multiplication by $21$ does the same for the second box. Taking the product gives $M=945$. For $q_1=-7/(45\cdot8)$ and $q_2=11/(21\cdot4)$, the least exponents of $2$ for this $M$ are $3$ and $2$. The integer values are
$$
945\cdot 2^3 q_1=-147,\qquad 945\cdot 2^2 q_2=495.
$$
The least positive common away multiplier is $315$. The points $1/45$ and $1/21$ force divisibility by $45$ and $21$, and $315=3^2\cdot5\cdot7$ satisfies both local bounds. The extra factor $3$ in the product comes from clearing two boxes that use the same prime.

**[Expository] A single compact open box with arbitrary powers of $2$ in the rational denominator.** Still at $p=2$, take $I=\prod_{\ell\ne2}\mathbb Z_\ell$. For every $j\ge0$, $q_j=3/2^j$ has odd-place valuation $1$ at $\ell=3$ and $0$ at every other odd prime. Its diagonal point lies in the same compact open box $I$. Here $M=1$ serves the whole box because the reduced denominator of any rational in it is a power of $2$. In particular $2^j q_j=3$, and for $j\ge1$, $2^{j-1}q_j=3/2$. For any fixed positive integer $M$ and fixed exponent $e$, the valuation at $2$ of $M2^e q_j$ is $\nu_2(M)+e-j$. It is negative for $j>\nu_2(M)+e$. The odd part of the denominator is bounded uniformly while the required exponent at the omitted prime grows without bound.

## The group, its topology, and the two maps

**Definition [Lean, read].** Fix a prime $p$. Write $A=\mathbb A_f^{(p)}(\mathbb Q)=\prod'_{\ell\ne p}(\mathbb Q_\ell,\mathbb Z_\ell)$ for `AfP p`, and $\iota:\mathbb Q\to A$ for its diagonal map. An element is integral at all but finitely many places in the index set. A basic open box restricts finitely many coordinates to open sets and requires the remaining coordinates to lie in their valuation rings. Thus $I=\prod_{\ell\ne p}\mathbb Z_\ell$ is an open subring. The product of the compact local rings also makes it compact, although the denominator proof needs only its openness. The archive uses height-one primes of $\mathbb Z$ other than $(p)$, and evaluation is a $\mathbb Q$-algebra homomorphism. [Source register](../sources/SOURCES.md#chapter-12-compact-adelic-support-and-denominators) · [Milne, *Class Field Theory*, Chapter V, p. 172](https://www.jmilne.org/math/CourseNotes/CFT.pdf)

Let $G:\mathrm{HTGroup}(p)$ and $C=G.C$. Give $A\otimes_{\mathbb Q}C$ the $A$-module topology. Via a finite rational basis of $C$ it is the finite product topology on copies of $A$. The base-changed coordinate maps are continuous by the module topology property, and the inverse is continuous by the finite sum of scalar multiplications of basis elements. Multiplication is continuous by the finite-algebra module topology theorem, or by the finite multiplication table in these coordinates. The group `G.GAf` is the subgroup `UPts` of $(A\otimes_{\mathbb Q} C)^\times\times A^\times$ with the topology induced from that product of unit groups. For a topological ring $R$, the unit topology in Mathlib is induced by $u\mapsto(u,u^{-1})$ into $R\times R$ using underlying ring values. Taking the value of a unit is continuous, and inversion exchanges the two entries. [Topology declarations](../sources/SOURCES.md#chapter-12-compact-adelic-support-and-denominators)

For a fixed $\beta\in C^\times$, an element of `grp G β` is $y=(u,s)$ with $u\in C^\times$, $s\in\mathbb Q^\times$, $s>0$ and $u\beta u^\star=s\beta$. Here $\star$ is the archive's anti-involution, extended to the tensor algebra when needed. The map `inC` is $u\mapsto 1\otimes u$. The witnesses $x\in(A\otimes_{\mathbb Q}C)^\times$ and $t\in A^\times$ satisfy `Triv`, which means $x(1\otimes\beta)x^\star=t$ with $t$ viewed as a scalar in the tensor algebra. The map `toAfF` has components
$$
\operatorname{toAfF}(y)=\bigl(x(1\otimes u)x^{-1},\ \iota(s)\bigr).
$$
Put $U=1\otimes u$ and $B=1\otimes\beta$. Then $UBU^\star=\iota(s)B$. For $g_1=xUx^{-1}$ we have
$$
g_1\,t\,g_1^\star=xUBU^\star x^\star=\iota(s)t.
$$
The scalar $t$ is central and invertible, so cancellation gives the similitude identity $g_1g_1^\star=\iota(s)$ in the target. Thus the same multiplier survives trivialization. [Algebra and group declarations](../sources/SOURCES.md#chapter-12-compact-adelic-support-and-denominators)

**Lemma 1 (one compact set for the test) [Lean, read].** Fix a level $L$ with compact open subgroup $K=L.K$, a test $f$ satisfying `IsTest` for the identity twist and the pair $(K,K)$, and an element $h_1\in G(\mathbb A_f^{(p)})$. There is a compact set $Q$ containing every $g$ for which $f(h_1^{-1}gh_1)\ne0$.

**Proof.** The last clause of `IsTest` gives a finite set $S$ such that $f(a)\ne0$ implies $a=k_1rk_2$ with $r\in S$ and $k_1,k_2\in K$. For each $r$ the map $(k_1,k_2)\mapsto h_1(k_1rk_2)h_1^{-1}$ is continuous on the compact set $K\times K$. Take the union of its compact images over $S$. For every $g$ under consideration, apply the support clause to $a=h_1^{-1}gh_1$. Its representative and level factors exhibit $g$ in the union. This uses the finite support clause and the compactness field of the level. For the zero test one can use the empty cover. [A2, FundamentalCharacterIdealPowers.lean, lines 23–33](../sources/SOURCES.md#chapter-12-compact-adelic-support-and-denominators)

**Lemma 2 (the two compact images) [Lean, read].** With the same data and fixed `Triv` witnesses, there are compact sets $\Omega\subset A\otimes_{\mathbb Q} C$ and $\Omega'\subset A$ such that
$$
f(h_1^{-1}\operatorname{toAfF}(y)h_1)\ne0
\quad\Longrightarrow\quad
1\otimes u\in\Omega,\qquad \iota(s^{-1})\in\Omega'.
$$

**Proof.** Take $\Omega$ to be the image of $Q$ under $g\mapsto x^{-1}g_1x$, where $g_1$ is the first unit's tensor value. The subgroup inclusion, first projection, unit value map and multiplication by the fixed units give continuity. Take $\Omega'$ to be the image of the same $Q$ under $g\mapsto (g_2^{-1})_{\mathrm{val}}$. The subgroup inclusion, second projection, unit inversion and value map give continuity into $A$. The support assumption places $\operatorname{toAfF}(y)$ in $Q$. On this element the first map gives $x^{-1}(x(1\otimes u)x^{-1})x=1\otimes u$ by associativity and inverse cancellation. The second gives $\iota(s)^{-1}=\iota(s^{-1})$ because the scalar map on units preserves inverses. [A2, FundamentalCharacterIdealPowers.lean, lines 12–21 and 35–58](../sources/SOURCES.md#chapter-12-compact-adelic-support-and-denominators)

## From a compact scalar set to a uniform away denominator

**Lemma 3 (compact denominator clearing away from $p$) [Lean, read].** For any compact $W\subset A$ there is a positive integer $M$ such that
$$
\forall q\in\mathbb Q,\quad \iota(q)\in W
\ \Longrightarrow\
\exists k\in\mathbb Z\ \exists e\in\mathbb N,\qquad q(Mp^e)=k.
$$
Here $W$ is the scalar set called $\Omega$ in `den_bounded_of_isCompact`. In Lemma 2 the scalar set is $\Omega'$.

**Proof.** Apply the finite-subcover argument from [Chapter 6, §6.4.12](06-stepanovs-method-and-multiplicity.md#6412-rational-finite-order-on-a-fixed-host) to the places indexing $A$. For $a\in A$, let $S(a)$ be the finite set of places where $a_\ell\notin\mathbb Z_\ell$. At each such place choose a positive integer $m_\ell$ satisfying $m_\ell a_\ell\in\mathbb Z_\ell$. In the rational local model one can take $\ell^{-\nu_\ell(a_\ell)}$. The archive obtains a nonzero integer from a local completion lemma and takes its absolute value, using closure under negation for a negative witness. Put $m(a)=\prod_{\ell\in S(a)}m_\ell$. At an exceptional place its own factor clears the coordinate and the remaining factors are local integers. Elsewhere the coordinate and whole multiplier are integral. The empty product is $1$.

Now $U_a=\{b\in A:m(a)b\in I\}$ is open by continuity of multiplication by $m(a)$ and openness of $I$. Each $a$ belongs to $U_a$. Take a finite subcover of $W$ and multiply the selected positive integers to obtain $M$. For $b\in W$, one selected $m(a)$ clears $b$. Write $M=d\,m(a)$ with $d\in\mathbb N$, so $Mb=d(m(a)b)\in I$. The empty set can use the empty product.

Apply this to $b=\iota(q)$. Evaluation commutes with the rational scalar map, so every valuation away from $p$ sees $Mq$ as integral. Write $Mq=c/d_0$ in lowest terms with $d_0>0$. A prime $\ell$ dividing $d_0$ cannot divide $c$, so $\nu_\ell(Mq)=-\nu_\ell(d_0)<0$. Hence all prime factors of $d_0$ equal $p$, and $d_0=p^e$ for some $e\ge0$. This includes $d_0=1$ and $q=0$. Taking $k=c$ proves the claim. The archive compares the rational valuation with the completion valuation and uses `Rat.valuation_le_one_iff_den`. The additive convention $\nu_\ell\ge0$ corresponds to multiplicative valuation at most $1$. The chosen exponent is the length of the prime-factor list of the reduced denominator of $Mq$. [A2, HopfOrderPullbackAlongHom.lean, lines 13–99](../sources/SOURCES.md#chapter-12-compact-adelic-support-and-denominators)

**Remark (why multiply the witnesses?).** The source uses `Finset.prod_pos` and `Finset.dvd_prod_of_mem` twice, first for the bad coordinates of one adèle and then for the finite subcover. The quotients supplied by divisibility are natural numbers and their images preserve integrality at every retained place. A least common multiple of the same positive integers also suffices. The source requires a positive common multiple, with room for redundant factors and no choice of locally minimal witnesses. In particular $M$ may itself have a factor of $p$. The coefficient estimate uses only its exponents at the other primes.

**Remark (what fails with weaker hypotheses?).** Enumerate the primes away from $p$ as $\ell_1,\ell_2,\ldots$ and put
$$
r_j=\frac{\bigl(\prod_{i<j}\ell_i\bigr)^j}{\ell_j}\qquad (j\ge1).
$$
Each $r_j$ has reduced denominator $\ell_j$. For any $M>0$ choose $j$ with $\ell_j\nmid M$. No $e$ makes $Mp^e r_j$ integral. The set of $0$ and all diagonal images of the $r_j$ is noncompact in the restricted-product topology. Each open set $U_a$ used in the proof contains only finitely many of the terms, since membership requires $\ell_j\mid m(a)$. The cover by the $U_a$ has no finite subcover.

In the ordinary product $\prod_{\ell\ne p}\mathbb Q_\ell$, the same diagonal points converge to $0$. At a fixed $\ell_i$, $\nu_{\ell_i}(r_j)=j$ for all $j>i$, and a basic neighborhood of $0$ tests only finitely many coordinates. The terms together with their limit form a compact set in that topology. In any open cover the member containing $0$ contains all but finitely many terms. The points all belong to the restricted product as a set, so the counterexample also works with the subspace topology from the ordinary product. In that topology $I$ fails to be open because every basic neighborhood of $0$ leaves some coordinate free.

## The original away call

The published away producer is `GlobalTheory.LKCx.BoundedDen.main`. With the original arguments $p,G,\beta,x,t,h_x,L,f,h_f,h_1$, it gets $\Omega,\Omega'$ from Lemma 2. For $b=\mathrm{Module.finBasis}(\mathbb Q,C)$, let $b'_i$ be the coordinate functional of the base-changed basis. At lines 42–44 it applies Lemma 3 to the compact image $W=b'_i(\Omega)$. The rational argument at line 51 is $q=b_i^\vee(u)$ since $b'_i(1\otimes u)=\iota(b_i^\vee(u))$. The other call at line 45 takes $W=\Omega'$ and applies the result to $q=s^{-1}$ at lines 56–57. The existing producer combines the $m_i$ and $M'$ as $D=(\prod_i m_i)M'$ and reads off the denominator exponents away from $p$. [Published finite-fixing companion](12-denominator-bounds-and-finite-fixing-elements.md#the-fixed-vector-finiteness-theorem) · [Original calls](../sources/SOURCES.md#chapter-12-compact-adelic-support-and-denominators)

In the fixed-vector proof at `ExistsIntOfDenLe.lean:61`, $h_1=h.1$ and the test is the original $f$. The next line uses $K',f',h_f',h.2$ in `p_adic_denominator_bound` for the uniform exponent at $p$ of the same rational coordinates and inverse multiplier. At line 63 the square bound uses $G.a=1$, the signature at $v$, symmetry of $\beta$, real trivialization and the positive vector $z$. At line 72 the simultaneous embeddings give the real-independence input. The [finite-fixing companion](12-denominator-bounds-and-finite-fixing-elements.md) uses these supplies in the lattice argument. The positive fixed-line result serves its own subsequent uniqueness argument. [Positive fixed lines](12-positive-fixed-lines.md)

**Reading scope.** The working proofs follow the local production bodies of Alpöge with Claude at the fixed [A2 archive](../sources/SOURCES.md#a2). The classical topology, Mathlib supplies and inherited bounds have separate entries in the [source register](../sources/SOURCES.md#chapter-12-compact-adelic-support-and-denominators). The two hand calculations and topology counterexample are expository. This chapter records author-level source reading. Independent review and Lean kernel replay remain [Open].
