<a id="ramification-residue-tower"></a>

# 11.4.3.25 Ramification indices and residue degrees in towers

## Motivation

The restriction square for the local invariant in [§11.4.3.17](11-the-window-bound-vwin.md#114317-arithmetic-realization-of-the-non-archimedean-local-class-formation-localclassformation) has two unramified edges, $L/K$ and $L'/K'$. Its valuation map needs the ramification index of the edge $L'/L$, whereas its statement uses the ramification index of $K'/K$. To identify them, follow the original maximal ideal from $K$ to $L'$ along both routes. Over general commutative rings the pinned proof makes this comparison by tensoring one local quotient and measuring its length. For the residue degree it compares bases over the actual embedded residue fields.

## Two towers to compute

**Mixed characteristic, degree four.** Put $K=\mathbb Q_3$, $L=K(i)$ with $i^2=-1$, and $M=L(\pi)$ with $\pi^2=3$. The polynomial $X^2+1$ has no root in $\mathbb F_3$, so it has no root in $\mathbb Q_3$: any root would have order zero and would reduce to a root. On $L$ the formula
$$
w(a+bi)=\min\{v_3(a),v_3(b)\},\qquad w(0)=+\infty
$$
is a valuation. After removing the appropriate power of $3$ from each nonzero factor, their reductions are nonzero in $\mathbb F_3[X]/(X^2+1)$. Their product has nonzero reduction, proving multiplicativity. The triangle inequality follows coefficientwise. Thus $\mathcal O_L=\mathbb Z_3[i]$, $\pi_L=3$, and $k_L=\mathbb F_3[\bar i]\cong\mathbb F_9$, with the base residue map given by the inclusion of constants.

Since $w(3)=1$, a square in $L$ cannot equal $3$. In the resulting quadratic extension define
$$
v_M(a+b\pi)=\min\{2w(a),\,2w(b)+1\}.
$$
For a nonzero element the minimum belongs to exactly one summand by parity. In a product, the two least terms multiply to the unique least term before collecting equal powers of $\pi$, since $\pi^2=3$ preserves the assigned weight. Every other term has strictly larger weight, so collection cannot cancel the minimum. The triangle inequality follows from that for $w$. Integrality now requires $a,b\in\mathcal O_L$, and reduction is $a+b\pi\mapsto\bar a$. Its kernel consists of $a+b\pi$ with $a=3c$, $c\in\mathcal O_L$, and these are exactly $\pi(b+c\pi)$. The valuations on these finite direct sums of complete fields are complete by the displayed minimum formulas. Both extensions are quadratic, and $1,i,\pi,i\pi$ is a basis of $M$ over $K$.

| Edge | Image of the lower uniformizer | Extension of the lower maximal ideal | Residue embedding | $(e,f)$ |
|---|---|---|---|---|
| $K\to L$ | $3\mapsto 3$ | $(3)\mathcal O_L=(3)$ | $\mathbb F_3\hookrightarrow\mathbb F_9$ | $(1,2)$ |
| $L\to M$ | $3\mapsto\pi^2$ | $(3)\mathcal O_M=(\pi)^2$ | $\mathbb F_9\to\mathbb F_9$, identity | $(2,1)$ |
| $K\to M$ | $3\mapsto\pi^2$ | $(3)\mathcal O_M=(\pi)^2$ | $\mathbb F_3\hookrightarrow\mathbb F_9$ | $(2,2)$ |

The same $M$ makes the restriction square concrete. Take $K'=K(\pi)$. The two coefficient terms in $a+b\pi$, for $a,b\in K$, have the same parity computation. Hence $\mathcal O_{K'}=\mathbb Z_3[\pi]$ with uniformizer $\pi$, residue $\mathbb F_3$, and $(3)\mathcal O_{K'}=(\pi)^2$. The residue map on $K	o K'$ is the identity on $\mathbb F_3$, so $(e,f)=(2,1)$. On $K'\to M$ the uniformizer maps to $\pi$, the extended ideal is $(\pi)$, and the residue embedding is $\mathbb F_3\hookrightarrow\mathbb F_9$, so $(e,f)=(1,2)$. Thus $L/K$ and $M/K'$ are unramified, and both remaining edges have $e=2$.

**Equal characteristic.** Let $k_0=\mathbb F_2$, $k_1=k_0(\omega)$ with $\omega^2+\omega+1=0$, and $k_2=k_1(\eta)$ with $\eta^2+\eta+\omega=0$. The first polynomial has no root in $k_0$. On $k_1=\{0,1,\omega,\omega+1\}$ the map $x\mapsto x^2+x$ has image $\{0,1\}$, so the second polynomial has no root there. These fields have $2,4,16$ elements with adjacent bases $(1,\omega)$ and $(1,\eta)$, and composite basis $(1,\omega,\eta,\omega\eta)$.

Take $K=k_0((t))$, $L=k_1((u))$, $M=k_2((v))$, with $t\mapsto u^2$ and $u\mapsto v^3$. Coefficients map by the displayed field inclusions. The integer rings are the power series rings and the residue maps take the constant coefficient. For $L/K$, group exponents modulo $2$ and expand each coefficient in $(1,\omega)$ to recover its four Laurent-series coordinates over $K$. For $M/L$, group exponents modulo $3$ and expand in $(1,\eta)$ to recover six coordinates over $L$. Directly over $K$, group exponents modulo $6$ and expand in the four-element $k_0$-basis of $k_2$. Each recovered Laurent series is bounded below, and summing the resulting terms recovers every coefficient uniquely. The degrees are $4,6,24$ respectively. This calculation permits the inseparable $t=u^2$ step in characteristic two.

| Edge | Image of the lower uniformizer | Extension of the lower maximal ideal | Residue embedding | $(e,f)$ |
|---|---|---|---|---|
| $K\to L$ | $t\mapsto u^2$ | $(t)\mathcal O_L=(u)^2$ | $k_0\hookrightarrow k_1$ | $(2,2)$ |
| $L\to M$ | $u\mapsto v^3$ | $(u)\mathcal O_M=(v)^3$ | $k_1\hookrightarrow k_2$ | $(3,2)$ |
| $K\to M$ | $t\mapsto v^6$ | $(t)\mathcal O_M=(v)^6$ | $k_0\hookrightarrow k_2$ | $(6,4)$ |

## Definitions and canonical maps

For a valued field $F$ write $\mathcal O_F=\{x:|x|_F\le1\}$, $\mathfrak m_F=\{x:|x|_F<1\}$ and $k_F=\mathcal O_F/\mathfrak m_F$. The symbols $|x|_F$ may take values in an ordered group with zero. A compatible map $i_{FE}:F\to E$ preserves and reflects comparisons of **all** pairs of values, as required by `ValuativeExtension.vle_iff_vle`. Suppose $K\to L\to M$ is a field tower with compatible adjacent maps and the given composite structure map. For all $a,b\in K$,
$$
|i_{KM}a|_M\le |i_{KM}b|_M
\iff |i_{KL}a|_L\le |i_{KL}b|_L
\iff |a|_K\le |b|_K.
$$
This is `valuativeExtension_trans`. In particular on every edge membership in $\mathcal O_F$ and in $\mathfrak m_F$ is equivalent to membership of the image in the corresponding upper ring and ideal. The strict comparison follows by reversing the weak comparison and negating it. Hence the restricted map $j_{FE}:\mathcal O_F\to\mathcal O_E$ is local, injective, and contracts $\mathfrak m_E$ to $\mathfrak m_F$.

For every $x\in\mathcal O_K$, both $j_{KM}(x)$ and $j_{LM}j_{KL}(x)$ have the same underlying element of $M$. Equality in the subring gives `isScalarTower_integer`. On residue classes, the map is $\bar x\mapsto\overline{j_{FE}(x)}$. The contraction identity proves well-definedness and injectivity. For every element of $k_K$, choose a representative $x\in\mathcal O_K$. Reducing the integer-ring equality in $\mathcal O_M$ proves equality of the two residue maps at $\bar x$, independently of its representative. These are the original algebra structures. Equality of their ring maps implies the scalar-tower identities for multiplication on the upper rings and fields. [A2 `Interface.lean:11–35` and `Integers.lean:159–176`](../sources/SOURCES.md#chapter-11-ramification-residue-tower)

For the more general ideal statements, take any tower of commutative rings $R\to S\to T$, and ideals $q\subseteq S$, $r\subseteq T$ with $q=r\cap S$, where contraction means inverse image. If $r$ is prime, so are $q$ and $p=r\cap R=q\cap R$. Write $A=S_q$, $B=T_r$, with the local map $A\to B$ sending $s/u$ to $\varphi(s)/\varphi(u)$ for $\varphi:S\to T$. The denominator is outside $r$ by contraction. The maximal ideal of $A$ is $qA$, and its preimage from the maximal ideal of $B$ is precisely $qA$. Write $\kappa(p)=R_p/pR_p$, $\kappa(q)=A/qA$, and $\kappa(r)=B/rB$.

Write $e(r/R)$ and $f(r/R)$ for Mathlib's `r.ramificationIdx R` and `r.inertiaDeg R`, respectively. For prime $r$, the first is the natural-number image of $\ell_B(B/pB)$, where $pB$ denotes the ideal generated by the image of $p$. The length takes values in the extended naturals, and $\operatorname{toNat}(\infty)=0$. The second is $\operatorname{finrank}_{\kappa(p)}\kappa(r)$, the natural-number image of vector-space rank, with value zero for infinite dimension. If $r$ is nonprime, both definitions assign zero. The same conventions apply with $q$ as upper ideal or $S$ as base.

## The two ideal tower laws

**Lemma 1 (ramification).** For every such commutative ring tower and every $r$ lying over $q$, if $T$ is flat over $S$ then
$$
e(r/R)=e(q/R)e(r/S).
$$
In the prime case it suffices that the canonical localized map $S_q\to T_r$ be flat.

*Proof.* For nonprime $r$ the two occurrences with upper ideal $r$ are zero. For prime $r$, use $A,B,p$ above. Under the whole-ring flatness hypothesis $T_r$ is flat over $S$: localization is flat over $T$ and flatness composes. Every element of $S\setminus q$ already acts invertibly on $T_r$, so $T_r$ is flat over $S_q$. Indeed tensoring an $S_q$-module with $T_r$ over $S$ or $S_q$ gives the same tensor product, since compatibility with the inverses follows from compatibility with the original scalars. This is the passage from `ramificationIdx_tower` to `ramificationIdx_tower'`. For the latter the algebra structure must be the one induced by the given ring map, as expressed by `Localization.AtPrime.IsLiesOverAlgebra`.

Let $I=pA$. Its extension to $B$ is exactly $pB$ since the same $p$ has the same image under the composite ring map. Also $(qA)B=qB$. The $B$-linear comparison
$$
B/pB \longrightarrow B\otimes_A(A/I),\qquad
[b]\longmapsto b\otimes[1],
$$
has inverse $b\otimes[a]\mapsto[b\,\varphi_A(a)]$, where $\varphi_A:A\to B$ is the localized map. Changing $a$ by an element of $I$ changes the product by an element of $IB=pB$. The forward map kills $IB$ by tensor balancing with $[1]$, and the inverse respects balancing by multiplication. The composites act as the identity on every quotient element and on all pure tensors, hence on the whole tensor product. This is the quotient-ideal comparison used in the formal proof.

For every $A$-module $N$, put $c=\ell_B(B/qB)$. We claim
$$
\ell_B(B\otimes_A N)=\ell_A(N)c.
$$
If $\ell_A(N)=d<\infty$, take a composition series $0=N_0\subset N_1\subset\cdots\subset N_d=N$. Each successive quotient is $A/qA$: a nonzero vector in a simple module generates it, and the kernel of its cyclic presentation is the unique maximal ideal of $A$. Flatness preserves each inclusion and tensors its short exact sequence to a short exact sequence with quotient $B\otimes_A A/qA\cong B/qB$, using the same comparison. Additivity of extended length gives $dc$, including $d=0$ and the case of infinite $c$.

If $N$ has infinite length, the flat local map is faithfully flat. To see why, a nonzero vector in any $A$-module generates $A/J$ with $J$ proper, so $J\subseteq qA$. Its tensor injects into the tensor of the whole module by flatness, and $B/JB$ is nonzero because $JB\subseteq(qA)B\subseteq rB$. Every strict inclusion of submodules of $N$ therefore remains strict under tensoring, by applying this argument to its nonzero quotient. An infinite-length $N$ has strict chains of arbitrarily large finite length, so its tensor has infinite length as well. Since $B/qB$ is nonzero, $c>0$, and the right side is also infinite. The pinned `length_baseChange` implements this branch by faithfully flat descent of Noetherianity and Artinianity.

Apply the formula to $N=A/pA$ and use the two extended-ideal identities and the comparison. It gives $\ell_B(B/pB)=\ell_A(A/pA)\ell_B(B/qB)$. The operation $\operatorname{toNat}$ on extended naturals preserves multiplication, including an infinite factor and a zero factor. Applying it gives the claimed identity. This proof uses local flatness in the prime branch and applies to arbitrary commutative rings with the stated flatness over $S$. [Pinned length and tower declarations](../sources/SOURCES.md#chapter-11-ramification-residue-tower)

**Lemma 2 (inertia).** For every such commutative ring tower and every $r$ lying over $q$,
$$
f(r/R)=f(q/R)f(r/S).
$$
Only the stated contraction and scalar tower are required.

*Proof.* If $r$ is nonprime, both occurrences with upper ideal $r$ are zero. Otherwise each prime residue field can also be identified with the fraction field of the corresponding prime quotient. The identification sends the residue of $a/u$ to $(a\bmod p)/(u\bmod p)$ for the bottom prime, with the same formula at the other primes. The inverse lifts numerator and nonzero denominator from the quotient and takes the residue of their fraction in the localization. If lifts change or two fractions agree, cross-multiplication lies in the prime ideal, proving independence of lifts. Both composites recover every fraction or residue class. For a maximal ideal this identification is with the quotient field itself, and the inverse at a class uses the denominator $1$.

Contraction makes each induced map on prime quotients injective, and the original localized maps act on both numerator and denominator. Applying these maps twice is the same as the direct map for every fraction. Consequently the three original prime residue fields form a scalar tower. The pinned proof installs the three `Localization.AtPrime.algebraOfLiesOver` maps, uses the localized scalar tower and the induced residue tower, then applies `Module.finrank_mul_finrank`.

Indeed, over fields $F\subseteq E\subseteq D$ with those maps, take bases $(b_i)_{i\in I}$ of $E/F$ and $(c_j)_{j\in J}$ of $D/E$. Products $b_i c_j$ form an $F$-basis of $D$. Expand first in the $c_j$, then expand the finitely many resulting coefficients in the $b_i$. In the other direction, group a finite family of product coefficients by $j$. Uniqueness in the $c_j$ and then the $b_i$ recovers each coefficient, proving the two coordinate operations are inverse. Thus rank is the cardinal product $|I||J|$. In the finite case the dimensions multiply as ordinary positive integers. If either basis is infinite then the product is infinite because both bases are nonempty, and the same identity holds after applying the natural-number convention to rank. Taking $(F,E,D)=(\kappa(p),\kappa(q),\kappa(r))$ gives the result, with every residue field carrying its original map. [Pinned residue-field and tower declarations](../sources/SOURCES.md#chapter-11-ramification-residue-tower)

## The local-field theorem on the original integer rings

**Theorem.** For every tower $K\subseteq L\subseteq M$ of non-archimedean local fields with finite adjacent extensions and the compatible valuative relations above, write $e(F,E)=e(E/F)$ and $f(F,E)=f(E/F)$ for the A2 invariants of an edge. Then
$$
\begin{aligned}
\mathfrak m_K\mathcal O_L&=\mathfrak m_L^{e(K,L)},&
\mathfrak m_L\mathcal O_M&=\mathfrak m_M^{e(L,M)},\\
\mathfrak m_K\mathcal O_M&=\mathfrak m_M^{e(K,L)e(L,M)},&
e(K,M)&=e(K,L)e(L,M),\\
f(K,M)&=f(K,L)f(L,M),&
f(F,E)&=\dim_{k_F}k_E .
\end{aligned}
$$
The last identity holds for each of the three edges with the residue maps constructed above. The powers in the ideal identities and the residue dimensions recover the declared $e$ and $f$.

*Proof.* For `ramificationIndex_tower` the lower rings and upper ideals in Lemma 1 are precisely $R=\mathcal O_K$, $S=\mathcal O_L$, $T=\mathcal O_M$, $q=\mathfrak m_L$, $r=\mathfrak m_M$. The tower is the one verified elementwise above. Since $M/L$ is finite and both $L,M$ have their non-archimedean local-field structures, `finite_integer` gives finiteness over $\mathcal O_L$, and `free_integer` gives freeness. For finiteness, the coordinate functions of a finite field basis are bounded on the compact upper integer ring. Clearing all bounds by a single nonzero lower scalar places that ring inside one finitely generated lower lattice. The lower DVR is Noetherian, so the submodule is finite. Torsion-freeness follows because it sits in the upper field and the lower ring embeds there. The finite torsion-free module over the lower DVR is free. Freeness gives the flat instance required by Lemma 1. In A2 the ramification wrapper asks for local-field topology and structure on $L,M$ and finite dimension of $M/L$. The bottom $K$ in that wrapper needs only the field, valuative relation and compatible algebra maps. `residueDegree_tower` needs only the algebraic valuative tower, by Lemma 2.

For the ideal identifications in the stated finite local-field theorem, a uniformizer of any lower ring on an edge maps to a nonzero nonunit in the upper DVR. If its upper order is $n$, its principal image ideal is the $n$th power of the original upper maximal ideal. Localization at that maximal ideal identifies the ring with itself by $a/s\mapsto as^{-1}$, inverse $a\mapsto a/1$. The quotient by the $n$th power has length $n$: each consecutive quotient of maximal-ideal powers up to $n$ is the residue field, via multiplication by the corresponding uniformizer power. Thus the length definition recovers $n$. Conversely the same ideal equality determines $n$ uniquely by strictness of the ideal powers. A2's `map_maximalIdeal` obtains the equality by the DVR principal-power lemma and the bridge from the older Dedekind ideal exponent to the localized length. This accounts for all three original maximal ideals, including the direct map to $M$.

To check the actual exponent in the top ring, extension of ideals composes and preserves products. Each assertion follows by taking the ideal generated by the images of generators, with products generated by pairwise products of those images. Thus
$$
\mathfrak m_K\mathcal O_M
=(\mathfrak m_K\mathcal O_L)\mathcal O_M
=(\mathfrak m_L\mathcal O_M)^{e(K,L)}
=\mathfrak m_M^{e(K,L)e(L,M)}.
$$
Strictness recovers the same $e(K,M)$ as Lemma 1. The prime residue fields identify with $k_K,k_L,k_M$ by the maximal-ideal case of Lemma 2, compatibly on every lift. They are finite, and the basis calculation gives multiplication of the three actual residue dimensions. This proves the claim on the original objects. [A2 `Integers.lean:16–18,55–83,130–181`](../sources/SOURCES.md#chapter-11-ramification-residue-tower)

The PID construction of the finite free basis used on the upper integer-ring edge is given in [§11.4.3.26](11-finite-torsion-free-pid-basis.md#finite-torsion-free-pid-basis).

## Return to the restriction square

Use the two given towers $K\to L\to L'$ and $K\to K'\to L'$ and the compatible valuations of [§11.4.3.17](11-the-window-bound-vwin.md#114317-arithmetic-realization-of-the-non-archimedean-local-class-formation-localclassformation). The proof at `UnramifiedRes.lean:56–65` obtains the composite valuative extension through $K'$ and makes $L'/K$ finite via $K'/K$ and $L'/K'$. Restricting scalars gives finiteness of $L'/L$: a finite spanning family over $K$ spans over $L$ as well. The two calls at lines 61–62 now compute the ramification index in the same $\mathcal O_{L'}$:
$$
e(L'/K)=e(L/K)e(L'/L)=e(L'/L),\qquad
e(L'/K)=e(K'/K)e(L'/K')=e(K'/K).
$$
Here the two occurrences of $1$ come from the given unramified edges. This proves $e(L'/L)=e(K'/K)$, also when a tower edge is the identity. The source theorem itself omits local-field topology on $K$ and finite dimension of $L/K$ for this equality, because both calls need the topology and finite dimension on the middle-to-top edges only.

The previously proved `ord_algebraMap` inserts this value in the valuation map on the unit coefficients at `UnramifiedRes.lean:95–107`. The arithmetic Frobenius restriction uses the residue degree $f(K'/K)$, through residue cardinality at lines 67–93. The existing comparison at lines 108–117 combines that power with the valuation factor and uses $e(K'/K)f(K'/K)=[K':K]$. The cohomology maps, Frobenius and invariant scaling retain the hypotheses and proof of §11.4.3.17. [Original restriction proof](11-the-window-bound-vwin.md#114317-arithmetic-realization-of-the-non-archimedean-local-class-formation-localclassformation) · [Degree theorem](18-auditing-the-published-layer-case-studies.md#18337-how-the-prime-layers-add-up-to-the-extension-degree)

## Hypotheses and normalizations

- **Normalized orders.** On every discrete field give its *own* uniformizer order $1$. In the mixed tower, $v_L(3)=1$ and $v_M(3)=v_M(\pi^2)=2$. In the Laurent tower, $v_K(t)=1$, $v_L(t)=2$ and $v_M(t)=6$. Consequently identifying normalized orders across an edge would give $1=2$ already for the first ramified edge. For any specified nonzero element of a lower field, the inherited formula is $v_E(i_{FE}x)=e(F,E)v_F(x)$. The extending order on $E$ in the normalization of $F$ is $v_E/e(F,E)$. For signed orders the formulas apply also to inverses, for example $v_M(t^{-1})=-6$. A2's `ord_algebraMap` has a separate zero convention. The norm order uses $f$ in the opposite direction and has its own proof. [Norm order and modulus](15-two-proofs-side-by-side.md#154315-finite-local-extensions-field-norms-and-the-haar-modulus)
- **Flatness in the ideal theorem.** With $R=k$, $S=k[\epsilon]/(\epsilon^2)$, $T=k$ and $T=S/(\epsilon)$, the ideals are $p=0$, $q=(\epsilon)$, $r=0$. All three rings are finite over $k$, but tensoring the inclusion $(\epsilon)\hookrightarrow S$ with $T$ sends its nonzero generator to zero. Here $e(r/R)=1$, $e(q/R)=2$, $e(r/S)=1$, so the general ramification equality fails when flatness is deleted even for local Artinian rings.
- **Infinite levels.** The ideal statements keep their extended-length and dimension conventions. For the compatible directed union $\bigcup_{n\ge0}\mathbb F_2((t^{1/3^n}))$, the order extending the bottom order has value group $\mathbb Z[1/3]$, hence no least positive value. In its valuation ring every nonzero maximal-ideal element factors into two elements of positive value by dividing out a smaller positive power of $t$. The maximal ideal is idempotent, and $t$ generates a nonzero proper ideal strictly inside it. Thus no finite maximal-ideal exponent represents extension of the bottom maximal ideal at the union. In the other direction, $\bigcup_{n\ge0}\mathbb F_{2^{2^n}}((t))$ has discrete order, with maximal ideal still generated by $t$. Its residue field has infinite dimension over $\mathbb F_2$, so its natural `finrank` is zero even though the residue embedding is injective. These two unions show why the finite local-field interpretation depends on the endpoint hypotheses.
- **Compatibility.** On two copies of $\mathbb F_3(t)$, take the $t$-adic valuation on the source and the $(t-1)$-adic valuation on the target with the identity field map. The element $(t-1)^{-1}$ belongs to the source valuation ring and has negative order in the target. The map does not restrict to the required integer-ring map. The theorem requires compatible relations on the given embeddings, as supplied by the finite-extension construction in [§11.4.3.21](11-the-window-bound-vwin.md#114321-why-finite-extensions-are-local-fields-in-the-same-valuation-topology).
- **Other uses of the same factors.** The trace-character conductor uses the already proved `ord_algebraMap` on powers of the base uniformizer. The finite-character argument uses `Ideal.ramificationIdx_tower` at a particular chain of prime ideals to identify the ramification index below inertia. Its inertia-order input and its valuation divisibility proof are in §11.4.3.24. [Trace conductor](03-landau-window-criterion.md#trace-character-conductor) · [Finite characters](11-the-window-bound-vwin.md#114324-finitely-many-galois-characters-of-bounded-exponent-and-fixed-ramification-support)

**Source and reading scope.** [Lean, read] marks the pinned tower bodies, their local length and residue comparison inputs, and the calls in the restriction square. [Expository] marks the two calculations and the hypothesis tests. Milne, *Algebraic Number Theory*, v3.08, Remark 7.43, printed p. 124, records the uniformizer and order comparison. Proposition 7.55, pp. 129–130, treats the Eisenstein model, and Remark 7.41, p. 124, discusses nondiscrete algebraic extensions. The product-basis argument also appears in Stacks, Lemma 9.7.7, tag 09G9. The local invariant comparison is in Milne, *Class Field Theory*, v4.03, Chapter III, §2, Theorem 2.1 and equation (29), printed pp. 103–105. Independent review and Lean kernel replay of this reading remain [Open]. [Milne, ANT](https://www.jmilne.org/math/CourseNotes/ANT.pdf#page=126) · [Milne, CFT](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=114) · [Stacks, tag 09G9](https://stacks.math.columbia.edu/tag/09G9) · [Declaration map](../sources/SOURCES.md#chapter-11-ramification-residue-tower)
