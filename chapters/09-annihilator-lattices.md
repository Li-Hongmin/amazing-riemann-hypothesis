# Annihilator lattices, finite character duality and reciprocal volume

## The missing input to the Gauss modulus

The preceding [quadratic Gauss sum companion](09-quadratic-gauss-sums.md) ends with two counts on a period quotient. After weighting by the volume of a period coset, the calculation contains the volume of the support lattice and the volume of its annihilator. Their product is one in the archive's normalization. Biduality is needed earlier, when the inverse quadratic form puts a candidate radical vector back in the support. The theorem of this chapter supplies both steps and shows that the annihilator is again a compact open lattice. The [integral Gram companion](07-integral-gram-self-dual-lattice.md) constructs a Hermitian lattice and a basis for it. Here the operation is defined by an additive character on a topological ring.

Start with $K=\mathbb Q_5$, $O=\mathbb Z_5$, and the character $\psi_0$ that sends the class of $u/5^m$ modulo $O$ to $\exp(2\pi i u/5^m)$ for integers $u$ and $m\ge 0$. Every class has such a representative. Passing to a common denominator proves the rule is well-defined and additive in the character sense. Its kernel is $O$. To annihilate $5^2 O$, the test against $5^2$ requires $5^2z\in O$, and this condition suffices for every element of $5^2 O$. Thus the annihilator is $5^{-2}O$. The class of $1/25$ supplies the character on $O/25O$ sending $1$ to a primitive twenty-fifth root of unity. The question in the general argument is how to produce such a parameter for **each** quotient character when no generator has been chosen.

## Definitions and the local datum

Let $K$ be a commutative topological ring and $R$ a subring. An additive character is a map $\psi$ with $\psi(0)=1$ and $\psi(x+y)=\psi(x)\psi(y)$. Its values are invertible since $\psi(x)\psi(-x)=1$. The archive assumes $\overline{\psi(x)}=\psi(-x)$, so the values lie on the unit circle $\mathbb T$. For an additive subgroup $L$ put
$$
L^\perp=\{z\in K:\psi(zx)=1\text{ for every }x\in L\}.
$$
We use *lattice* for a compact open additive subgroup. The subgroup operations in $L^\perp$ follow from the character law. The pairing $\psi(zx)$ is symmetric and multiplicative in each additive argument. Consequently $L\subseteq (L^\perp)^\perp$, and $L\subseteq M$ implies $M^\perp\subseteq L^\perp$. For any unit $c\in K^\times$, substituting $cx$ in the test gives $(cL)^\perp=c^{-1}L^\perp$.

In A2, `LocalDatum K R ψ` supplies Hausdorffness, compact openness of $R$, a unit $\varpi\in R$ whose powers send each element eventually into $R$, Artinianness, reducedness, a unit in each additive coset of $R$, unitarity and $R^\perp=R$. The `PerpLat` statement adds the premise that every positive integer, viewed in $K$, is a unit. The proof below uses compact openness, self-duality, the topological ring operations and the integer-unit premise. It works with arbitrary compact open additive subgroups, which need not be $R$-modules. The other fields belong to the surrounding local package. [Statement and proof map](../sources/annihilator-lattices-source-map.md#datum-and-output)

## Characters of an intermediate quotient

**Lemma.** Suppose $A$ is an additive subgroup with $A^\perp=A$. Suppose $b\in K^\times$, $bA\subseteq L\subseteq A$, and $A/bA$ is finite. Then the evaluation pairing induces an isomorphism of finite groups
$$
L^\perp/A\longrightarrow \widehat{A/L},\qquad
[z]\longmapsto \bigl([x]\longmapsto \psi(zx)\bigr).
$$
Moreover $(L^\perp)^\perp=L$ and $[L^\perp:A]=[A:L]$.

**Proof.** Changing $x$ by an element of $L$ multiplies the value by one since $z\in L^\perp$. Changing $z$ by an element of $A$ has the same effect since $A^\perp=A$. Here $A\subseteq L^\perp\subseteq b^{-1}A$ by reversing inclusions. The character rules follow from distributivity. If two parameters induce the same character, their difference annihilates every element of $A$ and so lies in $A$. This proves injectivity.

First produce a parameter at the bottom quotient. Write $Q=A/bA$ and $P=b^{-1}A/A$. Multiplication by $b$ identifies $P$ with $Q$ as an additive group, so $P$ is finite. For $z\in P$ and $x\in Q$ write $B(z,x)=\psi(zx)$, using any lifts. The preceding argument applies with $L=bA$. For the second slot, if a lift $x\in A$ pairs to one with all of $b^{-1}A$, then $b^{-1}x$ pairs to one with all of $A$. Self-duality gives $b^{-1}x\in A$, or $[x]=0$ in $Q$. Thus for every nonzero $x\in Q$, $B(\cdot,x)$ is a nontrivial character of $P$.

Now take any character $\eta$ of $Q$. For each $z\in P$ form the coefficient $C_z=\sum_{x\in Q}B(z,x)\eta(x)^{-1}$. By the finite character sum rule, $C_z=|Q|$ if $B(z,\cdot)=\eta$ and $C_z=0$ otherwise. On the other hand, summing first in $z$ gives
$$
\sum_{z\in P}C_z
=\sum_{x\in Q}\eta(x)^{-1}\sum_{z\in P}B(z,x)
=|P|.
$$
Only $x=0$ survives, by the second-slot argument. In particular some coefficient is nonzero, which produces a parameter for $\eta$. Injectivity already proved its uniqueness. This use of orthogonality identifies a representative by a finite test. The finite sum rule itself is the translation argument from the [finite Fourier companion](FINITE_ABELIAN_FOURIER_SUPPORT_AND_EQUALITY_TEXTBOOK_EN.md).

For a character $\chi$ of $A/L$, pull it back along the projection $A/bA\to A/L$. The parameter $z\in b^{-1}A$ just obtained satisfies $\psi(zx)=\chi([x])$ for all $x\in A$. In particular the value is one on $L$, so $z\in L^\perp$. This is the required parameter before taking its class modulo $A$. All such classes are accounted for, and the equality $[L^\perp:A]=[A:L]$ now follows from the established finite character count $|\widehat{A/L}|=|A/L|$. Every complex character of a finite group is unitary, since its values have finite order.

For biduality let $x\in (L^\perp)^\perp$. Since $A\subseteq L^\perp$, one has $x\in A^\perp=A$. If $x\notin L$, the nonzero class of $x$ in $A/L$ can be separated from zero by a character $\chi$. This is the usual finite separation: choose a cyclic factor on which the class is nonzero and use the primitive character on that factor. Represent $\chi$ by $z\in L^\perp$ using the surjectivity just proved. Then $\psi(xz)=\psi(zx)=\chi([x])\ne 1$, a contradiction. The other inclusion was proved directly from symmetry. $\square$

**Lean comparison.** `charOf` evaluates on a chosen representative of $A/L$ and `psi_out` proves the value is independent of that choice. `charOf_eq_iff` and `dualMap_mk` do the same job for the parameter. For the bottom quotient, A2's `dualMap_bijective_mul` uses an injection and the finite character count. The equality of the two cardinalities in that argument is paid for by the explicit multiplication-by-$b^{-1}$ transport of the relative index. The hand proof uses the second-slot calculation and orthogonality at this step. A2 then pulls back and tests on $L$ in `exists_charOf`, packages the quotient bijection in `dualMap_bijective`, and uses Mathlib's character separation in `perp_perp`. [Finite declarations](../sources/annihilator-lattices-source-map.md#finite-descent)

## Indices, normalization and rescaling

For additive subgroups $U,V$, Lean's `U.relIndex V` means the cardinal of $V/(U\cap V)$. The subgroup written first cuts down the group written second. If $U\subseteq V$ this is $[V:U]$, whereas `V.relIndex U` is one. An infinite quotient has `Nat.card` equal to zero, and a finite quotient always has at least the identity coset. In the argument, a nonzero relative index is the certificate of finiteness used to pass to a finite type. When $V$ is compact and $U$ open, the cosets of $U\cap V$ in $V$ are open and cover $V$. A finite subcover, or compactness of the discrete quotient, gives finiteness. The index $n$ then satisfies $nV\subseteq U$ by the order of the finite quotient. These facts also apply to nonnested $U,V$.

For compact open subgroups $U,V$, write $g(U,V)=[U:U\cap V]/[V:U\cap V]$. This is the archive's `gi U V`. The relative volume is
$$
\operatorname{vol}_R(U)=g(U,R).
$$
Both indices are positive. Taking $U=R$ gives one. If $D$ is an open subgroup of $U\cap V$, the finite index multiplication law gives $g(U,V)=[U:D]/[V:D]$. For three lattices choose their common intersection for $D$ and cancel the middle index to obtain $g(U,V)g(V,W)=g(U,W)$. Multiplication by a unit $c$ is a homeomorphism, with inverse multiplication by $c^{-1}$. It transports intersections and cosets, so $g(cU,cV)=g(U,V)$. With $m_R(c)=g(cR,R)$ it follows that
$$
\operatorname{vol}_R(cU)
=g(cU,cR)g(cR,R)=m_R(c)\operatorname{vol}_R(U).
$$
Applying the same equation to $U=dR$ shows $m_R(cd)=m_R(c)m_R(d)$. The Hausdorff topological group is locally compact because $R$ is a compact neighborhood of zero. In its Haar measure normalized by giving $R$ volume one, decomposition into cosets of $U\cap R$ gives precisely the index ratio above. The index proof of the scaling law is already complete before giving this measure interpretation. [Volume and scaling declarations](../sources/annihilator-lattices-source-map.md#volume-and-scaling)

## The compact open lattice theorem

**Theorem.** Under the original `LocalDatum` and the integer-unit premise of `PerpLat`, every compact open additive subgroup $L$ satisfies
$$
L^\perp\text{ is compact open},\qquad
(L^\perp)^\perp=L,\qquad
\operatorname{vol}_R(L)\operatorname{vol}_R(L^\perp)=1.
$$

**Proof.** First let $L\subseteq R$. The finite index $b=[R:L]$ is a positive integer, hence a unit of $K$ under the premise. Its action on $R/L$ is zero, so $bR\subseteq L$. The subgroup $bR$ is open by the unit homeomorphism and $R/bR$ is finite. The lemma with $A=R$ gives biduality and $[L^\perp:R]=[R:L]$. The inclusions $R\subseteq L^\perp\subseteq b^{-1}R$ give compact openness: a subgroup containing an open subgroup is open, an open subgroup is closed because its other cosets are open, and $b^{-1}R$ is compact. With $n=[R:L]$, the two volumes are $1/n$ and $n$, by the index direction just explained.

For general $L$, the index $c=[L:L\cap R]$ is finite and positive. It acts by zero on $L/(L\cap R)$, so $L'=cL\subseteq R$. Here $c$ is again a unit and $L'$ is a lattice. The first case gives the three conclusions for $L'$. The scaling law for annihilators yields $L^\perp=c(L')^\perp$, which is compact open. Annihilating again gives $(L^\perp)^\perp=c^{-1}((L')^\perp)^\perp=c^{-1}L'=L$. Finally
$$
\operatorname{vol}_R(L)\operatorname{vol}_R(L^\perp)
=\operatorname{vol}_R(L)m_R(c)\operatorname{vol}_R((L')^\perp)
=\operatorname{vol}_R(L')\operatorname{vol}_R((L')^\perp)=1.
$$
Equivalently one may take $b=[R:L']$ in the inner argument and write the original sandwich as $c^{-1}bR\subseteq L\subseteq c^{-1}R$. The finite duality lemma is applied after rescaling to the self-dual reference $R$. The upper endpoint $c^{-1}R$ has annihilator $cR$. $\square$

**Where the hypotheses enter.** Self-duality identifies the parameter kernel with $A$, makes the second slot of the bottom pairing faithful, and supplies the reference for reciprocal volume. The compactness step uses the closedness of an open subgroup and works even at that step without Hausdorffness. Hausdorffness is in the original datum and supports the usual locally compact Hausdorff Haar interpretation. The proof does not assume continuity of $\psi$ separately. Since $1\in R$, self-duality implies $\psi|_R=1$ and therefore local constancy. Nontriviality enters as the existence of a character value different from one for each nonzero finite quotient class. It follows from self-duality and the inverse scaling in the bottom pairing. A nontrivial ambient character with an incompatible conductor can still fail this test for the chosen reference, as the examples below show. [Topological declarations](../sources/annihilator-lattices-source-map.md#compact-open-annihilators)

## Two calculations over the 5-adics

**One dimension.** For any integer $a$ take $L_a=5^aO$. Testing the generator $5^a$ gives $L_a^\perp=5^{-a}O$, and applying the same rule twice gives $L_a$. For $a\ge 0$, every element of $O/L_a$ has a unique residue $x\bmod 5^a$ and every class of $L_a^\perp/O$ has a representative $j/5^a$ with $j\bmod 5^a$. The pairing is $\exp(2\pi i jx/5^a)$. A character is determined by the image of $1$, which can be any $5^a$-th root of unity, so this list exhausts them. A nonzero residue pairs nontrivially with $j=1$. Each of the $5^a$ cosets of $L_a$ in $O$ has volume $5^{-a}$, and there are $5^a$ cosets of $O$ in $L_a^\perp$, giving volume $5^a$. At $a=0$ the quotients are trivial and both volumes are one. For $a<0$ put $k=-a$. Now $L_a/O$ and $O/L_a^\perp$ each have $5^k$ elements, and pairing $j/5^k$ with $x\bmod 5^k$ gives the same root formula with $k$ in the denominator exponent. The volumes are $5^k$ and $5^{-k}$. In particular the same formula $\operatorname{vol}_O(L_a)=5^{-a}$ holds for either sign.

**A non-diagonal lattice.** Use product Haar measure on $\mathbb Q_5^2$, with $A=O^2$ of volume one, and the pairing $\psi_0(z_1x_1+z_2x_2)$. This also fits the ring theorem with componentwise multiplication and character $(w_1,w_2)\mapsto\psi_0(w_1+w_2)$. Testing the two coordinate vectors shows $A^\perp=A$. Put
$$
T=\begin{pmatrix}5&1\\0&5\end{pmatrix},\qquad
L=TA=\{(5u+v,5v):u,v\in O\}.
$$
The column tests give $5z_1\in O$ and $z_1+5z_2\in O$, so $L^\perp=T^{-\mathsf T}A$ with generators $(1/5,-1/25)$ and $(0,1/5)$. Testing those generators to take the second annihilator gives $x_2/5\in O$ and $x_1/5-x_2/25\in O$. With $v=x_2/5$ the second condition is $x_1-v\in 5O$, just the displayed description of $L$.

The quotient $A/L$ is cyclic of order $25$. Indeed $(x_1,x_2)\mapsto 5x_1-x_2\bmod 25$ is onto and has kernel $L$. If the difference is in $25O$, then $x_2=5v$ with $v\in O$, and $x_1-v\in 5O$. In particular $25A\subseteq L$. In $L^\perp/A$, with $w=(1/5,-1/25)$, the other generator equals $-5w$ modulo $A$. Reducing the coefficient of $w$ modulo $25$ accounts for all classes since $25w\in A$ and the second coordinate forces any integer multiple in $A$ to be divisible by $25$. The quotient pairing is
$$
(jw,[x])\longmapsto \exp\bigl(2\pi i j(5x_1-x_2)/25\bigr).
$$
Reduction modulo $25$ is understood in the exponent. A generator of $A/L$ can be represented by $(0,-1)$, on which the $25$ values are precisely the $25$ possible character values. Any nonzero class is detected by $w$. The two coset counts give $\operatorname{vol}_A(L)=1/25$ and $\operatorname{vol}_A(L^\perp)=25$. The determinant values $|\det T|_5=1/25$ and $|\det T^{-\mathsf T}|_5=25$ give an independent calculation.

**Deleting the character conditions.** Keep $O$ as reference but use $\psi_1(t)=\psi_0(5t)$. The annihilator of $L_a$ is then $5^{-1-a}O$. Taking it twice still gives $L_a$, but $O^\perp=5^{-1}O$ and the volume product with $O$ of volume one is $5$. In the finite test with $A=O$ and $L=5O$, the class of $1/5$ in $L^\perp/A$ is nonzero and pairs trivially with every class in $A/L$. This exhibits the missing injectivity. Giving $O$ volume $5^{-1/2}$ instead would restore the product. With the trivial character, all annihilators are $K$, including $K^\perp$. Taking $L=O$ in $\mathbb Q_5$ loses compactness and biduality, and the Haar volume of $K$ is infinite. The wrong conductor and the trivial character thereby expose different uses of the self-duality condition. [Classical source pages](../sources/SOURCES.md#ch09-annihilator-lattice-sources)

## Returning to the modulus proof

At `GaussSumModulusOfLattice.lean:427` the call to `PerpLat` returns three separate witnesses. Compact openness passes to the coordinate subgroup and then to its inverse-matrix image at lines 431 and 434. Biduality is passed to `normSq_sum` at line 436 for the radical-in-support test. The reciprocal volume is substituted at lines 468–470 after the two finite indices have acquired their volume weights. `orthogonal_lattice_properties` supplies this particular contract at line 507. `GaussIndexIndependentOfChoice.lean:959,961` uses the biduality projection for two different support lattices. The comparison of sums there is proved in the [Gauss integral independence companion](09-gauss-lattice-choice.md). [Consumer map](../sources/annihilator-lattices-source-map.md#consumers)

The hand proofs and examples are textbook exposition [Expository]. The indicated A2 and Mathlib bodies are locally read [Lean, read]. The declaration map records the named imported inputs [Lean]. Fresh kernel replay and declaration-level reachability from `Main` remain [Open]. Tate's local character and measure conventions, Conrad's finite-character results, and Poonen's indicator calculation provide the classical context. [Sources, pages and credit](../sources/SOURCES.md#ch09-annihilator-lattice-sources) · [Original Chapter 9 outline](../notes/outline.md#ch09-annihilator-outline)
