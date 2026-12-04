# 13.4.48 Schur–Zassenhaus existence for normal Hall subgroups

## Motivation

In [Proposition 13.11](13-greens-theorem-and-the-literature-layer.md#prop-13-11), the Brauer argument needs a subgroup that represents the quotient by a normal Sylow subgroup. A homomorphic choice of coset representatives gives such a subgroup and lets us pull virtual characters back along a homomorphism. [§13.4.46](13-abelian-hall-complements.md) constructs that choice for an abelian normal Hall subgroup by averaging a factor set. A normal Sylow subgroup can be nonabelian. We use its normalizer and center to reach the abelian case.

## A nonabelian example

Work over $F=\mathbb F_3$. For $a,b,c\in F$ put
$$
u(a,b,c)=\begin{pmatrix}1&a&c\\0&1&b\\0&0&1\end{pmatrix},
\qquad t=\operatorname{diag}(-1,1,1).
$$
The matrices $u(a,b,c)$ form a group $N$ of order $27$. Matrix multiplication and inversion give
$$
u(a,b,c)u(d,e,f)=u(a+d,b+e,c+f+ae),\qquad
u(a,b,c)^{-1}=u(-a,-b,ab-c).
$$
The identity is $u(0,0,0)$. With $x=u(1,0,0)$ and $y=u(0,1,0)$ we have $xy=u(1,1,1)$ and $yx=u(1,1,0)$, so $N$ is nonabelian. Conjugation by $t$ multiplies the first-row off-diagonal entries by $-1$ and preserves the $(2,3)$ entry. Thus
$$
t u(a,b,c)t^{-1}=u(-a,b,-c),\qquad t^2=I .
$$

Let $G=\langle N,t\rangle\le\mathrm{GL}_3(F)$. The conjugation relation moves $t$ to the right in every word, so the elements have the form $u(a,b,c)t^\epsilon$ for $\epsilon\in\{0,1\}$. The diagonal is $((-1)^\epsilon,1,1)$ and determines $\epsilon$. Multiplication on the right by $t^{-\epsilon}$ recovers $a,b,c$ from the entries. There are exactly $54$ elements. Their product rule is
$$
\bigl(u(a,b,c)t^\epsilon\bigr)\bigl(u(d,e,f)t^\delta\bigr)
=u\bigl(a+(-1)^\epsilon d,\ b+e,\ c+(-1)^\epsilon f+ae\bigr)t^{\epsilon+\delta},
$$
with the last exponent reduced modulo $2$. In particular, the map to $C_2=\mathbb Z/2\mathbb Z$ given by $u(a,b,c)t^\epsilon\mapsto\epsilon$ is onto with kernel $N$. Thus $N$ is normal, $G/N\cong C_2$, and $[G:N]=2$ is coprime to $27$. The subgroup $H=\{I,t\}$ meets $N$ only at $I$ by the diagonal test and $NH=G$ by the displayed forms. The action of the nonidentity element of $C_2$ on $N$ is $(a,b,c)\mapsto(-a,b,-c)$. It has order two since it squares to the identity and sends $x$ to $x^{-1}\ne x$. The product rule exhibits $G\cong N\rtimes C_2$ for that action.

## Definitions and elementary lemmas

Let $G$ be finite and $N\trianglelefteq G$. Write $q:G\to G/N$ for the quotient map and $m=[G:N]$. The subgroup $N$ is *Hall* if $\gcd(|N|,m)=1$. A subgroup $L$ is a *supplement* to $N$ if $NL=G$. A *complement* is a supplement $H$ with $N\cap H=\{1\}$.

**Lemma (complements and sections).** For $H\le G$, the conditions $NH=G$ and $N\cap H=\{1\}$ are equivalent to $q|_H$ being an isomorphism onto $G/N$. In that case both multiplication maps $N\times H\to G$ and $H\times N\to G$ are bijections, and $G$ is the internal semidirect product of $N$ by $H$.

*Proof.* The kernel of $q|_H$ is $N\cap H$. If $q|_H$ is onto, for every $g$ choose $h\in H$ with $q(h)=q(g)$. Then $gh^{-1}\in N$. Conversely $g=nh$ implies $q(g)=q(h)$. This proves the equivalence. For a complement, $g$ determines exactly one $h=(q|_H)^{-1}(q(g))$. Then $gh^{-1}$ is the unique left factor in $N$ and $h^{-1}g$ is the unique right factor in $N$. Taking inverses also reverses a unique factorization, so it interchanges the two complement directions. In Mathlib, `IsComplement' N H` takes the order of factors to be $N,H$, and `IsComplement' H N` takes it to be $H,N$.

Conjugation by $H$ preserves $N$ because $N$ is normal. Under the bijection $(n,h)\mapsto nh$, multiplication is
$$
(n,h)(n',h')=\bigl(n(hn'h^{-1}),hh'\bigr).
$$
This is the semidirect product law. The projection $\pi=(q|_H)^{-1}\circ q$ is a homomorphism and the inverse of $q|_H$ gives a homomorphic section after inclusion in $G$. In particular $|H|=m$. Conversely, if $N$ is Hall, any subgroup of order $m$ is a complement. Its intersection with $N$ has order dividing both $|N|$ and $m$, so $q|_H$ is injective between finite groups of the same order and is therefore onto. $\square$

**Lemma (the Sylow normalizer supplement).** If $N\trianglelefteq G$ and $P$ is a Sylow $p$-subgroup of $N$, then $G=N N_G(P)$, where $N_G(P)=\{g\in G:gPg^{-1}=P\}$.

*Proof.* For each $g\in G$, conjugation by $g$ is an automorphism of $N$, so $gPg^{-1}$ is also Sylow in $N$. Sylow conjugacy in $N$ gives $n\in N$ with $gPg^{-1}=nPn^{-1}$. Thus $n^{-1}g\in N_G(P)$ and $g=n(n^{-1}g)$. This is the Frattini argument in the form needed here. $\square$

## Existence by induction on group order

**Theorem (Schur–Zassenhaus, existence).** If $G$ is finite, $N\trianglelefteq G$ and $\gcd(|N|,[G:N])=1$, then there is a subgroup $H\le G$ with $NH=G$ and $N\cap H=\{1\}$.

*Proof.* If $N=\{1\}$, take $H=G$. If $N=G$, take $H=\{1\}$. For $|G|=1$ both choices give the trivial subgroup. Otherwise, suppose there is a counterexample and choose one with $|G|$ least. This is strong induction over group order, with the existence theorem available for every group of strictly smaller order and every normal Hall subgroup in that group. In the counterexample $1<|N|<|G|$ and $m>1$ by the first two cases.

**A supplement in a proper subgroup would give a complement in $G$.** Suppose $NL=G$ with $L<G$. Put $M=N\cap L$. It is normal in $L$ as the kernel of $q|_L$, and $q|_L$ is onto because $NL=G$. Counting fibers gives $[L:M]=m$. By Lagrange, $|M|$ divides $|N|$, so $\gcd(|M|,[L:M])=1$. Since $L$ is proper, $[G:L]\ge 2$ and $|L|=|G|/[G:L]<|G|$. Induction gives $H\le L$ with $L=MH$ and $M\cap H=\{1\}$. As a subgroup of $G$ it satisfies $N\cap H=M\cap H$ because $H\le L$. Also $NH=N(MH)=NL=G$ because $M\le N$. This contradicts the choice of $G$. Consequently every supplement is $G$ itself.

**A proper nontrivial normal subgroup inside $N$ would give a proper supplement.** Suppose $K\trianglelefteq G$ and $\{1\}<K<N$. Write $r:G\to G/K$ and $\bar N=r(N)=N/K$. The image $\bar N$ is normal because $N$ is normal and $r$ is onto. The order formulas give
$$
|G/K|=|G|/|K|<|G|,\qquad
|\bar N|=|N|/|K|,\qquad [G/K:\bar N]=m .
$$
The strict decrease uses $|K|\ge 2$. Since $|\bar N|$ divides $|N|$, it is coprime to $m$. Apply induction to $G/K$ and $\bar N$ to obtain a complement $\bar H$. Put $L=r^{-1}(\bar H)$. For $g\in G$ write $r(g)=r(n)\bar h$ with $n\in N$, $\bar h\in\bar H$, using $\bar N\bar H=G/K$. Choose $h\in L$ over $\bar h$. Then $g(nh)^{-1}\in K\le N$ and hence $g\in NL$. Also $N\cap L=K$ since $\bar N\cap\bar H=\{1\}$. The fibers of $r|_L$ have size $|K|$ and $|\bar H|=m$, so
$$
|L|=|K|m<|N|m=|G|,
$$
where strictness follows from $[N:K]\ge 2$. This is a proper supplement, which the preceding argument excludes by induction in $L$. In that argument the kernel is now $K$ with index $m$ in $L$, so its order and index are coprime. Thus a subgroup of $N$ that is normal in $G$ is either $\{1\}$ or $N$. The same dichotomy applies to a subgroup of $N$ whose image under the inclusion of $N$ is normal in $G$.

**A Sylow subgroup accounts for the whole kernel.** Choose a prime $p$ dividing $|N|$, which exists since $|N|>1$. If $p^a$ is the full power of $p$ dividing $|N|$, then $a\ge 1$ and a Sylow $p$-subgroup $P$ of $N$ has $|P|=p^a>1$. The normalizer lemma gives $N N_G(P)=G$. The supplement result forces $N_G(P)=G$, so $P\trianglelefteq G$. The normal-subgroup dichotomy forces $P=N$ by $|P|>1$. Therefore $N$ is a nontrivial $p$-group.

**The center accounts for the whole kernel.** Let $N$ act on itself by conjugation. The one-point orbits are precisely the elements of $Z(N)$. Every other orbit has size the index of its stabilizer in $N$, which is a power of $p$ greater than one. Counting orbits gives $|Z(N)|\equiv |N|\equiv 0\pmod p$. The identity belongs to $Z(N)$, so $|Z(N)|\ge p>1$. Every automorphism of $N$ preserves its center since it sends an element that commutes with all of $N$ to another such element. As $N$ is normal in $G$, conjugation by $G$ restricts to those automorphisms. Hence $Z(N)\trianglelefteq G$. The same dichotomy gives $Z(N)=N$. Thus $N$ is abelian in the supposed counterexample.

Apply the existence half of [§13.4.46](13-abelian-hall-complements.md) to this abelian normal subgroup with the original coprimality hypothesis. Its factor-set average gives a homomorphic section of $q$, whose image is a complement. This contradicts the counterexample and completes the induction. $\square$

The quotient step can be seen inside the matrix example. Commutation with $x$ forces $b=0$ and commutation with $y$ forces $a=0$. The product formula shows that $Z(N)=\{u(0,0,c):c\in F\}$, of order $3$. The complement $H=\{I,t\}$ maps to a complement to $N/Z(N)$ in the quotient of order $18$. Its full preimage has order $6$ and consists of the elements $u(0,0,c)t^\epsilon$ for $c\in F$ and $\epsilon\in\{0,1\}$. Its intersection with $N$ is precisely the center. The quotient complement lifts first to that supplement, where splitting over the center gives a complement in $G$.

## Two tests of the hypotheses and conclusion

In the additive group $C_4=\mathbb Z/4\mathbb Z$, take $N=\{0,2\}$. Here $|N|=[G:N]=2$. A complement would map isomorphically to $G/N\cong C_2$, so its nonidentity element would have order two and would be odd. The odd elements $1$ and $3$ both double to $2$, and $2$ itself lies in $N$. Thus there is no complement. The factor-set calculation in [§13.4.46](13-abelian-hall-complements.md) exhibits this same obstruction.

In $S_3$, compose permutations from right to left and take $N=\langle(123)\rangle$ and $H=\{1,(12)\}$. The sign map has kernel $N$ and restricts to an isomorphism on $H$. Thus $N$ is normal Hall, since $|N|=3$ and its index is $2$, and $H$ is a complement. The coset $N(12)$ consists of $(12),(13),(23)$. Conjugation by $(123)$ sends $(12)$ to $(23)$, outside $H$. A complement need not be normal. Each of the three transpositions generates a complement, and conjugating by $(123)$ cycles through them.

## Notes on the proof and its use

The theorem is classical and is named for Issai Schur and Hans Zassenhaus. Keith Conrad's notes give the Sylow normalizer argument and the reduction through a minimal normal subgroup. The induction here ends with the earlier abelian average. It uses elementary finite-group theory and that average, with no use of Feit–Thompson. The conjugacy theorem proved in §13.4.46 applies to abelian kernels. The general theorem above asserts existence. [Classical and formal sources](../sources/SOURCES.md#ch13-schur-zassenhaus-sources)

[§13.4.51](13-schur-zassenhaus-solvable-conjugacy.md) compares two complements when the normal Hall kernel is solvable. It uses the existence result above to supply complements and the abelian-kernel conjugacy of §13.4.46 to compare their lifts.

The Frattini argument in the normalizer lemma concerns the position of a Sylow subgroup inside a normal subgroup and the ambient group. The [Frattini quotient and Burnside basis theorem](13-frattini-burnside-basis.md) concern generators of a fixed finite $p$-group. Here the subgroup used to conclude commutativity is the center.

Thomas Browning's pinned Mathlib proof uses the same order induction. Its final abelian step compares left transversals via a product over the quotient, then takes a stabilizer. The English proof is **[Expository]** and uses the already proved factor-set average at that step. [Declaration-level mapping](../sources/SOURCES.md#ch13-schur-zassenhaus-sources)

In the archive proof of Proposition 13.11, the direct call to `Subgroup.exists_right_complement'_of_coprime` takes a normal Sylow $p$-subgroup $P$ of an admissible finite group $E$ and uses the coprimality of its order and index. The next two lines reverse the complement order and compose the quotient map with the inverse of its restriction to $H$. For each $g\in E$ this yields $g=\pi(g)s$ with $s\in P$. Admissibility supplies that $s$ commutes with $\pi(g)$. The Brauer-lift argument on the prime-to-$p$ complement constructs the virtual power sums, which are pulled back by $\pi$. The proof uses the commuting decomposition and injectivity of iterated Frobenius to compare the eigenvalue multisets. The archive's private `lu_conj` compares two lifts through an abelian kernel in the separate local lifting argument `lu_abs`. [Proposition 13.11](13-greens-theorem-and-the-literature-layer.md#prop-13-11) · [Call sites](../sources/SOURCES.md#ch13-schur-zassenhaus-sources)
