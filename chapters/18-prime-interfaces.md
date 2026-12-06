# Degree-one prime ideals, ramification, and Frobenius selection

<a id="ch18-prime-interfaces"></a>

**Status: living draft.** The interface proofs and calculations below are textbook exposition. The declaration table records the precise archive bodies read for this chapter.

## Motivation

A prime-selection theorem is useful only if the chosen prime comes with the hypotheses needed in the next argument. Here there are three tests. The Stickelberger proof wants a prime in a given ideal class whose residue field is the field of integers modulo a rational prime. The twisted Selmer interface also asks that the prime of the base field be unramified over $\mathbb Q$. To prescribe Frobenius in a finite extension, both arguments need to distinguish ramification in that extension from ramification of the base field over $\mathbb Q$.

The [cyclotomic crossing companion](18-chebotarev-cyclotomic-crossing.md) supplies the finite-avoidance theorem used here. It also gives the Dirichlet density proof, the fixed-coset multiplicity and the argument for Gassmann equivalence at ramified Euler factors. We use its existence theorem and follow the fields returned by the selector into [Chapter 10 §10.4.13](10-congruence-modules-to-sha.md#10413-choosing-the-auxiliary-primes-in-a-common-galois-quotient) and [Chapter 11, Lemma 2](11-stickelberger-theorem.md#step-2-choosing-a-prime-of-rational-prime-norm-in-every-ideal-class).

## Example: three primes in the Gaussian integers

Set $K=\mathbb Q(i)$, so that $\mathcal O_K=\mathbb Z[i]$ and complex conjugation is the nonidentity element of $\operatorname{Gal}(K/\mathbb Q)$. Reducing the presentation $\mathbb Z[X]/(X^2+1)$ modulo $p$ gives the following primes. The last column gives the arithmetic Frobenius in the decomposition group modulo inertia at the indicated prime of $K/\mathbb Q$.

| $p$ | Prime $v$ of $\mathbb Z[i]$ | $e(v/p)$ | $f(v/p)$ | Residue field | $N(v)$ | Arithmetic Frobenius |
|---|---|---|---|---|---|---|
| $2$ | $(1+i)$ | $2$ | $1$ | $\mathbb F_2$ | $2$ | Identity in the trivial quotient. Both identity and conjugation lift it. |
| $5$ | $(5,i-2)$ and $(5,i+2)$, each | $1$ | $1$ | $\mathbb F_5$ | $5$ | Identity at each prime, with trivial decomposition group. |
| $3$ | $(3)$ | $1$ | $2$ | $\mathbb F_9$ | $9$ | Conjugation, with trivial inertia. |

At $2$ the identity $(1+i)^2=2i$ gives $(2)=(1+i)^2$ as ideals. The quotient by $(1+i)$ has $i=-1=1$ and is $\mathbb F_2$. There is one prime above $2$, so the entire Galois group stabilizes it. Both automorphisms induce the identity on the residue field.

At $5$ the factorization $X^2+1=(X-2)(X+2)$ in $\mathbb F_5[X]$ has distinct factors. The two quotient maps given by $i\mapsto 2,-2$ have distinct maximal kernels. The Chinese remainder theorem identifies their product quotient with $\mathbb Z[i]/(5)$, so the product of the two prime ideals equals $(5)$. Conjugation interchanges the primes and the fifth-power map is the identity on each residue field.

At $3$ the polynomial $X^2+1$ has no root in $\mathbb F_3$, so $(3)$ itself is prime with quotient of size $9$. This prime occurs once in the factorization of $(3)$. In its residue field $\bar i^3=-\bar i$, which identifies the third-power map with conjugation. The exponent in this last column is $3$ because the base is $\mathbb Q$. If this same prime $(3)$ of $K$ were the base prime for an extension over $K$, the exponent would be $N((3))=9$.

In particular $(1+i)$ is a degree-one prime of prime norm with absolute ramification index $2$. It satisfies even the relative unramifiedness test for the tower $\mathbb Q\subset K\subset K$: the upper extension is the identity and has trivial relative inertia. This is a counterexample to a pointwise implication from the degree-one and relative conditions to absolute unramifiedness. An existence assertion that permits choosing a different prime can still arrange absolute unramifiedness by enlarging the forbidden set.

## Definitions and the norm test

For a number field $F$, let $v$ be a nonzero prime ideal of $\mathcal O_F$ and write $v\cap\mathbb Z=(p)$. The absolute residue degree is $f(v/p)=[\mathcal O_F/v:\mathbb F_p]$. The absolute ramification index $e(v/p)$ is the exponent of $v$ in $p\mathcal O_F$. Relative to a finite extension $L/F$ and a prime $w$ over $v$, $e(w/v)$ is instead the exponent of $w$ in $v\mathcal O_L$, and $f(w/v)=[\mathcal O_L/w:\mathcal O_F/v]$. The tower law for residue fields gives $f(w/p)=f(w/v)f(v/p)$. The ramification indices multiply as $e(w/p)=e(w/v)e(v/p)$, by extending the prime factorization of $p\mathcal O_F$ to $\mathcal O_L$ and reading the exponent at $w$. In a finite Galois extension the indices are the same at all primes over $v$, so relative unramifiedness can be tested by $e(w/v)=1$ for one such $w$.

**Lemma 1 (Norm and finite absolute ramification).** For every $v$ as above,
$$
N(v)=\lvert\mathcal O_F/v\rvert=p^{f(v/p)}.
$$
Thus $N(v)$ is a rational prime exactly when $f(v/p)=1$, in which case $N(v)=p$. The set
$$
R_F=\{v : e(v/p(v))\ne 1\},\qquad (p(v))=v\cap\mathbb Z,
$$
is finite.

**Proof.** The residue field is an $f(v/p)$-dimensional vector space over $\mathbb F_p$. Since that dimension is positive, its cardinality is prime precisely in dimension one. Each prime in $R_F$ lies over a rational prime dividing the nonzero discriminant of $F$, by the discriminant criterion. There are finitely many such rational primes and finitely many primes over each. The archive expresses the two conclusions as separate conjuncts. Its finiteness proof bounds the norm using $p\le \lvert\operatorname{disc} F\rvert$ and $N(v)\mid N(p\mathcal O_F)=p^{[F:\mathbb Q]}$. [Milne, *Algebraic Number Theory*, Theorem 3.35, pp. 59–60](https://www.jmilne.org/math/CourseNotes/ANT.pdf#page=61)

For a finite Galois extension $L/F$, the decomposition group $D(w/v)$ stabilizes $w$. Its action on $k(w)=\mathcal O_L/w$ has kernel $I(w/v)$, the inertia subgroup. The decomposition–inertia exact sequence identifies $D(w/v)/I(w/v)$ with $\operatorname{Gal}(k(w)/k(v))$ and gives $\lvert I(w/v)\rvert=e(w/v)$. The residue Frobenius is $x\mapsto x^{N(v)}$. Each of its lifts to $D(w/v)$ satisfies the arithmetic congruence at $w$. The lifts form one inertia coset, a singleton whenever $w/v$ is unramified. [Milne, *Algebraic Number Theory*, Proposition 8.10 and §8, pp. 139–142](https://www.jmilne.org/math/CourseNotes/ANT.pdf#page=141)

For an algebraic closure $\Omega$ of $F$, a prolongation of $v$ is a valuation ring $B$ of $\Omega$ whose maximal ideal $\mathfrak m_B$ contracts to $v$ on $\mathcal O_F$. Write $G_F=\operatorname{Gal}(\Omega/F)$. The group $D_B$ stabilizes $B$, and $I_B$ is the kernel of the action of $D_B$ on $B/\mathfrak m_B$. The predicate $\operatorname{IsFrob}(B,N(v),\sigma)$ means $\sigma\in D_B$ and
$$
\sigma(x)-x^{N(v)}\in\mathfrak m_B\qquad (x\in B).
$$
This is arithmetic Frobenius. The archive writes membership in $B$ as valuation $\le 1$ and membership in $\mathfrak m_B$ as valuation $<1$. We use the standard compatibility of inertia with finite Galois quotients: the image of $I_B$ in $\operatorname{Gal}(L/F)$ is $I(w/v)$ for the contraction $w$ of $B$. This is the finite restriction of the absolute decomposition and inertia groups. [Chapter 18 §18.3.11](18-auditing-the-published-layer-case-studies.md#18311-frobenius-elements-at-a-place-existence-inertia-cosets-and-conjugation)

**Lemma 2 (Restriction at the same prolongation).** Let $L/F$ be finite Galois inside $\Omega$, let $B$ lie over $v$, and suppose $\operatorname{IsFrob}(B,N(v),\sigma)$. Put $w=\mathfrak m_B\cap\mathcal O_L$. Then $\sigma|_L$ is an arithmetic Frobenius lift at $w/v$, with exponent $N(v)$. If $I_B\subseteq\operatorname{Gal}(\Omega/L)$, this is the unique arithmetic Frobenius element at $w/v$.

**Proof.** All algebraic integers of $L$ belong to $B$. They are integral over $\mathbb Z\subseteq B$ and $B$ is integrally closed. Contraction gives a prime $w$ over $v$, and $w$ is nonzero because it contains the image of $v$. The automorphism $\sigma$ preserves both $L$ and $B$, so it preserves $w$. For every $x\in\mathcal O_L$ its Frobenius congruence lies in $\mathfrak m_B\cap\mathcal O_L=w$, proving the assertion about residue action. The exponent remains $N(v)$ because the base of the finite restriction is still $F$. The inertia condition makes $I(w/v)$ trivial. Any two lifts of the same residue automorphism at $w$ differ by inertia, which gives uniqueness.

If the prolongation changes to $tB$ with $t\in G_F$, the congruence at $tB$ is satisfied by $t\sigma t^{-1}$: apply the congruence at $B$ to $t^{-1}x$ and transport it by $t$. The restricted element changes by conjugation with $t|_L$. Thus choosing the prolongation allows a particular representative of the Frobenius conjugacy class to be specified. The uniqueness statement in the lemma holds at the chosen prime and in the finite unramified extension. [Chapter 18 §18.3.11](18-auditing-the-published-layer-case-studies.md#18311-frobenius-elements-at-a-place-existence-inertia-cosets-and-conjugation)

## The finite-avoidance interface

<a id="finite-avoidance-interface"></a>

**Theorem 3 (Prescribed Frobenius with finite avoidance).** Let $F$ be a number field, $\Omega$ an algebraic closure, and $L/F$ a finite Galois subextension of $\Omega/F$. For every $a\in\operatorname{Gal}(L/F)$ and every finite set $S$ of nonzero primes of $\mathcal O_F$ there exist $v$, $B$ and $\sigma$ such that
$$
\begin{gathered}
v\notin S,\qquad f(v/p)=1,\quad v\cap\mathbb Z=(p),\\
B\text{ lies over }v,\qquad I_B\subseteq \operatorname{Gal}(\Omega/L),\\
\operatorname{IsFrob}(B,N(v),\sigma),\qquad \sigma|_L=a .
\end{gathered}
$$
In particular, $N(v)=p$, and the prime $w$ contracted from $B$ is unramified over $v$ in $L/F$ and has arithmetic Frobenius $a$.

**Proof.** The existence statement is the degree-one finite-avoidance theorem from the [cyclotomic crossing companion](18-chebotarev-cyclotomic-crossing.md#reading-the-two-lean-proofs), formulated in the archive as `ChebotarevDegreeOne`. The last assertion follows from Lemmas 1 and 2. In the producer `chebotarevDegreeOne'`, lines 26–37 exclude the given $S$ and the relative inertia exceptions, via the finite-fiber map from primes of the auxiliary field. Lines 38–43 return the same valuation ring after scalar restriction and take the first conjunct of the norm-and-ramification lemma to obtain $f(v/p)=1$. Lines 44–64 identify $\sigma|_L$ using the auxiliary cyclotomic label. These steps give the displayed output for the supplied $S$. For a choice with $e(v/p)=1$, apply the theorem with $S\cup R_F$. This gives a new witness with the same target and with both exclusions.

**Corollary 4 (The open normal quotient interface).** Let $U$ be an open normal subgroup of $G_F$ with the Krull topology, let $g\in G_F$, and let $A$ be a finite set of primes of $F$. There exist $v\notin A$ with $f(v/p)=e(v/p)=1$, a prolongation $B$ over $v$ with $I_B\subseteq U$, and a Frobenius lift $\sigma$ at $B$ satisfying $\sigma g^{-1}\in U$. As universally quantified selection principles, this statement and Theorem 3 are equivalent.

**Proof.** An open subgroup of a profinite group is closed and has finite index. By the Galois correspondence, $L=\Omega^U$ is finite Galois over $F$, and restriction $\rho:G_F\to\operatorname{Gal}(L/F)$ has kernel $U$. Use Theorem 3 for $a=\rho(g)$ and the finite set $A\cup R_F$. Avoiding $A$ and avoiding $R_F$ give the two different exclusion conclusions, and relative inertia lands in $U$. Finally
$$
\rho(\sigma g^{-1})=\rho(\sigma)\rho(g)^{-1}=1 .
$$
Conversely, start from $L/F$, $a$ and $S$ as in Theorem 3. Take $U=\operatorname{Gal}(\Omega/L)$ and choose a lift $g$ of $a$ by surjectivity of restriction. Use the quotient interface with $A=S$. Then $\sigma g^{-1}\in U$ gives $\sigma|_L=a$, and the other outputs give Theorem 3 after dropping $e(v/p)=1$. In Lean the reverse step turns the finite set $S$ into a `Finset`.

This is the exact passage from `ChebotarevDegreeOne` to `TwSys.Cheb`. Lines 32–36 of `ChebotarevDegreeOneIffCheb.lean` introduce $R_F$ before selection. The field $F$ in the absolute ramification test is the field on which the selector places $v$. For example, the Chapter 10 consumer `exists_pick` instantiates $F$ with the CM field of its host and $U$ with its common open normal subgroup. At lines 209–210 it obtains a degree-one prime and a representative over some $B$ and discards the $e=1$ witness at that call. At lines 227–235 it transports Frobenius from the prolongation used for selection to the prolongation fixed by its own data, using conjugation and the fact that lifts at the same prolongation differ by inertia inside $U$. [Chapter 10 §10.4.13](10-congruence-modules-to-sha.md#10413-choosing-the-auxiliary-primes-in-a-common-galois-quotient)

## The ideal-class consumer

<a id="prime-norm-ideal-classes"></a>

Let $H/K$ be the Hilbert class field for the ordinary ideal class group. We use the class-field theorem that $H/K$ is finite abelian and unramified at every finite prime, with real places split, and that arithmetic reciprocity identifies $\mathrm{Cl}(\mathcal O_K)$ with $\operatorname{Gal}(H/K)$. The identification $\operatorname{Art}_{H/K}$ sends the class of any finite prime $v$ to the arithmetic Frobenius at a prime of $H$ above $v$. Since the group is abelian, the conjugacy class is a singleton. [Milne, *Class Field Theory*, Theorem 0.4, p. 4](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=13) · [Theorem 0.8, p. 9](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=18) · [Modulus-one ray classes](11-ray-class-modulus-one.md)

**Lemma 5 (Inverse Artin value of a lift).** If $B$ lies over a prime $v$ of $K$ and $\sigma\in G_K$ satisfies $\operatorname{IsFrob}(B,N(v),\sigma)$, then
$$
\operatorname{Art}_{H/K}^{-1}(\sigma|_H)=[v].
$$

**Proof.** Contract $\mathfrak m_B$ to $\mathcal O_H$ to obtain $w$ over $v$. By Lemma 2 the restriction $\sigma|_H$ induces the $N(v)$-power map at $w$. The Frobenius representing $\operatorname{Art}_{H/K}([v])$ induces the same map at that very $w$, so the quotient of these two elements belongs to $I(w/v)$. The Hilbert class field theorem makes this inertia group trivial, and applying the inverse Artin isomorphism proves the assertion. The archive's `artFrob` first uses `place_between` and `res_frob` for the contraction and congruence. It then compares the two lifts by `mul_inv_mem_inertia`, proves the inertia group has cardinality one from the relative ramification index, and rewrites the canonical lift using `hilbertClassFieldArtinEquiv_mk0`. Here `artCl` is inverse Artin composed with restriction and `primeCl v` is $[v]$. The relative unramifiedness used in this argument comes from $H/K$ itself.

**Corollary 6 (Prime norm in every ideal class).** For every number field $K$, every finite set $S$ of nonzero primes of $K$ and every $c\in\mathrm{Cl}(\mathcal O_K)$ there is $v\notin S$ with $N(v)$ a rational prime and $[v]=c$.

**Proof.** Apply Theorem 3 to $H/K$ with target $a=\operatorname{Art}_{H/K}(c)$ and the original set $S$. Lemma 1 turns $f(v/p)=1$ into prime norm, and Lemma 5 gives $[v]=\operatorname{Art}_{H/K}^{-1}(a)=c$. In `DegOne.lean:13–21` the relative inertia witness from the selector is discarded because `artFrob` has its own Hilbert-class-field argument. The proof uses no absolute ramification-index field.

**Use in Stickelberger's theorem.** The next caller, `Stick.carryAll`, takes $K=\mathbb Q(\zeta_M)$ and $S$ the primes dividing $(M)$. The norm $p=N(v)$ gives the reduction map to $\mathbb F_p$. If $p\mid M$ then $M\in v$ since $p\in v$, contrary to $v\notin S$. Hence $p\nmid M$, which pays for the cyclotomic root and character calculations of the following step. The class identity lets the caller substitute this prime into the class-group product. These are the fields actually used by the caller. [Chapter 11, Steps 2–4](11-stickelberger-theorem.md#step-2-choosing-a-prime-of-rational-prime-norm-in-every-ideal-class)

## Notes on sources and scope

The following paths are relative to `lean/src` in [archive A2](../sources/SOURCES.md#a2), tarball SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`, with Mathlib pinned to `0df444a360eaa60ab8c11dca51a86af692955474`. In the table, `AV` abbreviates `Development/AbelianVarietyTheory` and `GL` abbreviates `Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary`.

| Role | Declaration and location | Reading |
|---|---|---|
| Original theorem | `ChebotarevDegreeOne`, `AV/PublishedTheorems/GaloisCohomology₂/ChebotarevDegreeOneIffCheb.lean:12–18`; `chebotarevDegreeOne'`, `AV/Proofs/InertiaEigenvalues/ChebotarevDegreeOne.lean:17–64` | [Lean, read]. Finite avoidance, absolute degree one and relative inertia at the chosen prolongation. |
| Norm test and extra exclusion | `absNorm_prime_iff_inertiaDeg_eq_one_and_finite_ramified`, `AV/Proofs/FoundationProofs/AbsNormPrimeIffInertiaDegEqOneAndFiniteRamified.lean:8–64` | [Lean, read]. The norm equivalence and finiteness have distinct proofs. |
| Stronger output and conversion | `TwSys.Cheb`, `AV/Definitions/NonGaloisDescent/GaloisSideTwistedSelmerAuxiliaryPrimes.lean:11–14`; `chebotarevDegreeOne_iff_cheb`, `AV/PublishedTheorems/GaloisCohomology₂/ChebotarevDegreeOneIffCheb.lean:20–47`; `cheb_holds`, `AV/Proofs/InertiaEigenvalues/ChebotarevDegreeOne.lean:66–67` | [Lean, read]. Enlarge the forbidden set forward, and forget the extra witness in reverse. |
| Place and restriction | `IsPlaceOver`, `normV`, `Inertia`, `IsFrob`, `Formalism/ConjugateSelfDual/Statement.lean:20–29`; `Ine`, `ReciprocityTheory/GaloisValuations/Global.lean:45–69`; `place_between`, `res_frob`, `GL/KummerTheory/ArtFrob.lean:10–76` | [Lean, read]. Same valuation ring, contracted prime and base norm. |
| Chapter 10 consumer | `Pick` and `exists_pick`, `AV/Proofs/InertiaEigenvalues/ExistsAuxiliaryPrimesPrescribedFrobenius.lean:195–235` | [Lean, read]. Call the quotient selector and then compare prolongations. |
| Hilbert class field inputs | `isUnramifiedEverywhere_hilbertClassField`, `hilbertClassFieldArtinEquiv`, `hilbertClassFieldArtinEquiv_mk0`, `GroundTheory/GlobalFields/ClassFieldConsequences/HilbertClassField.lean:31–47,69–81` | [Lean, read] for the local wrappers. The underlying ray class field and reciprocity theorems are inherited [Lean]. |
| Chapter 11 consumer | `artFrob`, `GL/KummerTheory/ArtFrob.lean:81–97`; `artCl`, `GL/KummerTheory/ClPullApply.lean:10–12`; `primeCl`, `GL/KummerTheory/Mk0IdMapCongr.lean:16–17`; `Stick.degOne`, `GL/StickelbergerTheorem/DegOne.lean:8–21`; `Stick.carryAll`, `GL/StickelbergerTheorem/CarryAll.lean:9–30` | [Lean, read]. Identify the class by the same prime and pass prime norm and avoidance to reduction. |

The earlier same-source review of the crossing companion covered the density proof, fixed-coset descent, Gassmann argument and the mismatch in the old Lemma 2 wording. Its scope was the preceding text and the interface issue it identified. The present chapter uses those results and supplies the interface exposition and corrected consumer proof at author level. The cited archive bodies were read at the fixed pin. No Lean kernel replay was performed for this chapter. [Source ledger](../sources/SOURCES.md#ch18-prime-interfaces-sources)
