# 13.4.29 Primary torsion as an internal direct sum

[Expository].

## Why different primes are separated first

The cyclic decomposition of a primary block starts with a single irreducible and a module whose elements are killed by powers of that irreducible. To use it for an arbitrary matrix, we first need to find the different primary blocks inside the same polynomial module. Chapter 9 isolates kernels of coprime powers of linear factors by congruences. The same construction works with ideals whose prime powers may have no generators. Over a polynomial ring it also handles irreducibles of degree greater than one. [Chapter 9, independence of generalized eigenspaces](09-heights-slopes-and-near-orthogonality.md#9411-independence-of-generalized-eigenspaces)

## A calculation over the integers

Let $M=\mathbb Z/(72)\oplus\mathbb Z/(12)$. Its annihilator is $(72)$ since $72$ kills both summands and any common annihilator must kill $(1,0)$. As $72=8\cdot9$, use the scalars $9$ and $64$. Their residues modulo $8$ and $9$ are respectively $(1,0)$ and $(0,1)$, and $9+64=73\equiv1\bmod72$. The projections on the original module are $\pi_2(a,b)=(9a,9b)$ and $\pi_3(a,b)=(64a,64b)$. The two congruences give idempotence and orthogonality on both coordinates because $12\mid72$.

| Primary block in $M$ | Internal generators | Cyclic quotients |
| --- | --- | --- |
| $M[(8)]=\ker(8:M\to M)$ | $(9,0),(0,9)$ | $\mathbb Z/(8),\mathbb Z/(4)$ |
| $M[(9)]=\ker(9:M\to M)$ | $(64,0),(0,64)$ | $\mathbb Z/(9),\mathbb Z/(3)$ |

The orders of the generators in this order are $72/\gcd(72,9)=8$, $12/\gcd(12,9)=4$, $72/\gcd(72,64)=9$, and $12/\gcd(12,64)=3$. The generators in each row span the image of its projector. The corresponding prime power kills that image, and the projector fixes every vector killed by the power. Thus the rows exhaust the indicated kernels.

All four cyclic coordinates of $(a,b)$ are $(a\bmod8,b\bmod4,a\bmod9,b\bmod3)$. Recover the original vector by $(u,v,s,t)\mapsto(9u+64s,9v+64t)$ in the original quotient rings. Changing a lift of any coordinate changes the output by a multiple of its original modulus, by the computed orders. Reducing the recovered pair modulo $8,4,9,3$ returns the four inputs. Recovering after reduction gives $(73a,73b)=(a,b)$. For instance, $(35,11)$ projects to $(27,3)$ and $(8,8)$, with cyclic coordinates $(3,3,8,2)$. The projected vectors add to the original one.

## Definitions

Let $R$ be a Dedekind domain and $M$ an $R$-module. For an ideal $I$, write $M[I]=\{x\in M: ax=0\text{ for every }a\in I\}$. For a nonzero prime ideal $\mathfrak p$, its primary submodule is $M_{\mathfrak p}^{\mathrm{tor}}=\bigcup_{n\ge1} M[\mathfrak p^n]$. These submodules increase with the power, so the larger of two witness exponents works for both vectors. Write $\operatorname{Ann}_R(x)=\{a:ax=0\}$ and $\operatorname{Ann}_R(M)=\{a:aM=0\}$. The torsion hypothesis is $\operatorname{Ann}_R(x)\ne(0)$ for every $x$. An internal direct sum means the canonical map from the external direct sum of the given submodules to $M$, sending a finitely supported tuple to its sum, is an $R$-linear isomorphism. This fixes the inclusions into the original module.

## Projectors for comaximal ideals

**Lemma.** Let $I_1,\ldots,I_s$ be pairwise comaximal ideals of a commutative ring $R$, and let $J=\prod_i I_i$. Then $M[J]$ is the internal direct sum of the $M[I_i]$.

*Proof.* For each $j\ne i$ write $1=a_{ij}+b_{ij}$ with $a_{ij}\in I_i$ and $b_{ij}\in I_j$. Set $c_i=\prod_{j\ne i}b_{ij}$. It lies in the product of the other ideals and is $1$ modulo $I_i$. This is the ideal version of the complementary-factor step from Chapter 9, and shows $I_i+\prod_{j\ne i}I_j=R$. For comaximal ideals $U,V$, an element $x\in U\cap V$ satisfies $x=xu+xv\in UV$ when $u+v=1$, $u\in U$, $v\in V$. Induction, using comaximality with the product, gives $\bigcap_i I_i=J$. Hence $\sum_i c_i-1\in J$ and $I_ic_i\subseteq J$.

For $x\in M[J]$, the elements $c_ix$ belong to $M[I_i]$ and sum to $x$. Conversely each $M[I_i]$ lies in $M[J]$. Multiplying a relation $\sum_i x_i=0$ with $x_i\in M[I_i]$ by $c_k$ leaves just $x_k=0$. Each summand consequently meets the sum of the other summands in zero. Any other scalar with the same congruences differs from $c_i$ by an element of $J$ and gives the same projection on $M[J]$. The empty family gives $J=R$ and $M[R]=0$. [Milne, Theorem 1.14, printed pp. 19–20](https://www.jmilne.org/math/CourseNotes/ANT.pdf#page=22)

Distinct nonzero prime ideals of a Dedekind domain are maximal, hence comaximal. Their positive powers are comaximal too. If $u+v=1$ with $u\in\mathfrak p$, $v\in\mathfrak q$, expand $(u+v)^{m+n-1}$. Every term lies in $\mathfrak p^m$ or $\mathfrak q^n$, so $1\in\mathfrak p^m+\mathfrak q^n$.

## The primary submodules of a torsion module

**Theorem.** For every torsion module $M$ over a Dedekind domain, the canonical sum map $S:\bigoplus_{\mathfrak p\ne(0)\text{ prime}}M_{\mathfrak p}^{\mathrm{tor}}\to M$ is an isomorphism.

*Existence.* For $x\in M$, factor its nonzero annihilator ideal as $\operatorname{Ann}_R(x)=\prod_{\mathfrak p\in F_x}\mathfrak p^{n_{\mathfrak p}}$, with distinct primes and positive exponents. Ideal factorization supplies the finite set $F_x$. The unit ideal is the empty product and occurs for $x=0$. Apply the lemma to this factorization and $x\in M[\operatorname{Ann}_R(x)]$. Its finite decomposition has components $c_{\mathfrak p}x\in M_{\mathfrak p}^{\mathrm{tor}}$. Each prime in the factorization contributes a nonzero component. Indeed, if $c_{\mathfrak p}x=0$, then $c_{\mathfrak p}\in\operatorname{Ann}_R(x)\subseteq\mathfrak p^{n_{\mathfrak p}}$, contrary to $c_{\mathfrak p}\equiv1$ modulo this proper ideal. Over a field there are no nonzero prime ideals and the only torsion module is zero. [Milne, Theorem 3.7, printed p. 49](https://www.jmilne.org/math/CourseNotes/ANT.pdf#page=51)

*Uniqueness and recovery.* For any finite relation $\sum_{\mathfrak p\in F}y_{\mathfrak p}=0$ with $y_{\mathfrak p}\in M_{\mathfrak p}^{\mathrm{tor}}$, choose one killing exponent for each term. Apply the lemma to those powers. The projector for each prime fixes its term and kills every other term, so the tuple is zero. Comparing two decompositions uses the union of their supports. Thus the unique component tuple of $x$ is the inverse image under $S$. The inverse is linear because adding or scaling component tuples gives a decomposition of the corresponding sum or scalar multiple. This gives both composites even with infinitely many nonzero primary blocks. There is a global coordinate projection for each prime. Its value at $x$ is computed using $F_x$, with zero at primes outside $F_x$. The scalars used in the calculation may depend on $x$.

## Finite generation over a PID and the cyclic coordinates

Suppose $R$ is a PID and $M$ is finitely generated and torsion. Take a nonzero scalar killing each generator. Their product $a$ is nonzero and kills all of $M$. Write the actual module annihilator as $(d)$, where $d\mid a$, and factor $d$ up to a unit as $\prod_{i\in I}p_i^{n_i}$ with nonassociate irreducibles $p_i$ and positive exponents $n_i$. The set $I$ is finite, and a unit $d$ gives the zero module. The lemma on $M[(d)]=M$ gives projections $\pi_i$ onto $M_i=\ker(p_i^{n_i}:M\to M)$. These are the full primary submodules at $(p_i)$. Uniqueness in the all-primes theorem identifies the finite decomposition of any vector in a single primary submodule with that vector in its own coordinate. In particular the primary submodules outside this list are zero. If some listed $M_i$ were zero, the product of the remaining powers would kill all the summands and hence all of $M$. This product does not belong to $(d)$.

Each $M_i$ is generated by the projections of the original finite generating family. The published one-prime decomposition gives an $R$-linear isomorphism $\phi_i:M_i\to\bigoplus_{j\in J_i} R/(p_i^{k_{ij}})$ with $J_i$ finite. Exponent zero is permitted and gives a zero quotient. Let $D=\bigoplus_{(i,j):\,i\in I,\, j\in J_i}R/(p_i^{k_{ij}})$, and write $\iota_i:M_i\hookrightarrow M$ for the inclusion. The two maps on the same $M$ are

$\Phi(x)_{ij}=(\phi_i\pi_i x)_j,\qquad \Psi((u_{ij}))=\sum_{i\in I}\iota_i\,\phi_i^{-1}((u_{ij})_{j\in J_i}).$

In $\Psi\Phi$, each $\phi_i^{-1}$ recovers $\pi_i x$ and the sum returns $x$. In $\Phi\Psi$, the map $\pi_i\iota_h$ is zero for $h\ne i$ and the identity for $h=i$. The $i$-th tuple returns to itself under $\phi_i\phi_i^{-1}$. This yields the finite cyclic-quotient equivalence on the entire module. A prime labels one primary block and can occur in several cyclic coordinates within it. [Chapter 13, one-prime cyclic splitting](13-greens-theorem-and-the-literature-layer.md#134611-lifting-torsion-classes-and-splitting-off-a-cyclic-factor)

## The original matrix and its polynomial action

Let $A$ be any square matrix on the finite-dimensional column space $V=K^n$ over any field $K$. Give the same vector space the action $f\cdot v=f(A)v$ of $K[X]$, and denote the resulting module by $V_A$. Any $K$-basis generates it as a $K[X]$-module by using constants. A linear dependence among the powers of $A$ in the finite-dimensional endomorphism space gives a nonzero polynomial annihilating $A$. The pinned source uses the nonzero minimal polynomial. Apply the PID equivalence to $V_A$. If $o:V\to V_A$ is the underlying $K$-linear identification, set $L=\Phi o$. On $D$ let $C$ act by multiplication by $X$ in each quotient. Then $LA=CL$ because $o(Av)=X\cdot o(v)$ and $\Phi$ is $K[X]$-linear. Thus $A=L^{-1}CL$ with $L^{-1}=o^{-1}\Psi$. In the residue bases of the monic moduli, the blocks of $C$ are companion matrices of powers of irreducibles. This includes higher-degree factors and the zero-dimensional case.

In `ExistsBilinCyclic.lean:164–198`, line 170 obtains $\Phi$. Lines 171–172 select the published forms on its cyclic quotients. Lines 173–186 use the coordinate maps after restricting scalars. Line 193 uses $\Phi^{-1}$ on a tuple supported at one coordinate. In `SimilarTranspose.main`, lines 205–208 give the original space its polynomial action, apply the torsion-form construction, and pull the resulting form back along $o$ on both inputs. Line 212 identifies the two $X$-actions with $A$. The published balance and left-radical argument yields an invertible $P$ with $PA=A^{\mathsf T}P$. [Chapter 13, transpose similarity and the flip](13-harish-chandra-product-commutativity.md#from-transpose-similarity-to-the-flip)

## A calculation over the field of two elements

Take $R=\mathbb F_2[X]$, $q=X^2+X+1$, $f=X^2q^2=X^6+X^4+X^2$, and $h=Xq=X^3+X^2+X$. The quadratic $q$ is irreducible since its values at $0$ and $1$ both equal $1$. Start with $V=R/(f)\oplus R/(h)$ as a nine-dimensional vector space in the two residue bases. Write $C(g)$ for multiplication by $X$ in the ordered basis $1,X,\ldots,X^{\deg g-1}$ of $R/(g)$. The original matrix is $A=C(f)\oplus C(h)$. The first five and first two columns, respectively, are the next basis vectors, and the final columns are the coefficients of $X^4+X^2$ and $X^2+X$. The evaluation module of $A$ is therefore the given $R$-module. Its annihilator is $(f)$ since $h\mid f$ and the class of $(1,0)$ has annihilator $(f)$.

The polynomial $E_X=q^2=1+X^2+X^4$ is $1$ modulo $X^2$ and $0$ modulo $q^2$. The polynomial $E_q=X^2+X^4$ has the opposite congruences. Their sum is $1$. The projectors on $V$ are $E_X(A)=\operatorname{id}_V+A^2+A^4$ and $E_q(A)=A^2+A^4$. They act by the displayed polynomials on each original residue pair. Reduction modulo $f$ and $h$ gives idempotence and zero product. Their images are $\ker A^2$ and $\ker q(A)^2$: the corresponding power kills its projector, and a vector killed by that power is fixed.

| Primary block | Internal generators | Cyclic quotients |
| --- | --- | --- |
| $\ker A^2$ | $(E_X,0),(0,E_X)$ | $R/(X^2),R/(X)$ |
| $\ker q(A)^2$ | $(E_q,0),(0,E_q)$ | $R/(q^2),R/(q)$ |

For example, $rE_X$ vanishes modulo $f$ exactly when $X^2$ divides $r$. Reduction modulo $X^2$ gives necessity, and divisibility by $q^2$ is automatic. Modulo $h$, the same reasoning uses $X$ and $q$. The two checks for $E_q$ interchange the factors. These are the exact cyclic relations, and the images of both projectors consist of the indicated generated pairs. The table exhausts both blocks.

Take cyclic coordinates by reducing $(u,v)$ to $(u\bmod X^2,v\bmod X,u\bmod q^2,v\bmod q)$. In the other direction use

$(a,b,c,d)\longmapsto(E_Xa+E_qc\bmod f,\ E_Xb+E_qd\bmod h).$

The cyclic relations make this formula independent of representatives. Reducing again returns each input by the four congruences. For an original $(u,v)$, reducing before reconstruction gives the same result as multiplying both entries by $E_X+E_q=1$. For instance, $(1+X^2,1+X)$ projects to $(q^2,q)$ and $(X^4,X^2)$ and has cyclic coordinates $(1,1,1+X^2,1+X)$.

The four coordinate maps commute with multiplication by $X$. In the new bases the final columns of the four companion blocks are the coefficients of $0$, $0$, $1+X^2$, and $1+X$, respectively. All other columns shift to the next basis vector. Multiplying a cyclic basis vector $X^j$ and then recovering acts as multiplication by $X$ on $E_X X^j$ or $E_q X^j$ in its original quotient. This verifies the intertwining on all nine basis vectors, including the four final columns, and the two recovery identities give the original $A$ back.

## What the hypotheses supply

**Without torsion.** Take $R=\mathbb Z$ and the finitely generated module $M=\mathbb Z\oplus\mathbb Z/(6)$. For every prime $p$ and every positive $n$, $p^n(a,b)=0$ implies $a=0$. The $2$- and $3$-primary submodules are generated by $(0,3)$ and $(0,2)$ and sum to the second summand. Other primes act invertibly there. The primary sum misses $(1,0)$, although its inclusions are still independent. This deletes precisely the torsion premise from the Dedekind theorem.

**Pointwise support and support of the entire module.** Take $R=\mathbb Z$ and $M=\bigoplus_{p\text{ prime}}\mathbb Z/(p)$. A particular tuple is killed by the product of the primes in its finite support. For each $p$, the tuple equal to $1$ in the $p$-coordinate and zero elsewhere has exactly that singleton support. Any proposed finite set of primes omits such a tuple, and any proposed nonzero common annihilator misses a prime that does not divide it. The general theorem holds on this module with infinitely many nonzero primary submodules. Finite generation is used for the uniform statement.

The annihilator factorization uses cancellation and reverse divisibility of integral ideals. [§13.4.30](13-dedekind-fractional-ideal-inversion.md) proves the underlying inverse law in the fixed Mathlib production order.

## Reading the fixed production

[Lean, read].

The pinned Mathlib theorem `Submodule.isInternal_prime_power_torsion` has a finite-generation premise. `DedekindDomain.lean:59–70` uses the annihilator of the top submodule and the common non-zero-divisor obtained from finite generation. Lines 35–57 factor that ideal, identify the intersection of its prime powers with their product, and prove pairwise comaximality. `Torsion/Basic.lean:418–450` decomposes $1$ into elements of complementary intersections and multiplies them by the given vector. Lines 463–472 show disjointness from any finite complementary sum, and lines 519–529 combine independence and spanning as `DirectSum.IsInternal`. The all-primes theorem above is the elementwise extension of this mechanism. [DedekindDomain.lean:35–70](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Module/DedekindDomain.lean#L35-L70)

`PID.lean:77–85` replaces each powered ideal with the span of a powered generator. Lines 89–98 package the finite index and prove irreducibility of the generators. Lines 237–244 invoke the one-prime decomposition on each bounded torsion block. Lines 246–252 use the inverse of the canonical sum map, apply the fiberwise linear equivalences, flatten the index to pairs, and use equal-submodule quotient equivalences. These are the operations in $\Phi$ and $\Psi$. [PID.lean:77–98](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Module/PID.lean#L77-L98) · [PID.lean:234–252](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Module/PID.lean#L234-L252)

Milne's ideal factorization and Chinese remainder theorem supply classical context. Green uses primary canonical blocks in Section 1, especially printed p. 406. The fixed Mathlib production credits Pierre-Alexandre Bazin and the Mathlib community. The A2 consumer is due to Levent Alpöge with Claude. The ideal projections, inverse formulas and worked calculations are the book's exposition. The fixed A2 archive SHA-256 is `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. The Mathlib revision is `0df444a360eaa60ab8c11dca51a86af692955474`. The normalized-factor library remains a named input. The source reading is author-level local R3. Same-source preliminary review (12031135) accepted five load-bearing claims. Different-source final review, Lean kernel replay and reachability from Main remain [Open]. [Milne](https://www.jmilne.org/math/CourseNotes/ANT.pdf) · [Green](https://doi.org/10.1090/S0002-9947-1955-0072878-2) · [Declaration map](../sources/SOURCES.md#chapter-13-primary-torsion-as-an-internal-direct-sum)
