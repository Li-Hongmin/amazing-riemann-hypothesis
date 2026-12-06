# Orthogonal splitting of smooth admissible unitary representations

## Motivation

A stable subspace of a unitary representation has a stable orthogonal complement. Does every vector decompose into the sum of a vector in the subspace and a vector in that complement? In an algebraic representation the answer needs an argument for existence. A projection in a Hilbert completion may land in the closure of the subspace there. Here each vector has a fixing subgroup, so its component can be found by solving a finite Gram system in the original representation. Averaging each test vector over its finite orbit then proves orthogonality to the entire subspace.

The proof adapts the fixed-space argument of [Chapter 7, §7.4.3.13](07-chains-of-theta-lifts.md#74313-invariant-complements-of-admissible-smooth-representations) to the subgroup family used by the matched-plane theta lift. [Expository]

## Two calculations

### A permutation representation with a non-diagonal Gram matrix

Let $G=S_3$ act on $S=\mathbb C^4$ by permuting the first three coordinates and fixing the fourth. Use $B(x,y)=\sum_i x_i\overline{y_i}$. Permutations preserve $B$ and the subspace $C=\{x:\sum_i x_i=0\}$. Take all subgroups of $G$ as the family. Their intersections belong to the family and have finite index in either subgroup. The trivial subgroup fixes every vector, and all fixed spaces are finite-dimensional. This is also a smooth admissible representation for the discrete topology.

For $K=\langle(12)\rangle$, the fixed space consists of the vectors $(a,a,b,d)$. Inside it the equation $2a+b+d=0$ gives the basis $b_1=(1,1,-2,0)$ and $b_2=(0,0,1,-1)$ of $C\cap S^K$. For $x=(4,4,0,0)$, solve $B(\alpha b_1+\beta b_2,b_i)=B(x,b_i)$:
$$
6\alpha-2\beta=8,\qquad -2\alpha+2\beta=0.
$$
Thus $\alpha=\beta=2$. The $C$-component is $(2,2,-2,-2)$ and the residual is $(2,2,2,2)$. To test a vector that $K$ moves, take $y=(1,0,-1,0)\in C$. The orbit sum is $y+(12)y=b_1$. The residual pairs equally with the two orbit vectors, so its pairing with $y$ is half its zero pairing with $b_1$.

For arbitrary $x$, orthogonality to all the differences of coordinate vectors forces all four coordinates of a complementary vector to agree. Conversely any constant vector pairs to zero with $C$. The complementary component is therefore $\tfrac14(\sum_i x_i)(1,1,1,1)$, and subtracting it gives the component in $C$. Both formulas commute with the action of $G$.

### A character sum with unbounded conductor over $\mathbb Z_p$

Use the additive group $G=\mathbb Z_p$ and the subgroups $K_m=p^m\mathbb Z_p$ for $m\ge0$. Put $\chi_0=1$, and for $n\ge1$ set $\chi_n(t)=\exp(2\pi i r_n(t)/p^n)$, where $r_n(t)$ is any integer representing $t\bmod p^n$. The exponential is independent of the representative and addition gives multiplication of character values. The character has modulus one and kernel $K_n$. In the algebraic direct sum $S=\bigoplus_{n\ge0}\mathbb C e_n$ put $\rho(t)e_n=\chi_n(t)e_n$ and make the $e_n$ orthonormal. The form is invariant because each character has modulus one.

Here $K_m\cap K_\ell=K_{\max(m,\ell)}$ and $[K_m:K_{\max(m,\ell)}]=p^{\max(m,\ell)-m}$. A vector supported in degrees at most $m$ is fixed by $K_m$. Conversely, for $n>m$, the element $p^m\in K_m$ has $\chi_n(p^m)\ne1$, which forces the $e_n$ coefficient of a $K_m$-fixed vector to vanish. Thus $S^{K_m}=\bigoplus_{0\le n\le m}\mathbb C e_n$ has dimension $m+1$. The $K_m$ are open and form a neighbourhood basis. A compact open subgroup contains some $K_m$, so its fixed space is contained in $S^{K_m}$. This verifies ordinary smoothness and admissibility as well as the subgroup-family conditions.

Take $C=\bigoplus_{n\text{ even}}\mathbb C e_n$. Its fixed subspace at level $m$ consists of the even indices through $m$. The Gram matrix there is the identity. The equations assign the original coefficient to each of those even positions and leave the odd positions in the residual. At level zero the whole space there is $\mathbb C e_0$ and the residual is zero. At level one the $e_1$ direction enters the residual, and at level two the $e_2$ direction enters $C$. For $x=3e_0+2e_1-(1+i)e_2$ the two components are $3e_0-(1+i)e_2$ and $2e_1$. This same decomposition is obtained at every level $m\ge2$.

An orbit sum can be seen directly on a higher-conductor vector in $C$. For $n>m$ even, the orbit of $e_n$ under $K_m$ consists of $\zeta^j e_n$ for $0\le j<p^{n-m}$, where $\zeta=\exp(2\pi i/p^{n-m})$. Multiplication of the scalar sum by $1-\zeta$ gives $1-\zeta^{p^{n-m}}=0$, so the average is zero. For example, with $p=2$, $m=2$ and $n=4$, the four terms are $e_4, i e_4,-e_4,-i e_4$. Every vector of $S$ has finite support, so testing against the orthonormal basis gives $C^\perp=\bigoplus_{n\text{ odd}}\mathbb C e_n$ in $S$.

## Definitions

Let $S$ be a complex vector space with a linear action $\rho$ of a group $G$. For a subgroup $K$ of $G$, set $S^K=\{s\in S:\rho(k)s=s\text{ for all }k\in K\}$. An invariant positive-definite Hermitian form $B$ is linear in its first variable, satisfies $B(x,y)=\overline{B(y,x)}$ and $B(x,x)>0$ for $x\ne0$, and obeys $B(\rho(g)x,\rho(g)y)=B(x,y)$. Fix such a form. For a stable subspace $C$ set $C^\perp=\{u\in S:B(u,c)=0\text{ for every }c\in C\}$. The direct sum sought is algebraic: each $s$ must be a unique sum of two vectors of $S$.

The archive starts with an ambient group $H$, a subgroup $G_0\le H$ and a stable subspace $S\le\mathbb C^H$. The action is right translation on functions, $\rho(k)\phi(h)=\phi(hk)$, so $\rho(k)\rho(l)=\rho(kl)$. In the general notation above $G=G_0$. The predicate `unitary` in this chapter means that the invariant form is available on $S$. In the archive the form is a function on the ambient function space in both slots, with its laws asserted on $S$.

The archive's condition `SmAdm` on a family $\mathcal K$ has four parts:

1. Each $K\in\mathcal K$ lies in $G_0$, so translations by $K$ act on $S$ and on every $G_0$-stable $C$, and preserve $B$.
2. For $K,L\in\mathcal K$, the intersection belongs to $\mathcal K$ and $[K:K\cap L]$ is finite. The index gives the orbit bound below. Intersection closure gives a common family member for simultaneous fixedness, for example for a finite list of vectors. The splitting argument uses the index but never projects at the intersection.
3. Every $s\in S$ is fixed by some $K\in\mathcal K$. This is used first for the vector to be split, then separately for each test vector in $C$.
4. For every $K\in\mathcal K$, the space $S^K$ is finite-dimensional. This ensures the Gram system on $C\cap S^K$ is finite.

For a Hausdorff topological group with a basis of compact open subgroups at the identity, take $\mathcal K$ to be all compact open subgroups. Their intersections are compact and open. The left cosets of $K\cap L$ cover the compact group $K$ by disjoint open sets, so only finitely many occur. Smoothness means open stabilizers, each containing a member of the basis. Admissibility gives the fourth clause. The abstract family also applies when no topology has been specified.

## Two lemmas

**Gram projection.** Let $M\subseteq S$ be finite-dimensional. There is a unique $v\in M$ with $B(s-v,w)=0$ for every $w\in M$. In a basis $a_1,\ldots,a_d$ the map $T(v)=(B(v,a_i))_{i=1}^d$ is linear. If it vanishes, conjugate linearity in the second variable gives $B(v,w)=0$ for every $w\in M$, in particular $B(v,v)=0$. Positivity makes $T$ injective. Its domain and codomain both have dimension $d$, hence it is onto. The solution of $T(v)=T_s$, where $(T_s)_i=B(s,a_i)$, is the desired vector. Equivalently the system has entries $B(a_j,a_i)$ in row $i$ and column $j$. If $M=0$, its unique solution is zero.

**Finite orbit average.** If $c\in C$ is fixed by $L\in\mathcal K$, the orbit $\mathcal O=Kc$ is the image of the finite set of left cosets $k(K\cap L)$ in $K$: for $a^{-1}b\in K\cap L$, $\rho(b)c=\rho(a)\rho(a^{-1}b)c=\rho(a)c$. No normality of $K\cap L$ is needed. The orbit contains $c$, and $K$ permutes it by invertible actions. Thus
$$
A_Kc=\frac{1}{|\mathcal O|}\sum_{z\in\mathcal O}z\in C\cap S^K.
$$
If $u\in S^K$ and $z=\rho(k)c$, invariance gives $B(u,z)=B(\rho(k)u,\rho(k)c)=B(u,c)$. The average uses a real scalar, so conjugate linearity gives $B(u,A_Kc)=B(u,c)$.

## The splitting theorem

**Theorem.** For a family satisfying the four clauses and a fixed invariant positive-definite form, every stable $C\subseteq S$ has stable $C^\perp$ and $S=C\oplus C^\perp$.

**Proof.** Linearity in the first slot makes $C^\perp$ a subspace. For $g\in G$, $u\in C^\perp$ and $c\in C$, invariance gives $B(\rho(g)u,c)=B(u,\rho(g^{-1})c)=0$, since $C$ is stable. Thus the complement is stable. If $u\in C\cap C^\perp$ then $B(u,u)=0$, so positivity gives $u=0$.

For $s\in S$, choose a subgroup $K$ in the family fixing $s$. Apply Gram projection with $M=C\cap S^K$, which is finite-dimensional as a subspace of $S^K$. Write $s=v+u$ with $v\in M$ and $B(u,M)=0$. Because $s$ and $v$ are fixed by $K$, so is $u$. For any $c\in C$, choose its own fixing subgroup $L$ and use the orbit lemma. The average $A_Kc$ is in $M$, so $B(u,c)=B(u,A_Kc)=0$. This puts $u$ in $C^\perp$ and proves existence. The zero intersection gives uniqueness.

The same argument applies at each subgroup fixing $s$, and uniqueness makes the component independent of that choice. It also makes $s\mapsto v$ linear and equivariant, by adding, scaling or translating the two components. The restriction of the quotient map $S\to S/C$ identifies $C^\perp$ equivariantly with the quotient. On each fixed space the decomposition restricts to $S^K=C^K\oplus(C^\perp)^K$. Indeed uniqueness forces both components of a fixed vector to be fixed.

## What completeness would give

For the inner-product norm, let $\widehat S$ be the Hilbert completion and $\overline C$ the closure there. The Hilbert projection theorem applies to $\overline C$ in $\widehat S$. To obtain the desired decomposition that way, one must still prove its projection sends $S$ into $C$. The algebraic proof gives this directly. The pairing with any $u\in C^\perp$ vanishes also on $\overline C$ by continuity. Therefore the algebraic decomposition of each $s\in S$ is the Hilbert decomposition relative to $\overline C$, and its $C$-component is the Hilbert projection. In particular $S\cap\overline C=C$. No closure hypothesis on $C$ and no completeness hypothesis on $S$ enter the Gram and orbit steps. For the separate identification of smooth vectors after completion, see [Chapter 7's Hilbert completion discussion](07-chains-of-theta-lifts.md#smooth-vectors-in-the-hilbert-completion).

**Deleting fixed-space finiteness.** Take the discrete group $\mathbb Z$ and its right translations $\rho(k)f(n)=f(n+k)$ on $S=c_{00}(\mathbb Z)$, the finitely supported functions. The finite coordinate pairing $B(f,g)=\sum_n f(n)\overline{g(n)}$ is positive definite and invariant by reindexing. The only compact open subgroup is $\{0\}$, which fixes every vector and satisfies containment, intersection closure and index one. Its fixed space is all of the infinite-dimensional $S$, so precisely the finiteness clause fails for this family.

The coefficient sum $\epsilon(f)=\sum_n f(n)$ is invariant and surjective, as $\epsilon(\delta_0)=1$ for the point mass $\delta_0$. Its kernel $C$ is stable and $S/C$ is a nonzero trivial representation. Each $\delta_i-\delta_j\in C$, so a vector in $C^\perp$ has equal values at all integers. Finite support forces it to be zero. Even a general stable complement would be impossible: it would map isomorphically to the trivial quotient, while the only translation-fixed finitely supported function is zero. The failure also explains the Hilbert caveat. The vectors $a_N=N^{-1}\sum_{j=1}^N\delta_j$ have sum one and norm squared $1/N$. For $f\in S$, the vectors $f-\epsilon(f)a_N\in C$ converge to $f$, so $\overline C=\ell^2(\mathbb Z)$. In the completion the Hilbert projection onto $\overline C$ is the identity, which does not send $S$ into $C$. This is the shift example of §7.4.3.13 with the subgroup-family conditions made explicit.

## Source and use in the theta lift

Casselman's *Introduction to the Theory of Admissible Representations of $p$-adic Reductive Groups*, draft of 1 May 1995, states the finite-orbit result in Proposition 2.1.2 (printed p. 19) and orthogonal splitting for the ambient admissible representation in Proposition 2.1.5 (printed p. 20). The same page presents the compact-open average as a finite sum on each smooth vector. [Paper] [Author-hosted draft](https://personal.math.ubc.ca/~cass/research/pdf/p-adic-book.pdf)

In the A2 archive, `compRed_of_unitary` builds the orthogonal submodule, solves the system via a linear map to basis pairings, and averages by summing distinct orbit vectors. Its last pairing calculation divides out the nonzero orbit cardinality. The predicate `CompRed` records stable complements with zero intersection and sum $S$. The proof constructs the orthogonal one for the form witnessing `Unitary`. [Lean, read]

The wrapper `GlobalTheory.T.unitary_admissible_completely_reducible` is used in `splitInv` at `MatchedPlaneTowerIdentity.lean:45–48`. There $G_0$ is the local subgroup `UAtSub` and $S$ is `liftSpace`, the span of theta lifts formed from the specified local changes of test data and right translates of the input. At a split place outside the union of the three exceptional sets, the first adapted-plane result supplies the subgroup family and `SmAdm`. The second supplies `Unitary` and `rStable_liftSpace` supplies stability. The resulting `CompRed` goes to `right_invariant_under_subgroup` with the third adapted-plane result, `QuotTriv`. That last hypothesis says every quotient by a maximal proper stable subspace is trivial. The invariance lemma uses a stable complement to the orbit span of a nonzero displacement to obtain a maximal proper stable subspace omitting that displacement, contradicting `QuotTriv`. Finally `thLift_mem_liftSpace` puts the specified lift in $S$, so the output is its right invariance under $G_0$. [Lean, read] [Pinned declarations](../sources/SOURCES.md#ch07-unitary-admissible-splitting-sources)

The comparison above is a local source reading. Fresh Lean kernel replay and proof-term reachability from `Main` are [Open].
