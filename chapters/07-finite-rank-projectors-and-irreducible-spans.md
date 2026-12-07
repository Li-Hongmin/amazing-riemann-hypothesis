# Finite-rank projectors and irreducible spans

[Chapter 7: Chains of theta lifts](07-chains-of-theta-lifts.md) · [Source register](../sources/SOURCES.md#ch07-fixed-projector-sources)

## Motivation

A cuspidal vector in the theta-lift argument generates a space under compact and Lie algebra operators. The generated space can be infinite dimensional even when the vector lies in a finite-dimensional compact-stable space. In the two A2 applications below, a finite-dimensional space of compact types gives a projector that fixes the vector and preserves every relevant invariant subspace. The algebraic question is whether this one vector is a finite sum of vectors from irreducible subspaces of its generated space.

The dimension that matters is the dimension seen by the projector. An invariant subspace may have an arbitrarily long descending chain outside the projector's image. The proof minimizes the positive dimension of its intersection with the image, and uses orthogonality to deal with subspaces that have zero intersection.

## Two examples [Expository]

### Two copies of the same irreducible block

Let $U=\mathbb C^2$ and let $E=N=U\oplus U\oplus\mathbb C$ with the standard Hermitian form. The algebra $M_2(\mathbb C)\times\mathbb C$ acts by $(M,a)(u,v,z)=(Mu,Mv,az)$. Let $P$ mean stability under this action. The two copies of $U$ are isomorphic irreducible modules. In either copy, a nonzero vector can be sent to any vector by a matrix, so any invariant subspace containing it is the whole copy. The graph $\{(u,u,0):u\in U\}$ is another irreducible subspace by the same argument.

Intersections of stable spaces are stable. If $x$ is orthogonal to a stable space $A$ and $a_0\in A$, the pairing of $a_0$ with $(M,a)x$ equals the pairing of $(M^\dagger,\overline a)a_0$ with $x$, which is zero. Thus $A^\perp$ is stable. Take $e(u,v,z)=(u,v,0)$, the action of $(I_2,0)$. Every stable subspace is preserved. The block formula gives $e^2=e$, self-adjointness and rank four. Its fixed vectors are exactly $(u,v,0)$, and their coordinate decomposition is $(u,0,0)+(0,v,0)$. For example, with $u=(1,i)$ and $v=(2,-1)$, there is also the decomposition
$$
((1,i),(2,-1),0)=((1,i),(1,i),0)+(0,(1,-1-i),0).
$$
The first summand lies in the diagonal copy and the second in the second coordinate copy. Repeated blocks allow several choices of irreducible subspaces for the same fixed vector.

### A coordinate projector on a countable algebraic direct sum

Let $E=N=\bigoplus_{j\ge 1}\mathbb C u_j$. Every vector has finite support. Use $b(x,y)=\sum_j\overline{x_j}y_j$ and let $P(A)$ mean stability under each coordinate projection $p_j(x)=x_j u_j$. If $x\in A$ has $x_j\ne 0$, then $u_j=x_j^{-1}p_j(x)\in A$. Finite support now gives $A=\bigoplus_{j\in J}\mathbb C u_j$ for some $J\subseteq\mathbb Z_{\ge 1}$. Intersections correspond to intersections of index sets, orthogonal complements to their complements, and the nonzero minimal spaces to singletons.

For a finite set $F$, $e_F=\sum_{j\in F}p_j$ preserves these subspaces, is self-adjoint and idempotent, and has rank $|F|$. Each fixed vector is the finite sum $\sum_{j\in F}x_j u_j$. In particular, for $F=\{2,5,9\}$,
$$
e_F(u_1+2u_2-iu_5+3u_9)=2u_2-iu_5+3u_9.
$$
The three terms belong to three distinct minimal spaces. The ambient space has a countable basis throughout this calculation.

## Definitions [Expository]

Let $E$ be a complex vector space and $b:E\times E\to\mathbb C$ a sesquilinear form, conjugate-linear in the first argument. For subspaces $A\subseteq N\subseteq E$, the **relative orthogonal complement** is
$$
A^{\perp_N}=\{x\in N:b(a,x)=0\text{ for every }a\in A\}.
$$
For a predicate $P$ on subspaces of $E$, call $A$ **$P$-minimal in $N$** when $0\ne A\subseteq N$, $P(A)$ holds, and every subspace $B\subseteq A$ with $P(B)$ is either $0$ or $A$. When $P$ is invariance under the representation operators these are the irreducible subspaces. The algebraic sum of a family consists of all finite sums of vectors from its members, with the empty sum allowed.

## Lemma 1. Projection onto a finite-dimensional subspace [Expository]

Suppose $T\subseteq E$ is finite dimensional and $t\in T$ with $b(t,t)=0$ always implies $t=0$. For every $x\in E$ there is a unique $s\in T$ with $b(t,x-s)=0$ for every $t\in T$.

**Proof.** Choose a basis $t_1,\ldots,t_d$ of $T$ and define $L(y)=(b(t_i,y))_{i=1}^d$. By conjugate-linearity, $L(y)=0$ implies $b(t,y)=0$ for all $t\in T$. In particular if $y\in T$ then $b(y,y)=0$, giving $y=0$. The restriction $L|_T:T\to\mathbb C^d$ is injective, hence bijective by equality of finite dimensions. The unique solution to $L(s)=L(x)$ gives the claimed decomposition, also when $d=0$. When $x\in T$ the solution is $x$, and linearity of the inverse gives a linear projection. This is the finite Gram system in arbitrary basis coordinates. [Axler, fourth edition, 3.65, 6.51 and 6.55–6.57](https://linear.axler.net/LADR4e.pdf)

## Theorem 2. Fixed vectors lie in the algebraic sum of irreducible subspaces [Expository]

Let $E$ be a complex vector space and $P$ a predicate on its subspaces. Suppose:

1. Every intersection of a family of $P$-subspaces is a $P$-subspace, including the empty intersection $E$.
2. $N\subseteq E$ satisfies $P(N)$. The form $b$ is Hermitian on $N$, and $\operatorname{Re} b(x,x)>0$ for every nonzero $x\in N$.
3. $P(A^{\perp_N})$ holds for every $A\subseteq N$ with $P(A)$.
4. A linear map $e:E\to E$ sends every $A\subseteq N$ with $P(A)$ into itself.
5. For $x,y\in N$, $e(e(x))=e(x)$ and $b(e(x),y)=b(x,e(y))$.
6. The image $e(N)$ is finite dimensional.

Then every $\psi\in N$ with $e(\psi)=\psi$ lies in the algebraic sum $S$ of all the $P$-minimal subspaces in $N$.

### Proof

**The finite slice and its orthogonal residual.** Write $V=e(N)=\operatorname{im}(e|_N)$. By preservation of $N$ and idempotence, $V$ is exactly the fixed space of $e$ in $N$. In particular $\psi\in V$. Set $T=S\cap V$. The subspace $T$ has finite dimension as a subspace of $V$. Lemma 1 and positivity give $s\in T$ such that $c=\psi-s$ pairs to zero on the right with all $t\in T$. Then $c\in V$.

For each $P$-minimal space $A$ and $a\in A$, preservation gives $e(a)\in A\cap V\subseteq T$. Thus
$$
b(a,c)=b(a,e(c))=b(e(a),c)=0.
$$
Consequently $c$ lies in the $P$-subspace $C=N\cap\bigcap_A A^{\perp_N}$, where the intersection runs over all $P$-minimal spaces in $N$. Including $N$ makes the definition valid also when there are none. This step uses complement closure for each $A$ and intersection closure for $C$. The sum $S$ need not be assumed to satisfy $P$.

**The subspace generated by a vector.** For $x\in N$ put
$$
\langle x\rangle_P=\bigcap\{A\subseteq E:x\in A,\ P(A)\}.
$$
The intersection contains $x$, satisfies $P$, and lies in every $P$-subspace containing $x$. In particular it lies in $N$. If $c\ne 0$, take $D=\langle c\rangle_P\subseteq C$. Consider the set of positive integers
$$
\{\dim(B\cap V): B\subseteq D,\ P(B),\ B\cap V\ne 0\}.
$$
The set contains $\dim(D\cap V)$ because $c\in D\cap V$. Each dimension is finite by inclusion in $V$ and positive by the required nonzero intersection. Choose a subspace $B$ realizing the least integer in this set, then choose $\beta\in B\cap V$ with $\beta\ne 0$. Set $G=\langle\beta\rangle_P\subseteq B\subseteq D$. The role of the second generated subspace is that any $P$-subspace containing $\beta$ contains all of $G$.

**Subspaces disjoint from the image.** Let $H\subseteq G$ satisfy $P(H)$. If $H\cap V=0$, preservation puts $e(y)\in H\cap V$ for $y\in H$, so $e(y)=0$. Since $e(\beta)=\beta$, self-adjointness gives $b(y,\beta)=b(e(y),\beta)=0$. Now $\beta\in H^{\perp_N}$, which satisfies $P$. Hence $G\subseteq H^{\perp_N}$. For $y\in H$ we have $y\in G$, so $b(y,y)=0$. Positivity gives $y=0$, and $H=0$.

**Subspaces meeting the image.** If $H\cap V\ne 0$, then $H\subseteq D$ makes $H$ an eligible competitor for minimal dimension. Since $H\cap V\subseteq B\cap V$, minimality and finite-dimensional inclusion give
$$
\dim(B\cap V)\le \dim(H\cap V)\le \dim(B\cap V).
$$
Equal finite dimensions imply $H\cap V=B\cap V$. Thus $\beta\in H$, and generation gives $G\subseteq H$. We get $H=G$.

**Contradiction.** The two branches make $G$ a $P$-minimal subspace in $N$, as it contains $\beta\ne 0$. Yet $G\subseteq C$ and $C\subseteq G^{\perp_N}$. Taking $\beta$ in both places gives $b(\beta,\beta)=0$, contradicting positivity. Therefore $c=0$ and $\psi=s\in S$. Equivalently $\psi=a_1+\cdots+a_m$ for finitely many $a_j\in A_j$ with $A_j$ $P$-minimal. $\square$

## Remarks and a test of the hypotheses

**Where the argument is finite [Expository].** The Gram system on $S\cap V$ and the comparison between $H\cap V$ and $B\cap V$ are finite-dimensional. No projection onto $S$ itself is used. The proof has no topology on $E$ and no Hilbert completion. The sum in the conclusion carries no assertion of directness or of a decomposition of every vector of $N$. If $N=0$ or $e(N)=0$, the only fixed vector in $N$ is zero.

Each summand in a decomposition of a fixed vector can also be made fixed. If $\psi=\sum_j a_j$, apply $e$ to get $\psi=\sum_j e(a_j)$ with $e(a_j)\in A_j\cap V$. For a subspace preserved by $e$ inside $N$, its intersection with $V$ equals its image under $e$. The conclusions use only the restriction $e|_N$. On this subspace the abstract proof uses the consequence $b(x,x)=0\Rightarrow x=0$ of strict positivity. The Hermitian hypothesis is retained to match A2, whose abstract proof does not invoke it. Intersection closure, relative complement closure, preservation, idempotence, self-adjointness and finite rank have the uses shown in the proof. For these assumptions the chapter records proof dependencies only.

**Dropping positivity [Expository].** Let $E=N=\mathbb C^2$ and let $L=\mathbb C(1,0)$. Define $P$ to hold on $0,L,N$ only, and set
$$
b((x_1,x_2),(y_1,y_2))=\overline{x_2}y_2,\qquad e=I_N.
$$
The form is Hermitian with radical $L$. The chain $0,L,N$ is closed under arbitrary intersections, and $0^{\perp_N}=N$, $L^{\perp_N}=N$, and $N^{\perp_N}=L$. The map $e$ preserves each space, is idempotent and self-adjoint for $b$, and has rank two. The unique nonzero $P$-minimal space is $L$. The fixed vector $(0,1)$ is outside its sum. In this case the Gram system on $S\cap V=L$ has zero Gram matrix, and residual orthogonality alone cannot force the vanishing of a vector with zero self-pairing.

## The two GK calls in A2 [Lean, read]

The declaration `GlobalTheory.T.mem_iSup_irreducible_of_fixed_projector` delegates directly to `GlobalTheory.abstract_complete_reducibility`. Its supremum is in the lattice of algebraic submodules, so it expresses the same finite-sum membership as Theorem 2. The projection step calls `GlobalTheory.exists_mem_sub_orth_of_finiteDimensional`. The two applications use the same predicate and generated space, but take their form and projector from different interfaces. File names and line ranges here refer to the fixed A2 archive. [Declaration map and archive pin](../sources/SOURCES.md#ch07-fixed-projector-sources)

### The shared predicate and its complements

In both calls $E$ is the space of functions `GA D V → ℂ`, and $N$ is `gkGen θ M ψ`, the intersection of all GK-stable subspaces containing $\psi$. Here `V` in the Lean function type is the archive's Hermitian-space datum. It is unrelated to the notation $V=e(N)$ in the proof above. The predicate `IsGKSub θ M` means stability under the operators $R_g$ given by the right translates `rTr V (atTau θ V τ g)` and under the differential operators $D_X$ given by `Rder θ V τ X`. The compact matrix $g$ satisfies `InK M τ g`, and $X$ lies in `lieAt V τ`. Stability under each operator passes to any intersection. The intersection defining $N$ therefore contains $\psi$ and satisfies the predicate. `IsIrrGKSub` adds nonzero minimality exactly as in Theorem 2.

Both calls prove relative complement stability in place. If $f\in A^{\perp_N}$, stability of $N$ gives $R_g f,D_X f\in N$. For $a\in A$ the supplied pairing has the adjoint identities
$$
b(a,R_g f)=b(R_{g^{-1}}a,f),\qquad b(a,D_X f)=-b(D_Xa,f).
$$
The right-hand sides vanish by invariance of $A$. The compact argument uses `InK.inv` to ensure that $g^{-1}$ is again allowed. Since the relative complement is defined by the kernels of $b(a,\cdot)$ inside $N$, this verifies precisely the missing hypothesis of the abstract call.

### The prerequisite dictionary

| Hypothesis or datum | `GKSubmoduleInfimumAndIrreducibleSupremum.lean:79–80` | `CuspFormsEqISupIrreducibleGK.lean:27–28` |
| --- | --- | --- |
| Argument package | `FunPr.Hypotheses₂`, the archimedean family and model, and $\psi$ smooth cuspidal with a finite-dimensional compact-stable witness $W$ containing it | `FunPr.ThetaLocalInputs`, with the corresponding family, model, smooth cuspidality and witness $W$ |
| $P$, arbitrary intersections, $P(N)$ and $\psi\in N$ | `IsGKSub θ M`, `isGKSub_sInf`, `isGKSub_gkGen` and `mem_gkGen` | Same declarations |
| $b$, positivity and Hermitian symmetry on $N$ | `cusp_form_finite_dim_compact_stable` at line 77, returning $b$ and `hpos`, `hherm`, `hK`, `hL` | `cusp_form_petersson_nonvanishing_gelfandKirillov` at line 25, returning the same four properties |
| Closure under $A^{\perp_N}$ | Lines 81–95, using `hK`, `hL` and `InK.inv` | Lines 29–43, using `hK`, `hL` and `InK.inv` |
| $e$, $e(\psi)=\psi$, preservation of every GK subspace in $N$, idempotence and self-adjointness on $N$, finite dimension of $e(N)$ | `cusp_form_finite_dim_frame_stable` at line 78, with fields `he1` through `he5` in that order | `kType_projection_of_kFinite` at line 26, with fields `he1` through `he5` in the same order |

The form suppliers restrict the properties of the Petersson form on the smooth cuspidal subspace to $N$, using `gkGen_le`. The positivity and the two adjoint identities come via `exists_form_cuspSub`, with `CuspRapidDecay` supplied by the corresponding package. Here the analytic input enters by citation. [Source register](../sources/SOURCES.md#ch07-fixed-projector-sources)

### Why the projector satisfies the dictionary

Both projector bodies set $F$ to `typeSpan (rhoK θ M) (W ⊓ N) N`. This is the sum of the images of $W\cap N$ under linear maps that intertwine the compact operators on $W\cap N$ and send that space into $N$. It lies in $N$ by construction and contains $W\cap N$ via the identity map. The first body invokes `finite_dim_K_stable_sesquilinear` for $\dim F<\infty$. The theta-dictionary body invokes `admissible_KType_span_finiteDimensional`. The dimension of $W$ alone does not bound this sum of images. The finite-dimensional type-span suppliers handle precisely that extra assertion.

In each body the projection supplier gives $e(x)\in F$ and $b(e(x),f)=b(x,f)$ for $f\in F$. For $x\in F$, applying this identity with $f=e(x)-x$ proves $e(x)=x$ by positivity. Consequently $\psi$ is fixed and $e$ is idempotent on $N$. Hermitian symmetry on $N$ gives $b(e(x),y-e(y))=0$, and the projection identity gives $b(e(x),e(y))=b(x,e(y))$. These are the two steps in self-adjointness on $N$. Since $e(N)\subseteq F$, the rank there is finite. In fact $F\subseteq N$ and $e|_F=1$ give $e(N)=F$.

For preservation, the projector bodies start with $x\in A\subseteq N$, where $A$ is GK-stable. The supplier `kFinite_of_mem_gKModuleGeneratedBy` puts $x$ in a finite-dimensional compact-stable space $Y$. Its intersection with $A$ is still compact-stable, lies in $N$ and contains $x$. The supplier `typeSpanProjection_preserves_finiteDim_invariant_subspace` puts $e(x)$ in $Y\cap A$, proving the required preservation of $A$. Hermitian symmetry is used in this projector construction even though the abstract fixed-vector proof can use the hypothesis list without invoking symmetry.

The first call is exported as `GlobalTheory.T.cusp_form_finite_dim_stable`. The second is exported as `GlobalTheory.T.cuspForms_eq_iSup_irreducible_gK`. Despite the second export's name, its conclusion is membership for the specified $\psi$ in the sum of irreducible subspaces inside `gkGen θ M ψ`. `ExistsFiniteSumGelfandKirillovMultiplicity.lean:31–40` consumes that membership along with separate type and isotypic-decomposition inputs. The Petersson, admissibility and other automorphic supplies retain their stated assumptions. [Source register](../sources/SOURCES.md#ch07-fixed-projector-sources)

## Reading status

The abstract argument, examples and counterexample are [Expository]. The fixed A2 abstract producer, statement alias and the two direct GK call bodies were read against the source. A local Lean replay covers the two abstract files against the pinned Mathlib cache. The GK calls and projector bodies are source readings. Full Main reachability and independent mathematical review are outside this reading record.

**Masullo's counterpart.** See the scope comparison in Chapter 7. [Masullo’s counterpart](07-chains-of-theta-lifts.md#753-masullos-counterpart)
