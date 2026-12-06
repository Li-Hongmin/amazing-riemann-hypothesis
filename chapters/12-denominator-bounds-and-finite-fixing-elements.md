# Denominator bounds and finite fixing elements

## Motivation

In the [marked fixed-line count](12-galois-representations-and-local-langlands.md#why-regular-fixed-line-counts-become-marked-pair-sums), fix a pair of finite-place representatives and a positive vector $z$ at one infinite place. Which rational similitudes preserve the line of $z$ and give a nonzero value in both tests? The finite-place tests control denominators. An estimate at the infinite places controls matrix entries in terms of the similitude multiplier. The link is that the tests control the denominator of the **inverse** multiplier. Together, these estimates put the algebra values of the fixing elements in a single lattice and a single bounded region.

The [compact-support companion](12-compact-adelic-support-and-denominators.md) reads the two underlying away-from-$p$ production proofs.

## Two worked examples

### A rational plane at $p=3$

**[Expository]** Use basis coordinates $(u,v)$ on $\mathbb Q^2$ and measure size after the shear $T(u,v)=(u+v,v)$. Suppose the part of each denominator away from $3$ divides $10$ and its exponent at $3$ is at most $2$. Apply these restrictions to $u,v$ and $s^{-1}$ for a positive multiplier $s$. Take
$$
(u,v)=(7/18,-2/15),\qquad s=45/7.
$$
The reduced denominators of $u,v,s^{-1}$ are $18=2\cdot3^2$, $15=5\cdot3$ and $45=5\cdot3^2$. With $N=10\cdot3^2=90$ the cleared values are
$$
90u=35,\qquad 90v=-12,\qquad 90s^{-1}=14.
$$
The first two give a point of $(1/90)\mathbb Z^2$. The last gives $s=90/14\le90$. Take the model square bound with $K=1/90$. The observed vector is $(23,-12)/90$. Its largest entry squared is $529/8100\le1/14=Ks$, since $14\cdot529=7406\le8100$.

Every point satisfying the same restrictions and $\|T(u,v)\|_\infty^2\le Ks$ has $\|T(u,v)\|_\infty\le1$. Writing $(u,v)=(a,b)/90$, the enclosing region is $|b|\le90,\ |a+b|\le90$. For each of the $181$ choices of $b$, the integer $a$ runs from $-90-b$ through $90-b$, giving $181^2=32761$ points of the enclosing lattice. Other conditions on the original objects can select a smaller set.

### A real quadratic field at both embeddings

**[Expository]** Take $F_0=\mathbb Q(\sqrt2)$ with rational basis $(1,\sqrt2)$ and $\sigma_\pm(\sqrt2)=\pm\sqrt2$. Use $p=3$, $D=2$, $k=1$, so $N=6$. The coordinates of $\alpha=(1+2\sqrt2)/6$ have reduced denominators $6$ and $3$. With $s=3$, the inverse multiplier also has denominator $3$. The cleared values are $1,2,2$, respectively. The images of the basis vectors are $(1,1)$ and $(\sqrt2,-\sqrt2)$, with determinant $-2\sqrt2$. From the observed values $x_+,x_-$ one recovers the rational coordinates as $(x_++x_-)/2$ and $(x_+-x_-)/(2\sqrt2)$.

Take $K=1/6$. Both values $\sigma_\pm(\alpha)=(1\pm2\sqrt2)/6$ have square at most $(9+4\sqrt2)/36<1/2=Ks$, using $\sqrt2<3/2$. The uniform bound is $\sqrt{KN}=1$. For a general point $(a+b\sqrt2)/6$ with $a,b\in\mathbb Z$, the simultaneous bounds by $1$ are equivalent to $|a|+\sqrt2\,|b|\le6$. The larger of $|a+b\sqrt2|$ and $|a-b\sqrt2|$ is the sum of the two absolute values, by choosing the sign that aligns the terms. Since $2\cdot4^2\le36<2\cdot5^2$, the possible $|b|$ are $0,1,2,3,4$. For $|b|=1,2,3,4$, the upper bounds on $|a|$ are $4,3,1,0$, respectively. The comparisons by squaring are $1<2<4$, $4<8<9$, $16<18<25$, and $25<32<36$. For $b=0$ the bound is $6$. The enclosing region contains $13+2(9+7+3+1)=53$ points. Both embeddings are used to bound the two coordinates. This real quadratic model illustrates the lattice argument. In the archive the infinite places belong to the CM field $G.F$, and each observation is a complex matrix. [Classical scalar comparison, Stein, §6.1, pp. 69–71](https://wstein.org/books/ant/ant.pdf#page=69)

## Definitions and hypotheses

Fix a natural prime $p$ and $G:\mathrm{HTGroup}(p)$. Write $F=G.F$, $C=G.C$, $n=G.n$, and $\psi_w=G.\mathrm{psi}(w)$ for $w\in\operatorname{Inf}(F)$, the infinite places of $F$. Let $b=\mathrm{Module.finBasis}(\mathbb Q,C)$, the particular finite rational basis used by the source, and write $b_i^\vee(c)$ for its $i$th coordinate. For $q\in\mathbb Q$ write $q=\operatorname{num}(q)/\operatorname{den}(q)$ in lowest terms with positive denominator. Write $\nu_\ell(d)$ for the exponent in the natural-number prime factorization of $d>0$ and set it to zero on nonprime indices. In particular $\operatorname{den}(0)=1$.

For $\beta\in C^\times$, let $\Gamma_\beta=\operatorname{grp}(G,\beta)$. Its elements $y=(u,s)$ have $u\in C^\times$, $s\in\mathbb Q^\times$ with $s>0$, and satisfy
$$
u\beta\,\operatorname{sh}_G(u)=\iota(s)\beta,\qquad \iota=\operatorname{algebraMap}(\mathbb Q,C).
$$
Here $\operatorname{sh}_G$ is the involution written without the opposite-ring notation. Let $\operatorname{val}(y)$ be $u$ viewed in $C$. At $v$, the vector action is $\psi_v(u)$ and the form matrix is $H_{v,\beta}=G.\operatorname{gram}(v)\psi_v(\beta^{-1})$. A vector $z\in\mathbb C^n$ is positive when $\operatorname{Re}(z^\dagger H_{v,\beta}z)>0$, where $z^\dagger$ is the conjugate transpose. Write $\operatorname{FixL}(y,z)$ for $\exists\lambda\in\mathbb C,\ \psi_v(u)z=\lambda z$. For positive $z$ the scalar is nonzero because $\psi_v(u)$ is invertible. The equation fixes the line $\mathbb Cz$ and allows any eigenvalue on that line.

Write $\operatorname{Triv}(G,R,\beta,x,t)$ for $x(1\otimes\beta)\operatorname{sh}_{G,R}(x)=t\cdot1$ in $R\otimes_\mathbb Q C$, with the extended involution $\operatorname{sh}_{G,R}$. With the chosen away-from-$p$ trivialization $h_x$, write $A(y)=\operatorname{toAfF}(G,\beta,x,t,h_x)(y)$ and $P(y)=\operatorname{toP1}(G,\beta)(y)$. The first conjugates the included unit by $x$ and maps the multiplier to the away-from-$p$ adèles. The second is $\operatorname{inclG}(G,1)\circ\operatorname{locC}(G)$ on the form group. For $h=(h_1,h_2)$ put
$$
F_h(y)=f(h_1^{-1}A(y)h_1),\qquad F'_h(y)=f'(h_2^{-1}P(y)h_2).
$$

The condition $\operatorname{IsTest}(\theta,K_0,K,\varphi)$ asks that $K$ be commensurable with $K_0$, that $\theta(K)\subseteq K$, and that $\varphi(k^{-1}g\theta(k))=\varphi(g)$ for all $k\in K$ and $g$ in the group. It also asks for a finite set of representatives $S$ such that each $g$ with $\varphi(g)\ne0$ lies in some $K_0rK_0$ with $r\in S$. [Definitions in the source register](../sources/SOURCES.md#chapter-12-denominator-bounds-and-finite-fixing-elements)

## Two elementary lemmas

**Lemma 1 (Combine denominators) [Lean, read].** For every prime $p$, every $D,k\in\mathbb N$ with $D>0$, and every $q\in\mathbb Q$, suppose
$$
\forall\ell\in\mathbb N,\quad \ell\ne p\ \Longrightarrow\
\nu_\ell(\operatorname{den}(q))\le\nu_\ell(D),
\qquad
\nu_p(\operatorname{den}(q))\le k.
$$
Then there is an integer $m$ with $(Dp^k)q=m$. This is `GlobalTheory.FinFix.exists_int_of_den_le`, `ExistsIntOfDenLe.lean:18–35`. [Source register](../sources/SOURCES.md#chapter-12-denominator-bounds-and-finite-fixing-elements)

**Proof.** Put $N=Dp^k>0$. The exponent at $\ell\ne p$ is $\nu_\ell(D)$, while the exponent at $p$ is $\nu_p(D)+k\ge k$. Both comparisons therefore give $\operatorname{den}(q)\mid N$ by the exponent criterion for divisibility. Write $N=\operatorname{den}(q)c$ with $c\in\mathbb N$. Then $Nq=c\,\operatorname{num}(q)\in\mathbb Z$. This works even if $p$ already divides $D$ and even if $q=0$. $\square$

**Lemma 2 (Recover the group element) [Lean, read].** For every $G$ and $\beta$ as above, $\operatorname{val}:\Gamma_\beta\to C$ is injective. This is `GlobalTheory.FinFix.grp_val_injective`, `ExistsIntOfDenLe.lean:37–50`. [Source register](../sources/SOURCES.md#chapter-12-denominator-bounds-and-finite-fixing-elements)

**Proof.** If two group elements have the same value in $C$, their first units agree because a unit is determined by its value. The defining equations now have identical left sides. Right multiplication by $\beta^{-1}$ yields $\iota(s)=\iota(s')$. The rational scalar map is injective, so the scalar values and then the units agree. Equality of both components gives equality in the subgroup. $\square$

## The fixed-vector finiteness theorem

**Theorem [Lean, read].** For every $p\in\mathbb N$ with $p$ prime and every $G:\mathrm{HTGroup}(p)$ with $G.a=1$, let $v\in\operatorname{Inf}(G.F)$ satisfy $\operatorname{sigPosH}(G.\mathrm{gram\_herm}(v))=1$. For every level $L:G.\mathrm{Level}$ and $f:G.\mathrm{GAf}\to\mathbb C$, assume $\operatorname{IsTest}(\operatorname{id},L.K,L.K,f)$, using the subgroup underlying $L.K$. For every $K'\le\mathrm{Gr}(G,1)$ and $f':\mathrm{Gr}(G,1)\to\mathbb C$, assume
$$
\operatorname{IsTest}\bigl(\operatorname{sigG}(G,1),
    \operatorname{KHT}(p,G.m,G.n,1,G.\mathrm{Fw}),K',f'\bigr).
$$
For every $\beta\in C^\times$, $x\in(\mathrm{AfP}(p)\otimes_\mathbb Q C)^\times$, $t\in\mathrm{AfP}(p)^\times$ and $h_x:\operatorname{Triv}(G,\mathrm{AfP}(p),\beta,x,t)$, assume $\operatorname{sh}_G(\beta)=\beta$ and
$$
\exists x_{\mathbb R}\in(\mathbb R\otimes_\mathbb Q C)^\times,\qquad
\operatorname{Triv}(G,\mathbb R,\beta,x_{\mathbb R},1).
$$
Then for **every** $h=(h_1,h_2)\in G.\mathrm{GAf}\times\mathrm{Gr}(G,1)$ and **every** $z\in\mathbb C^n$ with $\operatorname{Re}(z^\dagger H_{v,\beta}z)>0$, the set
$$
X_{h,z}=\{y\in\Gamma_\beta\mid \operatorname{FixL}(y,z)\ \text{and}\ F_h(y)F'_h(y)\ne0\}
$$
is finite. This is `GlobalTheory.FinFix.finite_fix_core`, `ExistsIntOfDenLe.lean:52–116` in [A2](../sources/SOURCES.md#a2), joined archive SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. [Declaration dictionary](../sources/SOURCES.md#chapter-12-denominator-bounds-and-finite-fixing-elements)

**Proof. Fix $h$ and $z$.** Use the three estimates called at `ExistsIntOfDenLe.lean:61–63`.

1. With $h_1$ fixed, `formGroup_testFunction_support_bounded_denominators` chooses a single $D>0$. For every $y=(u,s)\in\Gamma_\beta$ with $F_h(y)\ne0$, every $\ell\ne p$, and every $q$ among the coordinates $b_i^\vee(u)$ and $s^{-1}$, it gives $\nu_\ell(\operatorname{den}(q))\le\nu_\ell(D)$. The direct producer takes compact sets for the included $u$ and for $s^{-1}$. It takes coordinate images of the first compact set in the scalar extension of $b$, so a rational coordinate is carried to the same coordinate in the away-from-$p$ adèles. The compact denominator supply gives a positive bound $m_i$ for each coordinate and $M'$ for the reciprocal, with a further power of $p$ allowed in each clearing relation. At $\ell\ne p$ that power contributes zero to the prime exponent. Multiplying the bounds gives $D=(\prod_i m_i)M'$.
2. With $h_2$ fixed, `p_adic_denominator_bound` chooses a single $k$. For every $y$ with $F'_h(y)\ne0$ and the same list of $q$, it gives $\nu_p(\operatorname{den}(q))\le k$. Its direct producer takes an exponent $e_1$ for the reciprocal and uses a matrix bound to obtain an exponent $e_2$ for the rational basis coordinates. Both conclusions have the form $qp^e=a/m$ with $a\in\mathbb Z$ and $p\nmid m$. The reduced denominator of $q$ divides $mp^e$, so the exponent is at most $e$, and the producer uses $k=\max(e_1,e_2)$.
3. With the positive $z$ fixed, `fixed_vector_squared_bound` chooses one $K\in\mathbb R$ such that for every $y=(u,s)$ with $\operatorname{FixL}(y,z)$, every infinite place $w$, and all matrix indices $i,j$,
   $$
   |\psi_w(u)_{ij}|^2\le Ks.
   $$
   Its direct producer uses a positive-definite majorant at each $w$ and an entry-square estimate for that majorant. At $v$ the positive vector supplies the distinguished line. At other places the host signature and trivialization enter the majorant supply. The producer takes the sum of the absolute values of the constants over all infinite places, which dominates each individual constant. The majorant and the entry estimate enter at their named interfaces.

**One lattice for the algebra values.** For $y\in X_{h,z}$ both local values are nonzero, so the first two estimates apply to the same $y$. Put $N=Dp^k$. Lemma 1 gives integers $m_i=Nb_i^\vee(u)$ for all coordinates, hence
$$
u=\sum_i m_i\,\frac{b_i}{N}\in\Lambda_N,\qquad
\Lambda_N=\sum_i\mathbb Z\,\frac{b_i}{N}.
$$
In Lean the generating `Finset` is the image of the basis indices under $i\mapsto b_i/N$. Its `AddSubgroup.closure` is the subgroup generated by these vectors. It consists of integer combinations, with closure in the algebraic sense. The source expands by `b.sum_repr` and uses `zsmul_mem` for each summand.

**One bound for the multiplier.** Apply Lemma 1 to the rational value of the inverse unit. This gives $Ns^{-1}=m$ for some $m\in\mathbb Z$. Since $N>0$ and $s>0$, the integer $m$ is at least $1$. Multiplying $1\le N/s$ by $s>0$ proves $s\le N$. The same $N$ handles both the reciprocal and the lattice coordinates. Clearing the denominator of $s$ itself would give a lower bound on its distance from zero while allowing arbitrarily large integers.

**One archimedean bound.** For every $w,i,j$, the square estimate and $0<s\le N$ give
$$
|\psi_w(u)_{ij}|^2\le Ks\le\max(K,0)s\le\max(K,0)N.
$$
Taking square roots of the nonnegative quantities yields the entry bound $\sqrt{\max(K,0)N}$. This applies at every infinite place. The statement of the square estimate allows a real $K$. The maximum makes the comparison valid without a separate sign hypothesis on that constant.

**Count the values and lift back to elements.** The actual additive map is
$$
\Phi:C\longrightarrow \prod_{w\in\operatorname{Inf}(F)}\mathbb C^{n\times n},
\qquad \Phi(c)_{wij}=\psi_w(c)_{ij}.
$$
Additivity follows entry by entry from the ring maps. The target is treated as a real normed space with the nested product sup norm over $w,i,j$. The entry bound therefore bounds $\|\Phi(u)\|$. The supplied theorem `embeddings_real_independent` sends every finite rationally independent family in $C$ to a real-linearly independent family under $\Phi$. The images of $b_i/N$ form a real basis of their span, and $\Phi(\Lambda_N)$ is a lattice there. The [bounded-lattice argument in Chapter 17](17-periodic-ideal-lattice-sums.md#from-residues-to-translated-lattices) explains the integer-coordinate bound. The archive uses `finite_of_bounded_image_in_finitely_generated_subgroup` with $\Phi$, its real-independence supply, the generators of $\Lambda_N$, and $Y=\operatorname{val}(X_{h,z})$. This gives finiteness of $Y$ in $C$. In this application $\Phi$ is injective as well, since the images of a rational basis are real-linearly independent and the ring maps respect rational scalars. Finally `Set.Finite.of_finite_image` with Lemma 2 gives finiteness of $X_{h,z}$. $\square$

## Remarks

### Testing the hypotheses

**[Expository] Unbounded denominators.** In a scalar model with form $[1]$ and fixed positive vector $z=1$, take $u_j=3^{-j}$ and $s_j=u_j^2$ for $j\ge1$. The square estimate holds with $K=1$, all real values are bounded, and $s_j^{-1}=3^{2j}$ is integral. There are infinitely many values because the denominators of $u_j$ have unbounded exponent at $3$. In the reverse direction take $u_j=3^j$ and $s_j=u_j^2$. The coordinates are integral and the square estimate still holds, while the unbounded denominators of $s_j^{-1}$ prevent a uniform archimedean bound.

**[Expository] Loss of injectivity.** Enlarge the one-element scalar group $(u,s)=(1,1)$ by a free integer label. All labelled elements have the same positive multiplier, fixed vector, integral algebra value, and matrix bound. With both tests equal to one on that observation the set of labelled elements is infinite, while its value image is a singleton. The group equation in Lemma 2 prevents this loss of information for the actual form group. Real independence in the lattice step is a separate issue. The additive observation $(a,b)\mapsto a+\sqrt2\,b$ is injective over $\mathbb Q$, but the two basis images lie in one real dimension. The integer pairs $(-\lfloor\sqrt2\,b\rfloor,b)$ for $b\ge1$ are all observed in $[0,1)$, so even an injective rational observation can send infinitely many lattice points into a bounded set.

**[Expository] Loss of positivity of the fixed vector.** Let $H=\operatorname{diag}(1,-2)$ and $A=\begin{pmatrix}3&4\\2&3\end{pmatrix}$. Its columns have $H$-pairings $9-8=1$, $16-18=-2$ and $12-12=0$, so $A^\mathsf{T}HA=H$. Its determinant is one. The vector $z=(\sqrt2,1)^\mathsf{T}$ has $z^\mathsf{T}Hz=0$ and $Az=(3+2\sqrt2)z$. All $A^j$ for $j\ge1$ have integral entries and multiplier $1$, and fix that same isotropic line. Their eigenvalues on that line grow strictly, so the matrices are distinct and their entries cannot be uniformly bounded. Positivity of $z$ enters the supplied square estimate. Positivity of the multiplier enters the ordered comparison $1\le N/s$. With just $s\ne0$ and $N/s\in\mathbb Z$, the scalar calculation gives $|s|\le N$ via $|N/s|\ge1$. The actual square-bound supply uses the positive-multiplier group.

### Where the count uses finiteness

`ComplexCountRegularMarkedPoints.lean:566–571` supplies three arguments to `cxSumAtM_unfold`. Line 567 calls `finite_fix_core` for its first argument `hA`, using the chosen form's symmetry and real trivialization. At lines 268–273, `pairWeight_support_finite_of_finite_fixing` uses `hA` to bound the support in $y$ at each fixed datum. Line 568 supplies the point-set argument `hB` via `CxReg.finite_pts_reg`, and lines 569–571 supply positive-line uniqueness via full degree and separability. A statement of the form “for each $h,z$, $X_{h,z}$ is finite” leaves the union over all $h,z$ uncontrolled. The identity can fix infinitely many positive lines, as in the [mother chapter's identity example](12-galois-representations-and-local-langlands.md#why-regular-fixed-line-counts-become-marked-pair-sums).

The fixed-conjugacy-class proof in `FiniteCosetsAndFixedPoints.lean:160–228` supplies part of the second argument through `OrbitalIntegralTestFunctionSecond.lean:7–8` and `ClassSummandEqTermOfAOne.lean:48–57`. Fix $y_0$. The empty case has no contributing datum. Otherwise the proof obtains full degree and separability using the test regularity implication and invariance of the minimal polynomial under conjugation. It transports a witness to a positive reference vector $z_0$ fixed by $y_0$. The two finite local covers and the centralizer class-number supply give a finite set of finite-place representatives. After undoing the conjugation and the centralizer translation, the proof compares the transported positive vector with $z_0$ using [positive-line uniqueness](12-positive-fixed-lines.md), at line 204. The nonzero scalar and the finite-place factorization give the `Same` relation at line 228. Thus the represented points for this conjugacy class lie in a finite image. The supported point-set argument assembles this with the real-trivialization finiteness and the first orbital test, which supplies the finite list of conjugacy representatives used in the union. These inputs control the supported point orbits, whereas `hA` controls the fixing elements of a fixed datum.

### Reading scope

The denominator product, reciprocal comparison, uniform matrix bound, additive map, and return from values to elements follow the three bodies in `ExistsIntOfDenLe.lean`. The source register locates the direct estimate producers and the count call slices. The compactness and local coordinate estimates below those producers, the positive-definite majorant and entry estimate, and the real scalar-extension injectivity input retain their original interfaces. The [positive-similitude companion](12-positive-similitudes-and-separability.md) and the [tensor product simplicity source register](../sources/SOURCES.md#chapter-12-tensor-product-simplicity) document earlier inputs. Independent review, kernel replay, compiled reachability from `Main`, and the outer `FixK_holds` and `TraceDefinitePairsEqAutomorphicTrace` remain [Open]. [Source register](../sources/SOURCES.md#chapter-12-denominator-bounds-and-finite-fixing-elements)
