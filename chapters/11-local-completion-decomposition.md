# Finite completions and the local degree formula

## Motivation

Fix a finite place $v$ of a number field $K$. After extending scalars to $K_v$, a finite extension $L/K$ can split into several fields. Each remembers a particular prime $w$ of $L$ over $v$. In the finite adèle construction, one needs to recover the coefficients of a $K$-basis of $L$ from a tuple containing a value at **every** such $w$. The map to this tuple is explicit on pure tensors. The work is to prove that it gives every tuple exactly once.

The two directions have different proofs. Weak approximation lets global elements approximate a tuple arbitrarily well. Scalar extension puts those elements inside a finite-dimensional image, and closedness makes the approximation exact. Injectivity then comes from an arithmetic count. [Finite adèles and tensor base change](11-finite-adele-tensor-base-change.md)

## A first look at the Gaussian field

Use the same generator $T=1\otimes i$ at all three primes for $L=\mathbb Q(i)$. The tensor algebra has basis $(1,T)$ and presentation $\mathbb Q_p[T]/(T^2+1)$, since extending the basis $(1,i)$ leaves the relation $i^2=-1$ unchanged.

- At $5$, the roots $2$ and $-2$ modulo $5$ are simple. The lift $r\equiv2\bmod5$ satisfies $r^2=-1$. Writing $r=2+5k$ modulo $25$ gives $1+4k\equiv0\bmod5$, so $r\equiv7\bmod25$. The two evaluations send $a+bT$ to $(a+br,a-br)$. They label the primes $(5,i-2)$ and $(5,i+2)$ in $\mathbb Z[i]$. The inverse sends $(u_+,u_-)$ to
  $$
  \frac{u_++u_-}{2}+\frac{u_+-u_-}{2r}T.
  $$
  In particular the tuple $(1,0)$ comes from the idempotent $(1+T/r)/2$. Both factors are $\mathbb Q_5$ with uniformizer $5$ and residue field $\mathbb F_5$. Each has $(e,f)=(1,1)$ and local degree $1$, so the dimension of the block is $1+1=2$.
- At $3$, the only squares modulo $3$ are $0,1$, so $T^2+1$ has irreducible reduction. A root over $\mathbb Q_3$ would have order zero and would reduce to a root. There is one factor, $\mathbb Q_3(\eta)$ with $\eta^2=-1$, and the map sends $a+bT$ to $a+b\eta$, with inverse substitution of $T$ for $\eta$. To compute its order, divide an element by the common minimum power of $3$ in the two coefficients. The resulting reduction is nonzero in $\mathbb F_3[\bar\eta]$. The product of two such reductions is nonzero, so the minimum coefficient order is multiplicative in the additive valuation convention. The valuation ring is $\mathbb Z_3[\eta]$, with uniformizer $3$ and residue field $\mathbb F_9$. Thus $(e,f)=(1,2)$ and the local degree is $2$.
- At $2$, write $\pi=1+\eta$ where $\eta^2=-1$. The polynomial for $\pi$ is $U^2-2U+2$, which is Eisenstein at $2$. The map sends $a+bT$ to $(a-b)+b\pi$, with inverse $c+d\pi\mapsto(c+d)+dT$. The global ideal $(1+i)$ has quotient $\mathbb F_2$, and $(1+i)^2=(2)$ as ideals because the square of the element $1+i$ is $2i$. Thus there is one prime, $\pi$ has order $1$ there, and $2$ has order $2$. Completion preserves this order and the residue field. In the basis $(1,\pi)$ the two orders in $c+d\pi$ are $2\operatorname{ord}_2(c)$ and $2\operatorname{ord}_2(d)+1$. Their parity gives a unique least order when both terms are nonzero. Hence the valuation ring is $\mathbb Z_2[\pi]$, with residue given by $c\bmod2$. The pair is $(e,f)=(2,1)$ and the local degree is $2$.

The justification that the polynomial factors are precisely the indicated completions follows from the canonical map below. These examples keep the total degree $2$ fixed while the number of factors, the ramification and the residue extension vary. [Gaussian splitting and Hensel's lemma](../sources/SOURCES.md#ch11-local-completion-classical)

## Places, residue fields and the canonical map

Write $R=\mathcal O_K$, $S=\mathcal O_L$, and let $\mathfrak p$ denote the nonzero prime of $R$ defining $v$. The places $w\mid v$ correspond to the prime ideals $\mathfrak q_w$ of $S$ with $\mathfrak q_w\cap R=\mathfrak p$. They are exactly the prime factors in
$$
\mathfrak pS=\prod_{w\mid v}\mathfrak q_w^{e_w},\qquad
k_v=R/\mathfrak p,\qquad k_w=S/\mathfrak q_w,\qquad f_w=[k_w:k_v].
$$
Here $e_w$ is the ramification index and $f_w$ the residue degree, called the inertia degree in the archive. In the localization at $\mathfrak q_w$, the image of a uniformizer of $R_{\mathfrak p}$ generates the $e_w$-th power of the maximal ideal. An element of $R_{\mathfrak p}^\times$ stays a unit because the upper maximal ideal contracts to the lower one. Writing each $x\in K^\times$ as a unit times a power of the lower uniformizer therefore gives $\operatorname{ord}_w(x)=e_w\operatorname{ord}_v(x)$ on $K^\times$.

Choose normalized additive orders, with the order of zero taken to be $+\infty$. Completion preserves the value group and the residue field of a discretely valued field. Indeed each nonzero completed element has a field approximant whose difference has strictly higher order than that element, hence has the same order. For an element of nonnegative order one can approximate to positive order with an element of the original localized DVR. Reduction of such an approximant gives a residue class independent of the choice, with kernel the completed maximal ideal. Localization itself leaves $R/\mathfrak p$ and $S/\mathfrak q_w$ unchanged since every inverted element already has nonzero residue. These observations also identify the map on residues with the original map $R/\mathfrak p\to S/\mathfrak q_w$.

The order formula gives a uniformly continuous embedding of $K$ into $L_w$ for the $v$-adic topology, so there is a unique continuous extension $\iota_{w/v}:K_v\to L_w$. It is a field embedding since it preserves $1$. Applying the order formula to sufficiently close nonzero approximants preserves the same formula on $K_v^\times$. Thus scalar multiplication on the finite product $B_v=\prod_{w\mid v}L_w$ is continuous. Write $x_w$ for the image of $x\in L$ in $L_w$. The maps from $K_v$ and $L$ to $B_v$ agree on $K$ and have commuting images, so the tensor product gives the $K_v$-algebra homomorphism
$$
\theta_v:K_v\otimes_K L\longrightarrow B_v,\qquad
a\otimes x\longmapsto\bigl(\iota_{w/v}(a)x_w\bigr)_{w\mid v}.
$$
In A2 this is `tensorMap` on `CompletionsOver`. The degree $n=[L:K]$ is finite, so a $K$-basis $(b_j)$ of $L$ gives a $K_v$-basis $(1\otimes b_j)$ of its source. [Place embeddings and tensor map](../sources/SOURCES.md#ch11-local-completion-sources)

## Weak approximation and surjectivity

**Lemma 1 (finite-place approximation).** Let $J$ be a finite set of distinct finite primes of a number field $L$. The image of $L$ under the diagonal map to $\prod_{w\in J}L_w$ is dense.

**Proof.** For a fixed $i\in J$, [the Chinese remainder theorem for comaximal powers](17-behrends-sphere-lemma-and-host-geometry.md#174184-how-one-element-controls-finitely-many-prime-places) gives $a_{i,m}\in S$ with residue $1$ modulo $\mathfrak q_i^m$ and residue $0$ modulo $\mathfrak q_j^m$ for every $j\ne i$, for every positive integer $m$. Distinct maximal ideals have comaximal powers. At each $j$, the difference from the prescribed value has order at least $m$ in $L_j$, hence tends to zero. The diagonal sequence of $a_{i,m}$ therefore converges to the coordinate idempotent $\delta_i$ with entry $1$ at $i$ and zeros elsewhere.

The closure of the diagonal is a subring by continuity of the ring operations. It contains each $\delta_i$, so it contains $\sum_i\delta_i\operatorname{diag}(x_i)$ for arbitrary $x_i\in L$. These sums fill the product of the individual dense images of $L$ in $L_i$. Every nonempty basic open box meets that product, so the closed subring is the whole product. This is the finite nonarchimedean weak approximation argument used by `denseRange_algebraMap_pi`. [Approximation proof and inherited ideal facts](../sources/SOURCES.md#ch11-local-completion-approximation)

**Lemma 2 (closed image and surjectivity).** The range of $\theta_v$ is closed and equals $B_v$.

**Proof.** Use the maximum of the component absolute values on $B_v$, choosing each $|\cdot|_w$ as a positive power of its place absolute value so that it restricts to a common $|\cdot|_v$ on $K_v$. Such a choice is possible by the order formula and $e_w>0$. This maximum gives the product topology because the product is finite.

Here is the closed-subspace argument in this setting. The valuation ring of $K_v$ is compact. Its residue field is finite and a uniformizer gives finite quotients by all positive powers of the maximal ideal, by the successive residue layers. They supply finite covers by arbitrarily small balls. The valuation ring is closed in the complete field, so completeness and total boundedness give compactness. For any nonzero finite-dimensional subspace $W$ of $B_v$, let $u_1,\ldots,u_d$ be a basis. The sphere $\max_j |a_j|_v=1$ is closed in a finite product of these compact valuation rings. The continuous function $a\mapsto\|\sum_j a_j u_j\|$ is positive there by independence. It has a minimum $c>0$. Divide any nonzero coefficient tuple by one coefficient of maximal absolute value and obtain
$$
\Bigl\|\sum_j a_j u_j\Bigr\|\ \ge\ c\,\max_j|a_j|_v.
$$
Thus if a sequence from $W$ converges in $B_v$, its coordinates are Cauchy in $K_v$. They converge, and continuity of the coordinate sum puts the limit in $W$. The zero subspace is closed as well.

Apply this with $W=\operatorname{im}\theta_v$. It is finite-dimensional because it is a linear image of the $n$-dimensional source. It contains the diagonal of $L$, since $1\otimes x$ maps to $(x_w)_w$. Lemma 1 makes $W$ dense, and closedness gives $W=B_v$. At this point each $L_w$ is finite-dimensional over $K_v$, as the image of the composite of $\theta_v$ and a product projection. No local degree computation is needed for surjectivity. [A2 surjectivity body and Mathlib closed-subspace input](../sources/SOURCES.md#ch11-local-completion-sources)

## The arithmetic count and injectivity

**Lemma 3 (local lower bound).** For each $w\mid v$,
$$
[L_w:K_v]\ \ge\ e_w f_w.
$$

**Proof.** Fix $w$ and write $e=e_w$, $f=f_w$. Choose a basis $\bar\omega_1,\ldots,\bar\omega_f$ of $k_w$ over $k_v$, with lifts $\omega_j\in S$, and a uniformizer $\pi$ at $w$, chosen in $L$ using the localized DVR. We show that the elements $\pi^i\omega_j$ for $0\le i<e$ and $1\le j\le f$ are linearly independent over $K_v$.

For one row of coefficients $(c_j)_j$ with at least one nonzero coefficient, let $m=\min_j\operatorname{ord}_v(c_j)$ and take a lower uniformizer $\varpi$. The elements $d_j=\varpi^{-m}c_j$ belong to the lower valuation ring, and at least one has nonzero residue. Choose representatives $r_j\in R$ for their classes in $k_v=R/\mathfrak p$. Then the difference between $d_j$ and $r_j$ has positive lower order. Its image has positive upper order by the order formula, and multiplication by $\omega_j$ preserves this property. The sum $\sum_j d_j\omega_j$ is integral at $w$ with reduction $\sum_j\bar r_j\bar\omega_j\ne0$, by residue-basis independence. Consequently
$$
\operatorname{ord}_w\Bigl(\sum_j c_j\omega_j\Bigr)
=e\min_j\operatorname{ord}_v(c_j).
$$
This is the additive-order form of the archive's `valued_sum_eq`. The corresponding all-zero row contributes zero.

In any proposed relation, write $s_i=\sum_j c_{ij}\omega_j$. For each row with nonzero coefficients, $\pi^i s_i$ has finite order congruent to $i$ modulo $e$. The nonzero rows thus have distinct orders. If there is at least one such row, the unique term of least order cannot cancel in the sum. Indeed after division by that term the sum has residue $1$. Therefore a zero sum forces every coefficient to be zero, proving the bound. [Local degree declarations](../sources/SOURCES.md#ch11-local-completion-degree)

**Lemma 4 (global degree count).** For the same nonzero prime $\mathfrak p$,
$$
\sum_{w\mid v}e_w f_w=n.
$$

**Proof.** Apply the [Dedekind prime-layer sum of §18.3.37](18-auditing-the-published-layer-case-studies.md#18337-how-the-prime-layers-add-up-to-the-extension-degree) to $R\subseteq S$ at $\mathfrak p$. The module $S$ is finite torsion-free over $R$, with generic fiber $L$ over $K$. The special fiber is $S/\mathfrak pS$ because the denominators outside $\mathfrak p$ already act invertibly there. In the $w$-block of that fiber the localized ideal is $(\mathfrak q_wS_{\mathfrak q_w})^{e_w}$, so the length in the cited theorem is exactly $e_w$. Its residue field is $S/\mathfrak q_w$, with degree $f_w$ over $R/\mathfrak p$. The theorem gives the asserted sum. This calculation takes place entirely in quotients of the global integer rings, before computing any completion degree.

**Theorem (finite completion decomposition and degrees).** The map $\theta_v$ is a $K_v$-algebra isomorphism, and
$$
[L_w:K_v]=e_w f_w,\qquad \sum_{w\mid v}[L_w:K_v]=[L:K].
$$

**Proof.** Write $d_w=[L_w:K_v]$. Lemma 2 and the source basis give $\sum_w d_w=\dim_{K_v} B_v\le n$. Lemmas 3 and 4 give the reverse inequality. Thus the sum of the nonnegative integers $d_w-e_w f_w$ is zero, so each vanishes. The surjective map now has source and target of equal dimension. Rank–nullity gives a zero kernel, and the inverse of this bijective algebra homomorphism is a $K_v$-algebra homomorphism. This is the archive's `tensorEquiv`. [Degree sandwich and injectivity in A2](../sources/SOURCES.md#ch11-local-completion-sources)

## A non-Galois cubic with unequal local degrees

Let $g(X)=X^3-X-1$, and let $L=\mathbb Q(\alpha)$ for a root. The only possible rational roots $\pm1$ both give $-1$, so the cubic is irreducible. Its discriminant $-4(-1)^3-27(-1)^2=-23$ is nonsquare. For a separable cubic the product of root differences transforms by the sign of the permutation, so a Galois cubic, whose group acts by three-cycles, would have square discriminant. Thus this field is non-Galois. [Earlier use of the same cubic](11-norm-limitation-and-abelianization.md#the-ray-field-cubic)

At $7$, the values of $g$ on $0,1,2,3,4,5,6$ reduce to $6,6,5,2,3,0,6$. The only root is $5$, and $g'(5)=74$ is a unit. Let $r$ be its Hensel lift. Modulo $49$,
$$
g(5+7k)\equiv119+7\cdot 74k,\qquad
17+74k\equiv 0\bmod7,\qquad r\equiv12\bmod49.
$$
Since $r^3-r=1$,
$$
g(X)=(X-r)q(X),\qquad q(X)=X^2+rX+r^2-1.
$$
The reduction of $q$ is $X^2+5X+3$, with discriminant $6$, outside the squares $\{0,1,2,4\}$ modulo $7$. Thus $q$ is irreducible over $\mathbb Q_7$: a root of this monic integral polynomial would be integral, because a negative order would give the leading term uniquely least order, and would reduce to a root. Write $E=\mathbb Q_7(\beta)$ for $q(\beta)=0$. The Chinese remainder theorem over $\mathbb Q_7$ gives the two factors of the algebra, with $T=1\otimes\alpha$ sent to $r$ and $\beta$, respectively. Explicitly,
$$
a+bT+cT^2
\longmapsto \bigl(a+br+cr^2,\ (a-c(r^2-1))+(b-cr)\beta\bigr).
$$
Given $(s,u+v_1\beta)$, solve the two quadratic-factor equations first. The full inverse is
$$
c=\frac{s-u-rv_1}{3r^2-1},\qquad b=v_1+rc,\qquad a=u+(r^2-1)c.
$$
The denominator is the unit $g'(r)$. For example, take the tuple $(1,0)$, so that $s=1$ and $u=v_1=0$. Modulo $49$ we have $r^2=46$, $3r^2-1=39$, and $39\cdot44\equiv1$. The tensor coefficients reduce to $(a,b,c)=(20,38,44)$. Substituting gives $20+38\cdot12+44\cdot46\equiv1$, $20-44\cdot45\equiv0$, and $38-44\cdot12\equiv0$ modulo $49$. In general the idempotent projecting onto the linear factor is $q(T)/q(r)$, with $q(r)=3r^2-1$, and the other is its complement.

The order in $E$ is the minimum of the two coefficient orders in the basis $(1,\beta)$. As at the inert Gaussian prime, the reduction of a normalized element is nonzero in the field $\mathbb F_7[X]/(X^2+5X+3)$, which proves the product rule for this order. This gives residue field $\mathbb F_{49}$ and uniformizer $7$. The linear factor has residue $\mathbb F_7$ and the same uniformizer. Each restriction to $L$ determines a place over $7$, with $\bar\alpha$ reducing to $5$ and $\bar\beta$, respectively. These residue tests distinguish the places. The images of $L$ are dense in the stated factors: $\mathbb Q$ is dense in $\mathbb Q_7$, and in the quadratic factor rational coefficients are dense in both basis coordinates. The displayed factorization accounts for the full tensor source of dimension $3$. The two places therefore have $(e,f,d_w)=(1,1,1)$ and $(1,2,2)$, and $1+2=3$. The example shows why a single common local degree cannot replace the sum.

## Two limits of the argument

**Keeping one upper place.** At the split Gaussian prime $5$, the projection onto $w_+$ sends $T-r$ to zero and sends $T+r$ to $2r$. The tuple of values of $T-r$ in the two factors is $(0,-2r)$, so $T-r$ is a nonzero tensor killed by the projection. A single completion is a field, while the complete block in this case has two nonzero orthogonal idempotents. The ability to choose an upper place is weaker than the product theorem, which keeps the full tuple.

**Dropping finite dimension.** Over the same scalar field $\mathbb Q_p$, take the space $c_0(\mathbb Q_p)$ of sequences tending to zero with the supremum norm. The inclusion of its finite-support subspace is linear, and truncations converge to every sequence in supremum norm. Yet the sequence $(p^j)_{j\ge1}$ belongs to the closure and has infinite support. The dense image is proper and fails to be closed. In Lemma 2 it is the finite dimension of the image that allows us to pass from approximation to an exact preimage.

## From the local isomorphism to finite adèle coordinates

For a $K$-basis $(b_j)$ and $z=(z_w)_{w\mid v}\in B_v$, let $c_j$ be the coefficients of $\theta_v^{-1}(z)$ in the basis $(1\otimes b_j)$. In A2, `AdeleBaseChange.localCoord b v j` is the coefficient map of the tensor basis composed with `(tensorEquiv L v).symm` as a linear map. Applying $\theta_v$ to the basis expansion gives, for every $w\mid v$, the identity $z_w=\sum_j\iota_{w/v}(c_j)(b_j)_w$. For the diagonal of $x\in L$, the tensor preimage is $1\otimes x$. Both facts use the given evaluation map on pure tensors.

For an actual finite adèle $y$ of $L$, its block is $z=(y_w)_{w\mid v}$. The $v$-component of `finiteCoord b j y` is exactly this `localCoord` applied to that block. The restricted-product membership proof is `eventually_localCoord_mem`, which uses trace-dual coordinates. The integral trace there uses the Chapter 6 local-integer comparison, `isIntegral_of_mem_integer` with `mem_valuationInteger_iff`. The local algebra isomorphism gives the coefficients at a fixed place, and the finite adèle chapter proves that they assemble across places. Its global tensor map has the order $L\otimes_K\mathbb A_{K,f}$. Evaluation at $v$ uses $L\otimes_K K_v$ and `tensorEquiv'` for the flip of the local map above. [Finite adèle coordinates and inverse](11-finite-adele-tensor-base-change.md) · [Exact archive call sites](../sources/SOURCES.md#ch11-local-completion-consumers)

## Notes on sources and scope

[Lean, read] refers here to the specified A2 bodies for the finite-place embeddings, the CRT approximation, the local lower bound, and the algebra and degree assembly. The textbook proofs use standard Dedekind ideal factorization, discrete valuation completions, linear algebra, and Hensel's simple-root lemma. The source register names the pinned Mathlib inputs beneath the A2 proofs and distinguishes the boundary at the Chapter 6 integer-ring comparison. [Declaration register](../sources/SOURCES.md#ch11-local-completion-sources)

[Paper] Milne and Neukirch prove the classical decomposition by factoring a primitive element's polynomial over the completion. The two computations above use this polynomial description after specifying the evaluations. The general proof here follows A2's density and degree argument. [Classical references](../sources/SOURCES.md#ch11-local-completion-classical)
