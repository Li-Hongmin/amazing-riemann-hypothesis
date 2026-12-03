# 13.4.28 Why the Harish–Chandra product commutes

[Expository] [Lean, read].

## Why exchanging two blocks needs a proof

The Harish–Chandra product induces a weight from a subspace and its quotient. Reversing the two factors asks for a subspace of the other dimension, with its own quotient action. The three-block associativity law lets us group adjacent factors. The two-block exchange proved here lets us reverse them.

For instance, over $\mathbb F_3$ the matrix $x=\operatorname{diag}(I_2+E_{12},-1)$ has two stable lines and two stable planes. The line $\langle e_3\rangle$ carries $-1$ and leaves a Jordan block on the quotient. The plane $\langle e_1,e_2\rangle$ carries that Jordan block and leaves $-1$ on the quotient. The two roles are reversed even though the Jordan block has no invariant complementary line inside its plane. We will account for the exchange directly in the whole-group sum by transposing across the anti-diagonal.

## The normalized product

Fix a prime $g$, let $k=\mathbb F_g$, and put $G_m=\mathrm{GL}_m(k)$ with $G_0=\{1\}$. Let $a,b$ be nonnegative integers and $n=a+b$. Use column vectors and index matrix entries starting at zero. For a cut at $a$, let $E_a$ be the span of the first $a$ coordinate vectors. The standard parabolic $P_{a,b}\subset G_n$ stabilizes $E_a$ and consists of
$$
z=\begin{pmatrix}A&B\\0&D\end{pmatrix},
\qquad A\in G_a,\quad D\in G_b,\quad B\in k^{a\times b}.
$$
Its Levi projection sends $z$ to $(A,D)$. The actual block multiplication is $(A,B,D)(A',B',D')=(AA',AB'+BD',DD')$, so this projection is a homomorphism with section $(A,D)\mapsto\operatorname{diag}(A,D)$. The determinant is $\det(A)\det(D)$, which gives the validity of the diagonal blocks. The unique free rectangle gives $|P_{a,b}|=|G_a||G_b|g^{ab}$, the order in the archive's `ParBasic.card_par`. For functions $\alpha:G_a\to\mathbb C$ and $\beta:G_b\to\mathbb C$ define
$$
F_{a,b}(z)=
\begin{cases}
\alpha(A)\beta(D),&z\in P_{a,b},\\
0,&z\notin P_{a,b},
\end{cases}
\qquad
(\alpha\star\beta)(x)=\frac{1}{|P_{a,b}|}\sum_{y\in G_n}F_{a,b}(y^{-1}xy).
$$
Write $F_{b,a}$ for the function with the opposite cut and input order $\beta,\alpha$. This is the `GLq.hc` normalization. The filter in `hcT` counts the actual $P_{a,b}$, which includes the identity. In the true branch of the filter, `toG` reads the valid diagonal units. Elsewhere `toG` has the default value $1$ on a singular matrix. A class function is a function constant under conjugation in its own group.

## From transpose similarity to the flip

**Lemma (transpose similarity).** Over every field, every square matrix $M$ admits an invertible matrix $Q$ with $QM=M^{\mathsf T}Q$. This includes singular $M$ and size zero.

**Proof.** Here is the construction used by `SimilarTranspose.main`. On the finite-dimensional space $V$ let $T$ act by $M$. Regard $V$ as a module over $k[X]$ with $Xv=Tv$. It is finitely generated over $k[X]$ because a $k$-basis generates it, and torsion because for each $v$ the vectors $v,Tv,T^2v,\ldots$ are linearly dependent. Use the structure theorem for finitely generated torsion modules over the PID $k[X]$ to express this module as a finite direct sum of cyclic modules $k[X]/(f_i)$ with nonzero monic $f_i$. The archive uses the elementary-divisor form, with $f_i$ powers of irreducibles. Unit-polynomial summands are zero and may be omitted.

For a monic $f$ of degree $d>0$, set $\ell(h)$ to be the coefficient of $X^{d-1}$ in the remainder of $h$ modulo $f$. It is $k$-linear and kills every multiple of $f$. Given a nonzero class with representative $r$ of degree $e<d$, the product $rX^{d-1-e}$ has degree $d-1$ and top coefficient equal to the nonzero leading coefficient of $r$. Thus $B_f(\bar u,\bar v)=\ell(uv)$ has zero left radical. To see that it is well defined, replacing $u,v$ by $u',v'$ changes the product by $(u'-u)v'+u(v'-v)$, a multiple of $f$. Bilinearity follows by expanding in the quotient. Commutativity of polynomial multiplication gives $B_f(X\bar u,\bar v)=B_f(\bar u,X\bar v)$.

Transport the sum of these forms along the cyclic decomposition. Multiplication by $X$ acts separately on each summand, so the transported $B$ satisfies $B(Mv,w)=B(v,Mw)$. If $B(v,w)=0$ for all $w$, choose $w$ supported on each summand in turn to get that every component of $v$ is zero. In the original basis write $B(v,w)=v^{\mathsf T}Qw$. If $v^{\mathsf T}Q=0$ then $v=0$ by the radical calculation. The row action by $Q$ is injective and hence bijective in finite dimension, so $Q$ is invertible. The two evaluations of $B$ give $v^{\mathsf T}M^{\mathsf T}Qw=v^{\mathsf T}QMw$ for all $v,w$. Testing basis vectors yields $QM=M^{\mathsf T}Q$. The empty direct sum gives the unique invertible empty matrix. $\square$

**Lemma (anti-diagonal transposition).** Set $r_m(i)=m-1-i$ on the indices of size $m$, and let $J_m$ be the matrix with entry $1$ at $(i,r_m(i))$ and zero otherwise. For an $m$-by-$m$ matrix $M$ define $\tau_m(M)_{ij}=M_{r_m(j),r_m(i)}$. This is an involutive anti-automorphism of the matrix algebra. Every $M$ is similar to $\tau_m(M)$.

**Proof.** Left multiplication by $J_m$ picks out row $r_m(i)$ and right multiplication picks out column $r_m(j)$. Thus $J_m^2=I_m$ and $\tau_m(M)=J_m M^{\mathsf T}J_m$. The flip is $k$-linear and fixes $I_m$. Entrywise, for matrices $M,N$,
$$
\begin{aligned}
\tau_m(MN)_{ij}
&=\sum_{t=0}^{m-1} M_{r_m(j),t}N_{t,r_m(i)}\\
&=\sum_{s=0}^{m-1}N_{r_m(s),r_m(i)}M_{r_m(j),r_m(s)}
=(\tau_m(N)\tau_m(M))_{ij},
\end{aligned}
$$
where $t=r_m(s)$ is a bijective reindexing. Applying the flip twice reverses each index twice and restores the entry. For $Q$ from the transpose lemma take $P=J_m Q$. Then $P$ is invertible and
$$
PM=J_m QM=J_m M^{\mathsf T}Q
=(J_m M^{\mathsf T}J_m)(J_mQ)=\tau_m(M)P.
$$
For a unit $z$, flipping $z^{-1}z$ and $zz^{-1}$ shows $\tau_m(z^{-1})=\tau_m(z)^{-1}$. The induced map on $G_m$ is the same involution on underlying matrices, and $\tau_m(z)=pzp^{-1}$ for the unit $p=P$. If $M$ is singular, its flip is singular by similarity, so the two defaults in `toG` agree. Hence for a class function $f$ on $G_m$,
$$
f\bigl(\operatorname{toG}(\tau_m(M))\bigr)=f\bigl(\operatorname{toG}(M)\bigr)
$$
for all $M$. All index assertions on an empty matrix are vacuous, and its flip is the identity of $G_0$. $\square$

## The two cuts and their sums

**Lemma (supports and Levi weights).** The involution $\tau_n$ restricts to an anti-isomorphism $P_{a,b}\to P_{b,a}$. For class functions $\alpha,\beta$ one has $F_{b,a}(\tau_n(z))=F_{a,b}(z)$ for every $z\in G_n$.

**Proof.** Suppose $i\ge b$ and $j<b$. Then $r_n(j)\ge a$ and $r_n(i)<a$, and $\tau_n(z)_{ij}=z_{r_n(j),r_n(i)}$. These pairs exhaust the original lower-left $b$-by-$a$ rectangle, since index reflection and exchange have themselves as inverse. Thus the guard for the flipped cut is equivalent to the original guard. For $i,j<b$, $r_n(i)=a+r_b(i)$ and $r_n(j)=a+r_b(j)$, so the new top-left block is $\tau_b(D)$. For $0\le i,j<a$, $r_n(b+i)=r_a(i)$ and $r_n(b+j)=r_a(j)$, so the new bottom-right block is $\tau_a(A)$. More explicitly, the upper-right block is $J_bB^{\mathsf T}J_a$, giving
$$
\tau_n\begin{pmatrix}A&B\\0&D\end{pmatrix}
=\begin{pmatrix}\tau_b(D)&J_bB^{\mathsf T}J_a\\0&\tau_a(A)\end{pmatrix}.
$$
These formulas apply with empty blocks as well. Consequently the restricted map is bijective in both directions and reverses multiplication. Off the guard both weights vanish. On it the swapped weight is $\beta(\tau_b(D))\alpha(\tau_a(A))=\beta(D)\alpha(A)=\alpha(A)\beta(D)$ by the preceding lemma and scalar commutativity. $\square$

**Theorem (commutativity).** For every prime $g$, nonnegative ranks $a,b$ with $n=a+b$, and complex-valued class functions on $G_a,G_b$, the original `hc a b α β n` and `hc b a β α n` agree as functions on $G_n$.

**Proof.** Fix $x\in G_n$ and abbreviate $\tau=\tau_n$. The support bijection proves $|P_{a,b}|=|P_{b,a}|$ directly, in agreement with the order formula. The term identity gives
$$
\sum_y F_{a,b}(y^{-1}xy)
=\sum_y F_{b,a}\bigl(\tau(y^{-1}xy)\bigr).
$$
The flip reverses the product, so $\tau(y^{-1}xy)=\tau(y)\tau(x)\tau(y)^{-1}$. Set $v=\tau(y)^{-1}$. Its inverse change of variables is $y=\tau(v^{-1})$, since $\tau$ is involutive. This changes the right side to $\sum_v F_{b,a}(v^{-1}\tau(x)v)$. Choose $p\in G_n$ with $\tau(x)=pxp^{-1}$ and set $u=p^{-1}v$, with inverse $v=pu$. The middle argument becomes
$$
v^{-1}(pxp^{-1})v=(p^{-1}v)^{-1}x(p^{-1}v)=u^{-1}xu.
$$
Thus the result is $\sum_u F_{b,a}(u^{-1}xu)$. The composite bijection $y\mapsto p^{-1}\tau(y)^{-1}$ has inverse $u\mapsto \tau((pu)^{-1})$, with the same term equality in reverse. Division by the common positive order proves the theorem. The conjugator here is for $x$. The map of parabolics came from reversing multiplication and reversing coordinates. $\square$

## Reading the sum on subspaces

The map $y\mapsto yE_a$ is onto the $a$-dimensional subspaces by extension of a basis. Two matrices give the same subspace exactly when they differ by right multiplication by an element of $P_{a,b}$. The condition $y^{-1}xy\in P_{a,b}$ is precisely $x$-stability of $yE_a$. On a stable subspace the block matrices describe the action on it and on its quotient. Replacing $y$ by $yp$ within its fiber conjugates each Levi block by the corresponding component of $p^{-1}$. Class invariance makes the weight constant on this fiber of size $|P_{a,b}|$. The normalized sum therefore takes one weight per stable subspace.

At a zero cut the parabolic is the full group and the parameter of rank zero is a scalar. For any class function $f$ on $G_m$ and scalar $c$ on $G_0$, both orders give $cf$ because the other block is the full conjugated matrix, with value $f(x)$ for all $|G_m|$ choices. At $a=b=0$ the unique summand is the product of the two scalars. These cases give the unit when $c=1$.

## Two complete hand calculations

In each calculation, the sum runs over every invertible change-of-basis matrix. A stable subspace of the cut dimension contributes one term for every adapted basis, hence exactly the order of the cut parabolic times its displayed weight. Every other basis contributes zero. The adapted-basis argument proves this interpretation directly from the normalized product.

### Two lines over the field of two elements

Take $k=\mathbb F_2$, ranks $(1,1)$ and both input functions equal to $1$. There are $|G_2|=(4-1)(4-2)=6$ ordered bases. Each diagonal entry of the parabolic is $1$ and the upper entry is free, so the denominator is $2$ in each order. Write $x=I+E_{12}$. The three lines and their weights are as follows.

| Line | At $1$ | Under $x$ | At $x$ |
| --- | --- | --- | --- |
| $\langle e_1\rangle$ | $1$ | fixed | $1$ |
| $\langle e_2\rangle$ | $1$ | goes to $\langle e_1+e_2\rangle$ | $0$ |
| $\langle e_1+e_2\rangle$ | $1$ | goes to $\langle e_2\rangle$ | $0$ |

These are all lines because every nonzero vector over $\mathbb F_2$ spans a distinct line. On any fixed line the induced one-dimensional action and its quotient action are both $1$. Thus the whole-group numerators are $2(1+1+1)=6$ and $2(1+0+0)=2$, in either order. The normalized values at $1,x$ are $3,1$. The matrix $x$ has minimal polynomial $(T-1)^2$ and is fixed by the two-dimensional flip. At $x$ its two contributing bases are $(e_1,e_2)$ and $(e_1,e_1+e_2)$.

### A line and a plane over the field of three elements

Take $k=\mathbb F_3$, ranks $(1,2)$, $\alpha(1)=1$, $\alpha(-1)=-1$, and let $\beta$ be the permutation character of $G_2$ on its four lines. These are genuine characters. The trace of a permutation matrix counts fixed basis vectors, so $\beta(I_2)=4$, $\beta(\operatorname{diag}(1,-1))=2$ and $\beta(I_2+E_{12})=1$. The first matrix fixes all four lines. For the second, the two coordinate lines are fixed and the other two are exchanged. For the third, only the first coordinate line is an eigenline.

Use the nonsemisimple test matrix $x=\operatorname{diag}(I_2+E_{12},-1)$. Set $H=\langle e_1,e_2\rangle$, $D=\langle e_3\rangle$, and $L=\langle e_1\rangle$. Every $x$-stable subspace splits into its intersections with $H$ and $D$: the polynomial $(x-I)^2$ acts as $0$ on $H$ and as $1$ on $D$, so it is the projector onto $D$. Within $H$ only $L$ is a stable line. Consequently the table exhausts the stable lines and planes. The other eleven lines and eleven planes have zero weight.

| Cut | Stable subspace | Action on subspace | Action on quotient | Weight |
| --- | --- | --- | --- | --- |
| $(1,2)$ | $L$ | $1$ | $\operatorname{diag}(1,-1)$ | $1\cdot2=2$ |
| $(1,2)$ | $D$ | $-1$ | $I_2+E_{12}$ | $(-1)\cdot1=-1$ |
| $(2,1)$ | $H$ | $I_2+E_{12}$ | $-1$ | $1\cdot(-1)=-1$ |
| $(2,1)$ | $L+D$ | $\operatorname{diag}(1,-1)$ | $1$ | $2\cdot1=2$ |

There are $(27-1)/2=13$ lines, as each contains two nonzero vectors, and $13$ planes by counting nonzero normals up to a factor of $-1$. Each cut has denominator $2\cdot48\cdot3^2=864$, with $48=(9-1)(9-3)$ ordered bases of a two-dimensional space. The full group has $(27-1)(27-3)(27-9)=11232$ elements. At the identity all $13$ subspaces have weight $4$, giving $13\cdot864\cdot4/864=52$ in both orders. At $x$ the complete numerators and results are
$$
\frac{864\cdot2+864\cdot(-1)+9504\cdot0}{864}
=
\frac{864\cdot(-1)+864\cdot2+9504\cdot0}{864}
=1.
$$

There is an explicit conjugator in this example. The flip sends $x$ to $\operatorname{diag}(-1,I_2+E_{12})$. Take $p$ sending $e_1$ to $e_2$, $e_2$ to $e_3$, and $e_3$ to $e_1$. Then $pxp^{-1}$ has precisely this matrix. Here $p$ conjugates the **test element**. In general a block-order permutation alone moves the upper-right free rectangle to the lower-left rectangle in the new coordinates. For example it sends $I+E_{12}$ for the cut $(1,2)$ to $I+E_{31}$ for this same cycle $p$, which fails the cut $(2,1)$.

### What the normalization and the class assumption do

**Drop one factor from the denominator.** The two independent upper-rectangle entries in the last example have three choices each. If one of those factors of $3$ is dropped, the divisor becomes $288$, so the very same numerators give $3$ at $x$ and $156$ at the identity. With the omission on one side only the scores at $x$ are $3$ and $1$. With the omission on both sides they still agree, but each stable subspace now contributes three copies of its weight.

**Drop class invariance.** Over $\mathbb F_3$ take $(a,b)=(2,1)$, $A=\operatorname{diag}(1,-1)$, $\alpha$ the indicator of the single matrix $A$, and $\beta=1$. For $z=\operatorname{diag}(A,1)\in P_{2,1}$ the original weight is $1$. The flipped element belongs to $P_{1,2}$ and has Levi blocks $1$ and $\operatorname{diag}(-1,1)$, so the exchanged weight is $0$. These two rank-two blocks are conjugate by the coordinate swap, giving a direct failure of the class assumption and of the term identity. The same swap on the stable plane changes its bare weight at fixed $z$ from $1$ to $0$. For the rank-zero unit test on this same $\alpha$, its conjugacy average at $A$ is $4/48=1/12$: the centralizer consists exactly of the diagonal matrices with both entries nonzero because the eigenvalues are distinct. The unit would return $1$. At this same $z$, the only stable planes with nonzero averaged weight are each the $-1$ eigenline plus one of the four lines of the $+1$ eigenspace. At the opposite cut the four lines of the $+1$ eigenspace have the same averaged quotient weight. Each rank-two block in these cases is conjugate to $A$, so each average is $1/12$, giving $4/12=1/3$ for both orders. The remaining stable plane and line leave a rank-two block equal to the identity and contribute zero.

## What survives conjugacy averaging

For an arbitrary function $f:G_d\to\mathbb C$ define
$$
\bar f(A)=\frac1{|G_d|}\sum_{s\in G_d} f(s^{-1}As).
$$
It is a class function by left translation in the variable $s$. For each $s\in G_a,t\in G_b$, replace $y$ by $y\operatorname{diag}(s,t)$ in the original sum. Right translation is bijective, the parabolic test is unchanged, and on the true branch the new diagonal blocks are $s^{-1}As$ and $t^{-1}Dt$. Averaging this identity over $s,t$ makes the two averages independent, giving $\alpha\star\beta=\bar\alpha\star\bar\beta$. The opposite order has the corresponding identity. Thus the original whole-group sums commute even for arbitrary functions. The class hypothesis in the archive gives equality of the unaveraged flipped terms, a basis-independent subspace weight, and the zero-rank unit on the original functions. The rank-two indicator calculation exhibits all three effects while giving identical full sums.

## The adjacent exchange in the original list

A list entry consists of a rank and a function at that rank. Write $H(L)=\mathrm{hcL}(L,\deg L)$ with $\deg L$ the sum of the ranks. The archive folds from the right, with $H([])=1$ on $G_0$. The named input `harishChandra_induction_character_restriction_decomp`, first field, ensures genuine characters remain genuine under the binary product. Hence $H(L)$ is a class function for a tail of genuine characters. The genuine-character supplier is used through its Statement.

For head entries with characters $\rho\in\operatorname{Fun}(G_a,\mathbb C)$ and $\sigma\in\operatorname{Fun}(G_b,\mathbb C)$, put $\gamma=H(L)$ and $c=\deg L$. The actual swap starts with the order $[\sigma,\rho]$ in front of the tail and uses
$$
\sigma\star(\rho\star\gamma)
=(\sigma\star\rho)\star\gamma
=(\rho\star\sigma)\star\gamma
=\rho\star(\sigma\star\gamma).
$$
Both bracketings live at total rank $n=a+b+c=b+a+c$. Transport the intermediate rank $b+a$ to $a+b$ using the equality of the two sums. In `HarishChandraProductListIsCharacterAndPermInvari.lean:51–67`, lines 53–56 furnish the three class hypotheses, 62–63 align the middle ranks under unfolding, 64–65 regroup both sides against the same tail, 66 exchanges the two heads via `.2.1` of the Statement, and 67 transports that intermediate rank. Line 65 of `HarishChandraInductionExteriorProductAssocComm.lean` supplies this second field of `HcRing.main` directly from `HCComm.main`.

The fixed-head case transports the tail equality along equality of its rank sums, and the transitivity case transports membership and the total rank. Together with the empty list these are the four constructors used by `GLqPerm.hcL_perm`. The series theorem takes the permutation field at `HarishChandraSeriesLabelExistsUniqueGLn.lean:260–262` to rewrite the induction pairing on the reordered list. This is the named exchange used with the earlier associativity and polynomial label arguments.

## Notes on the sources

The fixed A2 archive is due to Levent Alpöge with Claude, using Mathlib. In `FlipSimilar.lean:14–111`, the matrix flip, its similarity witness $JQ$, the unit flip and the extension through `toG` are produced in that order. Lines 113–156 compare the two guards and diagonal slices. Lines 158–173 implement the two separate bijections of the ambient group. Lines 175–222 combine the Levi term equality, the two-way parabolic count and the ambient sum. The imported `IsMirClass.lean` reaches the actual definitions through `LabelDatum.lean`. Its mirabolic class predicate has restricted inputs. This proof invokes `GLq.IsClass` on the full groups. The matrix-to-transpose proof is in `ExistsBilinCyclic.lean:9–46,105–231`. The pinned Mathlib structure theorem `Module.equiv_directSum_of_isTorsion` supplies the cyclic decomposition. The same file also contains another bilinear-form route at lines 48–102. The path into `SimilarTranspose.main` instead uses the private quotient and torsion forms at lines 105 and 164.

Green's 1955 article gives the stable-flag formula in `2, Theorem 2, p. 410, and the symmetry argument via the dual module in Lemma 2.5, p. 411. Serre's 1977 English edition, `3.3, Theorem 12, pp. 30–31, and §7.2, pp. 55–56, gives the coset and normalized whole-group formulas for finite induction. Taussky and Zassenhaus give the symmetric conjugator theorem over a field in Theorem 1, p. 893, of their 1959 article. The cyclic form calculation above follows A2's production. [Green](https://doi.org/10.1090/S0002-9947-1955-0072878-2) · [Serre](https://math.mcgill.ca/darmon/courses/23-24/algebra4/Serre.pdf) · [Taussky and Zassenhaus](https://doi.org/10.2140/pjm.1959.9.893)

Hongmin Li with Codex supplies this English explanation, the two explicit reindexings, the hand calculations and the boundary checks. The reading is local R3. The deeper PID proof and genuine-character supply are recorded as named inputs. Same-source preliminary review, distinct-source final review, fixed Lean kernel replay, and declaration reachability from `Main.lean` for this section are [Open].

For the two preceding steps see [§13.4.26 on polynomial labels](13-greens-theorem-and-the-literature-layer.md#13426-unique-polynomial-labels-and-squarefree-harishchandra-series) and [§13.4.27 on associativity](13-greens-theorem-and-the-literature-layer.md#13427-harishchandra-associativity-counts-the-same-flags). [Fixed declaration map](../sources/SOURCES.md#chapter-13-harishchandra-commutativity-by-the-flip)
