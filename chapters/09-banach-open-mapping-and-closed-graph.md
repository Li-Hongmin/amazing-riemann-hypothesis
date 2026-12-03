# Banach open mapping and the closed graph of a Schur coefficient map

## Motivation

The Chapter 9 Schur argument fixes a vector $v$ in a complex Hilbert space $H$ and sends $w$ to the $L^2(\mu)$ class of $g\mapsto\langle \rho(g)v,w\rangle$. Square integrability gives one class for each $w$. To take an adjoint, we also need a single constant $M_v$ such that the norm of each class is at most $M_v\|w\|$. The coefficient calculation in [Chapter 9](09-heights-slopes-and-near-orthogonality.md#conditional-schur-orthogonality-and-formal-degree) already identifies the limit of any convergent sequence in the graph. The closed graph theorem turns precisely that information into a norm bound. Its proof uses a continuous inverse, whose existence comes from open mapping.

## Two calculations to keep in view

**A surjection with many lifts.** Give $\mathbb K^2$ the maximum norm and let $T(a,b)=a+2b$ in $\mathbb K$, where $\mathbb K$ is $\mathbb R$ or $\mathbb C$. Every lift of $y$ has norm at least $|y|/3$, and $(y/3,y/3)$ attains this bound. Thus the image of the open unit ball is the open ball of radius $3$. Starting with a half-accurate lift $u_0=(y/6,y/6)$ gives $T u_0=y/2$. Lifting the residual in the same way gives $u_1=(y/12,y/12)$, then $u_2=(y/24,y/24)$. The series sums to the exact lift. The kernel contains $(-2,1)$, so the procedure selects one lift among many.

**An inverse with a sharp bound.** With the maximum norm on both copies of $\mathbb K^2$, let $S(a,b)=(a+2b,b)$. Its inverse sends $(u,v)$ to $(u-2v,v)$ and has norm $3$, attained at $(1,-1)$, whose inverse is $(3,-1)$. Consequently $S$ sends every open ball of radius $r$ onto a set containing the open ball of radius $r/3$ about the image of its center. The radius $r/3$ is sharp: $(r/3,-r/3)$ has inverse of norm $r$. The graph parametrization $x\mapsto(x,Sx)$ also has norm $3$, since $\max(\|x\|,\|Sx\|)\le 3\|x\|$ with equality at $x=(1,1)$.

## Definitions and the closed-cover lemma

A **Banach space** is a complete normed vector space. We write $B_X(x,r)$ for the open norm ball, $\overline B_X(x,r)$ for the closed ball, and $\operatorname{cl} A$ for the closure of a set. An **open map** sends each open subset of its domain to an open subset of its codomain. Throughout the textbook proofs both spaces use the same field $\mathbb K=\mathbb R$ or $\mathbb C$. Positive real numbers act as scalars in both cases. For an everywhere-defined linear map $A:X\to Y$, its **graph** is the subspace $\Gamma_A=\{(x,Ax):x\in X\}$ of $X\times Y$, with the norm $\|(x,y)\|=\max(\|x\|,\|y\|)$.

**Closed-cover lemma.** If a nonempty complete metric space $Y$ is covered by countably many closed sets $F_n$, then some $F_n$ contains an open ball of positive radius.

**Proof.** If all the interiors are empty, each complement $U_n=Y\setminus F_n$ is open and dense. Start with any nonempty open ball. Choose a point in its intersection with $U_0$ and a closed ball of radius $0<r_0\le 1$ about that point contained in the intersection. Given the ball at stage $n$, its open ball meets $U_{n+1}$. Choose a closed ball there of radius $0<r_{n+1}\le 2^{-(n+1)}$. The closed balls are nested. If $x_n$ is their sequence of centers, then $d(x_m,x_n)$ is at most $r_n$ for $m\ge n$. Completeness gives a limit in every closed ball, hence in every $U_n$, contrary to the cover. Running the construction inside any initial nonempty open set gives the dense-intersection formulation of Baire. [Paper] [Brezis, Theorem 2.1, pp. 31–32](https://www.math.toronto.edu/almut/Brezis.pdf#page=46)

**The Mathlib premise.** [Lean, read] At the fixed pin, the instance from a complete pseudometrizable uniform space gives complete pseudometrizability, and the nested closed extended balls in the first Baire theorem supply `BaireSpace`. The closed-cover lemma is then obtained from density of the union of interiors and nonemptiness of the ambient space. The normed codomain has its complete norm metric and contains zero. Chapter 7 uses a separate locally compact Baire instance for the double coset. Every infinite-dimensional Hilbert space has an orthonormal sequence in its closed unit ball, with mutual distances $\sqrt{2}$. A compact neighborhood of zero would contain a closed ball of positive radius, which is compact as a closed subset of the neighborhood. Scaling that ball to the unit ball contradicts the orthonormal sequence. [Complete pseudometrizability](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/Metrizable/CompletelyMetrizable.lean#L59-L73) · [First Baire theorem](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/Baire/CompleteMetrizable.lean#L23-L119) · [Closed covers](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/Baire/Lemmas.lean#L204-L259) · [Chapter 7](07-local-compactness-baire.md)

## Open mapping by geometric correction

**Approximate lifting lemma.** Let $X$ be normed, let $Y$ be Banach, and let $T:X\to Y$ be linear and surjective. There exists a finite $C_0>0$ such that for each $y\in Y$ there is $u\in X$ with
$$
\|u\|\le C_0\|y\|,\qquad \|y-Tu\|\le \tfrac12\|y\|.
$$

**Proof.** Surjectivity gives $Y=\bigcup_{n\ge1}\operatorname{cl}(T(B_X(0,n)))$, because any preimage has finite norm. Choose $N\ge1$, $a\in Y$ and $\varepsilon>0$ such that $B_Y(a,\varepsilon)\subseteq\operatorname{cl}(T(B_X(0,N)))$. For $z\in B_Y(0,\varepsilon)$, both $a+z$ and $a$ lie in that closed set. For any prescribed error $\eta>0$, approximate them by $Tx_1$ and $Tx_2$ within $\eta/2$ with $\|x_i\|<N$. Their difference approximates $z$ within $\eta$ and comes from $x_1-x_2$ of norm below $2N$. Hence
$$
B_Y(0,\varepsilon)\subseteq\operatorname{cl}(T(B_X(0,2N))).
$$
For $y\ne0$ take $t=\varepsilon/(2\|y\|)$. Approximate $ty$ from that image to within $t\|y\|/2$ and divide the chosen preimage by $t$. This gives the stated inequalities with $C_0=4N/\varepsilon$. Use $u=0$ for $y=0$. This step uses completeness of $Y$. The approximation uses only linearity and surjectivity of $T$. [Lean, read] [`exists_approx_preimage_norm_le`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Normed/Operator/Banach.lean#L81-L153)

**Theorem (Banach open mapping).** Let $X$ and $Y$ be Banach and $T:X\to Y$ continuous, linear and surjective. A constant $K>0$ works simultaneously for all $y\in Y$ and all balls:
$$
\forall y\in Y\ \exists x\in X,\quad Tx=y,\quad\|x\|\le K\|y\|,
\qquad
B_Y(Tb,r/K)\subseteq T(B_X(b,r))\quad(b\in X,\ r>0).
$$

**Proof.** Fix $y$, put $r_0=y$, and choose $u_j$ by the lemma for $r_j$. Set $r_{j+1}=r_j-Tu_j$. Induction gives $\|r_j\|\le 2^{-j}\|y\|$ and $\|u_j\|\le C_0 2^{-j}\|y\|$. For $s_m=\sum_{j<m}u_j$ and $n>m$, we have
$$
\|s_n-s_m\|\le C_0\|y\|\sum_{j=m}^{n-1}2^{-j}
\le 2C_0\,2^{-m}\|y\|.
$$
Completeness of $X$ gives $s_m\to x$ and $\|x\|\le 2C_0\|y\|$. The recursion telescopes to $Ts_m=y-r_m\to y$. Continuity of $T$ gives $Tx=y$. We can take $K=2C_0$ here, or $K=2C_0+1$ as in the formal proof, where the approximate constant may be zero.

If $\|z-Tb\|<r/K$, lift $z-Tb$ to $w$ with $\|w\|\le K\|z-Tb\|<r$. Then $z=T(b+w)$ with $b+w\in B_X(b,r)$. For an open $U\subseteq X$ and $Tb\in T(U)$ with $b\in U$, take a ball about $b$ contained in $U$. The inclusion gives a neighborhood of $Tb$ inside $T(U)$, which proves openness. [Lean, read] [`exists_preimage_norm_le` and `ContinuousLinearMap.isOpenMap`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Normed/Operator/Banach.lean#L155-L248) · [Paper] [Brezis, Theorem 2.6, pp. 35–37](https://www.math.toronto.edu/almut/Brezis.pdf#page=50)

**Proof correspondence.** For open mapping and inverse continuity the pinned code works with semilinear maps over nontrivially normed fields, using isometric scalar homomorphisms that are inverse to each other in the inverse-map theorem. It chooses a scalar $c$ with $\|c\|>1$ and brings nonzero $y$ into the shell of outer radius $\varepsilon/2$ by a nonzero target scalar $d$. The lower shell bound gives $\|d\|^{-1}\le (2/\varepsilon)\|c\|\|y\|$. Approximation of $a+d y$ and $a$ within $\|d\|\|y\|/4$ each, followed by scaling back in the source, gives half error with approximate constant $(2/\varepsilon)\|c\|\,2N$. Over $\mathbb R$ and $\mathbb C$ the positive scalar $t$ used above reaches $\varepsilon/2$ exactly. The formal correction uses the iterates of the same residual function and sums the chosen lifts. The closed graph declarations use ordinary linear maps over one nontrivially normed field. [Lean, read] [Scalar hypotheses and lifting](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Normed/Operator/Banach.lean#L81-L225)

## The continuous inverse and the closed graph

**Bounded inverse theorem.** If $T:X\to Y$ is a continuous linear bijection of Banach spaces, its algebraic inverse is linear and satisfies $\|T^{-1}y\|\le K\|y\|$.

**Proof.** The controlled lift has to be $T^{-1}y$ by injectivity. Equivalently, for any open $U\subseteq X$ the preimage $(T^{-1})^{-1}(U)$ is $T(U)$ and is open. This latter argument is the proof of `LinearEquiv.continuous_symm`. The inverse theorem here concerns an inverse on all of $Y$. Injectivity alone gives an algebraic inverse on the range, and continuity there can fail if the range is nonclosed. [Lean, read] [`LinearEquiv.continuous_symm` and its packaging](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Normed/Operator/Banach.lean#L307-L336) · [Paper] [Brezis, Corollary 2.7, p. 35](https://www.math.toronto.edu/almut/Brezis.pdf#page=50)

**Closed graph theorem.** Let $X$ and $Y$ be Banach and $A:X\to Y$ an everywhere-defined linear map. Then $A$ is continuous exactly when $\Gamma_A$ is closed, or equivalently when
$$
x_j\to x,\qquad Ax_j\to y
\quad\Longrightarrow\quad y=Ax.
$$

**Proof.** In the product maximum metric convergence is coordinatewise. If the graph is closed, every sequence in the graph converging in the product has its limit in the graph. Conversely, for $(x,y)$ in its closure, choose $(x_j,Ax_j)$ at product distance less than $1/(j+1)$ from $(x,y)$. The sequence condition then puts $(x,y)$ in the graph. The ball choice uses metrizability alone. Continuity of $A$ implies the sequence condition by uniqueness of the limit in $Y$.

Assume the graph is closed. A Cauchy sequence in $\Gamma_A$ is Cauchy in each coordinate. Completeness of $X$ and $Y$ gives the coordinate limits, and closedness puts the pair back in the graph. Thus $\Gamma_A$ is Banach. The first projection $p:\Gamma_A\to X$ is linear and contractive, injective because each $x$ has a unique graph value, and onto because $A$ is defined at each $x\in X$. The bounded inverse theorem gives a bounded $p^{-1}:X\to\Gamma_A$. The second projection $q:\Gamma_A\to Y$ is also contractive, so $A=q\circ p^{-1}$ is continuous, with $\|Ax\|\le\|p^{-1}\|\|x\|$. In this application of open mapping the complete source is $\Gamma_A$ and the complete target is $X$. [Lean, read] [Closed and sequentially closed graph declarations](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Normed/Operator/Banach.lean#L530-L561) · [Paper] [Brezis, Theorem 2.9, p. 37](https://www.math.toronto.edu/almut/Brezis.pdf#page=52)

## Where the hypotheses matter

- **Two norms on $c_{00}$.** On the finitely supported sequences, the identity from the $\ell^1$ norm to the supremum norm is a continuous linear bijection since $\|x\|_\infty\le\|x\|_1$. The vector $x^{(m)}=m^{-1}\sum_{j=1}^m e_j$ has $\|x^{(m)}\|_\infty=1/m$ and $\|x^{(m)}\|_1=1$, so the inverse fails continuity at zero and the forward map fails openness. In either norm the partial sums $\sum_{j=1}^m 2^{-j}e_j$ are Cauchy. Every coordinate of a putative limit is forced, so the limit would have infinite support. Both spaces here are incomplete. The inverse has closed graph, since convergence in the two indicated norms forces agreement coordinate by coordinate.
- **Two norms on the whole vector space $\ell^1$.** Use the ordinary norm and $\|x\|_w=\sum_{j\ge1}|x_j|/j$. The identity from ordinary to weighted is a continuous bijection and its inverse fails continuity, since $\|e_j\|_w=1/j$ and $\|e_j\|_1=1$. The weighted Cauchy sequence $\sum_{j=1}^m e_j/j$ has no weighted limit in $\ell^1$: its coordinatewise limit has divergent ordinary $\ell^1$ norm. This forward map drops only codomain completeness for open mapping and bounded inverse. Its reverse has closed graph by coordinatewise uniqueness, and drops only domain completeness for closed graph.
- **Testing the other side independently.** Extend the map $e_j\mapsto j$ on $c_{00}$ to an algebraic linear functional $L$ on $\ell^1$ using a vector-space basis extension. Put $\|x\|_+=\|x\|_1+|Lx|$. The identity from plus to ordinary is continuous and bijective. Its inverse is unbounded on the $e_j$. The sequence $e_j/j$ is Cauchy in the plus norm since $L(e_j/j)=1$ for all $j$ and $e_j/j\to0$ in the ordinary norm. Any plus-norm limit must be zero by ordinary convergence, whereas $|L(e_j/j)|=1$. Thus only the domain is incomplete for the forward open-mapping and inverse statements. The reverse map has closed graph since plus-norm convergence implies ordinary convergence, and only its codomain is incomplete. On ordinary $\ell^1$ the everywhere-defined linear map $L$ into $\mathbb K$ shows the need for the closed-graph hypothesis: $(e_j/j,L(e_j/j))\to(0,1)$ outside its graph.
- **Dense domain in a Banach space.** In $\ell^2$ define $D(A)=\{x\in\ell^2:(j x_j)_{j\ge1}\in\ell^2\}$ and $(Ax)_j=jx_j$. Truncations converge in $\ell^2$, so $c_{00}\subseteq D(A)$ is dense. The vector with coordinates $1/j$ lies in $\ell^2$ and outside $D(A)$. If $x^{(m)}\in D(A)$, $x^{(m)}\to x$ and $Ax^{(m)}\to y$ in $\ell^2$, then coordinate convergence gives $y_j=jx_j$ for every $j$. Since $y\in\ell^2$, $x\in D(A)$ and $Ax=y$. The graph is closed in $\ell^2\times\ell^2$, yet $\|Ae_j\|_2=j$. The graph is Banach in its graph norm. Its first projection misses the vectors outside $D(A)$, so the bounded inverse theorem cannot apply with target the ambient $\ell^2$.
- **The other open-mapping assumptions.** The continuous inclusion $\mathbb K\to\mathbb K^2$, $t\mapsto(t,0)$, has images with empty interior and lacks surjectivity. The continuous real surjection $t\mapsto\max(t-1,0)+\min(t+1,0)$ collapses $(-1,1)$ to $\{0\}$ and lacks linearity. A discontinuous linear bijection can also fail to be open: on $\ell^1\times\mathbb K$ with its Banach product norm, $(x,t)\mapsto(x,Lx-t)$ is its own inverse and is discontinuous along $(e_j/j,0)\to(0,0)$. If it were open its inverse would be continuous.

The sequence-space examples use the usual completeness of $\ell^1$ and $\ell^2$. To see this directly for $p=1,2$, take the coordinate limits of a Cauchy sequence. Beyond any Cauchy threshold with error $\varepsilon$, the sum of the first $N$ coordinate differences raised to the $p$th power is at most $\varepsilon^p$ from each fixed member of the tail to the coordinate limit. This holds for every $N$, so the difference lies in $\ell^p$ with norm at most $\varepsilon$. The coordinate limit therefore lies in $\ell^p$ and the sequence converges in norm. These calculations are [Expository]. For the separate identification of quotient norms with distance and the dual distance formula, see [Chapter 12](12-closed-subspace-quotient-and-dual-distance.md).

## Back to the same coefficient map

In A2, `Formalism.MainNotions.BridgeCSchur.Tlin h v` is the complex-linear map $w\mapsto[\langle\rho(\cdot)v,w\rangle]$. The inner product here is linear in its second argument. The source has `[CompleteSpace H]` at line 205. In the target, `Lp.instCompleteSpace` uses completeness of the coefficient field $\mathbb C$ and $1\le 2$; see the [Chapter 2 proof of Bochner $L^p$ completeness](02-functional-equations-and-primitive-characters.md#23272-rieszfischer-completeness-of-bochner-lp-spaces). At lines 208–227, `Tlin_cont` invokes `LinearMap.continuous_of_seq_closed_graph` and supplies the already proved almost-everywhere subsequence identification. It says exactly that if $w_j\to w$ in $H$ and `Tlin h v` sends $w_j$ to a sequence converging to $F$ in $L^2(\mu)$, then $F=T_{\!v}w$ as an $L^2$ class.

Thus line 229 bundles the same map as `Tcl h v` in the space of continuous complex-linear maps from $H$ to $L^2(\mu)$. In ordinary notation,
$$
\|T_{\!v}w\|_{L^2(\mu)}\le \|\operatorname{Tcl}(h,v)\|_{\mathrm{op}}\,\|w\|,
\qquad T_{\!v}=\operatorname{Tlin}(h,v).
$$
Line 289 uses this continuous map in the adjoint composition `Aop h v v'`, namely $(\operatorname{Tcl}(h,v))^\dagger\operatorname{Tcl}(h,v')$. The inverse and Baire steps enter through the library proof of the closed graph theorem, independently of group topology or Haar invariance. [Lean, read] `BridgeCSchur.lean:187–229,237–243,287–292` · [Source ledger](../sources/SOURCES.md#chapter-9-banach-open-mapping-and-closed-graph)

The proof correspondence has author-level local R3 for the named Mathlib production bodies and the A2 handoff. The hand proofs and examples are [Expository]. Chapter 2 completeness and Chapter 9 coefficient identification retain their existing reading scope. The published LUMI dependency graph records this use of the Mathlib chain from the Main export for primitive Dirichlet characters. Pinned kernel replay in this run, independent mathematical review of this page and peer review of the RH claim are [Open]. [Verification map](../notes/proof-map.md#chapter-9-banach-open-mapping-and-closed-graph)
