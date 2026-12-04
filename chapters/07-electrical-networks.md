# Electrical networks, hitting times, and commute times

**[Expository]** This companion to Chapter 7 starts with the row convention of the [finite Markov chain companion](07-finite-markov-chains.md) and the detailed-balance energy of the [reversible-chain companion](07-reversible-markov-gap.md). Its new problem is how long a walk takes to reach a specified vertex.

## Motivation

When a walk starts far from its target, every step costs one unit of time, including a step that moves it farther away. The expected remaining time is therefore one plus its average after the next step. A voltage has a related averaging rule. At a vertex with no external current, its value is an average of the neighbouring voltages. To compare the two problems, multiply the expected-time equation by the total conductance out of the starting vertex. This turns its left side into the same operator that measures current leaving a vertex.

A walk from $a$ to $b$ may take a different expected time from a walk in the reverse direction. The sum of the two expected times depends on a single voltage drop. The reason is that subtracting the two expected-time equations cancels every source term away from $a$ and $b$.

## Examples by hand

### A path with unequal conductances

Take $a$–$m$–$b$, with conductance $p>0$ on $\{a,m\}$ and $q>0$ on $\{m,b\}$. Each endpoint steps to $m$ with probability one, while $m$ steps to $a$ and $b$ with probabilities $p/(p+q)$ and $q/(p+q)$. The row weights are $(p,p+q,q)$ and their sum is $C=2(p+q)$. For target $b$, write $u_x$ for the expected time, with $u_b=0$. Conditioning on the first step gives
$$
u_a=1+u_m,\qquad
u_m=1+\frac{p}{p+q}u_a,
\qquad u_a=\frac{2(p+q)}q.
$$
For target $a$, the corresponding values have $v_a=0$ and satisfy
$$
v_b=1+v_m,\qquad
v_m=1+\frac{q}{p+q}v_b,
\qquad v_b=\frac{2(p+q)}p.
$$
One ampere from $a$ to $b$ must pass through both edges, since each endpoint has only one edge and $m$ draws no current. The drops on the two edges are $1/p$ and $1/q$. Thus $R_{\rm eff}=1/p+1/q$, and the sum of the two expected times is $2(p+q)(1/p+1/q)=C R_{\rm eff}$. For $p=1,q=2$, the two times are $3$ and $6$, while the resistance is $3/2$ and $C=6$.

### A triangle with two parallel routes

Add an edge $\{a,b\}$ of conductance $1$ to the path with $p=1,q=2$. Now the row weights are $(2,3,3)$, so $C=8$. Hold $a$ at voltage $1$ and $b$ at voltage $0$. Current conservation at $m$ gives $(V_m-1)+2V_m=0$, so $V_m=1/3$. The branch through $m$ carries $2/3$ ampere, since $1(1-V_m)=2V_m=2/3$. The direct edge carries one ampere. With total current $5/3$ at unit voltage, the effective resistance is $3/5$. Equivalently, the conductance of the series branch is $(1+1/2)^{-1}=2/3$, and the parallel conductances add.

For a walk toward $b$ the first-step equations are $u_a=1+u_m/2$ and $u_m=1+u_a/3$. They give $u_a=9/5$ and $u_m=8/5$. For a walk toward $a$ the equations are $v_b=1+2v_m/3$ and $v_m=1+2v_b/3$. They give $v_b=v_m=3$. The two times sum to $24/5=8(3/5)$. The boundary value in each system is zero.

## Definitions and normalizations

Let $V$ be a finite set with at least two vertices. Take symmetric conductances $c_{xy}=c_{yx}\ge0$, initially with $c_{xx}=0$. The unordered edges $E$ are the pairs $\{x,y\}$ with $x\ne y$ and $c_{xy}>0$. Assume this graph is connected. In particular
$$
c_x=\sum_y c_{xy}>0,\qquad C=\sum_x c_x=2\sum_{\{x,y\}\in E}c_{xy},
\qquad P_{xy}=\frac{c_{xy}}{c_x}.
$$
The rows of $P$ sum to one. It acts on functions by $(Pf)_x=\sum_y P_{xy}f_y$. The probability law $\pi_x=c_x/C$ has detailed balance $\pi_xP_{xy}=\pi_yP_{yx}=c_{xy}/C$. In particular $\sum_x\pi_x P_{xy}=c_y/C=\pi_y$. Thus the stationary edge mass $\pi_xP_{xy}$ is the physical conductance divided by $C$.

Use $D=\operatorname{diag}(c_x)$ and let $L=D(I-P)$ on real functions. The sign convention is
$$
(Lf)_x=\sum_y c_{xy}(f_x-f_y).
$$
Thus $L$ gives the net current leaving each vertex when the potential is $f$. Put
$$
\mathcal D(f,g)=\frac12\sum_{x,y}c_{xy}(f_x-f_y)(g_x-g_y),
\qquad \mathcal D(f)=\mathcal D(f,f).
$$
The factor $1/2$ cancels the two orientations of each edge. The resulting energy is $\sum_{\{x,y\}\in E}c_{xy}(f_x-f_y)^2$. For the weighted inner product $\langle f,g\rangle_\pi=\sum_x\pi_x f_x g_x$, the reversible-chain energy is $\mathcal D(f,g)/C=\langle f,(I-P)g\rangle_\pi$.

A flow $j$ assigns real numbers $j_{xy}=-j_{yx}$ to the two orientations of a positive edge, and is extended by zero elsewhere. Its divergence is $(\operatorname{div}j)_x=\sum_y j_{xy}$. Write $\delta_z$ for the function equal to one at $z$ and zero elsewhere. A unit flow from $a$ to $b$ has divergence $\delta_a-\delta_b$, so it has net outflow one at $a$ and net inflow one at $b$. Its energy, also defined for flows with other divergences, is
$$
\mathcal T(j)=\frac12\sum_{(x,y):\,\{x,y\}\in E}\frac{j_{xy}^2}{c_{xy}}.
$$
The sum is over ordered pairs on positive edges, and again each edge is paid for once. A potential $f$ induces the current $i^f_{xy}=c_{xy}(f_x-f_y)$ by Ohm's law. Then $\operatorname{div}i^f=Lf$ and $\mathcal T(i^f)=\mathcal D(f)$.

Write $\mathbb P_x$ and $\mathbb E_x$ for the law and expectation of the walk with $X_0=x$. The hitting time of $b$ is $\tau_b=\inf\{n\ge0:X_n=b\}$, with the infimum of the empty set taken as infinity. In particular $\tau_b=0$ under $\mathbb P_b$.

## The equations and their proofs

### Lemma 1. Energy, symmetry, and the constant kernel [Expository]

For real functions $f,g$ and every flow $j$,
$$
\begin{aligned}
\sum_x (Lf)_x &=0,\\
\sum_x f_x(\operatorname{div}j)_x
&=\frac12\sum_{(x,y):\,\{x,y\}\in E}(f_x-f_y)j_{xy},\\
\sum_x f_x(Lg)_x&=\mathcal D(f,g)=\sum_x g_x(Lf)_x.
\end{aligned}
$$
The kernel of $L$ consists precisely of constants, and $L$ maps $\{f:f_b=0\}$ bijectively onto the vectors of coordinate sum zero.

*Proof.* Summing $Lf$ cancels each edge against its reverse. In the divergence pairing, interchange $x,y$ in one copy of the sum and use $j_{yx}=-j_{xy}$. Averaging the two expressions yields the second identity. Substitute $j=i^g$ for the third, which is finite Green reciprocity. If $Lf=0$, the third identity with $g=f$ gives $\mathcal D(f)=0$. Each positive-edge summand is nonnegative, so $f$ is constant along every edge and hence on the connected graph. Constants clearly give $Lf=0$. The space $f_b=0$ and the space of coordinate sum zero both have dimension $|V|-1$. The restriction of $L$ is injective by the kernel calculation and its image lies in the second space. It is therefore bijective. Each class in $\mathbb R^V/\mathbb R\mathbf1$ has exactly one representative with $f_b=0$, obtained by subtracting $f_b$ everywhere. Both energy and voltage differences are independent of this choice. $\square$

### Lemma 2. Finite mean and the Dirichlet problem for a target [Expository]

For every $x$, the mean $h_b(x)=\mathbb E_x\tau_b$ is finite. It is the unique real solution of
$$
h_b(b)=0,\qquad (Lh_b)_x=c_x\quad(x\ne b).
$$
On all of $V$, if $\mathbf c=(c_x)_{x\in V}$ then $Lh_b=\mathbf c-C\delta_b$.

*Proof.* From each $x\ne b$ choose a simple positive-edge path to $b$, of length at most $M=|V|-1$. The probability of following one of these prescribed paths from its own initial vertex is the product of its positive transitions. Take $\varepsilon$ to be the minimum of these products and $1$. Then for every $x$, $\mathbb P_x(\tau_b\le M)\ge\varepsilon>0$, including at $b$. Given the history through $kM$ on the event $\tau_b>kM$, the Markov property gives conditional probability at most $1-\varepsilon$ of missing $b$ for the next $M$ steps. Thus $\mathbb P_x(\tau_b>kM)\le(1-\varepsilon)^k$ by induction. The bound at $k=0$ is one. Summing the tails in blocks gives
$$
\mathbb E_x\tau_b
=\sum_{n\ge0}\mathbb P_x(\tau_b>n)
\le M\sum_{k\ge0}(1-\varepsilon)^k=\frac M\varepsilon.
$$
The tail identity comes from writing $\tau_b=\sum_{n\ge0}\mathbf1_{\{\tau_b>n\}}$ and taking increasing partial sums. It applies even before finiteness has been proved.

For $x\ne b$ the conditional mean at the first step is one plus the mean from the state reached, so $h_b(x)=1+\sum_yP_{xy}h_b(y)$. Multiplication by $c_x$ gives the equation, with the time-zero convention supplying the boundary value. In any solution the coordinates of $Lh_b$ sum to zero by Lemma 1, so the value at $b$ must be $-\sum_{x\ne b}c_x=c_b-C$. This gives the full source. The difference of two solutions has zero boundary value and $L$ equal to zero at all other points, hence also at the boundary. Lemma 1 makes the difference zero. $\square$

### Theorem 3. Unit current and two minimum-energy principles [Expository]

For distinct $a,b$, there is a unique potential $U$ satisfying $U_b=0$ and $LU=\delta_a-\delta_b$. Set $i=i^U$ and define $R=R_{\rm eff}(a,b)=U_a-U_b$. This is positive. The two principles are
$$
\begin{aligned}
R&=\min_{\operatorname{div}j=\delta_a-\delta_b}\mathcal T(j),\\
R^{-1}&=\min_{f_a=1,\,f_b=0}\mathcal D(f).
\end{aligned}
$$
The first minimum is Thomson's principle, attained uniquely by $i$. The second is the Dirichlet principle, attained uniquely by $W=U/R$.

*Proof.* The source has sum zero, so Lemma 1 gives $U$. Its flow has the prescribed divergence, and Green reciprocity gives
$$
\mathcal T(i)=\mathcal D(U)=\sum_x U_x(LU)_x=U_a-U_b=R.
$$
If the energy were zero, $U$ would be constant and its source would vanish. Thus $R>0$. Reversing the source negates $U$ up to an additive constant and leaves the energy unchanged, so the resistance is symmetric.

For Thomson's principle, any competing unit flow has the form $i+k$, with $\operatorname{div}k=0$. Its energy expands as
$$
\mathcal T(i+k)=\mathcal T(i)+\mathcal T(k)
+\sum_{(x,y):\,\{x,y\}\in E}(U_x-U_y)k_{xy}
=\mathcal T(i)+\mathcal T(k),
$$
where the cross term is $2\sum_x U_x(\operatorname{div}k)_x=0$. The residual energy is zero exactly when $k=0$ on every edge.

For the voltage problem, $W_a=1$, $W_b=0$, $LW=(\delta_a-\delta_b)/R$, and $\mathcal D(W)=1/R$. Write any competitor as $W+g$ with $g_a=g_b=0$. Then $\mathcal D(W,g)=\sum_x g_x(LW)_x=(g_a-g_b)/R=0$. Hence $\mathcal D(W+g)=R^{-1}+\mathcal D(g)$, with equality only for $g=0$ by connectedness and the boundary values. The minimizing voltage is harmonic away from the terminals. Conversely, any voltage harmonic there with these boundary values differs from $W$ by a function $g$ with $\sum_x g_x(Lg)_x=0$, so it equals $W$. The net current out of $a$ at this unit voltage is $1/R$. This agrees with the voltage per unit current used to define resistance. $\square$

### Theorem 4. The commute-time identity [Expository]

For distinct $a,b$, the expected time of a trip from $a$ to $b$ and then back to $a$ is
$$
\mathbb E_a\tau_b+\mathbb E_b\tau_a=C\,R_{\rm eff}(a,b).
$$

*Proof.* On $\{\tau_b=n\}$, the conditional law of the future given the history through time $n$ is the law of the chain started at $b$. This follows from the ordinary Markov property at the deterministic time $n$, because $\{\tau_b=n\}$ is decided by that history. Summing over $n$ gives mean $\mathbb E_b\tau_a$ for the second leg, using $\mathbb P_a(\tau_b<\infty)=1$. Both means are finite by Lemma 2.

Apply Lemma 2 at the two targets and subtract the full source equations. With $d=h_b-h_a$ this gives
$$
Ld=(\mathbf c-C\delta_b)-(\mathbf c-C\delta_a)=C(\delta_a-\delta_b).
$$
Thus $d/C$ and $U$ differ by a constant by Lemma 1. At the source $d_a=h_b(a)$ since $h_a(a)=0$. At the sink $d_b=-h_a(b)$ since $h_b(b)=0$. The voltage drop of $d/C$ is therefore $(h_b(a)+h_a(b))/C$, which equals $U_a-U_b=R_{\rm eff}(a,b)$. $\square$

Green reciprocity also identifies each directional mean in the same gauge $U_b=0$. Indeed
$$
h_b(a)=\sum_x h_b(x)(LU)_x
=\sum_x U_x(Lh_b)_x=\sum_x c_x U_x.
$$
Similarly $-h_a(b)=\sum_x c_x U_x-CU_a$, so $h_a(b)=\sum_x c_x(U_a-U_x)$. Adding gives the same commute identity. In an arbitrary gauge the first sum is $\sum_x c_x(U_x-U_b)$. Both directional formulas depend only on voltage differences.

### Corollary 5. Rayleigh monotonicity [Expository]

On the same vertex set and with the same terminals, let $c'_{xy}\ge c_{xy}$ for all $x,y$. Then $R'_{\rm eff}(a,b)\le R_{\rm eff}(a,b)$. This allows adding edges, represented by conductances increasing from zero.

*Proof.* For every voltage with $f_a=1,f_b=0$, each summand of $\mathcal D_{c'}(f)$ is at least the corresponding summand of $\mathcal D_c(f)$. The feasible voltages are the same, so their minima satisfy $1/R'_{\rm eff}\ge 1/R_{\rm eff}$ by Theorem 3. Both are positive, which gives the claim. In the flow formulation the old minimizing flow, extended by zero on added edges, still has the required divergence. Its energy can only decrease because each resistance $1/c_{xy}$ on an old edge can only decrease. Minimizing over the new flows yields the same inequality. $\square$

## Notes and boundary checks

**The total conductance matters.** The resistance comparison is for the physical network, whereas the step count depends on the product $CR_{\rm eff}$. On the unequal path keep $p=1$ and raise $q$ from $2$ to $3$. The resistance drops from $3/2$ to $4/3$, but the commute time increases from $9$ to $32/3$. Adding the direct edge in the triangle example instead takes the commute time from $9$ down to $24/5$. Multiplying *all* conductances by a single factor $s>0$ leaves $P$ and all hitting times unchanged. It multiplies $C$ by $s$, and the unit-current equation scales $U$ and $R_{\rm eff}$ by $1/s$. In particular, using normalized edge masses $\pi_xP_{xy}$ as the conductances gives total weight one and resistance $CR_{\rm eff}$.

**The alternating two-state walk and holding.** A single edge of conductance $w>0$ gives $C=2w$, $R_{\rm eff}=1/w$, and $\pi=(1/2,1/2)$. The walk alternates with period two. The first hit across the edge takes one step in either direction, and the commute takes two. To realize $P^{(s)}=(1-s)P+sI$ with $0\le s<1$, keep the off-diagonal conductances and set $c'_{xx}=s c_x/(1-s)$, counting each diagonal entry **once** in its row sum. Then $c'_x=c_x/(1-s)$ and $C'=C/(1-s)$, so $\pi$ and the physical voltage and flow problems are unchanged. Each diagonal entry cancels in $L' f$ and contributes zero to the energy. The first-step and tail proofs still apply, since the same paths have positive probability. The boundary Poisson equation gives $h'_b=h_b/(1-s)$ by uniqueness and the commute time scales by the same factor. For $s=1/2$ the two-state chain jumps across with probability $1/2$ on each step. The mean waiting time is $2$ in each direction, either by summing the geometric tail or solving $h=1+h/2$, and the commute mean is $4=C'R_{\rm eff}$ with $C'=4w$. A different representation multiplies every entry of $c'$ by $1-s$. Then the total is $C$, the off-diagonal conductance is $(1-s)w$, and the resistance is $1/[(1-s)w]$. The two representations give the same transition probabilities and step counts.

**Disconnected terminals and the clock convention.** If $b$ is outside the component of the starting vertex, the mean is infinite. For instance two disjoint positive-weight edges give positive row weights everywhere and a stationary law of the displayed form, yet no path or unit flow between components. Summing divergence in one component gives zero by cancellation, ruling out a source of total one there. If both terminals are in one component of a disconnected graph, the identity applies using the total conductance of that component. With the time-zero convention $h_b(b)=0$ even on a holding chain, a first *return* time from $b$ uses a different clock.

## What is read in the fixed Lean sources

**[Lean, read]** The pinned Mathlib simple-graph Laplacian is degree matrix minus adjacency matrix. Its quadratic-form proof explicitly doubles the sum, uses adjacency symmetry and swaps the two indices, then divides by two. Its PSD theorem feeds Hermitian symmetry and this nonnegative form into the finite matrix interface. The resulting zero-energy criterion propagates along walks and supplies the kernel basis indexed by connected components. This is the unit-conductance specialization of the energy and kernel calculation above. Mathlib's process-level hitting-time definition uses the first index at or after the start and a top value if the set is never hit. Its stopping-time proof uses a union over indices at most the observation time. The finite expectation, weighted Dirichlet problem, resistance principles and commute theorem are the classical proofs in this companion. [Pinned definitions, proof bodies, and consumers](../sources/SOURCES.md#ch07-electrical-sources)

**[Lean, read]** In A2, the original chapter's finite average is a coset sum divided by its stabilizer index. The nested sum uses a common normal refinement, permutes the outer cosets and cancels the inner count. In the cell calculation a support cut restricts that sum to the cosets from the intersection subgroup. The cell-kernel body uses the algebraic fixed projection to identify and kill the second average of the same coefficient. It passes the vanishing through a common depth and consumes it in the graded Jacquet map. That is the group-action calculation that motivates the finite averaging comparison. The network proof above lives on vertex functions with a prescribed value at the target. [Mother chapter](07-chains-of-theta-lifts.md#74329-why-fixed-vectors-complement-the-coinvariant-relations) · [Source ledger](../sources/SOURCES.md#ch07-electrical-sources)

**[Paper]** Doyle and Snell develop the voltage analogy, Thomson's principle, its Dirichlet dual and Rayleigh's law. Levin and Peres, with contributions by Wilmer, give the first-step recursion and state the same weighted commute-time identity. Their proof uses the expected occupation measure of a completed commute. The Poisson subtraction here is the electrical superposition argument of Chandra, Raghavan, Ruzzo, Smolensky, and Tiwari, written as a finite linear system. [Editions and page locators](../sources/SOURCES.md#ch07-electrical-sources)
