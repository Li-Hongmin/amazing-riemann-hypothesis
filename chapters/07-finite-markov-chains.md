# Finite Markov chains: stationary laws, Cesàro projection, and periodicity

**[Expository]**

For self-adjoint finite models, the [Hermitian matrix companion](07-hermitian-minmax.md) gives the two Rayleigh variational formulas and relates the spectrum to orthogonal compressions.

For nonnegative matrices with arbitrary row sums, see the [Perron–Frobenius and Collatz–Wielandt companion](07-perron-frobenius.md) for positive eigenvectors, spectral bounds, and the change of coordinates to a stochastic matrix.

For the time to hit a target and return on a weighted network, see [electrical networks, hitting times, and commute times](07-electrical-networks.md).

For quantitative bounds in the irreducible reversible case, see [spectral gaps, Poincaré, and Cheeger bounds](07-reversible-markov-gap.md).

## Motivation

A walker alternates between two states. Starting at one state tells us its location at every time, and the law at time $n$ keeps changing with the parity of $n$. Yet the average of its first $N$ laws converges to the uniform law. In a larger chain, the starting point can also determine which closed part of the graph the walker eventually enters. The average then has to remember the probabilities of these different destinations.

The [unitary Cesàro companion](UNITARY_CESARO_AVERAGES_AND_FIXED_VECTOR_PROJECTION_TEXTBOOK_EN.md) studies averages of powers on a Hilbert space. Here the finite transition graph will give the entries of the limiting matrix and explain exactly when the averages can be replaced by the ordinary powers.

## Two examples by hand

**Example 1 (alternation).** In the order $0,1$, the transition matrix and the two subsequences are
$$
P=\begin{pmatrix}0&1\\1&0\end{pmatrix},
\qquad P^{2m}=I,\qquad P^{2m+1}=P .
$$
Since $P^2=I$, the ordinary powers have two distinct limits. A pair of consecutive terms has mean
$$
\Pi=\frac{I+P}{2}
=\begin{pmatrix}1/2&1/2\\1/2&1/2\end{pmatrix}.
$$
The mean of the first $2m$ powers is exactly $\Pi$ when $m\ge1$. For $N=2m+1$ it is $\Pi+(I-\Pi)/(2m+1)$. A row law $(a,1-a)$ is stationary exactly when $a=1/2$. From either state the only closed class is entered with probability one, and its internal clock still alternates.

**Example 2 (one transient state and two absorbing states).** In the order $t,a,b$, let
$$
P=\begin{pmatrix}1/2&1/3&1/6\\0&1&0\\0&0&1\end{pmatrix}.
$$
The probability of waiting in $t$ through $k$ steps and jumping to $a$ on step $k+1$ is $2^{-k}/3$, and for $b$ it is $2^{-k}/6$. Summing for $0\le k<n$ computes the first row of $P^n$. The other rows stay at their initial states. For all $n\ge0$,
$$
P^n=\begin{pmatrix}
2^{-n}&\frac23(1-2^{-n})&\frac13(1-2^{-n})\\
0&1&0\\0&0&1
\end{pmatrix},\qquad
\Pi=\begin{pmatrix}0&2/3&1/3\\0&1&0\\0&0&1\end{pmatrix}.
$$
The absorption probabilities from $t$ are $2/3$ and $1/3$. Here $P^n\to\Pi$, so averaging the powers also gives $\Pi$. The stationary laws are $(0,w,1-w)$ for $0\le w\le1$. In particular, a start at $t$ selects just one of those laws.

## Definitions and the transition graph

Let $X$ be a nonempty finite set. A **row-stochastic matrix** $P$ has entries $P(x,y)\ge0$ and each row sums to one. We write $\mathbf 1$ for a column of ones, with a subscript when the index set needs specifying. A distribution $\mu$ is a nonnegative row with $\mu\mathbf 1=1$. At time $n$ the law is $\mu P^n$, where $P^0=I$. A distribution is **stationary** when $\mu P=\mu$.

An observable $f:X\to\mathbb C$ is a column. The function action is $(Pf)(x)=\sum_y P(x,y)f(y)$. For a chain $(X_j)_{j\ge0}$ with transition $P$, this gives $(P^n f)(x)=\mathbb E_x[f(X_n)]$, where $\mathbb E_x$ uses the initial state $x$. Indeed the probability of a specified path $x=x_0,x_1,\ldots,x_n$ is the product of its successive transition entries. Summing those products over intermediate states gives $(P^n)(x,y)$. The pairing satisfies $(\mu P)f=\mu(Pf)$. Define the matrix mean $A_N=N^{-1}\sum_{j=0}^{N-1}P^j$ for $N\ge1$.

Draw an edge $x\to y$ when $P(x,y)>0$. Reachability allows the path of length zero. States **communicate** if each is reachable from the other. This is an equivalence relation by concatenation of paths. A class is **closed** when every edge out of its states ends inside it. A chain is **irreducible** if it has just one communicating class.

**Lemma 1 (closed classes and the transient block).** Write $C_1,\ldots,C_k$ for the closed classes, $C$ for their union and $T=X\setminus C$. Then $k\ge1$, each state in $T$ is transient, and each state in $C$ is recurrent. In the order $T,C_1,\ldots,C_k$,
$$
P=\begin{pmatrix}Q&R\\0&S\end{pmatrix},
\qquad S=\operatorname{diag}(S_1,\ldots,S_k),\qquad S_i=P|_{C_i\times C_i}.
$$
Each $S_i$ is irreducible and row-stochastic. If $T\ne\varnothing$, the spectral radius $\rho(Q)$ is less than one and the fundamental matrix is
$$
Z=(I-Q)^{-1}=\sum_{m=0}^{\infty}Q^m .
$$
When $T$ is empty, all formulas with a $T$ block are read with that block omitted. [Grinstead–Snell, §11.2, pp. 417–418, for the absorbing-state case](../sources/SOURCES.md#ch07-finite-markov-sources)

**Proof.** Collapse each communicating class to a vertex. A directed cycle of distinct vertices would make all its states communicate, since one can travel within a class between the ends of successive edges. Hence the collapsed graph is acyclic and every vertex has a path to a sink. Its sinks are exactly the closed classes. A path between members of a class stays inside that class, since any intermediate state is reachable from and can return to the initial state. This gives the asserted block form and irreducibility.

For each $x\in T$ choose a path first entering $C$ in $\ell_x\ge1$ steps. Let $L=\max_{x\in T}\ell_x$ and let $\epsilon>0$ be the smallest product of the transition probabilities of the chosen paths. Each start in $T$ enters $C$ by time $L$ with probability at least $\epsilon$. Because $C$ is closed, the probability of still being in $T$ at time $n$ is the row sum $(Q^n\mathbf 1_T)(x)$. With $\|M\|_\infty=\max_x\sum_y|M(x,y)|$, the row sum bound and submultiplicativity give
$$
\|Q^L\|_\infty\le1-\epsilon,\qquad
\|Q^{mL+r}\|_\infty\le(1-\epsilon)^m\quad(0\le r<L).
$$
The bound for $m=0$ is one, including when $\epsilon=1$. If $\epsilon=1$, then $Q^L=0$. Otherwise, for an eigenvalue $\lambda$ of $Q$ and a nonzero complex eigenvector $v$, we have $|\lambda|^L\|v\|_\infty=\|Q^Lv\|_\infty\le(1-\epsilon)\|v\|_\infty$. In either case $\rho(Q)<1$. The bound sums over $m$ and $r$, so the series for $Z$ is absolutely convergent in norm. Multiplying its finite partial sums on either side by $I-Q$ gives $I-Q^{n+1}$ for the sum through $Q^n$. Passing to the limit proves the two-sided inverse formula.

The expected number of visits to any given $y\in T$ starting at $x\in T$, including time zero, is $\sum_{n\ge0}(Q^n)(x,y)=Z(x,y)$ by summing the visit indicators. In particular, the expected number of visits to $x$ from $x$ is finite. If its first positive return had probability one, the Markov property applied at each finite return time would give arbitrarily many returns with probability one. This follows by conditioning on each possible integer value of the preceding return time and using the transition law from $x$. Thus every $x\in T$ has positive probability of never returning. For $x\in C_i$, choose from each state in $C_i$ a positive-length path to $x$, including a positive-length return path from $x$ itself. Such a return exists by taking an outgoing edge and a path back. Finiteness gives a common length bound and a common positive lower bound on the chance of hitting $x$ at a positive time within that many steps. Applying this bound at successive block times makes the probability of avoiding $x$ forever zero. In particular, $x$ is recurrent.

**Lemma 2 (stationary law on a closed class).** A finite irreducible stochastic matrix $S_i$ has a unique stationary probability row $\pi_i$. Every coordinate is positive. Its fixed columns are the constant columns and its stationary real or complex rows are the scalar multiples of $\pi_i$.

**Proof.** Write $M=S_i$. Take any probability row $\nu$ and form $b_N=N^{-1}\sum_{j=0}^{N-1}\nu M^j$ in the compact probability simplex. A subsequence converges to a probability row $\pi$. The exact equation $b_N M-b_N=(\nu M^N-\nu)/N$ tends to zero, so $\pi M=\pi$. Take $x$ with $\pi(x)>0$. For each $y$ choose a path of length $m$ from $x$ to $y$. Then $\pi(y)=(\pi M^m)(y)\ge\pi(x)M^m(x,y)>0$.

If a real column $f$ satisfies $Mf=f$, at a maximum point its value is a convex combination of values no larger than itself. Every successor of positive weight attains the maximum as well. Paths propagate this equality to all states. For a complex $f$ apply the same argument to its real and imaginary parts. Thus the right kernel of $I-M$ is one-dimensional. The matrix and its transpose have equal rank, by equality of their nonzero minor sizes, so the left kernel has dimension one too. The probability normalization now determines $\pi$ uniquely. [Levin–Peres, with Wilmer, §1.5, pp. 11–13, for the irreducible stationary law](../sources/SOURCES.md#ch07-finite-markov-sources)

## Absorption and the Cesàro projection

Define the $C$-by-$k$ membership matrix $E$ by $E(y,i)=1$ if $y\in C_i$ and $0$ otherwise. Let $W$ be the $k$-by-$C$ matrix with row $i$ equal to $\pi_i$ on $C_i$ and zero elsewhere. The identities
$$
SE=E,\qquad WS=W,\qquad WE=I_k
$$
follow from closedness, stationarity and normalization. Set $D=EW$, so the $i$th diagonal block of $D$ has every row equal to $\pi_i$.

**Theorem 3 (absorption, stationarity and the matrix mean).** The matrix
$$
H=ZRE=(I-Q)^{-1}RE
$$
has entries $H(x,i)=\mathbb P_x\{X_{\tau}\in C_i\}$ for $x\in T$, where $\tau$ is the first entrance time into $C$. Its rows sum to one. The Cesàro limit in matrix norm is
$$
A_N\ \longrightarrow\ \Pi
=\begin{pmatrix}0&H W\\0&D\end{pmatrix}
=\begin{pmatrix}H\\E\end{pmatrix}\begin{pmatrix}0&W\end{pmatrix}.
$$
The matrix $\Pi$ is row-stochastic, $\Pi^2=\Pi$, and $P\Pi=\Pi P=\Pi$. Every stationary law is a unique convex combination of the extensions of the $\pi_i$ by zero. The weights selected by the limit of the mean of the laws starting at $\mu=(\mu_T,\mu_C)$ are $\mu_T H+\mu_C E$.

**Proof.** For $m\ge0$, the matrix $Q^m RE$ gives the probabilities of first entering each class on step $m+1$, because the first $m$ steps remain in $T$. Summing gives $H$. The block row-sum identity $R\mathbf 1_C=(I-Q)\mathbf 1_T$ gives $H\mathbf 1_k=\mathbf 1_T$, in agreement with the almost-sure entrance shown in Lemma 1. In particular $H=QH+RE$. For a stationary row $(a,b)$ the block equations give $a=aQ$ and $b=aR+bS$. The inverse for $I-Q$ gives $a=0$, so $b=bS$. By Lemma 2 the restriction to each $C_i$ is a multiple of $\pi_i$. For a probability row the multiples are its nonnegative class masses, which sum to one. Conversely, each such combination is stationary.

For the diagonal $C$ block let $B_N=N^{-1}\sum_{j=0}^{N-1}S^j$. In each irreducible block $B_N$ has rows in the probability simplex. Also $B_N S-B_N=(S^N-I)/N\to0$. Any subsequential limit has stationary rows on the corresponding class, which must all equal $\pi_i$ by Lemma 2. If the sequence failed to converge to $D$, some subsequence would stay a fixed positive distance from $D$ and would itself have a convergent subsequence by compactness. This is impossible, so $B_N\to D$.

For $j\ge1$, multiplication by the block matrix gives the exact identity
$$
P^j=\begin{pmatrix}Q^j&\displaystyle\sum_{m=0}^{j-1}Q^m R S^{j-1-m}\\0&S^j\end{pmatrix}.
$$
For $j=1$ it is the block form. In the induction the old upper-right block is multiplied by $S$ and $Q^j R$ is added. In the mean $A_N$ the upper-left block tends to zero because the norms of the $Q^j$ are summable. The upper-right block of $A_N$, for $N\ge2$, is
$$
U_N=\sum_{m=0}^{N-2}Q^m R\,\frac{N-1-m}{N}\,B_{N-1-m}.
$$
For fixed $m$ the factor after $Q^mR$ tends to $D$. Each factor has norm at most one and so does $D$. For a cutoff $M$, the sum over $m<M$ converges term by term, and the norm contributed to the difference by all $m\ge M$ is bounded by $2\|R\|_\infty\sum_{m\ge M}\|Q^m\|_\infty$. Letting $M$ grow proves $U_N\to ZRD=HW$. This proves convergence in $\|\cdot\|_\infty$, hence in every matrix norm in finite dimensions.

Put $F=\binom{H}{E}$ and $G=(0\ \ W)$. The identities $GF=I_k$, $PF=F$ and $GP=G$ follow from $WE=I_k$, $H=QH+RE$, $SE=E$ and $WS=W$. They give the three projection identities for $\Pi=FG$. Nonnegativity and row sums give stochasticity. Multiplication by $\mu$ gives $\mu\Pi=(\mu_T H+\mu_C E)G$ and proves the claim about the weights. [Grinstead–Snell, §11.2, p. 420, for absorption into singleton classes](../sources/SOURCES.md#ch07-finite-markov-sources)

**Corollary 4 (range and kernel).** On columns,
$$
\operatorname{range}\Pi=\ker(I-P)=\{(Hc,Ec)^{\mathsf T}:c\in\mathbb C^k\},
\qquad
\ker\Pi=\operatorname{range}(I-P)=\{f:Wf_C=0\}.
$$
Here $(Hc,Ec)^{\mathsf T}$ denotes the vertical stacking of the two columns. On rows, the range of right multiplication by $\Pi$ is the stationary row space. Its kernel consists of the rows $a=(a_T,a_C)$ with $a_T H+a_C E=0$, and is the range of right multiplication by $I-P$.

**Proof.** The relation $P\Pi=\Pi$ gives fixed columns in the range. A fixed column is preserved by all $A_N$ and therefore by $\Pi$. The factorization and $GF=I_k$ give the claimed range and kernel descriptions. Also $\Pi(I-P)=0$, so $\operatorname{range}(I-P)\subseteq\ker\Pi$. The two spaces have equal dimension by rank–nullity and the range identity. For rows the same argument uses $\Pi P=\Pi$ to obtain fixed rows and $(I-P)\Pi=0$ for the kernel inclusion. The factorization gives $a\Pi=0$ exactly when $aF=0$, by multiplying on the right by $F$. As an interpretation, a fixed column is determined by its constants on the closed classes. Its value at a transient state is their mean with weights given by the corresponding row of $H$.

## When ordinary powers converge

For an irreducible class with transition $M$ and state $x$, define the period $d_x$ as the greatest common divisor of the positive lengths of return paths at $x$. Each such set is nonempty and closed under addition. A class with common period one is **aperiodic**.

**Lemma 5 (period, cyclic classes, and positive powers).** In an irreducible finite chain, the period is independent of the state. With common period $d$, the states split into nonempty sets $V_0,\ldots,V_{d-1}$, and each edge runs from $V_s$ to $V_{s+1\bmod d}$. The restriction of $M^d$ to each $V_s$ is irreducible and aperiodic. For any irreducible aperiodic finite matrix $K$, some power $K^h$ is strictly positive. [Levin–Peres, with Wilmer, §1.3, Lemma 1.6 and Proposition 1.7, pp. 7–8](../sources/SOURCES.md#ch07-finite-markov-sources)

**Proof.** For distinct $x,y$ choose paths $x\to y$ and $y\to x$ of lengths $a,b$. For every positive return length $t$ at $y$, both $a+b$ and $a+t+b$ are return lengths at $x$. Thus $d_x$ divides $t$ and hence $d_y$. Interchanging the two states gives equality.

Choose a base point $o$. Give each $y$ the residue modulo $d$ of a path length from $o$ to $y$. Two lengths give the same residue because appending a common positive-length path from $y$ back to $o$ gives positive return lengths at $o$. Edges increase the residue by one. Along the first $d$ positions of a positive return path at $o$ all residues occur, since its length is a positive multiple of $d$. Each path between two states of one residue has length divisible by $d$. It can be split into $d$-step pieces, giving irreducibility of the restricted $M^d$. The positive return lengths at a state for that restricted chain are the original return lengths divided by $d$, so their gcd is one.

To prove the positive-power assertion, choose a base state $o$ for $K$. The return lengths there have gcd one. A finite list $a_1,\ldots,a_\ell$ of them already has gcd one, since successive gcds decrease by divisibility until they stabilize. In the group of residues modulo $a_1$, the residues generated by nonnegative sums of the $a_i$ form a subgroup: any residue in the set has finite order, so its negative is another nonnegative multiple. This subgroup is the whole group by Bézout's identity. For each residue $r$ choose a nonnegative sum $b_r$ representing it. Every integer $n\ge\max_r b_r$ equals $b_r+ja_1$ with $j\ge0$ for its residue $r$. Concatenation gives return paths of all such lengths, allowing the zero-length path if necessary. For each ordered pair $x,y$, attach a fixed path from $x$ to $o$ and one from $o$ to $y$ to these returns. Since there are finitely many pairs, one common $h\ge1$ is large enough to obtain a path of length $h$ for every pair. Thus every entry of $K^h$ is positive.

**Theorem 6 (ordinary convergence and residue limits).** For an irreducible $M$ with stationary row $\pi$, $M^n$ converges exactly when its period is one, and then the limit has all rows equal to $\pi$. In period $d$, for $x\in V_s$ and $0\le r<d$,
$$
\lim_{m\to\infty} M^{md+r}(x,y)
=\begin{cases}d\,\pi(y),&y\in V_{s+r\bmod d},\\0,&\text{otherwise}.\end{cases}
$$
In a general finite chain the whole matrix has an ordinary limit exactly when every closed class is aperiodic. [Levin–Peres, with Wilmer, §4.3, Theorem 4.9, pp. 52–53](../sources/SOURCES.md#ch07-finite-markov-sources)

**Proof.** First take an irreducible aperiodic $K$ on $b$ states. For $h$ as in Lemma 5 let $\eta=\min_{x,y}K^h(x,y)>0$ and $\alpha=b\eta$. Write $J$ for the matrix with each row uniform. If $\alpha<1$ then $K^h=\alpha J+(1-\alpha)L_0$ with $L_0$ row-stochastic. For any real or complex row $a$ with $a\mathbf 1=0$, we have $aJ=0$ and
$$
\|a K^h\|_1\le(1-\alpha)\|a\|_1,
\qquad \|a\|_1=\sum_x |a(x)|.
$$
The bound follows from $\|a L_0\|_1\le\sum_{x,y}|a(x)|L_0(x,y)=\|a\|_1$. When $\alpha=1$, $K^h=J$ and $aK^h=0$. Apply the bound in blocks to $a=\delta_x-\pi$, where $\delta_x$ is the point mass. Its mass stays zero, the remaining fewer than $h$ steps contract the row norm, and $\pi$ is stationary. Thus $\delta_x K^n\to\pi$.

In period $d$, all mass from $V_s$ goes into $V_{s+1\bmod d}$ in one step, and that target subset receives mass only from $V_s$. Stationarity gives $\pi(V_{s+1\bmod d})=\pi(V_s)$, so each has mass $1/d$. The restriction of $d\,\pi$ to a given $V_s$ is a stationary probability for the $M^d$ block, because transitions of $M^d$ preserve each subset and $\pi M^d=\pi$. Using the aperiodic result on $V_{s+r\bmod d}$, the row $\delta_x M^r$ there converges under repeated application of $M^d$ to the asserted limit. If $d>1$, the distinct residues give probability limits on disjoint sets, hence ordinary convergence fails from each point mass. A stationary starting law still stays stationary.

For the general chain let $d_i$ denote the period of $S_i$, let $p$ be their least common multiple, and let $L_r$ be the block-diagonal limit of $S^n$ along $n\equiv r\pmod p$, with $r$ read modulo $p$. The preceding calculation gives all its entries. The block power formula of Theorem 3 now gives the limit along $n\equiv r\pmod p$:
$$
\lim_{\substack{n\to\infty\\ n\equiv r\pmod p}}P^n
=\begin{pmatrix}
0&\displaystyle\sum_{m=0}^\infty Q^m R L_{r-1-m}\\
0&L_r
\end{pmatrix}.
$$
For each fixed $m$, the factor $S^{n-1-m}$ converges to $L_{r-1-m}$. The remaining terms are bounded in norm by the summable tail of $\|Q^mR\|_\infty$, since powers and limits of $S$ are stochastic. This justifies the infinite sum by the same finite-cutoff estimate as before. If all $d_i=1$, the formula reduces to $\Pi$. If some $d_i>1$, the corresponding diagonal block already has distinct residue limits. Transient states can affect the distribution of the entrance phase through the factors $Q^mR$.

## A nonreversible chain and its Hilbert projection

**Proposition 7 (the stationary inner product).** On a closed irreducible class with law $\pi$, use
$$
\langle f,g\rangle_\pi=\sum_x \pi(x)\overline{f(x)}g(x).
$$
The function action of $P$ on that class is a contraction. Its Cesàro limit is the orthogonal projection onto constants in $L^2(\pi)$.

**Proof.** Because $\pi$ is positive, this is a Hilbert inner product on all the columns of the class. Weighted Cauchy–Schwarz in each row gives $|Pf(x)|^2\le\sum_y P(x,y)|f(y)|^2$. Multiply by $\pi(x)$ and sum over $x$. Stationarity gives $\|Pf\|_{2,\pi}^2\le\|f\|_{2,\pi}^2$. Theorem 3 gives $\Pi f=\mathbf 1(\pi f)$ and Lemma 2 gives the fixed space. The difference $f-\mathbf 1(\pi f)$ has $\pi$-mean zero, so it is orthogonal to every constant. This identifies the projection directly.

**Example 3 (a directed three-cycle with holding).** Index by $0,1,2$, with all indices modulo three, and let
$$
P=\frac12\begin{pmatrix}1&1&0\\0&1&1\\1&0&1\end{pmatrix}.
$$
The cycle makes the class irreducible and each diagonal entry is positive, so its period is one. The columns sum to one, hence $\pi=(1/3,1/3,1/3)$ is stationary. Detailed balance would require $\pi(0)P(0,1)=\pi(1)P(1,0)$, but these values are $1/6$ and $0$. For the same reason, with $e_j$ the coordinate indicator, $\langle e_0,Pe_1\rangle_\pi=1/6$ while $\langle Pe_0,e_1\rangle_\pi=0$. Thus $P$ is non-self-adjoint. Its mean projection is $\Pi=\frac13\mathbf 1\mathbf 1^{\mathsf T}$, orthogonal for the uniform inner product.

In fact if $f$ has zero mean, then $(Pf)(x)=(f(x)+f(x+1))/2=-f(x+2)/2$. Thus the norm on this subspace decreases by exactly $1/2$ in one step. Writing $(Uf)(x)=f(x+1)$ gives $P^n f=\Pi f+(-1/2)^n U^{2n}(f-\Pi f)$ for every column, including $n=0$. The full operator norm of $P$ is one since it fixes constants. [Levin–Peres, with Wilmer, §1.6, pp. 13–14, for detailed balance](../sources/SOURCES.md#ch07-finite-markov-sources)

## Notes on the three averaging operations

**Laws, functions, and trajectories.** For a fixed start $x$ the value $(A_N f)(x)$ is the expectation of the empirical average $N^{-1}\sum_{j=0}^{N-1} f(X_j)$. The expectation is deterministic and its limit is the absorption-weighted mixture computed above. The empirical average is a random variable. For example, in Example 2 with $f=1_{\{a\}}$ and start $t$, the empirical average tends to $1$ on the event of absorption at $a$ and to $0$ on the event of absorption at $b$. Entrance occurs at a finite time almost surely, and after entrance the function value is constant. Its expected limit is $2/3$, the entry $(\Pi f)(t)$. The [Birkhoff companion](07-birkhoff-pointwise-ergodic.md) gives almost-everywhere averages along the orbits of a probability-preserving transformation. On the path space of a stationary chain the shift preserves probability: every finite-coordinate cylinder and its preimage have equal probability by stationarity and the transition law, and these cylinders determine the measure. The observable on the initial coordinate gives the empirical sum on this space. The matrix calculation here concerns the expected values, including starts at transient states.

**Where orthogonality lives.** Every stationary law puts zero mass on $T$, so the corresponding $L^2$ identifies functions that differ there. With a positive mixture of the closed-class laws, $\Pi$ on that $L^2$ space keeps the mean of each class separately. Those classes are orthogonal by disjoint support and the residual has mean zero on each of them. On all columns, the algebraic projection also supplies transient values through $H$. For Example 2, in the ordinary Euclidean inner product $\Pi$ is not orthogonal: its $(t,a)$ entry is $2/3$ but its $(a,t)$ entry is zero.

**The finite-cell calculation in Chapter 7.** The original construction averages a smooth complex coefficient action over finite coset sets. In the cell-kernel argument, the first average is $v$ at the identity. A second average gives $u$ fixed under a compact open subgroup $B$ of the cell unipotent group. The difference $v-u$ belongs to the span of $B$-relations on the same coefficient module. The original <code>fixedProj_eq_iff</code> identifies $u$ with the fixed component of $v$, and <code>fixedProj_apply_of_mem_coinvariantsKer</code> makes it vanish using the relation for $v$ at that same subgroup. The fixed component comes from the algebraic complement of the relation span. In the finite stochastic calculation the corresponding algebraic identity is $\ker\Pi=\operatorname{range}(I-P)$, with weights obtained from entrance probabilities and stationary laws. The Markov calculation is a classical companion to the finite averages; the arithmetic argument acts on the original coefficient module by group translations. [Original cell averaging](07-chains-of-theta-lifts.md#74328-why-compact-subgroup-averaging-needs-no-topology-on-the-representation-space) · [Original fixed projection](07-chains-of-theta-lifts.md#74329-why-fixed-vectors-complement-the-coinvariant-relations) · [Pinned source and direct calls](../sources/SOURCES.md#ch07-finite-markov-sources)

**The fixed Mathlib comparison.** The pinned Hilbert theorem <code>ContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection</code> starts with a continuous linear contraction on a complete inner product space and takes the ambient-vector limit for each input. Proposition 7 provides the classical Hilbert setting on a closed finite class. The pinned matrix library defines row-stochastic matrices and identifies their action on the column of ones. Its positive-entry quiver identifies positive entries of powers with paths of the given length. The kernel library has a reference-measure irreducibility predicate and composes transitions by integrating the second against the first. On a finite discrete space, the kernel $K(x,\{y\})=P(x,y)$ gives $(L\circ K)(x,\{z\})=\sum_y P(x,y)L(y,\{z\})$, the matrix product in that order. The source search at the fixed pin located these interfaces. The communicating-class, absorption, matrix-limit and period proofs above are classical textbook proofs. [Declaration map and reading scope](../sources/SOURCES.md#ch07-finite-markov-sources)
