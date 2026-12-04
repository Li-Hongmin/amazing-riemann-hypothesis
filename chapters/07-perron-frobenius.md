# Perron–Frobenius and Collatz–Wielandt for nonnegative matrices

**Chapter 7 companion [Expository].** In a finite Markov chain, the column of ones is already fixed. A matrix of nonnegative weights may have a different total in every row. We want a positive column whose image is a common multiple of itself, and a way to estimate that multiplier using any positive test column. The multiplier will turn out to be the largest modulus in the complex spectrum. The resulting change of coordinates lets us use the Markov theorem for ordinary powers. [Finite Markov chains](07-finite-markov-chains.md) · [Sources](../sources/SOURCES.md#ch07-perron-sources)

## A two-state calculation

Take $A=\begin{pmatrix}2&1\\1&1\end{pmatrix}$. The row sums are $3$ and $2$. Expanding the determinant gives
$$
\det(tI-A)=(t-2)(t-1)-1=t^2-3t+1.
$$
Its roots are $(3+\sqrt5)/2$ and $(3-\sqrt5)/2$, both positive, so $\rho=(3+\sqrt5)/2$. Put $\varphi=(1+\sqrt5)/2$. Since $\varphi^2=\varphi+1$ and $\rho=\varphi+1$,
$$
v=\begin{pmatrix}\varphi\\1\end{pmatrix},
\qquad Av=\begin{pmatrix}2\varphi+1\\\varphi+1\end{pmatrix}=\rho v,
\qquad
w^{\mathsf T}=\frac{(\varphi,1)}{\varphi^2+1},
\qquad w^{\mathsf T}A=\rho w^{\mathsf T}.
$$
The left equation follows from symmetry and the scaling gives $w^{\mathsf T}v=1$. For $x=(1,1)^{\mathsf T}$, the ratios $(Ax)_i/x_i$ are $3,2$ and the bounds are $2\le\rho\le3$. For $x=v$ the ratios are $(2\varphi+1)/\varphi=2+1/\varphi=\rho$ and $\varphi+1=\rho$, giving $\rho\le\rho\le\rho$. More generally, for $x=(t,1)^{\mathsf T}$ with $t>0$ the two ratios are $2+1/t$ and $1+t$. The first decreases and the second increases. Their intersection $t=\varphi$ maximizes the smaller ratio and minimizes the larger one.

## Definitions and a comparison lemma

Let $A=(a_{ij})$ be a real $n\times n$ matrix with $n\ge1$. We use $A\ge0$ and $A>0$ for entrywise nonnegativity and strict positivity. The corresponding vector inequalities are also coordinatewise. The complex spectrum $\sigma(A)$ is the set of roots of $\det(tI-A)$, or equivalently the complex eigenvalues, since a square matrix is singular exactly when it has nonzero kernel. Define $\rho(A)=\max_{\lambda\in\sigma(A)}|\lambda|$. The maximum exists because the characteristic polynomial has degree $n$ and splits over $\mathbb C$.

The directed graph of $A\ge0$ has an edge $i\to j$ when $a_{ij}>0$. We call $A$ **irreducible** if every ordered pair, including $i=j$, has a walk of positive length. This convention matches the pinned graph declaration. For $n>1$ it is equivalent to strong connectivity with length-zero walks allowed, since a vertex can go to another vertex and return. A matrix is **primitive** if $A^k>0$ for a single $k\ge1$. For each $k\ge1$, expanding $(A^k)_{ij}$ gives a sum of products of weights along length-$k$ walks. This follows from matrix multiplication by adjoining the last edge. All summands are nonnegative, so $(A^k)_{ij}>0$ exactly when there is such a walk. Thus $A>0$ implies primitive, which implies irreducible. The matrix $\begin{pmatrix}1&1\\1&0\end{pmatrix}$ is primitive with a zero entry because its square is the matrix in the opening example. The weighted three-cycle below is irreducible and has a zero in every row of every power. We treat the two degenerate dimensions at the end. [Pinned graph definitions and power criterion](../sources/SOURCES.md#ch07-perron-sources)

**Lemma 1 (weighted row bound).** For $A\ge0$ and $x>0$, put
$$
m_A(x)=\min_i\frac{(Ax)_i}{x_i},\qquad
M_A(x)=\max_i\frac{(Ax)_i}{x_i}.
$$
Then $|\lambda|\le M_A(x)$ for every $\lambda\in\sigma(A)$.

**Proof.** Choose $z\ne0$ with $Az=\lambda z$, and an index $i$ maximizing $|z_i|/x_i$. This maximum is positive. The triangle inequality and nonnegative entries give
$$
|\lambda|\,|z_i|\le\sum_j a_{ij}|z_j|
\le \frac{|z_i|}{x_i}\sum_j a_{ij}x_j.
$$
Divide by $|z_i|$. Equivalently, for $D_x=\operatorname{diag}(x_i)$ the matrix $D_x^{-1}AD_x$ has row sums $(Ax)_i/x_i$. Its maximum absolute row sum is $M_A(x)$ because its entries are nonnegative. This is the operator norm for the vector sup norm: the triangle inequality gives the upper bound and the column of ones attains it here. [Pinned row norm and spectral bound](../sources/SOURCES.md#ch07-perron-sources)

**Lemma 2 (positive matrix on the simplex).** If $B>0$, there are $t>0$ and $u>0$ such that $Bu=tu$ and $\sum_i u_i=1$.

**Proof.** Let $\Delta=\{u\in\mathbb R^n:u_i\ge0,\ \sum_i u_i=1\}$. Consider the pairs $(u,t)$ with $u\in\Delta$, $t\ge0$, and $Bu\ge tu$. For all such pairs,
$$
t\le \sum_i (Bu)_i = \sum_j u_j\sum_i b_{ij}\le \max_j\sum_i b_{ij}.
$$
The feasible set is closed in the compact product of $\Delta$ and the bounded interval for $t$. Taking $u=\mathbf 1/n$ shows that the maximum $t$ is positive, since the least row sum is positive. At a maximizing pair let $s=Bu-tu\ge0$. If $s\ne0$, then $Bs>0$. Since $y=Bu>0$, we have $By-ty=Bs$ and $\eta=\min_i(Bs)_i/y_i>0$. Dividing $y$ by its coordinate sum yields a feasible vector for $t+\eta$, contradicting maximality. Hence $Bu=tu$, and positivity of $Bu$ and $t$ gives $u>0$.

## Perron–Frobenius and the variational formulas

**Theorem 3 (irreducible Perron–Frobenius).** If $A\ge0$ is irreducible, then $\rho=\rho(A)>0$. There exist $v,w>0$ such that
$$
Av=\rho v,\qquad w^{\mathsf T}A=\rho w^{\mathsf T}.
$$
Each corresponding complex eigenspace is a line, and $\rho$ is a simple root of the characteristic polynomial. In particular one may normalize $w^{\mathsf T}v=1$. [Classical sources and page locators](../sources/SOURCES.md#ch07-perron-sources)

**Proof.** Let $J$ have every entry equal to one. Apply Lemma 2 to $A+\varepsilon J$ for $\varepsilon=1,1/2,1/3,\ldots$. The resulting $v_\varepsilon$ belong to $\Delta$, and the eigenvalues $t_\varepsilon$ are bounded by the maximum column sum of $A+J$. A convergent subsequence gives $v\in\Delta$, $t\ge0$, and $Av=tv$ by continuity of the finite sums.

Choose $j$ with $v_j>0$. For each $i$ there exists $k\ge1$ with $(A^k)_{ij}>0$. Therefore
$$
t^k v_i=(A^k v)_i\ge (A^k)_{ij}v_j>0.
$$
This proves $t>0$ and $v_i>0$ for all $i$. Lemma 1 applied to $x=v$ bounds every complex eigenvalue in modulus by $t$. Since $t$ is itself an eigenvalue, $t=\rho(A)$. Reversing each walk shows that $A^{\mathsf T}$ is irreducible, and transposing the characteristic determinant shows that it has the same spectrum. Applying the existence argument to $A^{\mathsf T}$ gives $w>0$.

For any real $f$ with $Af=\rho f$, set $c=\max_i f_i/v_i$ and $z=cv-f\ge0$. Then $Az=\rho z$, and some coordinate of $z$ is zero. If a coordinate $z_j$ were positive, a positive-length walk from an index $i$ with $z_i=0$ to $j$ would give $(A^kz)_i>0=\rho^k z_i$. Thus $f=cv$. Applying the real argument to real and imaginary parts gives the complex eigenspace, and applying it to the transpose gives the left line.

To check algebraic multiplicity, scale $w$ so that $w^{\mathsf T}v=1$. The hyperplane $H=\ker w^{\mathsf T}$ in $\mathbb C^n$ is invariant under $A$. The decomposition $\mathbb C^n=\mathbb C v\oplus H$ is invariant, and the restriction to $H$ has no eigenvector for $\rho$ by the preceding line calculation. Its characteristic polynomial therefore has nonzero value at $\rho$, so the factor $t-\rho$ occurs exactly once in $\det(tI-A)$. In particular, a Jordan chain of length two would require $(A-\rho I)y=cv$ with $c\ne0$, which gives $0=c$ after applying $w^{\mathsf T}$. A longer chain would yield one of length two.

**Theorem 4 (Collatz–Wielandt).** Under the hypotheses of Theorem 3, every $x>0$ satisfies
$$
m_A(x)\le \rho(A)\le M_A(x),\qquad
\sup_{x>0}m_A(x)=\rho(A)=\inf_{x>0}M_A(x).
$$
Both extrema are attained. Equality on either side of the pointwise bounds holds exactly on the positive Perron ray.

**Proof.** The left eigenvector of Theorem 3 turns the ratios into a weighted mean:
$$
\rho=\frac{w^{\mathsf T}Ax}{w^{\mathsf T}x}
=\sum_i\frac{w_i x_i}{w^{\mathsf T}x}\frac{(Ax)_i}{x_i}.
$$
Every weight is positive and their sum is one, so this number lies between the extreme ratios. Equality at either endpoint forces every ratio to equal that endpoint, meaning $Ax=\rho x$. Theorem 3 identifies the resulting positive columns as positive multiples of $v$. Conversely $x=v$ gives equality at both ends, proving the supremum and infimum assertions. [Classical variational formulas](../sources/SOURCES.md#ch07-perron-sources)

## The stochastic change of coordinates

**Corollary 5 (primitivity, peripheral spectrum, and ordinary powers).** In Theorem 3 set $D=\operatorname{diag}(v_i)$ and keep $w^{\mathsf T}v=1$. Then
$$
P=\frac1{\rho}D^{-1}AD,\qquad
\pi=w^{\mathsf T}D,\qquad
\frac{A^k}{\rho^k}=DP^kD^{-1}.
$$
The matrix $P$ is irreducible and row-stochastic, with stationary probability row $\pi$. The following are equivalent: $A$ is primitive, its graph has period one, $\rho$ is its only eigenvalue of modulus $\rho$, and $A^k/\rho^k$ has an ordinary limit. In this case the limit is $vw^{\mathsf T}$ and every other eigenvalue has modulus strictly less than $\rho$. In period $d$, the eigenvalues of modulus $\rho$ are $\rho\exp(2\pi i j/d)$ for $0\le j<d$, each algebraically simple.

**Proof.** Every entry of $P$ is $a_{ij}v_j/(\rho v_i)$, so $P$ has the same positive edges and $P\mathbf 1=\mathbf 1$ by $Av=\rho v$. The left equation gives $\pi P=\pi$ and $\pi\mathbf 1=1$. The power identity follows by multiplying the similarity. The graphs, periods and positivity of each corresponding power agree. By Lemma 5 of the finite Markov companion, aperiodicity gives some strictly positive power. Conversely in period $d>1$ a row of any power reaches only one of the $d$ cyclic classes, so no power is strictly positive. By its Theorem 6, $P^k$ converges exactly in period one and then tends to $\mathbf 1\pi$. Conjugating gives $D\mathbf 1\pi D^{-1}=vw^{\mathsf T}$. For any eigenvector with $Az=\lambda z$ and $\lambda\ne\rho$, the left equation gives $w^{\mathsf T}z=0$. Applying the limit to $z$ now gives $(\lambda/\rho)^k z\to0$, whence $|\lambda|<\rho$. [Finite Markov companion, Lemma 5 and Theorem 6](07-finite-markov-chains.md#when-ordinary-powers-converge)

For the peripheral spectrum in period $d$, use the same cyclic classes $V_0,\ldots,V_{d-1}$, with edges from $V_s$ to $V_{s+1\bmod d}$. Write $E$ for the space of columns constant on each class. By Lemma 5 the blocks of $P^d$ on the classes are irreducible and aperiodic. Theorem 6 on these blocks makes $P^{dm}$ converge to the projection $Q$ onto $E$: each limiting block has identical rows of mass one, and fixes constant columns. Since $P$ commutes with every $P^{dm}$, it commutes with $Q$. Thus $P$ preserves $E$ and $\ker Q$. On $\ker Q$, $(P^d)^m$ tends to zero, so any eigenvalue of the restriction of $P$ there has modulus less than one. On $E$, $P$ sends the class values $(c_s)_s$ to $(c_{s+1\bmod d})_s$. For each distinct $d$th root of unity $\zeta$, the values $c_s=\zeta^s$ give an eigenvector with eigenvalue $\zeta$. These $d$ eigenvectors have distinct eigenvalues and exhaust the $d$-dimensional space, giving algebraic simplicity in the direct sum $E\oplus\ker Q$. Multiplying eigenvalues by $\rho$ returns to $A$. In particular $d>1$ yields other eigenvalues on the spectral circle, which completes the equivalence. [Finite Markov companion, cyclic classes and block limits](07-finite-markov-chains.md#when-ordinary-powers-converge)

## Two boundary calculations

**A weighted directed three-cycle.** Take
$$
C=\begin{pmatrix}0&2&0\\0&0&4\\8&0&0\end{pmatrix},\qquad
C^2=\begin{pmatrix}0&0&8\\32&0&0\\0&16&0\end{pmatrix},
\qquad C^3=64I.
$$
The first return in the graph takes three steps, and all return times are its positive multiples. Thus the period is three. Expanding $\det(tI-C)$ along its first row gives $t^3-64$, hence $\rho(C)=4$ and the spectrum is $\{4,4\omega,4\omega^2\}$, where $\omega=\exp(2\pi i/3)$. Each root is simple because the derivative $3t^2$ is nonzero there. Direct multiplication gives the positive eigenvectors
$$
v=(1,2,2)^{\mathsf T},\qquad Cv=(4,8,8)^{\mathsf T},
\qquad w^{\mathsf T}=(1,1/2,1/2)/3,\qquad
w^{\mathsf T}C=(4,2,2)/3.
$$
Their pairing is one. With $D=\operatorname{diag}(1,2,2)$ the three positive entries of $D^{-1}CD/4$ are $2\cdot2/4$, $4\cdot2/(4\cdot2)$ and $8/(4\cdot2)$, all equal to one. Its stationary row is $(1,1,1)/3=w^{\mathsf T}D$. For comparison, the test column $\mathbf 1$ gives ratios $2,4,8$, so $2\le4\le8$. The column $v$ gives ratios $4,4,4$. The normalized powers $C^{3m}/4^{3m}=I$ and $C^{3m+1}/4^{3m+1}=C/4$ exhibit distinct residue limits in the original coordinates.

**Reducible upper-triangular examples.** Let $T=\begin{pmatrix}2&1\\0&1\end{pmatrix}$. There is no walk from state 2 to state 1. Its characteristic polynomial is $(t-2)(t-1)$, and $(T-2I)(u,v)^{\mathsf T}=(v,-v)^{\mathsf T}$, so the right eigenspace of $\rho(T)=2$ consists of columns $(u,0)^{\mathsf T}$. The left Perron row $(1,1)$ exists, as $(1,1)T=(2,2)$. For $x=(1,s)^{\mathsf T}$ with $s>0$, the ratios are $2+s,1$. Homogeneity covers every positive ray with this parametrization. Thus $\sup_{x>0}m_T(x)=1<2$ and $\inf_{x>0}M_T(x)=2$, the latter approached as $s\downarrow0$.

If the second diagonal entry is also $2$, then $U=\begin{pmatrix}2&1\\0&2\end{pmatrix}$ has characteristic polynomial $(t-2)^2$. Its right Perron vectors are multiples of $(1,0)^{\mathsf T}$ and its left ones multiples of $(0,1)$. Indeed $U-2I=N$ sends $(u,v)^{\mathsf T}$ to $(v,0)^{\mathsf T}$ and sends the row $(u,v)$ to $(0,u)$ by right multiplication. Here $N^2=0$ and $N\ne0$, so $(U/2)^k=I+(k/2)N$ has an unbounded entry. This shows how reducibility can lose both positive eigenvectors, algebraic simplicity, and bounded normalized powers.

**What remains true for a reducible matrix.** For every nonnegative matrix of positive size, the two pointwise bounds and $\inf_{x>0}M_A(x)=\rho(A)$ survive. To see this, take the same positive approximants $B_\varepsilon=A+\varepsilon J$ from Theorem 3. With $B_\varepsilon v_\varepsilon=t_\varepsilon v_\varepsilon$, Lemma 1 gives $\rho(A)\le M_A(v_\varepsilon)\le t_\varepsilon$. A subsequence converges to a pair $(v,t)$ with $v\in\Delta$ and $Av=tv$, so $t\le\rho(A)$. Along this subsequence $M_A(v_\varepsilon)\to\rho(A)$ by the two bounds. Applying the same construction to $A^{\mathsf T}$ gives a nonzero nonnegative left Perron vector. Its pairing with every $x>0$ is positive, so the weighted mean in Theorem 4 still gives the lower bound. Some weights can vanish, and the triangular calculations show the loss of a common positive optimizer and even of the positive-domain supremum formula. [Meyer, nonnegative eigenpair](../sources/SOURCES.md#ch07-perron-sources)

## Conventions and source reading

**Zero dimension.** The empty matrix has characteristic polynomial $1$ and empty spectrum. We may set its spectral radius to zero by the nonnegative supremum convention. There is no nonzero eigenvector, the simplex with sum one is empty, and coordinate minima and maxima in the variational formulas have no ordinary real values. The irreducibility and primitivity predicates on the empty index set can hold vacuously. The theorem assumes a nonempty index set.

**One state.** For $[a]$ with $a>0$, the spectrum is $\{a\}$, $v=w=(1)$ works, and $P=[1]$. If $a=0$, the only eigenvalue is zero and it is simple. Both ratios for a positive scalar test vector equal zero, and any positive scalar is a left or right eigenvector. The graph has no positive-length return, so $[0]$ is excluded by our irreducibility convention. Under the convention permitting the zero-length walk for singleton connectivity, it is an explicit exception to the positive-radius clause, and normalization by the radius is undefined.

**Source reading [Lean, read].** The fixed Mathlib sources supply nonnegative powers, positive-edge connectivity, the algebraic spectrum, finite-dimensional eigenvalues and the maximum absolute row-sum norm. Here the order concerns entries. Positive semidefinite matrices and positive operators on Hilbert space use a different order, defined by a quadratic form. The fixed Hilbert mean ergodic theorem concerns Cesàro averages of a contraction and is used in its own companion. Corollary 5 instead uses ordinary finite Markov powers. At the pin the Perron–Frobenius and Collatz–Wielandt arguments above are classical textbook proofs. [Pinned declarations](../sources/SOURCES.md#ch07-perron-sources) · [Hilbert averages](UNITARY_CESARO_AVERAGES_AND_FIXED_VECTOR_PROJECTION_TEXTBOOK_EN.md) · [Hilbert operator order](14-masullos-trace-formula-route.md#continuous-functional-calculus-and-the-positive-square-root)

**Original finite-matrix consumers [Lean, read].** In A2 the Chapter 7 finite-cell computation takes an average on a smooth coefficient module and uses the algebraic projection onto fixed vectors to kill the same averaged vector in the span of coinvariant relations. The graded Jacquet argument consumes that vanishing at the common depth. A separate A2 finite complex matrix proof transports spectrum to eigenvalues to bound the determinant of $I+M$ by an entrywise estimate on $M$. It applies the maximal-coordinate idea through Gershgorin, and the determinant estimate is used for signed Gram minors. Both readings follow their stated archive inputs. [Chapter 7 finite cell and fixed projection](07-chains-of-theta-lifts.md#74329-why-fixed-vectors-complement-the-coinvariant-relations) · [Original calls and archive pin](../sources/SOURCES.md#ch07-perron-sources)
