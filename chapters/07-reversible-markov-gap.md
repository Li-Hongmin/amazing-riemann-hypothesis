# Reversible Markov chains: spectral gaps, Poincaré, and Cheeger bounds

**Status [Expository].** This Chapter 7 companion develops the classical quantitative theory of finite reversible chains. The stationary law, periodic classes, and Cesàro projection come from the [finite Markov chain companion](07-finite-markov-chains.md). The [unitary mean ergodic companion](UNITARY_CESARO_AVERAGES_AND_FIXED_VECTOR_PROJECTION_TEXTBOOK_EN.md) and the [pointwise Birkhoff companion](07-birkhoff-pointwise-ergodic.md) give the Hilbert-space and trajectory background.

The [electrical network companion](07-electrical-networks.md) uses the same reversible energy, scaled by total conductance, to study hitting and commute times.

## Motivation

A transition operator averages a function over possible next states. Reversibility gives these averages a symmetry. In stationarity the flow on a directed edge equals the flow on its reverse. The resulting weighted inner product lets us resolve the averaging operator into orthogonal modes. The Poincaré constant measures the least energy needed for a given variance. Conductance estimates that energy by asking how much stationary flow leaves a set of mass at most one half. A second spectral scale enters when we iterate the operator, because a mode near eigenvalue $-1$ decays slowly while changing sign.

## Examples by hand

### A lazy walk around a ring

On the cycle of $n\ge3$ vertices, stay put with probability $1/2$ and take each of the two neighboring steps with probability $1/4$. The matrix is symmetric, so the uniform distribution $\pi(x)=1/n$ satisfies detailed balance.

For $k=0,\ldots,n-1$ let $e_k(j)=\exp(2\pi i k j/n)$. Applying $P$ gives
$$
Pe_k(j)=\left(\frac12+\frac14e^{2\pi i k/n}+\frac14e^{-2\pi i k/n}\right)e_k(j)
       =\cos^2(\pi k/n)e_k(j).
$$
The inner product of distinct modes is zero, by summing a geometric series of $n$ roots of unity with ratio different from one. Each mode has weighted squared norm one. These $n$ vectors therefore give the full spectrum over $\mathbb C$, which is the real matrix's spectrum as well. The largest eigenvalue below one is $\cos^2(\pi/n)$, attained at $k=1,n-1$. The gap is $\lambda=\sin^2(\pi/n)$.

Every proper nonempty set of vertices has at least two boundary edges, as each run of its vertices around the ring has an entrance and an exit. A consecutive block has exactly two. Each edge contributes $1/(4n)$ to the outward stationary flow, so a set of $s$ vertices has flow-to-mass ratio at least $1/(2s)$. A block of $\lfloor n/2\rfloor$ attains the minimum. The Cheeger bounds of Lemma 3 therefore read
$$
\Phi=\frac{1}{2\lfloor n/2\rfloor},
\qquad
\frac{1}{8\lfloor n/2\rfloor^2}
\le \sin^2(\pi/n)\le\frac{1}{\lfloor n/2\rfloor}.
$$
For $n=6$ the eigenvalues with multiplicity are $1,3/4,3/4,1/4,1/4,0$. The two bounds read $1/72\le 1/4\le 1/3$, and the optimal Poincaré constant is $4$. As $n$ grows, $\Phi$ is asymptotic to $1/n$ and $\lambda$ to $\pi^2/n^2$. The square in the lower bound has the correct order for this family.

### A nonuniform stationary law

On $\{0,1\}$ take
$$
P=\begin{pmatrix}3/4&1/4\\1/2&1/2\end{pmatrix},
\qquad \pi=(2/3,1/3).
$$
Both directed off-diagonal flows are $1/6$. For any $f$ with difference $d=f(0)-f(1)$, the two deviations from its mean are $d/3$ and $-2d/3$. Consequently
$$
\operatorname{Var}_\pi(f)=\frac{2}{9}d^2,
\qquad \mathcal E(f,f)=\frac12\left(\frac16+\frac16\right)d^2=\frac16d^2.
$$
The constant vector and $(1,-2)^{\mathsf T}$ are eigenvectors with eigenvalues $1$ and $1/4$, respectively, by direct multiplication. Their inner product is $2/3-2/3=0$. The gap is $3/4$ and every nonconstant function attains the optimal Poincaré ratio $\operatorname{Var}_\pi(f)/\mathcal E(f,f)=4/3$. The only admissible set for conductance is $\{1\}$, so $\Phi=(1/6)/(1/3)=1/2$ and $1/8\le3/4\le1$.

For a start at state $1$, the initial density minus one is $(-1,2)^{\mathsf T}$. At time $t$ it is $4^{-t}(-1,2)^{\mathsf T}$, by the density evolution proved below and the eigenvector calculation. Thus its weighted $L^2$ norm is $\sqrt{2}\,4^{-t}$ and the total variation distance is $(2/3)4^{-t}$. From state $0$ the initial centered density is $(1/2,-1)^{\mathsf T}$, giving total variation $(1/3)4^{-t}$. At threshold $1/4$ the worst-start mixing time is exactly one step.

## Definitions

Let $X$ be a finite set of size $n\ge2$. Use a row-stochastic matrix $P$, acting on functions by $(Pf)(x)=\sum_y P(x,y)f(y)$ and on probability rows by $\mu\mapsto\mu P$. Assume $P$ is irreducible, so a directed path of positive transitions joins every ordered pair, and reversible with respect to a positive stationary probability $\pi$. Detailed balance means
$$
Q(x,y):=\pi(x)P(x,y)=\pi(y)P(y,x)=Q(y,x).
$$
The row and column sums of $Q$ both equal $\pi$. Write $\pi(f)=\sum_x\pi(x)f(x)$ and let $\mathbf 1$ denote the constant function one. Use real-valued functions in $L^2(\pi)$ with
$$
\langle f,g\rangle_\pi=\sum_x\pi(x)f(x)g(x),\qquad
\|f\|_{2,\pi}^2=\langle f,f\rangle_\pi,\qquad
\operatorname{Var}_\pi(f)=\|f-\pi(f)\mathbf 1\|_{2,\pi}^2.
$$
The mean-zero subspace is $\mathbf 1^\perp$. The orthogonal projection onto constants is $\Pi f=\pi(f)\mathbf 1$. The change of coordinates $f\mapsto D^{1/2}f$, with $D=\operatorname{diag}(\pi)$, is an isometry to ordinary Euclidean space. Under this isometry $P$ becomes the symmetric matrix $D^{1/2}PD^{-1/2}$, by detailed balance.

The Dirichlet form and the conductance are
$$
\mathcal E(f,g)=\langle f,(I-P)g\rangle_\pi,\qquad
\Phi=\min_{S\subset X,\ 0<\pi(S)\le 1/2}\frac{Q(S,S^c)}{\pi(S)},
$$
where $\pi(S)=\sum_{x\in S}\pi(x)$ and $Q(S,T)=\sum_{x\in S,y\in T}Q(x,y)$. The minimum exists since $n\ge2$ guarantees a singleton of mass at most one half. Every admissible set has positive outward flow by irreducibility. Write the eigenvalues in decreasing algebraic order with multiplicity, $1=\lambda_1>\lambda_2\ge\cdots\ge\lambda_n\ge-1$. The gap is $\lambda=1-\lambda_2$. For ordinary powers use the absolute gap $\lambda_{\rm abs}=1-\rho$, where $\rho=\max_{2\le j\le n}|\lambda_j|=\max\{\lambda_2,-\lambda_n\}$.

## Lemmas

**Lemma 1 (energy and spectrum).** The operator $P$ is self-adjoint and contractive on $L^2(\pi)$, and its fixed space consists of constants. For all $f,g$,
$$
\mathcal E(f,g)=\frac12\sum_{x,y} Q(x,y)(f(x)-f(y))(g(x)-g(y)).
$$

**Lemma 2 (Rayleigh and Poincaré).** The gap satisfies
$$
\lambda
=\min_{\pi(f)=0,\ \|f\|_{2,\pi}=1}\mathcal E(f,f)
=\min_{\operatorname{Var}_\pi(f)>0}\frac{\mathcal E(f,f)}{\operatorname{Var}_\pi(f)}.
$$
The smallest $C$ in $\operatorname{Var}_\pi(f)\le C\mathcal E(f,f)$ for all $f$ is $1/\lambda$.

**Lemma 3 (conductance and the gap).** With the convention above,
$$
\frac{\Phi^2}{2}\le\lambda\le 2\Phi.
$$

**Lemma 4 (point starts and time to mix).** For any start $x$ and integer $t\ge0$,
$$
\left\|\frac{P^t(x,\cdot)}{\pi}-1\right\|_{2,\pi}
\le \rho^t\sqrt{\pi(x)^{-1}-1},
\qquad
\|P^t(x,\cdot)-\pi\|_{\rm TV}
\le \frac12\rho^t\sqrt{\pi(x)^{-1}-1}.
$$
Here $\|\mu-\pi\|_{\rm TV}=\tfrac12\sum_y|\mu(y)-\pi(y)|$ and the time-zero factor is one, including when $\rho=0$. If $P(x,x)\ge1/2$ at every state, $P$ is called lazy and $\rho=1-\lambda$. For a lazy chain define $\pi_{\min}=\min_x\pi(x)$ and $A=\tfrac12\sqrt{\pi_{\min}^{-1}-1}$. For $0<\varepsilon<1$ and
$$
t_{\rm mix}(\varepsilon)=\min\{t\in\mathbb Z_{\ge0}:\max_x\|P^t(x,\cdot)-\pi\|_{\rm TV}\le\varepsilon\},
$$
we have
$$
t_{\rm mix}(\varepsilon)
\le \left\lceil \frac{1}{\lambda}\max\{0,\log(A/\varepsilon)\}\right\rceil
\le \left\lceil \frac{2}{\Phi^2}\max\{0,\log(A/\varepsilon)\}\right\rceil .
$$

## Proofs

### Energy and Rayleigh minimization

In $\langle f,Pg\rangle_\pi=\sum_{x,y}Q(x,y)f(x)g(y)$, interchange $x$ and $y$ and use symmetry to obtain $\langle Pf,g\rangle_\pi$. For each row, $(Pf)(x)^2\le\sum_yP(x,y)f(y)^2$ by Cauchy–Schwarz against the weights of that row. Summing against $\pi(x)$ uses stationarity to give $\|Pf\|_{2,\pi}^2\le\|f\|_{2,\pi}^2$. Expanding the differences in Lemma 1 gives two diagonal terms that sum to $2\langle f,g\rangle_\pi$ by the two marginals, and two cross terms that sum to $-2\langle f,Pg\rangle_\pi$ by symmetry. Hence $\mathcal E(f,f)=0$ forces $f(x)=f(y)$ on every positive edge. A path of such edges joins every pair, so the kernel of the energy consists of constants. Row sums give $P\mathbf 1=\mathbf 1$. The finite-dimensional self-adjoint spectral theorem and contractivity now justify the ordered eigenvalues above, including simplicity of one.

Take an orthonormal eigenbasis $e_1=\mathbf 1,e_2,\ldots,e_n$. For $f$ of mean zero and norm one write $f=\sum_{j=2}^n a_j e_j$, where $\sum_{j=2}^n a_j^2=1$. Then
$$
\mathcal E(f,f)=\sum_{j=2}^n (1-\lambda_j)a_j^2\ge 1-\lambda_2,
$$
with equality at $e_2$. The energy is invariant under adding constants by Lemma 1. Subtracting the mean and normalizing any nonconstant $f$ gives the second minimum. This yields the Poincaré inequality with $C=1/\lambda$, and $e_2$ forces optimality.

### The upper Cheeger bound

For any admissible $S$, the energy of $\mathbf 1_S$ is $Q(S,S^c)$ because both ordered edge orientations contribute and the factor $1/2$ cancels them. Its variance is $\pi(S)(1-\pi(S))$. The Rayleigh formula gives
$$
\lambda\le \frac{Q(S,S^c)}{\pi(S)(1-\pi(S))}
\le 2\frac{Q(S,S^c)}{\pi(S)}.
$$
Use a minimizing $S$.

### The lower Cheeger bound

First let $h\ge0$ with $\pi(h>0)\le1/2$. For $s\ge0$ put $S_s=\{x:h(x)^2>s\}$. For each ordered pair, the integral of the difference of the two level-set indicators in absolute value is the length of the interval between the two squared values. Summing this identity with weights and counting cross edges in both directions gives discrete coarea.
$$
\begin{aligned}
\frac12\sum_{x,y}Q(x,y)|h(x)^2-h(y)^2|
&=\int_0^\infty Q(S_s,S_s^c)\,ds\\
&\ge\Phi\int_0^\infty\pi(S_s)\,ds
=\Phi\sum_x\pi(x)h(x)^2.
\end{aligned}
$$
The inequality applies to every nonempty level set by its mass bound and to the empty set with both sides zero. The last equality follows by integrating each point's indicator over an interval of length $h(x)^2$. All sums are finite.

Since each absolute difference of squares factors as $|h(x)-h(y)|(h(x)+h(y))$, weighted Cauchy–Schwarz yields
$$
\frac12\sum_{x,y}Q(x,y)|h(x)^2-h(y)^2|
\le \mathcal E(h,h)^{1/2}
\left(\frac12\sum_{x,y}Q(x,y)(h(x)+h(y))^2\right)^{1/2}.
$$
The second squared factor is at most $\sum_{x,y}Q(x,y)(h(x)^2+h(y)^2)=2\|h\|_{2,\pi}^2$, using $(a+b)^2\le2(a^2+b^2)$ and the two marginals. Therefore $\Phi\|h\|_{2,\pi}^2\le \sqrt{2\mathcal E(h,h)}\,\|h\|_{2,\pi}$. For $h\ne0$ divide by the norm and square. Including $h=0$, we have
$$
\mathcal E(h,h)\ge \frac{\Phi^2}{2}\|h\|_{2,\pi}^2.
$$

For an arbitrary real $f$, choose a weighted median $m$ by sorting its distinct values and taking the first value whose cumulative $\pi$-mass reaches $1/2$. The mass strictly below $m$ is less than $1/2$ and the mass strictly above it is at most $1/2$, even in the presence of ties. Define the two truncations $h_+=(f-m)_+$ and $h_-=(m-f)_+$, where $a_+=\max(a,0)$. Their positive supports satisfy the mass hypothesis. At each $x$, $h_+(x)h_-(x)=0$. On any pair $x,y$ this implies
$$
(h_+(x)-h_+(y))(h_-(x)-h_-(y))
=-h_+(x)h_-(y)-h_+(y)h_-(x)\le0.
$$
Since $f-m=h_+-h_-$, expanding its squared difference and summing yields
$$
\begin{aligned}
\mathcal E(f,f)
&\ge\mathcal E(h_+,h_+)+\mathcal E(h_-,h_-)\\
&\ge\frac{\Phi^2}{2}\bigl(\|h_+\|_{2,\pi}^2+\|h_-\|_{2,\pi}^2\bigr)
=\frac{\Phi^2}{2}\|f-m\mathbf 1\|_{2,\pi}^2.
\end{aligned}
$$
The centered and constant terms are orthogonal, so $\|f-m\mathbf 1\|_{2,\pi}^2=\operatorname{Var}_\pi(f)+(\pi(f)-m)^2$. Taking the minimum over nonconstant $f$ proves the lower bound. This argument applies before imposing laziness.

### From the spectrum to ordinary powers

For a law $\mu_t=\delta_xP^t$ write $r_t(y)=\mu_t(y)/\pi(y)$. Its $\pi$-mean is one, and detailed balance gives
$$
r_{t+1}(y)=\sum_z r_t(z)\frac{\pi(z)P(z,y)}{\pi(y)}
           =\sum_z P(y,z)r_t(z).
$$
It follows that $r_t-\mathbf1=P^t(r_0-\mathbf1)$. On the mean-zero space the eigenbasis gives
$$
\|P^t u\|_{2,\pi}^2=\sum_{j=2}^n|\lambda_j|^{2t}|\langle u,e_j\rangle_\pi|^2
\le\rho^{2t}\|u\|_{2,\pi}^2.
$$
An eigenvector with eigenvalue of modulus $\rho$ attains the operator norm. From the point mass, $r_0=\mathbf1_{\{x\}}/\pi(x)$ and expanding the square gives $\|r_0-\mathbf1\|_{2,\pi}^2=\pi(x)^{-1}-1$. Finally
$$
\|P^t(x,\cdot)-\pi\|_{\rm TV}
=\frac12\sum_y\pi(y)|r_t(y)-1|
\le\frac12\|r_t-\mathbf1\|_{2,\pi}
$$
by Cauchy–Schwarz and $\pi(X)=1$.

If $P$ is lazy, $R=2P-I$ is row-stochastic and reversible for $\pi$, with the same eigenvectors. Its eigenvalues lie in $[-1,1]$ by the contraction argument, so every eigenvalue of $P=(I+R)/2$ lies in $[0,1]$. Thus $\rho=1-\lambda$ and the worst-start distance is at most $A(1-\lambda)^t\le A e^{-\lambda t}$. At the integer time displayed in Lemma 4 this is at most $\varepsilon$, including when the displayed ceiling is zero. Substitution of the lower Cheeger bound proves the last inequality. For the six-cycle the power bound on total variation is $(\sqrt5/2)(3/4)^t$ from every start.

## Notes on the hypotheses and on Chapter 7

**A nearly alternating chain.** For $0\le a<1/2$, the matrix
$$
P_a=\begin{pmatrix}a&1-a\\1-a&a\end{pmatrix}
$$
has uniform stationarity, eigenvectors $(1,1)^{\mathsf T}$ and $(1,-1)^{\mathsf T}$, and eigenvalues $1$ and $2a-1$. Thus $\Phi=1-a$, $\lambda=2(1-a)=2\Phi$, and $\lambda_{\rm abs}=2a$. Starting from $0$ gives the row
$$
\left(\frac{1+(2a-1)^t}{2},\frac{1-(2a-1)^t}{2}\right),
\qquad
\|P_a^t(0,\cdot)-\pi\|_{\rm TV}=\frac12(1-2a)^t.
$$
At $a=0$ the distance stays $1/2$. For $a>0$ the chain has self-loops and is aperiodic, yet the decay becomes arbitrarily slow as $a\downarrow0$. For example at threshold $1/4$ the exact mixing time is $\lceil\log 2/[-\log(1-2a)]\rceil$. The conductance and Poincaré gap remain large throughout. A uniform estimate for ordinary powers needs control of the bottom eigenvalue as well as the top nonconstant eigenvalue. When $\lambda_{\rm abs}>0$, the proof of Lemma 4 gives the same exponential estimate with $\lambda_{\rm abs}$ in the exponent. Passing to $(I+P)/2$ makes the modes nonnegative and halves both the one-sided gap and the conductance, since it halves every off-diagonal flow.

**A reducible boundary.** With two absorbing states, $P=I$ and $\pi=(1/2,1/2)$ satisfy detailed balance and laziness. The gap is zero because eigenvalue one has multiplicity two. The conductance is zero and $\mathcal E$ vanishes identically, while the indicator of either state has variance $1/4$. A finite Poincaré constant for projection onto the constants therefore requires the irreducibility hypothesis here.

**The archive comparison.** The Chapter 7 compact average `avgOver` is a normalized coset sum on a finite stabilizer quotient. The coefficient projection `fixedProj` is an algebraic projection along the span of coinvariant relations. The producer `exists_avgOver_cellFun_eq_zero` uses `fixedProj_eq_iff` to identify the second average with the projection of the same coefficient $v$, then uses `fixedProj_apply_of_mem_coinvariantsKer` to kill it. The resulting vanishing passes to a common unipotent level and supplies the graded Jacquet kernel calculation. This is exact cancellation at a suitable level. Here $P$ acts on a specified finite weighted Hilbert space and its powers contract residual modes at a rate determined by the spectrum. The Rayleigh, Cheeger and mixing estimates are classical companions to the chapter's account of why averaging works. The theta chain still uses its own representation-theoretic and arithmetic inputs, including local duality, the geometric-lemma and Satake transfer, and the theta-integral identities. [Mother chapter](07-chains-of-theta-lifts.md#74328-why-compact-subgroup-averaging-needs-no-topology-on-the-representation-space) · [Pinned declarations and source boundaries](../sources/SOURCES.md#ch07-reversible-gap-sources)

**Classical reference.** Levin and Peres, with contributions by Wilmer, develop the reversible spectral representation and mixing estimate in Lemma 12.2 and Theorem 12.4, and the Dirichlet, Rayleigh and conductance results in Lemmas 13.6–13.7 and Theorem 13.10. Their conductance is the same flow-to-mass minimum. The median proof above applies the level-set estimate to both truncations of an arbitrary test function. [Edition, pages, and original papers](../sources/SOURCES.md#ch07-reversible-gap-sources)
