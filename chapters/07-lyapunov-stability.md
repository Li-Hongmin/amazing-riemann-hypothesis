# Lyapunov matrix equations and exponential stability

## Motivation

A matrix can have all its eigenvalues in the open left half-plane while some solutions of $\dot x=Ax$ grow substantially before they decay. Moving to a different norm can make the decay visible from time zero. The Lyapunov equation finds an inner product in which every trajectory loses energy at a prescribed quadratic rate. In discrete time the same idea measures energy lost in a single step of $x_{k+1}=Ax_k$.

This is classical finite-dimensional background for the [P17 reading path](07-chains-of-theta-lifts.md#finite-dimensional-reading-for-p17). The proofs and calculations in this companion are **[Expository]**. They use the published [Jordan block formulas](07-jordan-chains-and-matrix-exponentials.md) and build on the differentiation-and-endpoint argument of the [ordered Hermitian Sylvester equation](07-davis-kahan.md#an-ordered-sylvester-equation).

## Three hand calculations

### A stable shear with Euclidean transient growth

Take $Q=I$ and, for a real parameter $K$, let
$$
A=\begin{pmatrix}-1&K\\0&-1\end{pmatrix},\qquad
P=\begin{pmatrix}p&z\\\overline z&r\end{pmatrix},
\quad p,r\in\mathbb R.
$$
The eigenvalue is $-1$ twice. Multiplication gives
$$
A^*P+PA=\begin{pmatrix}
-2p&Kp-2z\\
Kp-2\overline z&K(z+\overline z)-2r
\end{pmatrix}.
$$
Equating entries to $-I$ forces $p=1/2$, $z=K/4$, and $r=1/2+K^2/4$. The leading entry is positive and the determinant is $1/4+K^2/16$, so completing the square gives $P>0$.

The nilpotent part squares to zero, so the Jordan formula gives
$$
e^{At}=e^{-t}\begin{pmatrix}1&Kt\\0&1\end{pmatrix}.
$$
For $K=20$ and $e_2=(0,1)^{\mathsf T}$ the amplification at $t=1$ is $\|e^A e_2\|_2/\|e_2\|_2=\sqrt{401}/e>7$. The Euclidean operator norm is at least this large. Every trajectory still tends to zero since both $e^{-t}$ and $te^{-t}$ tend to zero. Along the trajectory from $e_2$, the quadratic energy obtained from the displayed $P$ is
$$
V(t)=e^{-2t}\left(\frac12+\frac{K^2}{4}+\frac{K^2t}{2}+\frac{K^2t^2}{2}\right),
\qquad V'(t)=-e^{-2t}(1+K^2t^2).
$$
Its derivative is strictly negative throughout the transient.

### A rotation on the imaginary axis

Take
$$
A=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\qquad Q=I.
$$
Here $A^*=-A$ and $A^2=-I$, so $e^{At}=(\cos t)I+(\sin t)A$ is a Euclidean rotation. The vector $v=(1,-i)^{\mathsf T}$ satisfies $Av=iv$. For any matrix $P$, multiplying on the left by $v^*$ and on the right by $v$ gives
$$
v^*(A^*P+PA)v=(-i+i)v^*Pv=0,\qquad -v^*Qv=-2.
$$
The equation is inconsistent, even without a positivity requirement on $P$. The finite-time integral makes the obstruction visible too. Its integrand is $I$ at every time, so the integral up to $T$ is $TI$.

### A discrete shear

Set $A=\begin{pmatrix}1/2&1\\0&1/2\end{pmatrix}$ and $Q=I$. For $P$ with entries $p,z,\overline z,r$ as in the first example, the equation is
$$
P-A^*PA=\begin{pmatrix}
3p/4 & 3z/4-p/2\\
3\overline z/4-p/2 & 3r/4-p-(z+\overline z)/2
\end{pmatrix}=I .
$$
The entries give $p=4/3$, $z=8/9$, and $r=116/27$. Hence $\det P=400/81>0$ and $p>0$. Every entry is forced, so this positive definite solution is unique among Hermitian matrices. The eigenvalues of $A$ are both $1/2$. The Jordan power formula gives $A^k e_2=(k2^{1-k},2^{-k})^{\mathsf T}$ for $k\ge1$, and in particular $\|Ae_2\|_2=\sqrt{5}/2>1$.

The equation gives $V_{k+1}=V_k-\|x_k\|_2^2$ for $V_k=x_k^*Px_k$. The positive eigenvalues of $P$ have sum $152/27$, so $V_k\le(152/27)\|x_k\|_2^2$. Thus
$$
V_k\le (125/152)^k V_0,\qquad
\|x_k\|_P\le (125/152)^{k/2}\|x_0\|_P,
\quad \|x\|_P=(x^*Px)^{1/2}.
$$

## Definitions

Work with $A\in\mathbb C^{n\times n}$, $n\ge1$. The symbol $*$ means conjugate transpose, and $\|\cdot\|_2$ denotes the Euclidean norm or its induced operator norm. Write $H>0$ for a Hermitian matrix with $x^*Hx>0$ for every $x\ne0$, and $H\ge0$ when this quadratic form is nonnegative. For $P>0$, the form $x^*Py$ is an inner product and
$$
\lambda_{\min}(P)\|x\|_2^2\le \|x\|_P^2\le \lambda_{\max}(P)\|x\|_2^2.
$$
These inequalities follow by expressing the quadratic form in a Hermitian eigenbasis.

Write $\sigma(A)$ for the spectrum and $\rho(A)=\max_{\lambda\in\sigma(A)}|\lambda|$. Continuous exponential stability means $\|e^{At}\|_2\le C e^{-\alpha t}$ for $t\ge0$, with $C,\alpha>0$. Discrete exponential stability means $\|A^k\|_2\le C r^k$ for $k\ge0$, with $C>0$ and $0<r<1$.

## Lemma. Turning Jordan bounds into exponential bounds

If $a=-\max_{\lambda\in\sigma(A)}\operatorname{Re}\lambda>0$, then every $0<\alpha<a$ admits a constant $C$ such that $\|e^{At}\|_2\le C e^{-\alpha t}$. If $\rho(A)<1$, every $\rho(A)<r<1$ admits a constant $C$ such that $\|A^k\|_2\le Cr^k$.

*Proof.* Write $A=SJS^{-1}$ in Jordan coordinates. On a block $J_\lambda=\lambda I+N$ of size $s$, the published exponential formula gives the summands $e^{t\lambda}t^jN^j/j!$ for $0\le j<s$. For $t\ge0$, the scalar exponential series gives $t^j e^{-(a-\alpha)t}/j!\le(a-\alpha)^{-j}$. Thus the block norm is at most
$$
e^{-\alpha t}\sum_{j=0}^{s-1}\frac{\|N^j\|_2}{(a-\alpha)^j}.
$$
Taking the maximum of the finitely many block constants and multiplying by $\|S\|_2\|S^{-1}\|_2$ proves the first bound, including nonnormal similarity changes.

In discrete time and for $\lambda\ne0$, the $j$th power term for $k\ge j$ is $\binom{k}{j}\lambda^{k-j}N^j$. After division by $r^k$, its norm is bounded by
$$
\frac{\|N^j\|_2}{j!\,|\lambda|^j}\,k^j\left(\frac{|\lambda|}{r}\right)^k .
$$
For $j=0$ the polynomial factor is $1$, including at $k=0$. For every $j$ the factor $k^j(|\lambda|/r)^k$ is bounded by the same scalar exponential estimate, with $a-\alpha$ replaced by $\log(r/|\lambda|)>0$. At $\lambda=0$ the block is nilpotent, so only $k<s$ contribute to the supremum of $r^{-k}\|J_\lambda^k\|_2$. The finite block maximum and similarity constant again give the result. $\square$

Conversely, applying either bound to a nonzero eigenvector gives $e^{t\operatorname{Re}\lambda}\le C e^{-\alpha t}$ or $|\lambda|^k\le Cr^k$. Letting $t$ or $k$ grow gives the respective strict spectral condition.

## Theorem. Continuous-time Lyapunov equation

All eigenvalues of $A$ have negative real part if and only if, for every $Q>0$, there is a unique Hermitian $P>0$ satisfying
$$
A^*P+PA=-Q.
$$
Under the spectral condition the solution is unique in the full complex matrix space. Existence of a positive definite solution for a single positive definite $Q$ already implies the spectral condition.

*Proof.* Assume the spectral condition and set $E(t)=e^{At}$. For real $t$, taking adjoints of the convergent power series gives $E(t)^*=e^{A^*t}$. Put $F(t)=E(t)^*QE(t)$. Since the Euclidean operator norm is invariant under adjoint, the lemma gives
$$
\|F(t)\|_2\le C^2\|Q\|_2 e^{-2\alpha t},\qquad
\left\|\int_T^U F(t)\,dt\right\|_2
\le \frac{C^2\|Q\|_2}{2\alpha}e^{-2\alpha T}\quad(U\ge T\ge0).
$$
Finite-dimensional completeness gives the norm limit of the entrywise integrals,
$$
P=\int_0^\infty e^{A^*t}Qe^{At}\,dt .
$$
Hermiticity passes from $F(t)$ to $P$. For $x\ne0$ the integrand in $x^*Px$ is nonnegative at every time and equals $x^*Qx>0$ at zero. Continuity makes its integral over some initial interval strictly positive.

On every bounded time interval the differentiated power series for $E(t)$ converges uniformly. On $|t|\le R$ the norms of its terms with $m\ge1$ are bounded by $\|A\|_2(R\|A\|_2)^{m-1}/(m-1)!$. Hence $E'=AE=EA$. The adjoint derivative for real $t$ is $(E^*)'=A^*E^*=E^*A^*$, so
$$
F'(t)=A^*F(t)+F(t)A .
$$
If $P_T=\int_0^T F(t)\,dt$, the fundamental theorem of calculus gives $A^*P_T+P_TA=F(T)-Q$. Passing to the limit gives the equation, since $F(T)\to0$ and multiplication by a fixed matrix is continuous.

For uniqueness, a difference $D$ of solutions satisfies $A^*D+DA=0$. The derivative of $E(t)^*DE(t)$ is $E(t)^*(A^*D+DA)E(t)=0$, so that product equals $D$ for all $t$. The same exponential estimate with $D$ in place of $Q$ shows that the product tends to zero. This forces $D=0$ and also proves invertibility of the continuous Lyapunov operator, since the integral construction and the uniqueness argument work for an arbitrary matrix on the right.

For the reverse implication, take $Av=\lambda v$ with $v\ne0$. Then $v^*A^*=\overline\lambda v^*$, which yields
$$
2\operatorname{Re}\lambda\,v^*Pv=-v^*Qv<0 .
$$
Since $v^*Pv>0$, every eigenvalue has negative real part. $\square$

**Energy estimate.** For $x(t)=E(t)x_0$ and $V(t)=\|x(t)\|_P^2$ we have $V'=-x^*Qx\le-\gamma V$ with $\gamma=\lambda_{\min}(Q)/\lambda_{\max}(P)>0$. Differentiating $e^{\gamma t}V(t)$ shows it is nonincreasing. Consequently
$$
\|x(t)\|_P\le e^{-\gamma t/2}\|x_0\|_P,\qquad
\|e^{At}\|_2\le
\sqrt{\frac{\lambda_{\max}(P)}{\lambda_{\min}(P)}}\,e^{-\gamma t/2}.
$$
The prefactor allows Euclidean transient growth even though the $P$-norm decays from time zero.

## Theorem. Discrete-time Lyapunov equation

The condition $\rho(A)<1$ is equivalent to the following property. For every $Q>0$, there exists a unique Hermitian $P>0$ such that
$$
P-A^*PA=Q.
$$
Again the solution under the spectral condition is unique in the full matrix space, and a positive definite solution for one positive definite $Q$ suffices for the converse.

*Proof.* Under $\rho(A)<1$ the bound $\|A^k\|_2\le Cr^k$ gives $\|(A^*)^kQA^k\|_2\le C^2\|Q\|_2r^{2k}$. Thus
$$
P=\sum_{k=0}^\infty (A^*)^kQA^k
$$
converges absolutely in norm. Each summand is Hermitian positive semidefinite and the $k=0$ summand is $Q>0$, so $P\ge Q>0$. For the sum $P_m$ through $k=m$ we have
$$
P_m-A^*P_m A=Q-(A^*)^{m+1}QA^{m+1}.
$$
The last term tends to zero, giving the equation by continuity. If $D=A^*DA$, then $D=(A^*)^kDA^k$ for every $k$ by iteration. The norm is bounded by $C^2r^{2k}\|D\|_2$, forcing $D=0$. As in continuous time, convergence, telescoping and uniqueness apply to arbitrary complex right-hand sides.

Conversely, on $Av=\lambda v$ with $v\ne0$ the equation gives
$$
(1-|\lambda|^2)v^*Pv=v^*Qv>0.
$$
Thus $|\lambda|<1$ for every eigenvalue. $\square$

**Energy estimate.** For $x_k=A^k x_0$ let $V_k=\|x_k\|_P^2$. Set $\eta=\lambda_{\min}(Q)/\lambda_{\max}(P)$, so $0<\eta\le1$ by $P\ge Q$. Then
$$
V_{k+1}=V_k-x_k^*Qx_k\le(1-\eta)V_k.
$$
For $0<\eta<1$ iteration and norm equivalence give
$$
\|x_k\|_P\le(1-\eta)^{k/2}\|x_0\|_P,\qquad
\|A^k\|_2\le
\sqrt{\frac{\lambda_{\max}(P)}{\lambda_{\min}(P)}}\,(1-\eta)^{k/2}.
$$
When $\eta=1$ the estimate gives $V_1=0$ for every initial vector, hence $A=0$. The norm bound at $k=0$ uses the identity and all later powers are zero.

## Remarks. Semidefinite dissipation and source scope

**What a semidefinite weight can see.** With $Q\ge0$, the same constructions under the strict spectral hypotheses yield $P\ge0$. For a converse with $P>0$, the eigenvector tests initially give only $\operatorname{Re}\lambda\le0$ or $|\lambda|\le1$. A sufficient additional hypothesis is observability of $(Q^{1/2},A)$. Here observability means that the only vector annihilated by all $Q^{1/2}A^j$ for $0\le j<n$ is zero. Indeed, equality at a boundary eigenvalue forces $v^*Qv=\|Q^{1/2}v\|_2^2=0$, then $Q^{1/2}A^jv=\lambda^jQ^{1/2}v=0$ for every $j$, a contradiction. For this converse it suffices to exclude such invisible eigenvectors at the boundary. Observability also makes the stable integral or sum positive definite. If its quadratic form at $x$ vanishes, the nonnegative summands or continuous integrand force $Q^{1/2}A^j x=0$ in the discrete case and $Q^{1/2}e^{At}x=0$ for all $t\ge0$ in the continuous case. In the latter case differentiation at zero gives $Q^{1/2}A^j x=0$.

**Explicit failure without visibility.** In continuous time take $A=\operatorname{diag}(-1,i)$, $P=I$, $Q=\operatorname{diag}(2,0)$. Then $A^*P+PA=\operatorname{diag}(-2,0)=-Q$, but $e^{At}e_2=e^{it}e_2$ has norm one. In discrete time take $A=\operatorname{diag}(1/2,1)$, $P=I$, $Q=\operatorname{diag}(3/4,0)$. Then $P-A^*PA=Q$, but $A^k e_2=e_2$. In each example $Q$ is nonzero and positive semidefinite and the invisible second coordinate carries all the energy of a persistent solution. The same equations also hold for $P=\operatorname{diag}(1,c)$ with any $c>0$.

**Source scope.** The fixed Lean source comparisons cover the matrix exponential, generalized eigenspaces, adjoints, positive Gram forms and algebraic Sylvester injectivity. The source register follows their actual uses in primary and trace arguments, unitary-group calculations and a block conjugation. The searched pin yielded no matching producer for the two stability equivalences. The P17 connection is a reading link for finite-dimensional linear algebra. [Classical pages and fixed declarations](../sources/SOURCES.md#ch07-lyapunov-stability-sources) · [Chapter 7](07-chains-of-theta-lifts.md)
