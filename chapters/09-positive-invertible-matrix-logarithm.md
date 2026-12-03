# Norm continuity of the positive invertible matrix logarithm

**Motivation.** In the polar factorization $g=k\exp X$, the unitary factor disappears from the product $g^\dagger g=\exp(2X)$ when $X$ is Hermitian. Recovering $X$ therefore calls for the same logarithm that inverts the exponential on Hermitian matrices. The inverse polar coordinates also need this recovery to depend continuously on $g$. Chapter 14 supplies the continuous functional calculus for each fixed operator. Here the matrix itself varies in a fixed finite-dimensional space. [Continuous functional calculus and the positive square root](https://li-hongmin.github.io/amazing-riemann-hypothesis/chapters/14-masullos-trace-formula-route.html#continuous-functional-calculus-and-the-positive-square-root)

The [spectrum perturbation section](09-spectrum-upper-hemicontinuity.md) proves the general common compact-set result used by the pinned continuity theorem. The calculation below gives the positive matrix interval explicitly.

**Example 1 [Expository] (a rotating positive definite matrix).** For $0\le t<1$ put
$$
c_t=\frac{1-t^2}{1+t^2},\qquad s_t=\frac{2t}{1+t^2},\qquad
H_t=\begin{pmatrix}c_t&s_t\\s_t&-c_t\end{pmatrix},\qquad
P_t=\frac{5I+3H_t}{2}.
$$
Since $(1-t^2)^2+4t^2=(1+t^2)^2$, multiplication gives $H_t^2=I$. Thus $E_t^\pm=(I\pm H_t)/2$ are Hermitian orthogonal projections with $E_t^+E_t^-=0$ and sum $I$. Both have trace one, hence rank one. On their ranges $P_t=4E_t^++E_t^-$ acts by $4$ and $1$, so $x^\dagger P_t x=4\|E_t^+x\|^2+\|E_t^-x\|^2\ge\|x\|^2$. For any real function $f$ on $\{1,4\}$, the linear polynomial $f(1)+(f(4)-f(1))(s-1)/3$ agrees with it on the spectrum. Evaluation in the existing calculus gives $f(P_t)=f(4)E_t^++f(1)E_t^-$. In particular,
$$
\log P_t=\frac{\log 4}{2}\begin{pmatrix}1+c_t&s_t\\s_t&1-c_t\end{pmatrix},
\qquad
S_t=2E_t^++E_t^-=\frac{3I+H_t}{2}.
$$
The products of distinct projections vanish and each projection is idempotent. Consequently $S_t^2=4E_t^++E_t^-=P_t$. In the exponential series the constant term is $I$ and each power of $\log P_t$ of degree $j\ge1$ is $(\log 4)^jE_t^+$. Summing yields $\exp(\log P_t)=I+(4-1)E_t^+=P_t$ and $\exp(\tfrac12\log P_t)=S_t$. For $g_t=S_t$, one has $g_t^\dagger g_t=P_t$, $X_t=(\log 2)E_t^+$ and $k_t=S_t(\tfrac12 E_t^++E_t^-)=I$.

For $0<t<1$, the upper-right entry of $P_t$ is $3s_t/2>0$. The commutator $P_0P_t-P_tP_0$ is
$$
\frac{9s_t}{2}\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
$$
The difference $H_t-H_0$ is Hermitian and its square is $((c_t-1)^2+s_t^2)I=4t^2I/(1+t^2)$. Its operator norm is therefore $2t/\sqrt{1+t^2}$, by taking the squared norm of its action on a unit vector. This gives the exact distances
$$
\|P_t-P_0\|=\frac{3t}{\sqrt{1+t^2}},\qquad
\|\log P_t-\log P_0\|=\frac{(\log 4)t}{\sqrt{1+t^2}}.
$$
The ordered eigenvalues of $P_t$ and $P_0$ agree at every $t$. Their logarithms still have a positive distance for $t>0$, because the projections rotate.

**Example 2 [Expository] (a singular limit).** For $0<t\le1$ let $D_t=\operatorname{diag}(t,1)$ and $D_0=\operatorname{diag}(0,1)$. The diagonal entries give the eigenvalues and $x^\dagger D_t x=t|x_1|^2+|x_2|^2$. For $0<t<1$ the polynomial $(1-s)\log t/(1-t)$ takes the required log values at $t$ and $1$. At $t=1$ the log is zero. Hence
$$
\log D_t=\operatorname{diag}(\log t,0),\qquad
\exp(\log D_t)=D_t,\qquad
\|D_t-D_0\|=t,\qquad \|\log D_t\|=-\log t .
$$
With $g_t=\operatorname{diag}(\sqrt t,1)$ we have $g_t^\dagger g_t=D_t$, $X_t=\operatorname{diag}(\tfrac12\log t,0)$ and $g_t\exp(-X_t)=I$. As $t$ decreases to zero, $g_t$ converges to $D_0$ in norm, while $\|X_t\|$ tends to infinity. For $D_t$ the exact lower form bound on unit vectors is $t$, attained at the first coordinate vector.

**Definitions.** Fix $n\ge1$. Let $\mathcal H_n$ be the real vector space of Hermitian complex $n$ by $n$ matrices, with adjoint $\dagger$ and the operator norm induced by the Euclidean norm on $\mathbb C^n$. Let $\mathcal P_n$ consist of its positive definite matrices, meaning $x^\dagger P x>0$ for every $x\ne0$. Equivalently these are the positive semidefinite invertible matrices. We use the finite-dimensional Hermitian spectral theorem in its usual form. It gives real eigenvalues, an orthonormal eigenbasis and agreement between the real spectrum and the complex spectrum as subsets of $\mathbb C$. The equivalence follows because positive semidefiniteness means every eigenvalue is nonnegative and invertibility excludes zero.

For $B\in\mathcal H_n$, denote the real unital continuous functional calculus by $\Phi_B$. The calculus is unique among continuous unital real-algebra homomorphisms sending the coordinate to the matrix. The properties used here are that $\Phi_B$ is an isometric real-algebra homomorphism from continuous real functions on $\sigma(B)$, it has Hermitian values, and it sends $s\mapsto s$ to $B$. The spectrum of $\Phi_B(f)$ is $f(\sigma(B))$. For $P\in\mathcal P_n$ set $\log P=\Phi_P(\log|_{\sigma(P)})$, using the ordinary real logarithm on positive numbers. This is the restriction of Mathlib's definition `CFC.log P = cfc Real.log P` to this domain. Here and below $\exp$ of a matrix is the ordinary power-series exponential, `NormedSpace.exp` in the archive. [Chapter 14 calculus](https://li-hongmin.github.io/amazing-riemann-hypothesis/chapters/14-masullos-trace-formula-route.html#continuous-functional-calculus-and-the-positive-square-root) · [Pinned definition and exponential comparison](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/ContinuousFunctionalCalculus/ExpLog/Basic.lean#L68-L124)

**Lemma (one spectral interval on a neighborhood).** For every $P_0\in\mathcal P_n$ there are $0<a<b$ and $r>0$ such that every $B\in\mathcal H_n$ with $\|B-P_0\|<r$ is in $\mathcal P_n$ and has $\sigma(B)\subset[a,b]$. In particular $\mathcal P_n$ is open in $\mathcal H_n$.

**Proof.** Let $m=\min\sigma(P_0)>0$ and $M=\|P_0\|$. The lower form bound $x^\dagger P_0x\ge m\|x\|^2$ follows in an orthonormal eigenbasis of $P_0$. By Cauchy–Schwarz, $|x^\dagger(B-P_0)x|\le\|B-P_0\|\|x\|^2$. Take $r=a=m/2$ and $b=M+m/2$. In this ball the form of $B$ is at least $a\|x\|^2$ and $\|B\|\le b$. Evaluating the form on a unit eigenvector of $B$ gives the lower bound on its eigenvalue, and the norm gives the upper bound. The argument applies even when the eigenspaces of $P_0$ and $B$ differ. [Expository]

**Theorem (continuity and the two inverse identities).** On these spaces $\log:\mathcal P_n\to\mathcal H_n$ is norm continuous. For every $A\in\mathcal H_n$, $\exp A\in\mathcal P_n$ and $\log(\exp A)=A$. For every $P\in\mathcal P_n$, $\exp(\log P)=P$. In fact, for any $0<a\le b$ and all $B,C\in\mathcal H_n$ whose spectra lie in $[a,b]$,
$$
\|\log B-\log C\|\le\frac{1}{a}\|B-C\|.
$$

**Proof of continuity.** Fix a common interval $[a,b]$ as in the theorem and write $q=1-a/b<1$. For $s\in[a,b]$, integration of the geometric series on $[0,1-s/b]$ gives
$$
\log s=\log b-\sum_{j=1}^\infty\frac{(1-s/b)^j}{j}.
$$
Integration is justified by uniform geometric convergence on $[0,q]$. Let $p_N$ be the polynomial obtained by stopping at $j=N$. Uniformly on $[a,b]$, the error is at most $q^{N+1}/((N+1)(1-q))$. Since $\Phi_B$ agrees with polynomial evaluation, isometry on the spectrum gives
$$
\|\log B-p_N(B)\|\le\sup_{s\in[a,b]}|\log s-p_N(s)|.
$$
This bound is uniform in the matrix. Each $p_N(B)$ is norm continuous by continuity of addition and multiplication. Thus on the set of matrices with spectrum in $[a,b]$ the actual $\log$ is a uniform limit of continuous maps. The neighborhood lemma puts every $P_0$ inside such a set with a Hermitian ball around it.

For the quantitative bound, let $U=I-B/b$ and $V=I-C/b$. Isometry gives $\|U\|,\|V\|\le q$. For $j\ge1$ the ordered telescoping identity is
$$
U^j-V^j=\sum_{k=0}^{j-1}U^k(U-V)V^{j-1-k}.
$$
The consecutive terms cancel after distribution, so the identity also holds for noncommuting $U,V$. Dividing the bound $j q^{j-1}\|U-V\|$ by $j$ and summing gives
$$
\|p_N(B)-p_N(C)\|
\le\frac{\|B-C\|}{b}\sum_{j=1}^N q^{j-1}
\le\frac{\|B-C\|}{a}.
$$
Here the $j=1$ factor is $1$ even when $q=0$. Passing to the limits gives the stated estimate. A scalar mean value bound for corresponding eigenvalues alone would miss the rotating projections in Example 1. [Expository]

**Proof of the inverse identities.** For $A\in\mathcal H_n$, the exponential series converges uniformly as a scalar series on its compact spectrum. By isometry and agreement on polynomials, $\exp A=\Phi_A(\exp|_{\sigma(A)})$. The real spectrum of this value is $\exp(\sigma(A))$ by the spectral mapping property of the existing calculus, so $\exp A$ is positive definite. For a continuous real $f$ on $\sigma(B)$ and continuous real $h$ on $f(\sigma(B))$, calculus composition gives $\Phi_{\Phi_B(f)}(h)=\Phi_B(h\circ f)$. Indeed the map on the right is a continuous unital real-algebra homomorphism on functions of the image spectrum, sending the coordinate to $\Phi_B(f)$. Uniqueness identifies it with the map on the left. Apply this first to $f=\exp$, $h=\log$, where the exponential image lies in $(0,\infty)$. The scalar composition is the coordinate, giving $\log(\exp A)=A$. For $P\in\mathcal P_n$ use $f=\log$, $h=\exp$ and the exponential comparison on the Hermitian $\log P$. The scalar composition is again the coordinate on $\sigma(P)\subset(0,\infty)$, giving $\exp(\log P)=P$. On a norm ball the exponential series also converges uniformly as a matrix series, since its norm terms are bounded by $R^j/j!$ on $\|A\|\le R$. Thus the two maps are inverse homeomorphisms. [Expository]

**Returning to the original polar coordinates.** On $\mathrm{GL}_n(\mathbb C)$, with the matrix subspace topology, the Gram map $G(g)=g^\dagger g$ is norm continuous. For instance,
$$
\|G(g)-G(h)\|\le(\|g\|+\|h\|)\|g-h\|
$$
by adding and subtracting $g^\dagger h$, using submultiplicativity and the isometry of adjoint. Since $x^\dagger G(g)x=\|gx\|^2>0$ when $x\ne0$, $G$ maps into $\mathcal P_n$. The compositions
$$
X(g)=\tfrac12\log G(g),\qquad S(g)=\exp X(g),\qquad k(g)=g\exp(-X(g))
$$
are continuous. The inverse identities give $\exp(2X)=G(g)$ and $S^2=G(g)$ by the exponential law for a matrix commuting with itself. The same law for $X$ and $-X$ gives $S^{-1}=\exp(-X)$. The law follows by multiplying the absolutely convergent power series and grouping terms by total degree. Since $\exp(-X)$ is Hermitian, $k^\dagger k=\exp(-X)G(g)\exp(-X)=I$. Thus $g=k\exp X$, and $S$ is the positive square root from Chapter 14. If $g=k'\exp Y$ with $k'$ unitary and $Y$ Hermitian, then $G(g)=\exp(2Y)$. Applying $\log$ gives $2Y=\log G(g)=2X$ and hence $k'=k$.

Now let $J=J^\dagger=J^{-1}$ be the diagonal matrix of signs $J_m(\varepsilon)$ and impose $g^\dagger Jg=J$. Then $Jg^\dagger J$ is a left inverse of $g$, hence also its inverse in finite dimensions, and $gJg^\dagger=J$. Writing $P=G(g)$ gives $JPJ=(Jg^\dagger J)(JgJ)=g^{-1}(g^\dagger)^{-1}=P^{-1}$. Conjugating the exponential series gives
$$
\exp(2JXJ)=JPJ=P^{-1}=\exp(-2X).
$$
Both arguments are Hermitian. Applying $\log$ gives $JXJ=-X$. Thus $X^\dagger J+JX=0$ and $XJ=-JX$, exactly `inP ε X`. Conversely the two equations in `inP` imply $(X^\dagger-X)J=0$, and $J$ is invertible. The exponential series gives $J\exp X J=\exp(-X)$, so $S^\dagger JS=J$ and $k=gS^{-1}$ also preserves $J$. Unitarity of $k$ then gives $kJ=Jk$, exactly `Kset ε` together with unitarity. The continuous map $X$ is the restriction of `polarLog` to the set `inUJ ε`. Continuity into `inP ε` and `Kset ε` uses their induced topologies. The scoped matrix norm in the proof is the $\ell^2$ operator norm. The matrix entry and other finite-dimensional norm topologies agree with it.

**Remarks on the pinned production and its consumers.**

- [Lean, read] Frédéric Dupuis's `ExpLog/Basic.lean:52–89,119–183` uses the same calculus. It moves the power series through the continuous calculus homomorphism and evaluates the series pointwise to identify the exponentials. The inverse lemmas use `cfc_comp'`, the scalar identities and `cfc_id`. For continuity, the formal domain is the set of self-adjoint *units*, including matrices with negative eigenvalues. The scalar `Real.log` is continuous on the complement of zero, an open set containing each unit's real spectrum. The call to `ContinuousOn.cfc_of_mem_nhdsSet` uses upper hemicontinuity of the spectrum to put each nearby spectrum in a common compact neighborhood inside that open set. On a fixed compact set, continuity follows by uniform approximation from constants, the coordinate and its adjoint, using isometry to transport uniform function error to norm error. Here the Hermitian form gives the interval explicitly and the log series supplies the approximating polynomials. [Logarithm production](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/ContinuousFunctionalCalculus/ExpLog/Basic.lean#L112-L183) · [Jireh Loreaux's continuity proof](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Continuity.lean#L193-L367)
- [Lean, read] In Levent Alpöge and Claude's A2, `IndefiniteUnitaryPreservesForm.lean:31–36` applies `CFC.log_exp` to both sides to prove `exp_injective_hermitian`. Its `exp_log_of_pos_spectrum` at lines 76–84 uses the same composition proof with a positive-spectrum premise. At lines 102–130 the input of that lemma is the Gram matrix and its output is `exp_polarLog_double`. Lines 140–185 use Hermitian exponential injectivity for the signature relation. Lines 187–269 recover the compact factor and its uniqueness. At lines 271–285 the scalar $1/2$ times the composition with the Gram map supplies the continuity field of `Polar`. The modular-character proof calls the factorization field in `ModularCharacterEqOneOnExpHermitian.lean:103–116`. The analytic-orbit proof uses the same two inverse identities through `polar_exp_inj` and `polar_exp_log` in `AnalyticVectors/PolarJmConjTranspose.lean:40–42,77–85`. Its `polar_UJ` at lines 214–216 recovers the factors with the same $X(g)$. In the parallel formal-degree chart, `FormalDegree/PolarBasic.lean:43–51,62–97` uses the same Gram logarithm under the name `PolarDecomposition.polar_L`. Its entries supply the noncompact coordinates of `polarInv`, and the matrix $g\exp(-X(g))$ supplies the compact component through the inducing matrix embedding. [Book source record](https://li-hongmin.github.io/amazing-riemann-hypothesis/sources/SOURCES.html#chapter-9-positive-invertible-matrix-logarithm)
- [Expository] The positive logarithm here is the classical principal logarithm on positive definite matrices. Its Hermitian spectrum lies on the real axis, inside the principal strip. Higham's treatment gives the strip criterion, the series near the identity and the two inverse rules. The formulas in the examples and the common interval estimate apply these classical ideas in the norms and domains above. [Nicholas J. Higham, *Functions of Matrices*, Handbook chapter §17.3, pp. 17-5–17-6](https://eprints.maths.manchester.ac.uk/2109/1/fm2_final_njh.pdf)

**Where the hypotheses matter.** At the singular limit in Example 2 any interval containing all the approaching spectra must come arbitrarily close to zero. There is no positive $a$ for the common interval estimate there. The real log is unbounded along these spectra, and the displayed divergence rules out any finite continuous extension of the positive logarithm at $D_0$. Assigning a value to `Real.log 0` in the totalized scalar function cannot change this limit. A singular matrix also cannot be an exponential, since $\exp Y$ has inverse $\exp(-Y)$ for every matrix $Y$. If invertibility is kept and positivity dropped, take the Hermitian unit $-I$. The formal real logarithm agrees with $\log|s|$ at nonzero $s$, so its value there is zero and its exponential is $I$. The proof of $\exp(\log P)=P$ needs positivity at the scalar step. Finally, dropping the Hermitian hypothesis from the other inverse identity gives $A=2\pi i I$, where $\exp A=I$ and $\log(\exp A)=0$. Openness of $\mathcal P_n$ is relative to $\mathcal H_n$: the matrices $I+i\delta I$ for nonzero real $\delta$ approach $I$ in the full matrix norm and leave the Hermitian space. At $n=0$ the matrix algebra and both spaces are singletons, the spectrum is empty and the assertions hold with the unique maps.

**Reading status.** The source labels concern local proof-body reading at A2 SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc` and Mathlib pin `0df444a360eaa60ab8c11dca51a86af692955474`. This section gives a classical textbook proof using the published calculus. Lean kernel replay, compiled `Main` reachability and review of this section are separate verification items. [Book source record](https://li-hongmin.github.io/amazing-riemann-hypothesis/sources/SOURCES.html#chapter-9-positive-invertible-matrix-logarithm)
