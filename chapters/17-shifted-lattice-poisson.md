# Poisson summation on a shifted lattice

*Chapter 17 companion. Living draft.*

## Motivation

A lattice sum with a translating parameter is a periodic function of that parameter. Its Fourier coefficients explain both the average density of the lattice and how translating the sample points affects the oscillatory terms. The periodic ideal-lattice argument uses this identity to sample a smooth window on each residue-class translate. [Periodic ideal-lattice companion](17-periodic-ideal-lattice-sums.md#rapid-remainder-for-a-translated-full-lattice)

## A sheared lattice and a shifted Gaussian

In $\mathbb R^2$ with ordinary area, take $L=B\mathbb Z^2$, where
$$
B=\begin{pmatrix}2&1/2\\0&1\end{pmatrix},
\qquad L=\{(2p+q/2,q):p,q\in\mathbb Z\}.
$$
The two columns have dot product $1$. Their half-open parallelogram has area $2$. A frequency $(u,v)$ pairs integrally with every lattice point exactly when $2u=m$ and $u/2+v=n$ for integers $m,n$. Thus the dual frequencies are $\xi_{m,n}=(m/2,n-m/4)$. The dual basis has determinant $1/2$.

Let $a=(1/2,0)$ and take $g(y)=\exp(-\pi\|y-a\|^2)$. With the forward Fourier sign negative, substitution $z=y-a$ gives
$$
\widehat g(\xi)=e^{-2\pi i\langle\xi,a\rangle}\exp(-\pi\|\xi\|^2).
$$
Here the centered two-dimensional transform is the product of the two standard unit-scale real Gaussian transforms. At $x=a$, the points $y=\ell+a$ sample the Gaussian symmetrically around its centre. On the Fourier side, $\langle \xi_{m,n},a\rangle=m/4$, so the evaluation phase is $i^m$, which cancels the factor $i^{-m}$ in $\widehat g$. The theorem below therefore gives
$$
\sum_{p,q\in\mathbb Z}\exp\!\left(-\pi\big((2p+q/2)^2+q^2\big)\right)
=\frac12\sum_{m,n\in\mathbb Z}
   \exp\!\left(-\pi\big(m^2/4+(n-m/4)^2\big)\right).
$$
The term $m=n=0$ on the right is $1/2$. Equivalently it is the integral of $g$, which is one, divided by the area of the original cell. [Gaussian transform background, Chapter 1 §1.2.2.7](01-statement-and-fidelity.md#1227-from-poisson-summation-to-theta-inversion)

**Two checks on the formula.** Inserting the reciprocal of the dual area would change the factor $1/2$ to $2$. The zero term would become $2$, and the entire positive sum at $x=a$ would be multiplied by $4$. Reversing only the evaluation phase would change the product of phases to $(-1)^m$. Subtracting that result from the correct one gives exactly
$$
\sum_{\substack{m\in\mathbb Z\ \mathrm{odd}\\ n\in\mathbb Z}}
  \exp\!\left(-\pi\big(m^2/4+(n-m/4)^2\big)\right)
\ \ge\ 2e^{-5\pi/16}>0,
$$
where $(m,n)=(1,0),(-1,0)$ give the lower bound. A centered Gaussian would conceal this sign error, since its even transform lets one reindex $\xi\mapsto-\xi$. Here the Gaussian centre is fixed at $a$, and reversing the evaluation phase computes the periodization at $-a$.

## Definitions and theorem

Let $V$ be a real inner product space of finite dimension $d$, with Lebesgue measure $dy$ in orthonormal coordinates. A full lattice $L$ has the form $B\mathbb Z^d$ for a real linear isomorphism $B:\mathbb R^d\to V$. Take $D=B[0,1)^d$ and $v_L=\operatorname{vol}(D)=|\det B|$. The inner product identifies the frequency space with $V$. The dual lattice $L^\vee$ consists of $\xi$ with $\langle\xi,\ell\rangle\in\mathbb Z$ for every $\ell\in L$. We use the dual basis and covolume calculation from Chapter 9. In orthonormal coordinates the frequency map is $m\mapsto B^{-T}m$. Indeed $\langle \xi,Bk\rangle=(B^T\xi)\cdot k$, and the integral test on the standard coordinate vectors gives $B^T\xi\in\mathbb Z^d$. This parametrizes the torus characters by the coordinate frequencies $m$. [Euclidean lattice duality and transference](09-euclidean-lattice-transference.md)

Write $e(s)=\exp(2\pi i s)$ and use the forward transform
$$
\widehat f(\xi)=\int_V f(y)e(-\langle\xi,y\rangle)\,dy .
$$
This is the convention of the archive's $\mathcal F$, expanded by <code>Real.fourier_eq'</code> with <code>volume</code>. A Schwartz function is smooth and all its derivatives, including the function itself, decay faster than any inverse power in orthonormal coordinates. [Fourier convention in Mathlib](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Fourier/FourierTransform.html#Real.fourier_eq%27)

<a id="shifted-poisson-theorem"></a>

**Theorem (shifted lattice Poisson summation).** For every such $V,L$, every Schwartz $f:V\to\mathbb C$ and every $x\in V$,
$$
\sum_{\ell\in L} f(\ell+x)
=\frac{1}{v_L}\sum_{\xi\in L^\vee}\widehat f(\xi)e(\langle\xi,x\rangle).
$$
The left series is absolutely convergent uniformly on every compact set of shifts in the sense that the sum of the termwise suprema of the absolute values is finite there. The series on the right has that property on all of $V$. In dimension zero, the two lattices consist of $0$ and the measure of the single point is $1$, so the statement is $f(0)=f(0)$.

The proof in positive dimension uses the following more general hypotheses. Assume $f$ is continuous and, for one $b>d$, both $f(y)$ and $\widehat f(y)$ are $O(\|y\|^{-b})$ at infinity. The first bound makes $f$ integrable, as shown below. These are the hypotheses of <code>Formalism.H.PoissonDecay</code> in <code>Statement.lean:42–52</code>. The Schwartz specialization is <code>PoissonSchwartz</code> at lines 56–62. [Pinned declaration map](../sources/SOURCES.md#ch17-shifted-lattice-poisson-sources)

## Decay and periodization

**Lemma (summable majorants).** If $M$ is a full lattice of dimension $d$ and $b>d$, then $\sum_{u\in M}(1+\|u\|)^{-b}<\infty$. For any continuous $f$ with the preceding decay and any $R\ge0$, there is a summable majorant for $|f(\ell+x)|$ over $\ell\in L$, uniform in $\|x\|\le R$.

**Proof.** In a basis of $M$, the inverse basis map bounds the maximum coordinate of a point with $\|u\|\le T$ by $cT$ for some fixed $c>0$. There are at most $(2\lfloor cT\rfloor+1)^d$ possible integer tuples. The points of norm less than one form a finite set. For $j\ge0$, the shell $2^j\le\|u\|<2^{j+1}$ contributes at most a constant times $2^{j(d-b)}$, which sums geometrically. Any function on $V$ with this decay at infinity has absolutely summable values on $M$, since the finitely many values inside the exceptional ball can be added separately.

For continuous $f$, the bound at infinity can be extended to $|f(y)|\le C(1+\|y\|)^{-b}$ on all of $V$. Outside a ball of radius at least one, use $1+\|y\|\le2\|y\|$. On the ball, increase $C$ using the maximum of the continuous function $|f(y)|(1+\|y\|)^b$. Lebesgue measure of a ball of radius $T$ grows as $T^d$, so the same dyadic estimate with volume in place of lattice cardinality gives $f\in L^1(V)$. Finally,
$$
1+\|\ell\|\le (1+\|\ell+x\|)(1+R)
\qquad (\|x\|\le R)
$$
follows by the triangle inequality. Therefore $|f(\ell+x)|\le C(1+R)^b(1+\|\ell\|)^{-b}$. $\square$

**Lemma (periodization).** The function $P(x)=\sum_{\ell\in L}f(\ell+x)$ is continuous and $L$-periodic.

**Proof.** The majorant gives uniform absolute convergence on each closed ball. On its interior the sum is continuous as a uniform limit of finite continuous sums, and every point lies in such an interior. For $\ell_0\in L$, the bijection $\ell\mapsto\ell+\ell_0$ preserves the sum by absolute convergence, giving $P(x+\ell_0)=P(x)$. Hence $P$ descends to a continuous function on $V/L$. $\square$

## Unfolding a Fourier coefficient

The basis-coordinate integral and its covolume factor are proved in the coordinate integration companion, which follows the exact restricted-measure and torus coefficient rewrites. [Fundamental domains and covolume integration](17-fundamental-domains-and-covolume-integration.md)

On $V/L$, use probability Haar measure, represented by $dy/v_L$ on $D$. In coordinates $y=Bt$ this is ordinary probability volume on the unit cube with opposite faces identified. The character $\chi_\xi(y)=e(\langle \xi,y\rangle)$ descends to $V/L$ precisely when $\xi\in L^\vee$. Its conjugate appears in the coefficient $c_\xi$.

**Lemma (unfolding).** For $\xi\in L^\vee$,
$$
c_\xi=\frac{1}{v_L}\int_D P(y)e(-\langle\xi,y\rangle)\,dy
=\frac{\widehat f(\xi)}{v_L}.
$$

**Proof.** Put $h(y)=f(y)e(-\langle\xi,y\rangle)$. The exponential is invariant under each lattice translation because $\langle\xi,\ell\rangle$ is integral. It has modulus one, so $h\in L^1(V)$ and $P(y)e(-\langle\xi,y\rangle)=\sum_{\ell\in L}h(y+\ell)$. The translates $D+\ell$ tile $V$. In coordinates $B^{-1}y$, take integer parts to obtain the unique representative in $[0,1)^d$. Translation preserves volume, hence
$$
\sum_{\ell\in L}\int_D |h(y+\ell)|\,dy
=\sum_{\ell\in L}\int_{D+\ell}|h(z)|\,dz
=\int_V |f(z)|\,dz <\infty .
$$
This finite absolute integral permits the exchange even for complex $f$. Applying the same changes of variables to the integrals of $h$ gives
$$
\int_D P(y)e(-\langle\xi,y\rangle)\,dy
=\sum_{\ell\in L}\int_{D+\ell} h(z)\,dz
=\int_V h(z)\,dz=\widehat f(\xi).
$$
The absolute-integral argument also works for a measurable fundamental domain whose translates partition up to null sets. The division by $v_L$ comes from normalizing the original cell in the coefficient integral. The dual lattice indexes the characters. In particular $c_0$ is the average of $P$ and equals $\int_V f\,dy/v_L$. $\square$

## Reconstruction at every shift

**Proof of the theorem.** On the unit torus the coordinates $t=B^{-1}y$ turn $\chi_{B^{-T}m}(y)$ into $e(m\cdot t)$. The integral on the cube of $e((m-k)\cdot t)$ is the product of one-coordinate integrals. It is one for $m=k$ and zero otherwise. These characters are complete in $L^2$ because their finite linear combinations form a conjugation-closed algebra with constants and separate points of the torus. Stone–Weierstrass gives uniform density in continuous functions, which are dense in $L^2$ for this finite regular measure. This is the torus version of the Hilbert expansion used in Chapter 1. [The Hilbert expansion in Chapter 1](01-statement-and-fidelity.md#1228-hilbert-expansion-and-the-norm-behind-poisson-summation)

By the decay lemma on $L^\vee$, $\sum_\xi|c_\xi|<\infty$. The series $\sum_\xi c_\xi\chi_\xi$ therefore converges uniformly and absolutely on the torus, since $|\chi_\xi|=1$, and its sum $S$ is continuous. Uniform convergence for the cube partial sums in $m$ also gives $L^2$ convergence because the measure is a probability. The Hilbert expansion in those same increasing cubes converges in $L^2$ to $P$, so $S=P$ almost everywhere. Every nonempty torus open set has positive probability measure, as can be seen from a small Euclidean box in a coordinate chart. If the continuous difference $P-S$ were nonzero at a point, its modulus would be bounded away from zero on such an open set, contradicting the $L^2$ equality. Thus $P=S$ at every point. Evaluating at $x$ gives the stated formula with the positive phase.

For Schwartz $f$, one can obtain the two decay bounds by integration by parts. Choose an integer $k$ with $2k>d$ and write $\Delta$ for the Euclidean Laplacian. Then $(1+4\pi^2\|\xi\|^2)^k\widehat f(\xi)=\widehat{(1-\Delta)^k f}(\xi)$. All the derivatives in this identity are integrable by rapid decay, and in each coordinate the boundary terms vanish by the same decay. The right side is bounded by $\|(1-\Delta)^k f\|_1$. This gives order $2k$ for both $f$ and $\widehat f$. The archive uses the Schwartz Fourier map for these estimates and takes $b=d+1$. $\square$

The Schwartz Fourier companion proves the weighted estimates for every output derivative, follows the continuous linear map in Mathlib, and identifies the integral transform with the coercion used here. [Schwartz seminorms and the Fourier transform](17-schwartz-fourier-seminorms.md)

**Why the shift has a positive sign.** Fourier coefficients test against the conjugate character and the series evaluates against the character itself. The same sign follows independently from a change of variables. If $f_x(y)=f(y+x)$, substituting $z=y+x$ in its forward transform gives $\widehat{f_x}(\xi)=e(\langle\xi,x\rangle)\widehat f(\xi)$. Moving the centre of a fixed function to $a$ uses $f(y-a)$, which gives the negative factor seen in the Gaussian example.

## From the archive to the ideal-lattice sum

The Alpöge–Claude A2 source is pinned by the joined archive SHA-256 <code>9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc</code>. The following locations are under <code>lean/src/Formalism/LatticeTheta/</code>. [Archive release, p. 1 n. 1](https://alpo.ge/riemann.pdf) · [Pinned declaration map](../sources/SOURCES.md#ch17-shifted-lattice-poisson-sources)

| Role | Production body and what it provides |
| --- | --- |
| Restrict decay to a lattice | <code>LatticeThetaProofs/LatticeSummableDecay.lean:9–22</code>, <code>lattice_summable_decay</code> [Lean, read]. The lattice rank equals the real dimension, and the inclusion takes the cofinite filter to the ambient cocompact filter. This makes the bound eventual on the lattice. |
| Periodize | <code>LatticeThetaProofs/Periodization.lean:14–98,103–136</code>, <code>poisson_periodization</code> and its three helpers [Lean, read]. A global bound and a bounded-shift estimate give integrability, summability at every shift, continuity on balls and invariance by reindexing. |
| Unfold | <code>LatticeThetaProofs/UnfoldCoeff.lean:13–68</code>, <code>unfoldCoeff_char_periodic</code>, <code>unfoldCoeff_main</code> and <code>unfolding_fourier_coefficient</code> [Lean, read]. The sum of the integrals of the norms is finite before <code>integral_tsum</code>. The resulting integral is identified using <code>Real.fourier_eq'</code>. |
| Reconstruct | <code>LatticeThetaProofs/LatticeFourierSeries.lean:29–86</code>, <code>lattice_fourier_series</code> [Lean, read] in Chapter 9. The interface takes continuous periodic $G$, a fundamental domain of the original lattice and summability of the unnormalized coefficient integrals. It divides by primal covolume, uses <code>dualEquiv</code> to move the indices and gives <code>HasSum</code> at every $x$. |
| Assemble | <code>LatticeThetaProofs/Assembly.lean:13–53</code>, <code>poissonDecay_of</code> and <code>poissonSchwartz_of</code> [Lean, read]. First install the full dual lattice and use the unit absolute value of the phase for summability. Then unfold the coefficients on a chosen fundamental domain and invoke reconstruction. The last step uses the original summability to give <code>HasSum</code> for the primal family. The Schwartz wrapper supplies the common decay order $d+1$. |
| Export | <code>ThetaShiftInversion.lean:63–66</code>, <code>Formalism.H.poissonDecay</code> and <code>Formalism.H.poissonSchwartz</code> [Lean, read]. The wrappers connect the concrete producers to the assembly. Schwartz decay is supplied by <code>schwartz_decay_gaussian</code> in <code>LatticeThetaProofs/GaussSchwartz.lean:62–66</code> [Lean, read], via the Schwartz Fourier coercion. |

**The Chapter 17 call.** In <code>lean/src/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ZlatticeTsumDilateSubIntegralLeRapid.lean:40–53</code>, <code>latticeSum_dilate_sub_integral_le</code> makes the dilated compactly supported window $G(y)=f(ty)$ into a Schwartz map. Line 46 passes this $G$, the same $L$ and the same $x_0$ to <code>poissonSchwartz</code>. The two outputs give dual summability and the primal <code>HasSum</code> needed at line 48 to separate the zero term. The original cell volume and positive shift phase in this chapter are exactly the ones used at that call. The rapid estimate and Haar transport remain in the periodic ideal-lattice companion. Its common $\kappa$ is transported across class representatives by the existing argument. [Rapid remainder](17-periodic-ideal-lattice-sums.md#rapid-remainder-for-a-translated-full-lattice) · [The same coefficient in the class transport](17-periodic-ideal-lattice-sums.md#notes-on-the-hypotheses-and-the-source)

**Reading boundary.** Chapter 9 supplies the previously read dual lattice, covolume and Fourier-series bodies. Chapter 2 gives the trace-pairing special case through a separate archive path. The present reading checks the local <code>Formalism.H</code> chain and its interfaces. Deeper Fourier and measure-theoretic implementations retain their named [Lean] status. Independent mathematical review, Lean kernel replay and reachability from Main are [Open]. [Trace-pairing special case](02-functional-equations-and-primitive-characters.md#adelic-poisson)
