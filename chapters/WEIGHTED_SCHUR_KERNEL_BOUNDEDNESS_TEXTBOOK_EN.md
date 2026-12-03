# Weighted Schur test for integral kernels on $L^2$

<a id="weighted-schur-kernel-boundedness"></a>

## Motivation

A measurable kernel gives a candidate integral for each output coordinate. To obtain an operator on $L^2$, we need an absolutely convergent integral almost everywhere, a measurable output in $L^2$, and an answer that depends only on the class of the input. The row bound controls one Cauchy–Schwarz factor in each output coordinate. The column bound makes the other factor finite almost everywhere and controls its contribution to the output norm.

The finite unweighted estimate in the Herglotz argument provides a first reading of row and column control. It bounds a finite quadratic form with absolute row and column sums. Here the two weights can differ, the source and target can be different measure spaces, and the output integral has to be constructed. [Finite Schur estimate in Chapter 9](09-herglotz-lattice-samples.md#the-full-space-upper-bound)

## Two kernels to calculate by hand

**A positive kernel of rank one.** On $X=Y=(0,1)$ with Lebesgue measure, take $u(x)=x$, $v(y)=1+y$ and $k(x,y)=u(x)v(y)$. With $p=u$ and $q=v$, the row and column integrals are
$$
 \int_0^1 k(x,y)q(y)\,dy=\tfrac73 p(x),
 \qquad
 \int_0^1 k(x,y)p(x)\,dx=\tfrac13 q(y).
$$
Indeed $\int_0^1 (1+y)^2\,dy=7/3$ and $\int_0^1 x^2\,dx=1/3$. Ordinary Cauchy–Schwarz gives existence of $\int vf$ and the estimate $\|u\int vf\|_2\le\|u\|_2\|v\|_2\|f\|_2$. Taking $f=v/\|v\|_2$ gives equality. The norm is $\sqrt{7}/3$, exactly the geometric mean of the two weighted constants. With unit weights the row integral is $3x/2$ and the column integral is $(1+y)/2$, so the best unweighted constants are $3/2$ and $1$. Their geometric mean is larger than the exact norm.

**Interval convolution.** On the real line let $h(t)=\tfrac12\mathbf1_{[-1,1]}(t)$ and $k(x,y)=h(x-y)$. Both unweighted integrals equal $\|h\|_1=1$ by translation invariance and reflection. The test below gives $\|T\|\le1$. For $R>1$ let $f_R=(2R)^{-1/2}\mathbf1_{[-R,R]}$. Then $\|f_R\|_2=1$ and
$$
 Tf_R(x)=\frac{\lvert[x-1,x+1]\cap[-R,R]\rvert}{2\sqrt{2R}} .
$$
Here the bars denote interval length. In units of $(2R)^{-1/2}$ the output equals $1$ on $[-R+1,R-1]$, vanishes outside $[-R-1,R+1]$, and falls linearly from $1$ to $0$ as one moves outward along each end interval of length $2$. Each ramp contributes $\int_0^2(1-t/2)^2\,dt=2/3$ to the integral of the square in these units. Thus
$$
 \|Tf_R\|_2^2=\frac{2R-2+4/3}{2R}=1-\frac{1}{3R}\longrightarrow 1.
$$
The operator norm is exactly $1$. The constant weights here are admissible even though they have infinite $L^2$ norm.

## Definitions and hypotheses

Let $(X,\mathcal A,\mu)$ and $(Y,\mathcal B,\nu)$ be $\sigma$-finite measure spaces. Let $k:X\times Y\to\mathbb C$ be measurable for $\mathcal A\otimes\mathcal B$. Let $p$ and $q$ be measurable nonnegative extended-real functions on $X$ and $Y$, respectively, with $0<p<\infty$ $\mu$-almost everywhere and $0<q<\infty$ $\nu$-almost everywhere. Write $w(x,y)=|k(x,y)|$. The **weighted row and column bounds** with finite constants $A,B\ge0$ are
$$
 \int_Y w(x,y)q(y)\,d\nu(y)\le A p(x)\quad(\mu\text{-a.e. }x),
 \qquad
 \int_X w(x,y)p(x)\,d\mu(x)\le B q(y)\quad(\nu\text{-a.e. }y).
$$
We may first redefine each weight to be $1$ on its measurable exceptional set. Changes on the integrated side leave each nonnegative section integral unchanged, and changes on the other side affect only a null set in the corresponding almost-everywhere bound. We use the resulting positive finite versions below. If $L^2$ is presented using the completed measure, choose representatives measurable for the original sigma algebra. For complex-valued functions such a version exists by approximating with simple functions, replacing their level sets modulo null sets, and setting the limit to zero where the modified sequence fails to converge.

## Lemma (weighted Schur test)

Under the weighted row and column bounds there is a unique continuous complex linear map $T:L^2(Y,\nu)\to L^2(X,\mu)$ such that for each measurable representative $f$ of an input class an output representative satisfies
$$
 (T[f])(x)=\int_Y k(x,y)f(y)\,d\nu(y)
 \qquad\text{for }\mu\text{-almost every }x.
$$
The section integral is absolutely convergent almost everywhere, and $\|T\|_{2\to2}\le\sqrt{AB}$. The modulus kernel $w$ obeys the same estimate. [Paper] [Weighted real-line precedent, Heil, Exercise 8.3.7, p. 366](https://people.math.gatech.edu/~heil/metricnote/chap8.pdf#page=12)

## Proof

**Zero constants.** If $A=0$, the nonnegative function $w(x,\cdot)q$ has integral zero for almost every $x$. Positivity of $q$ gives $w(x,\cdot)=0$ almost everywhere on each such row. If $B=0$, use positivity of $p$ to obtain zero almost everywhere on almost every column. Tonelli applied to $w$ then gives zero product integral and hence zero almost everywhere on almost every row. In either case the input integrals are absolutely convergent with value zero on one common conull set for all inputs. The zero map has the required properties. Now take $A,B>0$.

**The column bound gives a finite square integral.** Fix a measurable representative $f$ with finite $L^2$ norm. Set
$$
 R(x)=\int_Y w(x,y)q(y)\,d\nu(y),\qquad
 D_f(x)=\int_Y w(x,y)\frac{|f(y)|^2}{q(y)}\,d\nu(y).
$$
These are measurable nonnegative section integrals, possibly infinite. Tonelli applies to the jointly measurable nonnegative function $p(x)w(x,y)|f(y)|^2/q(y)$. With the convention $0\cdot\infty=0$ in this nonnegative calculation,
$$
 \begin{aligned}
 \int_X p(x)D_f(x)\,d\mu(x)
 &=\int_Y \frac{|f(y)|^2}{q(y)}
            \left(\int_X w(x,y)p(x)\,d\mu(x)\right)d\nu(y)\\
 &\le B\int_Y |f(y)|^2\,d\nu(y)<\infty .
 \end{aligned}
$$
The exchange uses only nonnegative integrands. Values on the exceptional column set contribute zero to the integral. Finiteness and $p>0$ give $D_f<\infty$ almost everywhere. The row hypothesis gives $R(x)\le Ap(x)<\infty$ almost everywhere.

**Absolute convergence and measurability.** On the intersection of those good row sets, the squared integrals of $\sqrt{w(x,\cdot)q}$ and $\sqrt{w(x,\cdot)/q}\,|f|$ are $R(x)$ and $D_f(x)$. Their product is $w(x,\cdot)|f|$. Cauchy–Schwarz gives
$$
 M_f(x)^2\le R(x)D_f(x)\le A p(x)D_f(x),
 \qquad
 M_f(x)=\int_Y w(x,y)|f(y)|\,d\nu(y).
$$
The extended function $M_f$ is measurable by the nonnegative section theorem. On $\{M_f<\infty\}$, each of the positive and negative parts of the real and imaginary components of $kf$ has a finite section integral bounded by $M_f$. Each part has a measurable section integral. Subtract the two finite pairs there and assign zero elsewhere to obtain a measurable complex function $F_f$.

**Classes and linearity.** If $f=g$ $\nu$-almost everywhere, then for every $x$ the section integrands agree off the same input null set. The integrals agree on the intersection of the respective conull sets of integrability. For inputs $f,g$ and complex numbers $\alpha,\beta$, intersect their conull sets with that for $\alpha f+\beta g$ and apply ordinary integral linearity there. Thus $F_{\alpha f+\beta g}=\alpha F_f+\beta F_g$ almost everywhere. A jointly measurable change of $k$ on a product null set also preserves the bounds and the output classes. Tonelli on the indicator of that set gives null sections on almost every row and almost every column.

**The norm bound and the operator.** On the good rows $|F_f|\le M_f$. Integrating the square estimate gives
$$
 \int_X |F_f(x)|^2\,d\mu(x)\le A\int_X p(x)D_f(x)\,d\mu(x)
 \le AB\|f\|_2^2.
$$
The same bound holds for $M_f$ after assigning zero on its infinite set. We can now set $T[f]=[F_f]$ in $L^2(X,\mu)$. The class and linearity arguments give a complex linear map. The estimate on differences gives continuity and the operator norm bound. The integral determines the output class for every input, giving uniqueness. A zero measure on either side causes no difficulty, since every output class is zero when $\mu=0$ and every section integral is zero when $\nu=0$.

**Truncations and extension.** Choose increasing measurable finite-measure exhaustions $X_n\uparrow X$ and $Y_n\uparrow Y$ by taking finite unions of a $\sigma$-finite cover. Put $f_n=f\mathbf1_{Y_n\cap\{|f|\le n\}}$. These bounded inputs supported on sets of finite measure approximate $f$ in $L^2$ by dominated convergence applied to $|f-f_n|^2$. For every row with $M_f(x)<\infty$, the section integrals for $f_n$ converge to that for $f$ by domination by $w(x,\cdot)|f|$. The norm bound gives $\|T[f_n]-T[f]\|_2\le\sqrt{AB}\|f_n-f\|_2$. Thus restriction to bounded inputs supported on sets of finite measure has a unique bounded extension, which is the integral operator constructed here. Equivalently, the estimate makes the images of any approximating sequence Cauchy in the complete target and makes their limit independent of the sequence.

Put $k_n=k\mathbf1_{X_n\times Y_n}\mathbf1_{\{w\le n\}}$ to truncate the kernel. The same row and column bounds hold since $|k_n|\le w$, and $k_n\to k$ pointwise. For a fixed $f$, the section integrals converge on a common conull set by domination by $w(x,\cdot)|f|$. Since $|k_n-k|\le w$, the difference of the integrals is bounded by $M_f(x)$. Dominated convergence on $X$ with majorant $M_f^2$ gives $\|T_{k_n}[f]-T[f]\|_2\to0$. This is strong operator convergence. [Expository]

## Remarks on boundedness and the trace ideals

**Noncompactness of the interval convolution.** Take $R=2$ and translate $f_2$ by $8j$ for positive integers $j$. Translation invariance gives the corresponding translates of $Tf_2$. The output supports $[8j-3,8j+3]$ are disjoint, and each output has squared norm $5/6$. Distinct images have squared distance $5/3$. Since the input sequence lies in the unit ball and the images have no convergent subsequence, $T$ is noncompact. For $X_n=Y_n=[-n,n]$, a translate of $f_2$ supported outside $Y_n$ is killed by $T_{k_n}$ while its full output has norm $\sqrt{5/6}$. In particular the strong convergence just proved fails to be convergence in operator norm in this example.

**What the ideal conditions measure.** Boundedness controls image norms on the unit ball. Compactness requires that the image of the unit ball have compact closure. The Hilbert–Schmidt condition is $\sum_j\|Te_j\|^2<\infty$ in an orthonormal basis of the source, with the sum understood as the supremum of finite subsums when the basis is uncountable. For a compact operator this is square summability of its singular values. Trace class requires summability of those singular values. For an operator from a Hilbert space to itself the trace-class condition gives the absolutely convergent trace diagonal. The established inclusions give
$$
 \text{trace class}\ \subseteq\ \text{Hilbert–Schmidt}\ \subseteq\
 \text{compact}\ \subseteq\ \text{bounded}.
$$
The interval convolution excludes both ideal conclusions from the Schur hypotheses. The positive rank-one kernel belongs to both ideals and has a single nonzero singular value $\sqrt7/3$. [Chapter 14 trace-ideal inputs](14-masullos-trace-formula-route.md#hilbert-schmidt-products-and-cyclic-traces)

For the other strict inclusions, use counting measure on the positive integers and the kernel $k(m,n)=a_n\mathbf1_{\{m=n\}}$. For either $a_n=n^{-1/2}$ or $a_n=n^{-1}$ the constant weights give $A=B=1$. Finite diagonal truncations converge in operator norm since the error norm is $\sup_{n>N}a_n\to0$, so both operators are compact and positive. In the existing positive compact spectral theorem the diagonal entries are the positive eigenvalues with multiplicity, and here they are also the singular values. For $a_n=n^{-1/2}$ the square sum is harmonic and diverges. For $a_n=n^{-1}$ the square sum converges and the trace sum diverges. [Positive compact spectral decomposition](14-masullos-trace-formula-route.md#the-spectral-decomposition-of-a-positive-compact-operator)

**Role of the hypotheses.** For row control alone, take $X$ to be the positive integers with counting measure, $Y$ a singleton of mass one, $k(n,1)=1$ and unit weights. The output of the unit input is the constant sequence $1$, outside $\ell^2$. Transposing gives column control alone, and the input $f(n)=1/n\in\ell^2$ has a divergent section integral. To see why positivity almost everywhere matters, take two copies of the positive integers, weights that vanish at $1$ and equal $1$ elsewhere, and $k(1,1)=1$ with every other entry zero. Both bounds hold with $A=B=0$, yet the operator has norm $1$.

**Reading the original cut integral.** The existing §14.4.2.9 constructs the reflected kernel vector and supplies the finite-cut Bochner representative. The result in §14.4.2.10 takes already bounded cut operators with the required Bochner representations and supplies their Hilbert–Schmidt square and mixed trace. The original `BandHS` proof passes the two representations to `kp`. Those formulas use their own continuity, cut and square-control hypotheses. The scalar Schur theorem gives a boundedness criterion for a measurable kernel with two weighted bounds. [Kernel vectors and truncated convolution](14-masullos-trace-formula-route.md#14429-kernel-vectors-and-truncated-convolution) · [Hilbert–Schmidt norms and mixed traces](14-masullos-trace-formula-route.md#144210-hilbertschmidt-norms-and-mixed-traces-of-truncated-integral-operators)

[Paper] Schur's discrete criterion supplies the historical antecedent. [Expository] The general measure-space construction, examples and exceptional-set arguments above are the book's treatment. [Open] The search of pinned Mathlib and A2 found supporting declarations for the component estimates. The general weighted integral-kernel statement has no identified Lean declaration in that search. [Declaration and literature record](../sources/SOURCES.md#chapter-14-weighted-schur-test)
