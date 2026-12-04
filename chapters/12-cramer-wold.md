# The Cramér–Wold theorem

**Chapter 12 · Probability companion to [§12.4](12-galois-representations-and-local-langlands.md#124-lemmas-and-proofs)**

## Motivation

The scalar central limit theorem describes a sum in any fixed direction. A joint limit must also describe how the coordinates move together. For example, the variance of $aX+bY$ contains $2ab\operatorname{Cov}(X,Y)$, which disappears in either coordinate alone. The Cramér–Wold theorem says that the laws in **all** directions determine weak convergence of the joint law. The proof uses the coordinate directions to control escape of mass and the whole family of directions to identify the law. [Real-line tightness](12-real-line-tightness.md#theorem-the-real-line-subsequence-criterion)

## Worked examples

### Correlated Gaussian laws

Let $Z,W$ be independent standard normals and set $\rho_n=1/2+1/(4n)$ for $n\ge1$. Consider the law of
$$
X_n=(Z,\rho_n Z+\sqrt{1-\rho_n^2}\,W).
$$
Both coordinate variances are one, and the covariance is $\rho_n$ because $\mathbb E[ZW]=0$. In direction $t=(a,b)$ the projection is $(a+\rho_n b)Z+b\sqrt{1-\rho_n^2}\,W$. Independence and the real Gaussian transform give
$$
\mathbb E e^{is\langle t,X_n\rangle}
=\exp\left(-\frac{s^2}{2}\big((a+\rho_n b)^2+(1-\rho_n^2)b^2\big)\right).
$$
The projected law is $\mathcal N(0,a^2+2\rho_n ab+b^2)$, using the real-line uniqueness theorem. A centered scalar normal of variance $v\ge0$ has the law of $\sqrt v\,Z$, so convergence of the variances implies weak convergence by bounded convergence on this common realization. Cramér–Wold gives convergence to the law of $(Z,Z/2+\sqrt3\,W/2)$, of covariance
$$
\Sigma=\begin{pmatrix}1&1/2\\1/2&1\end{pmatrix},
\qquad \det\Sigma=3/4.
$$
The sum direction $(1,1)$ has limiting variance $3$. Two independent standard normals would give variance $2$ in that direction. [Real Gaussian kernel](12-characteristic-functions-and-levy-continuity.md#lemma-the-gaussian-kernel) · [Real-line uniqueness](12-characteristic-functions-and-levy-continuity.md#theorem-the-characteristic-function-determines-the-probability)

### A Gaussian limit on a line

With the same $Z,W$, let $Y_n=(Z,2Z+W/n)$. The covariance is
$$
\Sigma_n=\begin{pmatrix}1&2\\2&4+n^{-2}\end{pmatrix},
\qquad \det\Sigma_n=n^{-2}.
$$
The projection $(a+2b)Z+bW/n$ has variance $(a+2b)^2+b^2/n^2$, so its law tends to $\mathcal N(0,(a+2b)^2)$ by the same scalar calculation. In direction $(2,-1)$ the projection is $-W/n$, which tends to the point mass at zero in law. The candidate $(Z,2Z)$ has every one of the limiting projection laws. By the theorem its law is the joint limit, with covariance $\begin{pmatrix}1&2\\2&4\end{pmatrix}$ and support the entire line $y=2x$. Every open ball about a point on that line has positive mass since it pulls back to an interval of positive standard normal mass.

### Equal coordinate laws, different joint laws

Let $S$ be a uniform sign and compare the laws $\alpha$ of $(S,S)$ and $\beta$ of $(S,-S)$. Each coordinate in each law is uniform on $\{-1,1\}$. The joint event $x=y$ has probability one under $\alpha$ and zero under $\beta$. Their projections in direction $(1,1)$ are, respectively, the uniform law on $\{-2,2\}$ and $\delta_0$. The sequence alternating between $\alpha$ and $\beta$ has constant coordinate marginals and no joint weak limit. Indeed, the bounded continuous test $f(x,y)=\min\{1,|x+y|/2\}$ has alternating integrals $1$ and $0$.

## Definitions

Give $\mathbb R^d$ its Euclidean topology and Borel sigma algebra. For a Borel map $L$ and a probability $\lambda$, the **push-forward** $L_\#\lambda$ satisfies $(L_\#\lambda)(B)=\lambda(L^{-1}(B))$ on Borel $B$. Its integral rule is $\int g\,d(L_\#\lambda)=\int g\circ L\,d\lambda$ for bounded Borel $g$. This holds for indicators by definition, for simple functions by linearity and for bounded Borel functions by bounded approximation, taking real and imaginary parts when needed. The law $\mathcal L(X)$ of a random vector is the push-forward of its underlying probability.

For $t\in\mathbb R^d$ put $L_t(x)=\langle t,x\rangle=\sum_{j=1}^d t_jx_j$. Every real linear functional on $\mathbb R^d$ is of this form, by taking its values on the standard basis. Write $\lambda_n\Rightarrow\lambda$ for convergence of integrals against every bounded continuous real test. A family of probabilities is **uniformly tight** if for every $\epsilon>0$ some compact set has outside mass at most $\epsilon$ under every member.

## Lemma. Coordinate tightness and joint subsequences

If every coordinate family $\{(L_{e_j})_\#\mu_n:n\ge1\}$ is uniformly tight and $d\ge1$, then the joint family is uniformly tight. Every subsequence of a uniformly tight sequence in $\mathbb R^d$ admits a further subsequence weakly convergent to a probability on $\mathbb R^d$.

**Proof.** For $\epsilon>0$, choose $R_j>0$ so that the $j$th marginal gives mass at most $\epsilon/d$ to $\{|s|>R_j\}$ for every $n$. With $K=\prod_{j=1}^d[-R_j,R_j]$, the union bound gives
$$
\mu_n(K^c)\le\sum_{j=1}^d (L_{e_j})_\#\mu_n(\{|s|>R_j\})\le\epsilon .
$$
The box is compact. This estimate needs no independence.

For extraction, use the homeomorphism $h$ from $\mathbb R^d$ onto $U=(-1,1)^d$, given in each coordinate by $s\mapsto (2/\pi)\arctan(s)$. Regard $h_\#\mu_n$ as a probability on $C=[-1,1]^d$. From any subsequence take a further one for which $h_\#\mu_{n_k}\Rightarrow\eta$ on $C$, by the published compact metric subsequence theorem. Tightness gives $R>0$ with $\mu_n([-R,R]^d)\ge1-\epsilon$ for all $n$. Its image $K_R=h([-R,R]^d)$ is closed in $C$ and contained in $U$. The closed-set inequality on $C$ gives $\eta(K_R)\ge1-\epsilon$. Hence $\eta(U)=1$ by taking arbitrarily small $\epsilon$. The restriction to $U$ pushes back under $h^{-1}$ to a probability $\nu$. [Compact metric subsequences](12-weak-sequential-compactness-of-probabilities.md#a-single-subsequence-and-its-representing-measure) · [Compact metric Portmanteau](12-compact-metric-portmanteau.md)

For a bounded continuous $f$ on $\mathbb R^d$, choose on $C$ a continuous function $\chi$ with values in $[0,1]$, equal to one on $K_R$ and zero off $K_{R+1}$. For instance, use a piecewise linear cutoff in $\|y\|_\infty$ between the two image radii. The function $\chi(y)f(h^{-1}(y))$ on $U$ extends by zero to a continuous function on $C$, since its support stays inside $U$. Its integrals converge along $h_\#\mu_{n_k}$. Removing the cutoff costs at most $\epsilon\|f\|_\infty$ under each of these measures and under $\eta$, by the mass bounds on $K_R$. The limsup of the difference of the original integrals is at most $2\epsilon\|f\|_\infty$ in absolute value. Letting $\epsilon$ decrease to zero gives $\mu_{n_k}\Rightarrow\nu$. $\square$

## Lemma. All projections determine a probability

Two Borel probabilities on $\mathbb R^d$ with equal push-forwards under every $L_t$ are equal. In dimension zero this follows from uniqueness of the probability on a singleton.

**Proof.** For a probability $\lambda$ write $\phi_\lambda(t)=\int e^{i\langle t,x\rangle}\,d\lambda(x)$. The integral rule gives $\phi_\lambda(t)=\phi_{(L_t)_\#\lambda}(1)$, using the scalar transform on the right. Thus two laws with the same projections have the same characteristic function.

Here is the uniqueness argument in $d\ge1$. For $\sigma>0$ let $G_\sigma(x)=\prod_{j=1}^d g_\sigma(x_j)$, the density of $\sigma$ times a vector of independent standard normals. Multiplying the published scalar Gaussian kernel formula and applying Fubini gives
$$
G_\sigma(v)=\frac1{(2\pi)^d}\int_{\mathbb R^d}
   e^{-i\langle t,v\rangle} e^{-\sigma^2\|t\|^2/2}\,dt .
$$
Absolute integrability follows from the product of the scalar Gaussian integrals. The law of $X+\sigma Z$, where $X$ has law $\lambda$ and $Z$ is independent with standard normal coordinates, has density
$$
k_{\lambda,\sigma}(y)=\int G_\sigma(y-x)\,d\lambda(x)
=\frac1{(2\pi)^d}\int_{\mathbb R^d}
 e^{-i\langle t,y\rangle} e^{-\sigma^2\|t\|^2/2}\phi_\lambda(t)\,dt .
$$
The first equality as a density follows by Tonelli and translation of Lebesgue measure. The second uses Fubini with majorant $e^{-\sigma^2\|t\|^2/2}$, integrable against $dt\,d\lambda(x)$. Thus equal characteristic functions give equal smoothed laws. For each bounded continuous $f$, dominated convergence on the product probability gives $\mathbb E f(X+\sigma Z)\to\mathbb E f(X)$ as $\sigma\downarrow0$. The original laws therefore agree on every bounded continuous test. To see equality of measures, for each nonempty closed $F$ take $f_m(x)=\max\{0,1-m\operatorname{dist}(x,F)\}$. These tests converge boundedly to $\mathbf 1_F$. The laws agree on all closed sets, including the empty set. Closed sets form a generating pi-system containing the whole space, so finite measure uniqueness gives equality on the Borel sigma algebra. $\square$ [Scalar Gaussian kernel](12-characteristic-functions-and-levy-continuity.md#lemma-the-gaussian-kernel) · [Multivariate smoothing formula, Döbler, Lemma 2.1](https://arxiv.org/pdf/2111.01603v1#page=3)

## Theorem. The Cramér–Wold criterion

Let $d\ge0$ and let $\mu,\mu_1,\mu_2,\ldots$ be Borel probabilities on $\mathbb R^d$. Then
$$
\mu_n\Rightarrow\mu
\quad\Longleftrightarrow\quad
(L_t)_\#\mu_n\Rightarrow (L_t)_\#\mu
\quad\text{for every }t\in\mathbb R^d.
$$

**Proof.** In dimension zero the space has one point, there is a unique probability, and the only projection has law $\delta_0$. Suppose $d\ge1$. For the forward implication, if $g$ is bounded continuous on $\mathbb R$, then $g\circ L_t$ is bounded continuous on $\mathbb R^d$. The push-forward integral rule gives the claim. The same argument gives continuity of push-forward under any continuous map between Euclidean spaces.

For the converse, the projected convergence in directions $e_1,\ldots,e_d$ gives uniform tightness of the coordinate families by the real-line subsequence criterion, which includes the implication from weak convergence to tightness of the entire sequence. The box estimate and extraction lemma now apply to every subsequence of the joint laws. Suppose $\mu_{n_k}\Rightarrow\nu$ along one such extraction. Fix arbitrary $t$. The forward implication gives convergence of $(L_t)_\#\mu_{n_k}$ to $(L_t)_\#\nu$, and the hypothesis gives convergence along the same indices to $(L_t)_\#\mu$. Weak limits are unique, by equality of the limiting test integrals and the closed-set approximation just proved. This holds for every $t$ using this one subsequence. The projection uniqueness lemma now gives $\nu=\mu$. [Real-line subsequence criterion](12-real-line-tightness.md#theorem-the-real-line-subsequence-criterion)

If the full sequence failed to converge weakly to $\mu$, some bounded continuous $f$ would have integral discrepancy at least a fixed $\epsilon>0$ on a subsequence. That subsequence has a further subsequence with weak limit $\mu$, contradicting the discrepancy. $\square$

## Corollary. The multivariate iid central limit theorem

Let $X_1,X_2,\ldots$ be iid $\mathbb R^d$-valued random vectors with $\mathbb E\|X_1\|^2<\infty$. Set $m=\mathbb E X_1$ and $\Sigma=\mathbb E[(X_1-m)(X_1-m)^{\mathsf T}]$. Then
$$
\mathcal L\left(n^{-1/2}\sum_{j=1}^n(X_j-m)\right)\Rightarrow\mathcal N_d(0,\Sigma).
$$
The Gaussian on the right is defined also for singular $\Sigma$.

**Proof.** For every $t$, $t^{\mathsf T}\Sigma t=\mathbb E\langle t,X_1-m\rangle^2\ge0$, so the real symmetric matrix $\Sigma$ has a positive semidefinite square root $A$ by orthogonal diagonalization. For $Z$ with independent standard normal coordinates, define $\mathcal N_d(0,\Sigma)$ as the law of $AZ$. Its mean is zero and its covariance is $AA^{\mathsf T}=\Sigma$. The transform of $\langle t,AZ\rangle$ is $e^{-s^2\|A^{\mathsf T}t\|^2/2}$ at scalar frequency $s$, by the product of the real Gaussian transforms. Real-line uniqueness identifies the law as $\mathcal N(0,t^{\mathsf T}\Sigma t)$, with variance zero interpreted as $\delta_0$.

Now fix $t$. The variables $\langle t,X_j-m\rangle$ are iid by measurable composition and have mean zero and variance $v=t^{\mathsf T}\Sigma t$. If $v>0$, the published scalar theorem followed by the continuous scaling $u\mapsto \sqrt v\,u$ gives the projected limit $\mathcal N(0,v)$. If $v=0$, each projected summand vanishes almost surely, so the projection of every sum has law $\delta_0$. Cramér–Wold gives the result. The independence assumption concerns the sequence of vectors, and the coordinates of each vector may be dependent. Dimension zero again gives the one-point law. $\square$ [Scalar iid CLT](12-iid-central-limit-theorem.md#theorem-the-finite-variance-iid-central-limit-theorem)

## Notes

In the Gaussian corollary, $\operatorname{im}A=\operatorname{im}\Sigma=(\ker\Sigma)^\perp$ by diagonalization. This is the support of $AZ$. It is closed and contains $AZ$ almost surely, and every open neighborhood of a point in it has a nonempty open inverse image under $A$, hence positive standard Gaussian mass. For rank zero this is the origin. Adding a mean translates the support. The projection criterion itself applies to arbitrary Borel probabilities carried by proper subspaces, and to sequences whose limit acquires such support, as in the second example.

The pinned Mathlib proves finite-dimensional Lévy convergence when the limiting characteristic function is that of a specified probability. It also contains the characteristic-function projection identity and uniqueness. The pinned scalar CLT calls Lévy convergence directly, and the archive uses uniqueness in a density theorem under an integrable-characteristic-function hypothesis. Here the joint tail estimate uses the assumed convergence of the coordinate laws, and the finite-dimensional subsequence and uniqueness arguments are given explicitly. [Pinned declarations and consumers](../sources/SOURCES.md#ch12-cramer-wold-sources)

**Status.** [Expository] Classical textbook proof, examples and iid consequence. [Lean, read] The cited source bodies supply the individual interfaces recorded in the source register. The fixed-source search found these ingredients and no standalone Cramér–Wold convergence declaration. [Open] Formal assembly of this companion, kernel replay and independent review. [Back to the Chapter 12 probability companions](12-galois-representations-and-local-langlands.md#cramer-wold-probability-companion)
