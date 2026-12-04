# Characteristic functions and Lévy’s continuity theorem

**Chapter 12 · P12 foundations · [Expository]**

## Motivation

Weak convergence of real probability measures asks for convergence against every bounded continuous test. At one frequency $t$, the characteristic function combines just two such tests, $\cos(tx)$ and $\sin(tx)$. Can their integrals at all frequencies recover the measure? Can their pointwise limits produce a weak limit?

The [real-line Helly companion](12-real-line-tightness.md#theorem-the-real-line-subsequence-criterion) gives a way to produce a subsequential probability limit once one interval captures enough mass from every measure. Frequencies close to zero give a bound on the mass outside such an interval. To identify all the resulting weak limits, we will smooth each measure by a Gaussian and recover the original measure as the smoothing scale tends to zero.

## Two worked examples

**1. A shrinking Gaussian.** Let $g(z)=(2\pi)^{-1/2}e^{-z^2/2}$ and take $\mu_n$ with density $n g(nx)$ for $n\ge1$. The substitution $z=nx$ expresses its characteristic function as
$$
\int_{\mathbb R} e^{itx}n g(nx)\,dx
=\int_{\mathbb R} e^{i(t/n)z}g(z)\,dz
=e^{-t^2/(2n^2)}.
$$
The last identity is derived in the Gaussian lemma below. The pointwise limit is the constant $1$, which is continuous at zero. It is the characteristic function of the unit point mass $\delta_0$. The weak convergence can also be checked directly. If $f$ is bounded and continuous, then $f(z/n)\to f(0)$ and $|f(z/n)|\le\|f\|_\infty$. Hence
$$
\int_{\mathbb R} f(x)\,d\mu_n(x)=\int_{\mathbb R} f(z/n)g(z)\,dz\longrightarrow f(0).
$$
For a fixed radius $R>0$, the tail is $\int_{|z|>nR}g(z)\,dz$. It tends to zero with $n$, and its supremum over $n\ge1$ is $\int_{|z|>R}g(z)\,dz$, which tends to zero as $R$ grows.

**2. A uniform law on an expanding interval.** Let $\lambda_n$ have density $\mathbf 1_{[-n,n]}/(2n)$ for $n\ge1$. At $t=0$ the integral of the density is $1$. At $t\ne0$ a direct antiderivative gives
$$
\int_{\mathbb R} e^{itx}\,d\lambda_n(x)
=\frac{e^{int}-e^{-int}}{2nit}
=\frac{\sin(nt)}{nt}\longrightarrow 0.
$$
Thus the pointwise limit takes value $1$ at zero and $0$ everywhere else. It is discontinuous at zero. For each fixed $R>0$, $\lambda_n([-R,R])=\min(1,R/n)\to0$. To see directly why there is no weak probability limit even along a subsequence, take the continuous test $h_R$ which is one on $[-R,R]$, decreases linearly to zero on the two adjacent unit intervals, and vanishes outside $[-R-1,R+1]$. Its integral is bounded above by $\lambda_n([-R-1,R+1])\to0$. A weak limit $\lambda$ would have $\lambda([-R,R])\le\int h_R\,d\lambda=0$ for all positive integers $R$. Continuity from below would give $\lambda(\mathbb R)=0$, contradicting total mass one.

## Definitions

Let $\mathcal P(\mathbb R)$ denote the Borel probability measures on the real line with its usual topology. Write $dx$ for Lebesgue measure. For $\mu\in\mathcal P(\mathbb R)$ its **characteristic function** is
$$
\phi_\mu(t)=\int_{\mathbb R}e^{itx}\,d\mu(x)
=\int_{\mathbb R}\cos(tx)\,d\mu(x)+i\int_{\mathbb R}\sin(tx)\,d\mu(x),
\qquad t\in\mathbb R .
$$
The integrand has modulus one. Thus $\phi_\mu(0)=1$, $|\phi_\mu(t)|\le1$, and $\phi_\mu$ is continuous by dominated convergence as the frequency varies. In particular $0\le1-\operatorname{Re}\phi_\mu(t)\le2$.

We write $\mu_n\Rightarrow\mu$ for **weak convergence**, meaning convergence of the integrals against every bounded continuous real test $f\in C_b(\mathbb R)$. The same convergence holds for bounded continuous complex tests by taking real and imaginary parts. In particular $\mu_n\Rightarrow\mu$ implies $\phi_{\mu_n}(t)\to\phi_\mu(t)$ at every fixed $t$. Uniform tightness means that, for every $\epsilon>0$, one radius $R>0$ satisfies $\mu_n(\{|x|>R\})<\epsilon$ for all $n$.

## Lemma. The Gaussian kernel

For $\sigma>0$ let $g_\sigma(y)=\sigma^{-1}g(y/\sigma)$, with $g$ as in Example 1. These are probability densities and satisfy both identities
$$
\int_{\mathbb R}e^{ity}g_\sigma(y)\,dy=e^{-\sigma^2 t^2/2},
\qquad
g_\sigma(y)=\frac{1}{2\pi}\int_{\mathbb R}e^{-ity}e^{-\sigma^2t^2/2}\,dt .
$$

**Proof.** The positive integral $J=\int_{\mathbb R}e^{-z^2/2}\,dz$ has square $2\pi\int_0^\infty r e^{-r^2/2}\,dr=2\pi$ by Tonelli and polar coordinates on the plane. This normalizes $g$, and scaling normalizes $g_\sigma$.

Put $G(t)=\int_{\mathbb R}e^{itz}g(z)\,dz$. Differentiation under the integral is justified by the integrable bound $|z|g(z)$ on the difference quotients, using $|e^{ihz}-1|\le |hz|$. Since $g'(z)=-zg(z)$, integration by parts yields
$$
G'(t)=i\int_{\mathbb R} z e^{itz}g(z)\,dz
=-i\int_{\mathbb R}e^{itz}g'(z)\,dz=-tG(t).
$$
The boundary term vanishes on letting the finite interval expand to the whole line, since $|e^{itz}g(z)|=g(z)\to0$ at both ends. The integrals converge absolutely by the integrability of $g$ and $|z|g(z)$. The derivative of $e^{t^2/2}G(t)$ is zero and $G(0)=1$, so $G(t)=e^{-t^2/2}$. Substituting $y=\sigma z$ gives the first identity. In the second integral put $s=\sigma t$. Its value, including the factor $1/(2\pi)$, is $G(-y/\sigma)/(\sqrt{2\pi}\sigma)=g_\sigma(y)$. $\square$

## Lemma. A tail bound from frequencies near zero

For every $\mu\in\mathcal P(\mathbb R)$ and $a>0$,
$$
\mu(\{|x|\ge 2/a\})
\le \frac{1}{a}\int_{-a}^{a}\bigl(1-\operatorname{Re}\phi_\mu(t)\bigr)\,dt .
$$

**Proof.** Write $S(u)=\sin(u)/u$ for $u\ne0$ and $S(0)=1$. Integrating the cosine gives $\int_{-a}^{a}\cos(tx)\,dt=2aS(ax)$, also at $x=0$. The continuous function $(t,x)\mapsto1-\cos(tx)$ is nonnegative and bounded by $2$, so its integral over $[-a,a]\times\mathbb R$ with respect to $dt\,d\mu(x)$ is at most $4a$. Fubini gives
$$
\frac{1}{a}\int_{-a}^{a}(1-\operatorname{Re}\phi_\mu(t))\,dt
=2\int_{\mathbb R}(1-S(ax))\,d\mu(x).
$$
The bound $|\sin u|\le|u|$ makes the integrand on the right nonnegative. On $|x|\ge 2/a$ we have $|S(ax)|\le 1/|ax|\le 1/2$, so $2(1-S(ax))\ge1$ there. Integrating this lower bound proves the claim. $\square$

## Theorem. The characteristic function determines the probability

If $\mu,\nu\in\mathcal P(\mathbb R)$ and $\phi_\mu(t)=\phi_\nu(t)$ for every $t\in\mathbb R$, then $\mu=\nu$.

**Proof.** Fix $\sigma>0$. For a Borel set $B$, define the smoothed probability by
$$
\mu_\sigma(B)=\int_{\mathbb R}\int_{\mathbb R}\mathbf 1_B(x+y)g_\sigma(y)\,dy\,d\mu(x).
$$
This is the image of the product probability under addition. The integrand is jointly Borel and nonnegative. Changing variables $u=x+y$ in the inner integral and applying Tonelli shows
$$
\mu_\sigma(B)=\int_B p_{\mu,\sigma}(u)\,du,
\qquad
p_{\mu,\sigma}(u)=\int_{\mathbb R} g_\sigma(u-x)\,d\mu(x).
$$
The density is finite at every $u$ because $g_\sigma$ is bounded. Insert the second Gaussian identity into the formula for $p_{\mu,\sigma}$. For fixed $u$, the complex integrand is jointly continuous in $(x,t)$, and its absolute integral before the factor $1/(2\pi)$ is
$$
\int_{\mathbb R}\int_{\mathbb R}
\bigl|e^{-it(u-x)}e^{-\sigma^2t^2/2}\bigr|\,dt\,d\mu(x)
=\int_{\mathbb R} e^{-\sigma^2t^2/2}\,dt=\frac{\sqrt{2\pi}}{\sigma}.
$$
Fubini now gives the pointwise density identity
$$
p_{\mu,\sigma}(u)
=\frac{1}{2\pi}\int_{\mathbb R}
   e^{-itu} e^{-\sigma^2t^2/2}\phi_\mu(t)\,dt .
$$
The same computation for $\nu$ gives $p_{\mu,\sigma}(u)=p_{\nu,\sigma}(u)$ at every $u$. Hence $\mu_\sigma=\nu_\sigma$ for every $\sigma>0$.

For $f\in C_b(\mathbb R)$, the product representation, the substitution $y=\sigma z$, and Fubini give
$$
\int_{\mathbb R} f(u)\,d\mu_\sigma(u)
=\int_{\mathbb R}\int_{\mathbb R} f(x+\sigma z)g(z)\,dz\,d\mu(x).
$$
The absolute integral is at most $\|f\|_\infty$, and the integrand with respect to the probability $d\mu(x)g(z)\,dz$ tends pointwise to $f(x)$ as $\sigma\downarrow0$. Dominated convergence recovers $\int f\,d\mu$. The same limit for $\nu$ recovers $\int f\,d\nu$. Equality of the smoothed probabilities therefore implies equality of the two integrals for all bounded continuous real tests.

To recover the measures, for $b\in\mathbb R$ take the bounded continuous test that is one for $x\le b$, is $1-m(x-b)$ for $b<x<b+1/m$, and is zero for $x\ge b+1/m$, for each integer $m\ge1$. These tests take values in $[0,1]$ and converge pointwise to $\mathbf 1_{(-\infty,b]}$. Dominated convergence yields $\mu((-\infty,b])=\nu((-\infty,b])$ for all $b$. These half-lines are closed under finite intersections and generate the Borel sigma algebra. The class of Borel sets on which the probabilities agree contains the whole line and is closed under complements and countable disjoint unions. The $\pi$–$\lambda$ theorem gives equality on all Borel sets. $\square$

## Theorem. Lévy’s continuity theorem on the real line

Let $\mu_n\in\mathcal P(\mathbb R)$ and $\phi_n=\phi_{\mu_n}$. If $\phi_n(t)\to\phi(t)$ for every real $t$ and $\phi$ is continuous at zero, then there is a unique $\mu\in\mathcal P(\mathbb R)$ with $\phi_\mu=\phi$, and $\mu_n\Rightarrow\mu$. Conversely, if $\mu_n\Rightarrow\mu$ for a Borel probability $\mu$, then $\phi_n(t)\to\phi_\mu(t)$ at each $t$, and this limit is continuous at zero.

**Proof, from frequency limits to tightness.** The pointwise limit is Borel measurable, satisfies $|\phi(t)|\le1$, and has $\phi(0)=1$. Given $\epsilon>0$, continuity at zero gives $a>0$ so small that $0\le1-\operatorname{Re}\phi(t)<\epsilon/4$ on $[-a,a]$. Then
$$
\frac1a\int_{-a}^{a}(1-\operatorname{Re}\phi(t))\,dt\le\frac{\epsilon}{2}.
$$
The corresponding integrands for $\phi_n$ converge pointwise and are bounded between $0$ and $2$ on a finite interval. By dominated convergence, their integrals divided by $a$ eventually differ from the displayed limit by less than $\epsilon/2$. The tail bound therefore gives $\mu_n(\{|x|\ge 2/a\})<\epsilon$ for all sufficiently large $n$. For each of the finitely many earlier probabilities, the intervals $[-R,R]$ exhaust the line, so some finite radius gives exterior mass below $\epsilon$. Take $R$ to be the maximum of these radii and $2/a$, using $2/a$ alone if there are no earlier terms. This gives uniform tightness.

**Proof, existence, identification, and convergence of the whole sequence.** Apply the published [real-line subsequence criterion](12-real-line-tightness.md#theorem-the-real-line-subsequence-criterion) to obtain a weakly convergent subsequence $\mu_{n_k}\Rightarrow\mu$ with $\mu\in\mathcal P(\mathbb R)$. For each fixed $t$, the cosine and sine tests give $\phi_{\mu_{n_k}}(t)\to\phi_\mu(t)$. The pointwise hypothesis gives $\phi_{\mu_{n_k}}(t)\to\phi(t)$, so $\phi_\mu=\phi$. The uniqueness theorem identifies $\mu$ among all Borel probabilities.

Every subsequence inherits uniform tightness and the same pointwise limit of characteristic functions. Applying the criterion and the same identification to that subsequence gives a further subsequence with weak limit $\mu$. If the full sequence failed to converge weakly to $\mu$, some $f\in C_b(\mathbb R)$, some $\eta>0$, and a strictly increasing sequence of indices $n_j$ would satisfy
$$
\left|\int f\,d\mu_{n_j}-\int f\,d\mu\right|\ge\eta
\qquad\text{for every }j .
$$
A further subsequence converging weakly to $\mu$ would make this difference tend to zero, a contradiction.

**Proof of the converse.** If $\mu_n\Rightarrow\mu$, apply weak convergence to $\cos(tx)$ and $\sin(tx)$ at each fixed $t$. Their limits give $\phi_\mu(t)$, which is continuous by dominated convergence with respect to the fixed probability $\mu$. $\square$

## Notes

**Where compactness enters.** The [compact probability companion](12-weak-sequential-compactness-of-probabilities.md) represents subsequential limits on a fixed compact metric domain via real Riesz–Markov–Kakutani. Here the zero-neighborhood tail estimate supplies compact intervals at arbitrary mass tolerances, and the published Helly proof supplies the probability on the full line. The [Portmanteau companion](12-compact-metric-portmanteau.md) starts from a candidate probability on its compact domain and compares continuous tests with event probabilities. In the uniqueness proof above, the explicit bounded continuous ramps recover half-line masses, including any atom at the endpoint.

**Fourier convention.** The positive phase is $e^{itx}$. For the convention $\widehat\mu(\xi)=\int e^{-2\pi i\xi x}\,d\mu(x)$, the relation is $\phi_\mu(t)=\widehat\mu(-t/(2\pi))$. The fixed Mathlib character integral has the same positive phase as this chapter. Its extensionality proof uses the separating star algebra of character polynomials and a finite-measure extensionality theorem. The Gaussian argument above proves the real probability result directly. [Classical references and fixed Mathlib declarations](../sources/SOURCES.md#ch12-levy-continuity-sources)

**The A2 measure. [Lean, read]** The Gelfand factorization selects a compact Hausdorff space $S$ of algebra characters. The real Riesz–Markov–Kakutani representation in the fixed-vector proof gives a finite regular Borel measure on that $S$, of mass $\|w\|^2$ for the chosen vector $w$. The almost-everywhere consumer uses the same measure to infer vanishing from the zero integral of a nonnegative function. In this lesson the characters are the tests $x\mapsto e^{itx}$ of the additive real line, and the measures are probabilities on that line. [A2 declaration map](../sources/SOURCES.md#ch12-levy-continuity-sources)
