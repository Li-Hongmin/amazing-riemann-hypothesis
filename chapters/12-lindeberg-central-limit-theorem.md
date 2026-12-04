# The Lindeberg central limit theorem for independent arrays

**Chapter 12 probability companion · [Expository]**

## Motivation

The iid central limit theorem raises one characteristic function at a shrinking frequency to an integer power. A weighted sum may have a different law in every position, and both the weights and the number of terms can change from row to row. We will expand each factor at a fixed frequency and ask how much of the row variance comes from terms whose magnitude exceeds a fixed cutoff. [iid companion](12-iid-central-limit-theorem.md)

Throughout, $\mathcal L(Y)$ denotes the law of a real random variable $Y$ and $\phi_Y(t)=\mathbb E e^{itY}$ for real $t$. We use the published finite-sum transform rule and Lévy continuity theorem. Thus pointwise convergence to the characteristic function of a specified probability gives weak convergence to that law. In particular the standard Gaussian $\gamma=\mathcal N(0,1)$ has transform $e^{-t^2/2}$. [Finite-sum transform](12-iid-central-limit-theorem.md#lemma-independence-and-the-product-of-transforms) · [Lévy continuity](12-characteristic-functions-and-levy-continuity.md#theorem-lévys-continuity-theorem-on-the-real-line) · [Gaussian transform](12-characteristic-functions-and-levy-continuity.md#lemma-the-gaussian-kernel)

## Two examples to keep in view

In a row of weighted signs, every term is bounded in magnitude by its weight. If the largest weight tends to zero, the entire row variance eventually lies below any fixed cutoff.

A rare Bernoulli spike can also have tiny probability at each position. After centering and dividing by the row standard deviation, each successful trial can still create a jump of fixed order. With a fixed expected number of successes per row, the sum can retain a discrete Poisson limit. We compute both limits below.

## Definitions and normalization

For each positive integer $n$, let $J_n$ be a finite index set. On a probability space for row $n$, let $(X_{nj})_{j\in J_n}$ be jointly independent, real, and square-integrable. Write $\mathbb E$ and $\mathbb P$ for expectation and probability on the row in question. Assume
$$
\mathbb E X_{nj}=0,\qquad v_{nj}=\mathbb E X_{nj}^2,\qquad
\sum_{j\in J_n}v_{nj}=1,\qquad S_n=\sum_{j\in J_n}X_{nj}.
$$
The sets $J_n$ are nonempty by normalization. The row spaces may differ. Only the laws of the sums are compared, so there is no assumption about dependence across rows. Independence gives $\mathbb E(X_{nj}X_{nk})=0$ for $j\ne k$, hence $\mathbb E S_n=0$ and $\mathbb E S_n^2=1$. We write $\mathcal L(S_n)\Rightarrow\gamma$ when integrals against every bounded continuous real function converge to their integrals under $\gamma$.

For $\varepsilon>0$ the **Lindeberg tail sum** is
$$
D_n(\varepsilon)=
\sum_{j\in J_n}\mathbb E\!\left[X_{nj}^2\mathbf 1_{\{|X_{nj}|>\varepsilon\}}\right].
$$
The **Lindeberg condition** is $D_n(\varepsilon)\to0$ for every fixed $\varepsilon>0$. The **Feller condition** is $\max_{j\in J_n}v_{nj}\to0$. The latter implies small single-term probabilities by
$$
\max_{j\in J_n}\mathbb P(|X_{nj}|>\varepsilon)
\le \varepsilon^{-2}\max_{j\in J_n}v_{nj}.
$$

One way to obtain the normalized array is to start with a row of independent square-integrable $Y_{nj}$. If $s_n^2=\sum_j\operatorname{Var}(Y_{nj})>0$, take $s_n=\sqrt{s_n^2}$ and set $X_{nj}=(Y_{nj}-\mathbb E Y_{nj})/s_n$. The Lindeberg cutoff on the original centered variables is then $\varepsilon s_n$, and each original squared tail is divided by $s_n^2$.

## Lemma. One Taylor estimate for the entire row

For real $x$, write
$$
e^{ix}=1+ix-\frac{x^2}{2}+x^2 r(x).
$$
Then
$$
|r(x)|\le\min(1,|x|/6),\qquad |e^{ix}-1-ix|\le x^2/2.
$$

**Proof.** The integral formula used in the iid companion follows by applying the fundamental theorem of calculus twice to $u\mapsto e^{iux}$ on $[0,1]$:
$$
e^{ix}-1-ix=-x^2\int_0^1(1-u)e^{iux}\,du,\qquad
r(x)=\int_0^1(1-u)(1-e^{iux})\,du.
$$
The first integral has modulus at most $1/2$. The second has modulus at most $1$ using $|1-e^{iux}|\le 2$. Integrating the derivative of $v\mapsto e^{iv}$ between $0$ and $ux$ also gives $|1-e^{iux}|\le u|x|$. Since $\int_0^1(1-u)u\,du=1/6$, this gives the other bound. $\square$

For fixed real $t$, let $z_{nj}=\phi_{X_{nj}}(t)-1$. Centering and the lemma give
$$
z_{nj}=-\frac{t^2}{2}v_{nj}+R_{nj}(t),\qquad
R_{nj}(t)=t^2\mathbb E[X_{nj}^2r(tX_{nj})],\qquad
|z_{nj}|\le\frac{t^2}{2}v_{nj}.
$$
Each expectation exists because the variables are square-integrable and the remainder factor is bounded. On $|X_{nj}|\le\varepsilon$ use $|r(tX_{nj})|\le |t|\varepsilon/6$, and on $|X_{nj}|>\varepsilon$ use $|r(tX_{nj})|\le1$. Summation gives the uniform estimate
$$
\sum_{j\in J_n}|R_{nj}(t)|
\le t^2\left(\frac{|t|\varepsilon}{6}+D_n(\varepsilon)\right).
$$
The small-argument estimate is used only on the bounded part of each variable. On the complement the integrable majorant is quadratic, so third moments can even be infinite.

## Lemma. Finite products with varying factors

Suppose each $J_n$ is finite and nonempty, $z_{nj}\in\mathbb C$, $\max_j|z_{nj}|\to0$, and $\sup_n\sum_{j\in J_n}|z_{nj}|<\infty$. For all sufficiently large $n$ the logarithm $L(z)=\operatorname{Log}(1+z)$ from the [iid companion](12-iid-central-limit-theorem.md#lemma-integer-powers-of-complex-numbers-near-one) satisfies
$$
\prod_{j\in J_n}(1+z_{nj})=\exp\!\left(\sum_{j\in J_n}L(z_{nj})\right),
\qquad
\left|\sum_{j\in J_n}\bigl(L(z_{nj})-z_{nj}\bigr)\right|
\le 2\max_j|z_{nj}|\sum_{j\in J_n}|z_{nj}|.
$$
In particular, if $\sum_j z_{nj}\to a\in\mathbb C$, the product tends to $e^a$.

**Proof.** Eventually every factor lies in $|z_{nj}|\le 1/2$. The series $L(z)=\sum_{k\ge1}(-1)^{k+1}z^k/k$ satisfies $e^{L(z)}=1+z$, and its terms of order at least two have total modulus bounded by $\sum_{k\ge2}|z|^k\le 2|z|^2$. Multiply the identities for the individual factors and sum their error bounds, using $\sum_j|z_{nj}|^2\le\max_j|z_{nj}|\sum_j|z_{nj}|$. The resulting error tends to zero by the two hypotheses. This calculation takes a logarithm of each factor near one. The product itself can lie anywhere in the complex plane. $\square$

## Theorem. Lindeberg's central limit theorem

Under the row assumptions above, if $D_n(\varepsilon)\to0$ for every $\varepsilon>0$, then $\mathcal L(S_n)\Rightarrow\mathcal N(0,1)$.

**Proof.** For every entry and every $\varepsilon>0$,
$$
v_{nj}
\le \varepsilon^2+\mathbb E[X_{nj}^2\mathbf 1_{\{|X_{nj}|>\varepsilon\}}]
\le \varepsilon^2+D_n(\varepsilon).
$$
Take the maximum, then the limit superior as $n\to\infty$, then let $\varepsilon\downarrow0$. This proves the Feller condition.

Fix $t\in\mathbb R$. The uniform Taylor estimate gives
$$
\limsup_{n\to\infty}\sum_{j\in J_n}|R_{nj}(t)|
\le \frac{|t|^3\varepsilon}{6}
\qquad\text{for every }\varepsilon>0.
$$
Letting $\varepsilon\downarrow0$ shows that the sum of the moduli tends to zero. Therefore $\sum_j z_{nj}\to -t^2/2$ by $\sum_j v_{nj}=1$. Moreover,
$$
\max_j|z_{nj}|\le\frac{t^2}{2}\max_j v_{nj}\longrightarrow0,
\qquad
\sum_j|z_{nj}|\le \frac{t^2}{2}.
$$
Independence in row $n$ gives $\phi_{S_n}(t)=\prod_{j\in J_n}(1+z_{nj})$ by the published finite-sum rule, applied to an enumeration of this row. The product lemma works for every row length, since the bound on the sum of the moduli uses the total variance. It gives $\phi_{S_n}(t)\to e^{-t^2/2}$. At $t=0$ each transform is one. Lévy's theorem now gives weak convergence to the standard Gaussian. $\square$

## Corollary. The Lyapunov moment condition

Fix any $\delta>0$. In the normalized array, if $\sum_{j\in J_n}\mathbb E|X_{nj}|^{2+\delta}\to0$, then $\mathcal L(S_n)\Rightarrow\mathcal N(0,1)$.

**Proof.** For every $x$ with $|x|>\varepsilon$, we have $x^2\le \varepsilon^{-\delta}|x|^{2+\delta}$. On the complementary event the squared-tail term is zero. Taking expectations and summing yields
$$
0\le D_n(\varepsilon)
\le \varepsilon^{-\delta}\sum_{j\in J_n}\mathbb E|X_{nj}|^{2+\delta}
\longrightarrow0
$$
for every fixed $\varepsilon>0$. The theorem applies. For the unnormalized $Y_{nj}$, the moment sum in the hypothesis is $s_n^{-(2+\delta)}\sum_j\mathbb E|Y_{nj}-\mathbb E Y_{nj}|^{2+\delta}$ by the definition of $X_{nj}$. $\square$

## Worked example. Weighted Rademacher sums

Take independent signs $U_{nj}$ in row $n$ with probabilities $1/2$ each at $-1$ and $1$. Choose real weights $a_{nj}$ with $\sum_j a_{nj}^2=1$ and $M_n=\max_j|a_{nj}|\to0$. Set $X_{nj}=a_{nj}U_{nj}$. The two atoms give
$$
\mathbb E X_{nj}=\tfrac12(a_{nj}-a_{nj})=0,\qquad v_{nj}=a_{nj}^2,\qquad
D_n(\varepsilon)=\sum_{|a_{nj}|>\varepsilon}a_{nj}^2.
$$
For fixed $\varepsilon$ the sum is eventually zero. Also $\sum_j\mathbb E|X_{nj}|^{2+\delta}=\sum_j|a_{nj}|^{2+\delta}\le M_n^\delta$ for every $\delta>0$. For concrete unequal weights on $1\le j\le n$, take $a_{nj}=j/\sqrt{n(n+1)(2n+1)/6}$. Their squared sum is one by the sum-of-squares formula, and their maximum squared is $6n/((n+1)(2n+1))\to0$.

The transform calculation checks the scale directly. The $j$th factor is $(e^{ita_{nj}}+e^{-ita_{nj}})/2=\cos(ta_{nj})$. Taylor's formula with fourth derivative of modulus at most one gives
$$
\left|\sum_j\bigl(\cos(ta_{nj})-1\bigr)+\frac{t^2}{2}\right|
\le \frac{|t|^4}{24}\sum_j a_{nj}^4
\le \frac{|t|^4}{24}M_n^2.
$$
By $0\le 1-\cos u\le u^2/2$, the absolute sum of the increments is at most $t^2/2$ and their maximum is at most $t^2 M_n^2/2$. The product lemma gives the limit $e^{-t^2/2}$. This agrees with the Lindeberg and Lyapunov conclusions.

## Worked example. Rare Bernoulli spikes

Fix $\lambda>0$. For each $n\ge1$, use $m_n=n+\lceil\lambda\rceil$ trials and put $p_n=\lambda/m_n$, so $0<p_n<1$. Let $B_{nj}$ be independent Bernoulli variables with this success probability within each row. Define
$$
b_n=\sqrt{m_np_n(1-p_n)}=\sqrt{\lambda(1-p_n)},\qquad
X_{nj}=\frac{B_{nj}-p_n}{b_n},\qquad
S_n=\frac{\sum_{j=1}^{m_n}B_{nj}-\lambda}{b_n}.
$$
The two values of $X_{nj}$ are $(1-p_n)/b_n$ and $-p_n/b_n$. Thus the mean is zero and the second moment is
$$
v_{nj}=\frac{p_n(1-p_n)^2+(1-p_n)p_n^2}{b_n^2}=\frac1{m_n}.
$$
The row has total variance one and satisfies the Feller condition. For every fixed $\varepsilon>0$, the magnitude $p_n/b_n$ tends to zero, so eventually $\mathbb P(|X_{nj}|>\varepsilon)\le p_n\to0$, uniformly over the row. Yet the magnitude of a successful trial tends to $1/\sqrt\lambda$. For $\varepsilon=1/(2\sqrt\lambda)$, eventually exactly the successful trials contribute to the squared-tail sum:
$$
D_n(\varepsilon)=
m_n p_n\frac{(1-p_n)^2}{b_n^2}
=1-p_n\longrightarrow1.
$$

At each real $t$ the transform of the centered sum is
$$
\phi_{S_n}(t)=e^{-it\lambda/b_n}
\left(1+p_n(e^{it/b_n}-1)\right)^{m_n}.
$$
Write $z_n=p_n(e^{it/b_n}-1)$. Then $|z_n|\le2p_n\to0$, $m_n|z_n|\le2\lambda$, and $m_n z_n\to\lambda(e^{it/\sqrt\lambda}-1)$. Apply the product lemma to $m_n$ copies of $z_n$ and take the limit in the centering phase. The result is
$$
\phi_{S_n}(t)\longrightarrow
\exp\!\left(\lambda(e^{it/\sqrt\lambda}-1)-it\sqrt\lambda\right).
$$
Indeed, for $P_\lambda$ with masses $e^{-\lambda}\lambda^k/k!$ at $k=0,1,\ldots$, the exponential series gives total mass one and $\mathbb E e^{iuP_\lambda}=\exp(\lambda(e^{iu}-1))$. The displayed limit is exactly the transform of $(P_\lambda-\lambda)/\sqrt\lambda$. The same mass series gives $\mathbb EP_\lambda=\lambda$ and $\mathbb E[P_\lambda(P_\lambda-1)]=\lambda^2$ by shifting the index by one and two, so this centered limit has variance one. By Lévy, $S_n$ converges weakly to that law. It has an atom of mass $e^{-\lambda}$ at $-\sqrt\lambda$. This separates small single-term probabilities and small single-term variances from the tail control needed for the Gaussian conclusion.

## Notes on the converse

**A whole row can already be Gaussian.** Take $J_n=\{1,\ldots,n\}$, $X_{n1}=G_n$ of law $\mathcal N(0,1)$, and $X_{nj}=0$ for $j\ge2$. Constants are independent of the first variable and of one another, so all row assumptions hold. The row variance is one and $S_n=G_n$ for every $n$. For every finite $\varepsilon>0$,
$$
D_n(\varepsilon)=
\frac{2}{\sqrt{2\pi}}\int_\varepsilon^\infty x^2 e^{-x^2/2}\,dx>0,
$$
independently of $n$. The Feller maximum is one. The Gaussian limit alone therefore cannot imply the Lindeberg condition.

**With the Feller condition the converse holds.** Here is a direct argument in the same variance-one setting. Assume $\mathcal L(S_n)\Rightarrow\gamma$ and $\max_j v_{nj}\to0$. Use $t=1$ and $z_{nj}=\phi_{X_{nj}}(1)-1$. The centering bound gives $\max_j|z_{nj}|\to0$ and $\sum_j|z_{nj}|\le1/2$. The product lemma's logarithm identity gives $\log|\phi_{S_n}(1)|=\operatorname{Re}\sum_j L(z_{nj})$ for all sufficiently large $n$. The bounded cosine and sine tests give $\phi_{S_n}(1)\to e^{-1/2}$, so $\operatorname{Re}\sum_j z_{nj}\to-1/2$. Consequently
$$
\sum_j\mathbb E\!\left[\frac{X_{nj}^2}{2}-(1-\cos X_{nj})\right]
=\frac12+\operatorname{Re}\sum_j z_{nj}\longrightarrow0.
$$
The integrand function $g(x)=x^2/2-(1-\cos x)$ is nonnegative everywhere and strictly positive for $x\ne0$, since $|\sin(x/2)|<|x/2|$ there. The continuous ratio $g(x)/x^2$ for $x\ne0$ tends to $1/2$ as $|x|\to\infty$. Its infimum $c_\varepsilon$ on $|x|\ge\varepsilon>0$ is therefore positive, by compactness on the part inside a sufficiently large interval. It follows that $c_\varepsilon D_n(\varepsilon)\le\sum_j\mathbb E g(X_{nj})\to0$. This proves the claimed converse with the additional maximum-variance hypothesis.

## Lean source reading

**[Lean, read]** In the fixed Mathlib source, the real character integral has positive phase. The body of `taylor_charFun_two` uses the quadratic Taylor polynomial and the $C^2$ Taylor little-$o$ lemma for one centered unit-second-moment law. Its iid consumer substitutes $t/\sqrt n$ and uses a natural-power limit. The finite-sum product is supplied by induction on a finite index set in the dual-character version, splitting off one summand independent of the rest, then evaluated on the real inner-product form. The iid proof uses the pointwise finite-sum wrapper before turning equal factors into a power. The Lévy producer first obtains tightness and then passes convergence on character polynomials to weak convergence toward the prescribed law. Its two-way interface is consumed in the iid theorem with the specified Gaussian law.

**[Lean, read]** In A2, `P.gelf` supplies the compact Hausdorff spectrum from the closed commutative operator range. `P.specmeas` represents the matrix coefficient for one vector by a finite regular Borel measure. In `P.spec`, the selected vector is nonzero, and the constant-one test certifies that the measure is nonzero. The same measure supplies the spectral isometry and the almost-everywhere estimate and is passed through `oneStep_of` to the `FData` and `Desint` interfaces. Testing against one gives mass equal to the squared norm of the vector.

The array Taylor bound, varying-product estimate, central limit theorem, Lyapunov corollary and hand calculations above are **[Expository]** classical proofs. The pinned declarations provide the comparison interfaces and the archived consumers use their own fixed-vector spectral measure. [Classical sources and declaration map](../sources/SOURCES.md#ch12-lindeberg-array-sources) · [Chapter 12 entry](12-galois-representations-and-local-langlands.md)
