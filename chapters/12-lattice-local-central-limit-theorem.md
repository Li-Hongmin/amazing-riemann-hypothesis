# The lattice local central limit theorem for finite iid sums

**Chapter 12 · Probability companion · [Expository]**

## Motivation

The [iid CLT](12-iid-central-limit-theorem.md) gives probabilities of intervals on the scale of the standard deviation. The [Berry–Esseen bound](12-berry-esseen-normal-approximation.md) controls the error of the distribution function. Subtracting its approximations at two adjacent integers can leave an error of order $n^{-1/2}$, the same order as an atom near the center. [Cramér’s principle](12-cramer-large-deviations-for-bounded-iid-means.md) gives exponential rates for fixed deviations of the sample mean. Here we compute the mass of a single lattice point to an absolute error $o(n^{-1/2})$ uniform over the lattice.

The Gaussian supplies a density on the standardized scale. A lattice cell on that scale has width $h/(\sigma\sqrt n)$, where $h$ is the maximal spacing. The proof recovers one coefficient by orthogonality, much as a finite character average selects a coefficient in Chapter 5. [Finite character projection](05-the-square-root-barrier-core-gm.md#toy-finite-fourier-projection)

## Worked examples

### Bernoulli trials near the mean

Let $X$ be $1$ with probability $p$ and $0$ with probability $q=1-p$, where $0<p<1$ is fixed. Its mean and variance are $p$ and $pq$, its span is one, and its characteristic function is $q+pe^{it}$. Counting the choices of $k$ successes gives
$$
\mathbb P(S_n=k)=\binom nk p^kq^{n-k},\qquad 0\le k\le n.
$$
Take $k_n=\lfloor np\rfloor$ and $r_n=k_n/n$. Both $k_n$ and $n-k_n$ tend to infinity. Apply Stirling’s formula $m!\sim \sqrt{2\pi m}(m/e)^m$ to all three factorials. The powers of $n$ and $e$ cancel, leaving $(p/r_n)^{nr_n}$ and $(q/(1-r_n))^{n(1-r_n)}$. Thus
$$
\mathbb P(S_n=k_n)=
\frac{(1+o(1))e^{-nD(r_n)}}{\sqrt{2\pi n r_n(1-r_n)}},
\qquad
D(r)=r\log(r/p)+(1-r)\log((1-r)/q).
$$
Since $D(p)=D'(p)=0$ and $D''(r)=1/[r(1-r)]$ is bounded near $p$, we get $nD(r_n)=O(n^{-1})$. The central mass is therefore asymptotic to $(2\pi npq)^{-1/2}$. For $p=1/2$ and $n=2m$ it is exactly $\binom{2m}{m}/4^m\sim 1/\sqrt{\pi m}$. [Stirling’s expansion, DLMF §5.11(i)](https://dlmf.nist.gov/5.11.E3)

### Symmetric signs and a factor of two

Let $X$ be $-1$ or $1$ with probability $1/2$ each. Then $\mu=0$, $\sigma=1$, and $\phi(t)=\cos t$. If $B_n$ counts plus signs then $S_n=2B_n-n$, so
$$
\mathbb P(S_n=k)=
\begin{cases}
2^{-n}\binom{n}{(n+k)/2}, & |k|\le n,\ k\equiv n\pmod 2,\\
0,&\text{otherwise}.
\end{cases}
$$
For $n=2m$, the binomial calculation gives $\sqrt{2m}\,\mathbb P(S_{2m}=0)\to 2/\sqrt{2\pi}$. For odd $n$ the point $k=1$ uses the central binomial coefficient by symmetry and has the same scaled limit. The span is two. The error in applying the span-one formula at $k=0$ tends to $1/\sqrt{2\pi}$ along even $n$, and is exactly $1/\sqrt{2\pi}$ along odd $n$ because the point is forbidden.

In the integer inversion integral below, $(\cos t)^n e^{-ikt}$ gains the factor $(-1)^{n-k}$ under $t\mapsto t+\pi$. Over any interval of length $2\pi$ the two consecutive half-interval integrals add for legal parity and cancel for illegal parity. On legal parity the two equal contributions account for the factor of two. [Classical sign example](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=169)

### A three-point law with a hole

Take masses $1/2,1/3,1/6$ at $0,2,3$. Then $\mu=2/3+3/6=7/6$, $\mathbb EX^2=4/3+9/6=17/6$, and $\sigma^2=53/36$. The maximal span is $\gcd(2,3)=1$. Substituting $z=e^{it}$ in the probability-generating polynomial gives the characteristic function. For two trials the square of that polynomial is
$$
\left(\frac12+\frac{z^2}{3}+\frac{z^3}{6}\right)^2
=\frac14+\frac{z^2}{3}+\frac{z^3}{6}+\frac{z^4}{9}+\frac{z^5}{9}+\frac{z^6}{36}.
$$
The masses at $2$ and $3$ are $1/3$ and $1/6$. The integer $1$ is unattainable at every sample size, since each nonzero summand is at least $2$. At $n=6$ the center is $7$. Writing $7=2j+3\ell$ with nonnegative integers forces $j=2$ and $\ell=1$, leaving three zeros. Its mass is $6!/(2!\,1!\,3!)$ times $(1/3)^2(1/6)(1/2)^3$, which is $5/36$. When $n=6m$, the integer center is $7m$. The theorem below gives $\mathbb P(S_{6m}=7m)\sim 6/\sqrt{2\pi(6m)53}$.

Take $Y=1+2X$ with support $\{1,5,7\}$, maximal span $2$, mean $10/3$, and variance $53/9$. The sum of the transformed trials is $n+2S_n$, so at $n=6m$ its center is $20m$. The center has exactly the old mass and the standard deviation doubles. Dropping the span factor predicts half the correct leading mass on this legal point. The adjacent point $20m+1$ has mass zero and its standardized coordinate tends to zero.

## Definitions and statement

Let $A=\{x:\mathbb P(X=x)>0\}$ be the finite support, with $|A|\ge2$, and write $p_x=\mathbb P(X=x)$ for $x\in A$. Let $X_1,X_2,\ldots$ be independent with the common law of $X$, and set $S_n=\sum_{j=1}^n X_j$ for $n\ge1$, $\mu=\mathbb EX$ and $\sigma^2=\mathbb E(X-\mu)^2>0$. Write $g(z)=(2\pi)^{-1/2}e^{-z^2/2}$ for the standard normal density.

A lattice law has $A\subset a+h_0\mathbb Z$ for some $h_0>0$. We can take $a\in A$, since moving the base point within a containing lattice preserves that lattice. The **maximal span** is the largest admissible spacing. For integer support it equals the positive gcd of the differences $x-a$. More generally, take the gcd $d>0$ of the integers $(x-a)/h_0$. The spacing $h=h_0d$ is admissible. Bézout writes $h$ as an integer linear combination of the differences $x-a$. Every admissible spacing has all these differences as integer multiples, so $h$ is itself a positive integer multiple of that spacing. This proves maximality. The legal coset for $S_n$ is $L_n=na+h\mathbb Z$.

**Theorem (span one).** For finite integer support of maximal span one,
$$
\sup_{k\in\mathbb Z}
\left|\sigma\sqrt n\,\mathbb P(S_n=k)-
\frac{1}{\sqrt{2\pi}}\exp\left(-\frac{(k-n\mu)^2}{2n\sigma^2}\right)\right|
\longrightarrow0 .
$$

**Theorem (general maximal span).** For a nondegenerate finite lattice law of maximal span $h$,
$$
\sup_{x\in L_n}\left|
\frac{\sigma\sqrt n}{h}\,\mathbb P(S_n=x)-
g\left(\frac{x-n\mu}{\sigma\sqrt n}\right)\right|\longrightarrow0 .
$$
For $x\notin L_n$ the mass is exactly zero. The result also holds uniformly over $\mathbb R$ with the Gaussian term multiplied by $\mathbf 1_{L_n}(x)$.

## Lemma 1. Independent products and lattice inversion

The positive-phase characteristic function is $\phi(t)=\mathbb E e^{itX}=\sum_{x\in A}p_xe^{itx}$. Independence gives the product law on $A^n$, so
$$
\mathbb E e^{itS_n}
=\sum_{(x_1,\ldots,x_n)\in A^n}\prod_{j=1}^n p_{x_j}e^{itx_j}
=\phi(t)^n .
$$
For a finite law $W$ on $b+h\mathbb Z$ and $k\in b+h\mathbb Z$,
$$
\mathbb P(W=k)=\frac{h}{2\pi}\int_{-\pi/h}^{\pi/h}e^{-itk}\mathbb E e^{itW}\,dt .
$$

**Proof.** For $w,k\in b+h\mathbb Z$ write $w-k=hm$, $m\in\mathbb Z$. With $\theta=ht$, the normalized integral of $e^{it(w-k)}$ becomes $(2\pi)^{-1}\int_{-\pi}^{\pi}e^{im\theta}\,d\theta$. It is one for $m=0$ and zero otherwise by evaluating the antiderivative. Multiply by $\mathbb P(W=w)$ and integrate the finite sum term by term. The lattice condition on $k$ gives exactly the integer difference needed for orthogonality. For $k$ outside the coset the support gives zero probability. $\square$

With frequency $\xi=t/(2\pi)$ the inversion kernel is $e^{-2\pi i\xi k}$ and the normalized measure is $h\,d\xi$ on $[-1/(2h),1/(2h)]$. Chapter 14 takes the negative sign for the forward transform. Applied to the probability measure, the characteristic function equals that forward transform evaluated at $\xi=-t/(2\pi)$. [Chapter 14 Fourier convention](14-hilbert-transform.md#definitions-and-theorem)

## Lemma 2. Frequencies of modulus one and the spectral gap

For every real $t$, $|\phi(t)|=1$ if and only if all phases $e^{itx}$ agree on $A$. For maximal span $h$ this is equivalent to $th\in2\pi\mathbb Z$.

**Proof.** Expanding the squared modulus and taking real parts gives
$$
1-|\phi(t)|^2=\sum_{x,y\in A}p_xp_y\bigl(1-\cos(t(x-y))\bigr).
$$
The weights are positive and the terms nonnegative. The sum vanishes exactly when every $t(x-y)$ belongs to $2\pi\mathbb Z$. This is equality of the phases and follows from $th\in2\pi\mathbb Z$ by the lattice condition. Conversely, the Bézout identity for $h$ gives $th\in2\pi\mathbb Z$ from equality of the phases. $\square$

For span one and $0<\delta<\pi$, the compact set $\{t:\delta\le|t|\le\pi\}$ contains no modulus-one frequency. The continuous function $|\phi|$ attains a maximum $\rho<1$ there, including both endpoints. For span $h$, the same argument applies on $\delta\le|t|\le\pi/h$ with $0<\delta<\pi/h$.

## Lemma 3. The centered expansion and scaled domination

Let $\psi(t)=\mathbb E e^{it(X-\mu)}=e^{-it\mu}\phi(t)$. Taylor’s formula along a real segment gives $e^{iv}=1+iv-v^2/2+R(v)$ with $|R(v)|\le |v|^3/6$, by integrating the remainder with third derivative of modulus one. Since the centered first moment is zero,
$$
\psi(t)=1-\sigma^2t^2/2+O(|t|^3),\qquad
\left|\psi(t)-1+\sigma^2t^2/2\right|\le |t|^3\mathbb E|X-\mu|^3/6 .
$$
Choose $\delta>0$ with $\sigma^2\delta^2/2\le1$ and so small that the remainder has modulus at most $\sigma^2t^2/4$ on $|t|\le\delta$. Then
$$
|\psi(t)|\le1-\sigma^2t^2/4\le e^{-\sigma^2t^2/4}\qquad (|t|\le\delta).
$$
Put $b_n=\sigma\sqrt n$. For fixed $u\in\mathbb R$, the expansion gives $\psi(u/b_n)=1-u^2/(2n)+O_u(n^{-3/2})$. The [integer-power lemma](12-iid-central-limit-theorem.md#lemma-integer-powers-of-complex-numbers-near-one) gives $\psi(u/b_n)^n\to e^{-u^2/2}$. On $|u|\le\delta b_n$ the power has modulus at most $e^{-u^2/4}$. Centering preserves $|\psi|=|\phi|$, so the gap of Lemma 2 applies as well.

## Proof of the local limit theorems

First take integer support of maximal span one. Write $z_{n,k}=(k-n\mu)/b_n$. Apply Lemma 1 to $W=S_n$, substitute $\phi(t)^n=e^{itn\mu}\psi(t)^n$, and set $u=b_n t$. This gives
$$
b_n\mathbb P(S_n=k)=\frac1{2\pi}\int_{-\pi b_n}^{\pi b_n} e^{-iu z_{n,k}}\psi(u/b_n)^n\,du .
$$
The [Gaussian kernel lemma](12-characteristic-functions-and-levy-continuity.md#lemma-the-gaussian-kernel) gives $g(z)=(2\pi)^{-1}\int_{\mathbb R}e^{-iuz}e^{-u^2/2}\,du$. Subtract at $z=z_{n,k}$, use the modulus-one phase, and split at $\delta b_n$ with $\delta<\pi$ as in Lemma 3. For any $R>0$ and $n$ sufficiently large that $R\le\delta b_n$, we obtain
$$
\begin{aligned}
2\pi\sup_{k\in\mathbb Z}|b_n\mathbb P(S_n=k)-g(z_{n,k})|
&\le \int_{-R}^R\left|\psi(u/b_n)^n-e^{-u^2/2}\right|\,du\\
&\quad+\int_{|u|>R}e^{-u^2/4}\,du+\int_{|u|>R}e^{-u^2/2}\,du\\
&\quad+2(\pi-\delta)b_n\rho^n .
\end{aligned}
$$
The first tail bounds the power on $R<|u|\le\delta b_n$. The second covers the entire Gaussian complement $|u|>R$, including frequencies beyond the inversion interval. The last term bounds the power on $\delta b_n<|u|\le\pi b_n$. For $c>0$ we have $\int_{|u|>R}e^{-cu^2}\,du\le e^{-cR^2}/(cR)$ by using $1\le u/R$ for $u>R$ and integrating. Fix $R$ to make both tails arbitrarily small. The first term tends to zero by dominated convergence on $[-R,R]$, with bound $2$. The last tends to zero since $\rho<1$ and $b_n=\sigma\sqrt n$. This proves the uniform limit.

For maximal span $h$, apply the first theorem to $Y_j=(X_j-a)/h$. Its support is integral with span one by maximality. The mean is $(\mu-a)/h$ and the standard deviation is $\sigma/h$. On $L_n$, the event $S_n=x$ is equivalent to $\sum_jY_j=(x-na)/h$. The standardized coordinate is still $(x-n\mu)/(\sigma\sqrt n)$, and the correspondence between $x$ and the integer coordinate is bijective. Each summand lies in $a+h\mathbb Z$, so both the probability and the Gaussian masked by $\mathbf 1_{L_n}$ vanish outside $L_n$. $\square$

## Notes and hypothesis boundaries

**Endpoints and relative accuracy.** Let $\alpha=\min A$ and $\beta=\max A$. The sum lies in $[n\alpha,n\beta]$ almost surely. Its endpoint masses are $p_\alpha^n$ and $p_\beta^n$, because equality at an endpoint forces each summand to equal it. Since $\alpha<\mu<\beta$, at or beyond the endpoints $|x-n\mu|/b_n\ge c\sqrt n$ with $c=\min(\mu-\alpha,\beta-\mu)/\sigma>0$. The Gaussian is bounded there by $g(0)e^{-c^2n/2}$, and the scaled endpoint masses tend to zero. These endpoint probabilities give their own exact exponential rates. The uniform theorem gives absolute error on scaled masses. On legal points with $|x-n\mu|\le M b_n$ for fixed $M$, the Gaussian is bounded below by $g(M)>0$. Division gives a uniform ratio asymptotic there and shows that all these points are attained for sufficiently large $n$.

**Degeneracy.** If $A=\{a\}$ then $\sigma=0$, every positive spacing is admissible, and $S_n=na$ almost surely. The stated scaling requires positive variance and a finite maximal span.

**Reading route.** Allow 60–100 minutes including examples. Check the central binomial mass and the sign integral over two half-intervals. Then locate each term in the uniform error bound. As an exercise, explain why the sign calculation on the full interval of length $2\pi$ needs a second contribution. Lemma 2 locates the additional modulus-one frequencies and translation by $\pi$ gives their phase.

**Classical source [Expository].** Durrett’s §3.5, Theorems 3.5.2–3.5.3, gives the modulus-one criterion and the lattice local limit theorem under finite variance. This companion proves the finite-support case. The fixed source search located the ordinary weak iid CLT and adjacent Fourier and integration declarations, with no complete lattice local CLT located in the fixed Mathlib or A2 source. [Sources and statement map](../sources/SOURCES.md#ch12-lattice-local-clt-sources)

**Formal source comparison [Lean, read].** The pinned characteristic function uses positive phase, and its independent finite-sum product is consumed by the ordinary iid CLT. In A2, <code>fourAe</code> uses Fourier Fubini to identify two representatives of a real-line transform. Its actual consumers <code>fourConv</code> and <code>planch</code> use the identification for a convolution multiplier and a weighted kernel estimate. [Fixed bodies and consumers](../sources/SOURCES.md#ch12-lattice-local-clt-sources)

[Return to Chapter 12](12-galois-representations-and-local-langlands.md#124-lemmas-and-proofs).
