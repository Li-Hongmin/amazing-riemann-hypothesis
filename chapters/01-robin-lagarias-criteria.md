# Robin's and Lagarias's criteria: the size of $\sigma(n)$ and the Riemann hypothesis

<a id="robin-lagarias"></a>

> **[Expository]** Classical companion to Chapter 1. It proves Gronwall's theorem $\limsup\sigma(n)/(n\log\log n)=e^\gamma$ from Mertens' product theorem, and then the three-way equivalence: the Riemann hypothesis holds if and only if $\sigma(n)<e^\gamma n\log\log n$ for every $n>5040$ (Robin), if and only if $\sigma(n)\le H_n+\exp(H_n)\log H_n$ for every $n\ge1$ (Lagarias). The direction "RH false $\Rightarrow$ both inequalities fail infinitely often" is proved in full from the Landau–Pólya principle of the [Landau companion](03-landau-oscillation.md#landau-oscillation), following Nicolas's method. The direction "RH $\Rightarrow$ Robin" is proved from two explicit RH bounds quoted with page numbers (Schoenfeld 1976 and Nicolas 2012) and a computation certificate for all colossally abundant numbers whose largest prime factor is below $10^9$. The last section explains how these statements relate to the statement checked in [Chapter 1](01-statement-and-fidelity.md#12-mathlibs-riemann-hypothesis). [Sources and declaration map](../sources/SOURCES.md#ch01-robin-lagarias-sources)

## Motivation

Chapter 1 checks that the archive's final theorem is Mathlib's `RiemannHypothesis`, a statement about the zeros of a meromorphic function. Number theorists know many statements about integers that are equivalent to it. The one with the least analysis in its statement is about the sum of divisors $\sigma(n)=\sum_{d\mid n}d$.

The average of $\sigma(n)/n$ is $\pi^2/6$, but along special integers it grows without bound. Highly divisible numbers such as $5040=2^4\cdot3^2\cdot5\cdot7$ have $\sigma(n)/n=3.838$. Gronwall proved in 1913 that the largest possible order is $e^\gamma\log\log n$, where $\gamma$ is Euler's constant and $e^\gamma=1.7810724\ldots$ [Gronwall1913, (25), p. 119]. In 1984 Robin showed that the Riemann hypothesis is the statement that this extreme order is never reached from above after $5040$:
$$\text{RH}\iff\sigma(n)<e^\gamma n\log\log n\quad\text{for all }n>5040.$$
In 2002 Lagarias replaced $e^\gamma\log\log n$ by an expression in the harmonic numbers $H_n=1+\frac12+\cdots+\frac1n$ and removed the exceptional range:
$$\text{RH}\iff\sigma(n)\le H_n+\exp(H_n)\log H_n\quad\text{for all }n\ge1$$
[Lagarias2002, Theorem 1.1].

Why can a statement about divisors detect zeros of $\zeta$? Because $\sigma(n)/n$ is a product over the primes dividing $n$, and for the best $n$ it is essentially the Mertens product $\prod_{p\le x}p/(p-1)$, while $\log n$ is essentially $\theta(x)=\sum_{p\le x}\log p$. The comparison between $\prod_{p\le x}p/(p-1)$ and $e^\gamma\log\theta(x)$ is governed by the error term of the prime number theorem at the scale $x^{-1/2}$, and that is where the zeros of $\zeta$ enter. Under RH the two quantities differ by a factor of about $1+(2+\beta)/(\sqrt x\log x)$ at most, with $\beta=\sum_\rho1/(\rho(1-\rho))=0.0462$, while the extra prime powers in an optimal $n$ cost a factor of about $1-2\sqrt2/(\sqrt x\log x)$. Robin's inequality holds because $2\sqrt2>2+\beta$. If RH fails, a zero with real part $\Theta>\frac12$ produces fluctuations of size $x^{\Theta-1-\varepsilon}$, which are much larger than $x^{-1/2}$, and some $n$ violate the inequality.

## Examples

All numbers below come from three no-argument scripts in the run directory listed in the [source register](../sources/SOURCES.md#ch01-robin-lagarias-sources): `numerics.py` (pure Python, $226$ s CPU, 15 checks), `ca_certificate.py` ($18$ s CPU) and `explicit_lemma_check.py` (20 checks). They are a computation certificate, not part of a proof, except where the proof of Theorem 3 says explicitly that it uses them. Write
$$G(n)=\frac{\sigma(n)}{n\log\log n}\qquad(n\ge3).$$

**1. The Robin ratio up to $10^6$.** The values of $\sigma(n)$ for $n\le10^6$ come from a smallest-prime-factor sieve. The ratio $G(n)$ is largest at $n=3$ ($G(3)=14.18$, because $\log\log3=0.094$), and decreases on average. Around $5040$:

| $n$ | $\sigma(n)$ | $\sigma(n)/n$ | $e^\gamma\log\log n$ | $G(n)$ | Robin |
|---|---|---|---|---|---|
| $2520$ | $9360$ | $3.714286$ | $3.665838$ | $1.804611$ | fails |
| $3360$ | $12096$ | $3.600000$ | $3.730087$ | $1.718957$ | holds |
| $4320$ | $15120$ | $3.500000$ | $3.784377$ | $1.647234$ | holds |
| $5040$ | $19344$ | $3.838095$ | $3.816877$ | $1.790973$ | fails |
| $7560$ | $28800$ | $3.809524$ | $3.899634$ | $1.739917$ | holds |
| $10080$ | $39312$ | $3.900000$ | $3.956103$ | $1.755814$ | holds |
| $27720$ | $112320$ | $4.051948$ | $4.141556$ | $1.742537$ | holds |
| $55440$ | $232128$ | $4.187013$ | $4.258323$ | $1.751247$ | holds |

On $(5040,10^5]$ the maximum of $G$ is $G(10080)=1.755814$, which is $0.0253$ below $e^\gamma$. The next largest values are at $55440$, $27720$, $7560$ and $15120$. On $(10^5,10^6]$ the maximum is $G(110880)=1.734849$. No $n$ in $(5040,10^6]$ violates Robin's inequality, and $\lvert G(n)-e^\gamma\rvert\ge1.5\cdot10^{-3}$ for all $3\le n\le10^6$, so double precision decides every case.

**2. Lagarias's inequality for small $n$.** With $H_n$ computed exactly as a fraction and the right side evaluated to 50 digits:

| $n$ | $1$ | $2$ | $3$ | $4$ | $6$ | $8$ | $12$ | $24$ | $30$ | $2520$ | $5040$ |
|---|---|---|---|---|---|---|---|---|---|---|---|
| $\sigma(n)$ | $1$ | $3$ | $4$ | $7$ | $12$ | $15$ | $28$ | $60$ | $72$ | $9360$ | $19344$ |
| $H_n+e^{H_n}\log H_n$ | $1$ | $3.3172$ | $5.6245$ | $7.9780$ | $12.8342$ | $17.8633$ | $28.3218$ | $61.7575$ | $79.2375$ | $9567.49$ | $19836.32$ |

Equality holds at $n=1$, where $H_1=1$ and $\log H_1=0$. For $2\le n\le5040$ the inequality is strict; the smallest relative slack $(\text{right}-\sigma(n))/\text{right}$ is $0.01136$, at $n=12$. A double-precision sweep finds the same minimum, still at $n=12$, for $2\le n\le10^6$. Lagarias reports the same exhaustive check for $n\le5040$, made by E. Rains [Lagarias2002, p. 8].

**3. Colossally abundant numbers.** These are the maximizers of $\sigma(n)/n^{1+\varepsilon}$ (Definition 3 below). The first ten (excluding $1$) are
$$2,\ 6,\ 12,\ 60,\ 120,\ 360,\ 2520,\ 5040,\ 55440,\ 720720.$$
Each is the previous one times a prime: $3,2,5,2,3,7,2,11,13$. The number $10080$ is superabundant but not colossally abundant.

| $N$ | new prime | $\sigma(N)/N$ | $G(N)$ |
|---|---|---|---|
| $2520$ | $7$ | $3.714286$ | $1.804611$ |
| $5040$ | $2$ | $3.838095$ | $1.790973$ |
| $55440$ | $11$ | $4.187013$ | $1.751247$ |
| $720720$ | $13$ | $4.509091$ | $1.733065$ |
| $21621600$ | $5$ | $4.855944$ | $1.717900$ |
| $367567200$ | $17$ | $5.141588$ | $1.724349$ |
| $160626866400$ | $23$ | $5.647511$ | $1.737447$ |

After the dip near $2\cdot10^7$, $G(N)$ climbs slowly back toward $e^\gamma$ from below. Along all colossally abundant numbers with largest prime factor $x\le999999937$ (more than $5\cdot10^7$ numbers), the largest value of $\sigma(N)/(e^\gamma N\log\log N)$ is $0.999998793$, attained at the last one, where $\log N=1.00001453\cdot10^9$ and $\sigma(N)/N=36.9096$. At the sampled points between $x=10^5$ and $x=10^9$ the normalized gap $(e^\gamma\log\log N-\sigma(N)/N)\sqrt{\log N}$ lies between $1.34$ and $1.49$, close to Ramanujan's constant $e^\gamma(2\sqrt2-4-\gamma+\log4\pi)=1.3932$ of Remark 3.

**4. Mertens' product against $\log\theta(x)$.** Write $M(x)=\prod_{p\le x}p/(p-1)$.

| $x$ | $10$ | $10^2$ | $10^3$ | $10^4$ | $10^5$ | $10^6$ | $2\cdot10^6$ |
|---|---|---|---|---|---|---|---|
| $M(x)/(e^\gamma\log x)$ | $1.06679$ | $1.01332$ | $1.00388$ | $1.00123$ | $1.000304$ | $1.0000389$ | $1.0000497$ |
| $M(x)/(e^\gamma\log\theta(x))$ | $1.46514$ | $1.05396$ | $1.01043$ | $1.00237$ | $1.000578$ | $1.0001488$ | $1.0000984$ |
| $\bigl(\frac{M(x)}{e^\gamma\log\theta(x)}-1\bigr)\sqrt x\log x$ | $3.39$ | $2.49$ | $2.28$ | $2.18$ | $2.10$ | $2.06$ | $2.02$ |

The last row approaches $2$; under RH its limit points lie in $[2-\beta,2+\beta]=[1.954,2.046]$ [Nicolas1983, Thm 3(b), p. 376]. The comparison with $\log\theta(x)$ rather than $\log x$ is the one that matters for $\sigma$, because $\log n\approx\theta(x)$ for the optimal $n$.

### Anti-control: the 27 exceptions up to 5040

Exactly $27$ integers $2\le n\le5040$ satisfy $\sigma(n)\ge e^\gamma n\log\log n$:
$$2,3,4,5,6,8,9,10,12,16,18,20,24,30,36,48,60,72,84,120,180,240,360,720,840,2520,5040.$$
(For $n=1$, $\log\log1$ is undefined; Choie, Lichiardopol, Moree and Solé include it and list $28$ numbers [CLMS2007, p. 358].) The reasons are of two kinds.

- **Small $n$.** For $n<e^e=15.15$ we have $\log\log n<1$, and for $n=2$ even $\log\log2<0$. Nine exceptions come from this range: $2,3,4,5,6,8,9,10,12$.
- **Many small primes.** The other $18$ exceptions, $16\le n\le5040$, are all $7$-smooth and fifth-power free. At this size $\log\log n$ is only about $2$, so $\sigma(n)/n=\prod_{p^a\Vert n}(1+p^{-1}+\cdots+p^{-a})$ exceeds $e^\gamma\log\log n$ as soon as $n$ contains the right small prime powers. Sixteen of the 27 are superabundant ($\sigma(m)/m<\sigma(n)/n$ for all $m<n$). The other eleven, $3,5,8,9,10,16,18,20,30,72,84$, are not.

The exceptions stop at $5040$ because the next step costs too much: $55440=5040\cdot11$ multiplies $\sigma(n)/n$ by $12/11=1.0909$, while $\log\log n$ grows from $2.1430$ to $2.3909$, a factor of $1.1157$. The table in Example 1 shows that $G$ never returns above $e^\gamma$ up to $10^6$. Theorem 3 below shows that under RH this persists for every $n>5040$.

The second anti-control concerns the proof. Robin's inequality is a statement with a sharp constant, and a cruder comparison does not prove it. Under RH, Schoenfeld's bound $\lvert M(x)/(e^\gamma\log x)-1\rvert<(3\log x+5)/(8\pi\sqrt x)$ [Schoenfeld1976, (6.24), p. 341] has an error of order $\log x/\sqrt x$, and this is larger than the whole margin $0.78/(\sqrt x\log x)$ in the heuristic of the Motivation. A proof of Robin's inequality under RH needs the second-order term $2/(\sqrt x\log x)$ in the Mertens product, which Nicolas's estimate (I8) below supplies.

## Definitions and inputs

Throughout, $p$ and $q$ denote primes, $p_k$ is the $k$-th prime, $\gamma$ is Euler's constant, and
$$\theta(x)=\sum_{p\le x}\log p,\qquad\psi(x)=\sum_{p^k\le x}\log p,\qquad R(x)=\psi(x)-x,\qquad M(x)=\prod_{p\le x}\frac p{p-1}.$$
$H_n=\sum_{k\le n}1/k$. For $n\ge3$, $G(n)=\sigma(n)/(n\log\log n)$. Following Nicolas, for $x\ge2$ put
$$f(x)=e^\gamma\log\theta(x)\prod_{p\le x}\Bigl(1-\frac1p\Bigr)=\frac{e^\gamma\log\theta(x)}{M(x)}.$$
$\Theta=\sup\{\Re\rho:\zeta(\rho)=0,\ \Re\rho>0\}$; so $\frac12\le\Theta\le1$, and RH is the statement $\Theta=\frac12$ (the zeros are symmetric under $\rho\mapsto1-\bar\rho$). Finally $\beta=\sum_\rho1/(\rho(1-\rho))=2+\gamma-\log4\pi=0.0461914\ldots$ [Nicolas2012, (1.3)].

**Definition 1 (Robin's and Lagarias's inequalities).** *Robin's inequality at $n\ge3$* is $\sigma(n)<e^\gamma n\log\log n$. *Lagarias's inequality at $n\ge1$* is $\sigma(n)\le H_n+\exp(H_n)\log H_n$.

**Definition 2 (critical values).** For a prime $p$ and $a\ge1$ let
$$\varepsilon(p,a)=\frac{\log\bigl(1+1/(p+p^2+\cdots+p^a)\bigr)}{\log p},$$
and let $\mathcal E$ be the set of all these numbers. For $\varepsilon>0$ let $a_p(\varepsilon)$ be the number of $a\ge1$ with $\varepsilon(p,a)>\varepsilon$, and
$$N_\varepsilon=\prod_pp^{a_p(\varepsilon)},\qquad F_\varepsilon(n)=\frac{\sigma(n)}{n^{1+\varepsilon}}.$$
Since $\varepsilon(p,1)\to0$ as $p\to\infty$, only finitely many $a_p(\varepsilon)$ are nonzero.

**Definition 3 (colossally abundant numbers).** An integer $n>1$ is *colossally abundant* (CA) if $n=N_\varepsilon$ for some $\varepsilon>0$ with $\varepsilon\notin\mathcal E$. (For $\varepsilon>\varepsilon(2,1)=0.585$ one gets $N_\varepsilon=1$, which we exclude.)

Alaoglu and Erdős define CA numbers as the $n$ that maximize $F_\varepsilon$ for some $\varepsilon>0$, with strict inequality against larger $k$ [AlaogluErdos1944, §3, pp. 454–455]. Their Theorem 10 gives the exponent $k_q(\varepsilon)=\bigl[\log\{(q^{1+\varepsilon}-1)/(q^\varepsilon-1)\}/\log q\bigr]-1$, where $[\,\cdot\,]$ is the greatest integer *less than* its argument [AlaogluErdos1944, Theorem 10, p. 455]. The computation in Lemma 3(2) shows that $\varepsilon(q,a)>\varepsilon$ is equivalent to $q^{a+1}<(q^{1+\varepsilon}-1)/(q^\varepsilon-1)$, so $k_q(\varepsilon)=a_q(\varepsilon)$, and Lemma 3 shows that the two definitions give the same numbers.

The proofs use the following inputs. The first six are unconditional.

- **(I1) Mertens' theorem.** $M(x)=e^\gamma\log x\,(1+o(1))$. Mertens proved $\prod_{q\le G}(1-1/q)^{-1}=e^{\mathfrak C+\delta'}\log G$ with $\mathfrak C$ Euler's constant and $\lvert\delta'\rvert<\frac4{\log(G+1)}+\frac2{G\log G}+\frac1{2G}$ [Mertens1874, (15), p. 53] [Paper]. Rosser and Schoenfeld give the explicit form $e^\gamma\log x\,(1-\frac1{2\log^2x})<M(x)<e^\gamma\log x\,(1+\frac1{\log^2x})$ for $x>1$ [RosserSchoenfeld1962, (3.28), (3.30), p. 70] [Paper].
- **(I2) Chebyshev lower bound.** $\theta(x)>x(1-\frac1{2\log x})$ for $x\ge563$ [RosserSchoenfeld1962, Theorem 4, (3.14), p. 70] [Paper].
- **(I3) Chebyshev upper bound.** $\theta(x)\le x\log4$ for $x\ge0$. In Mathlib this is `primorial_le_four_pow` (`Mathlib/NumberTheory/Primorial.lean:142`), and the archive restates it as `ChebyshevThetaBound.intersectionNumber_baseChange` (`GroundTheory/HeightsAndTheta/Heights/RemainderTerms/Elementary.lean:157`) [Lean].
- **(I4) Harmonic numbers and Bertrand.** $\log n+\gamma<H_n<\log(n+1)+\gamma$ for $n\ge1$: Mathlib's `eulerMascheroniSeq_lt_eulerMascheroniConstant` and `eulerMascheroniConstant_lt_eulerMascheroniSeq'` (`Mathlib/NumberTheory/Harmonic/EulerMascheroni.lean:156,161`), with $\texttt{eulerMascheroniSeq}\,n=H_n-\log(n+1)$ and $\texttt{eulerMascheroniSeq'}\,n=H_n-\log n$ for $n\ge1$ [Lean]. Bertrand's postulate is `Nat.exists_prime_lt_and_le_two_mul` (`Mathlib/NumberTheory/Bertrand.lean:222`) [Lean].
- **(I5) Landau's principle.** [Theorem 2 of the Landau companion](03-landau-oscillation.md#the-landaupólya-continuation-principle): a Laplace transform of an eventually one-signed function that continues holomorphically along a real ray $(\theta,\infty)$, and meromorphically to $\Re s>\theta$, has no poles in $\Re s>\theta$. Its [Lemma 4](03-landau-oscillation.md#schmidts-oscillation-theorem): for $\Re s>1$, $\Phi(s)=\frac{\zeta'(s)}{s\zeta(s)}+\frac1{s-1}=-\int_1^\infty R(x)x^{-s-1}\,dx$; $\Phi$ is meromorphic on $\Re s>0$, holomorphic on $(0,\infty)$, with poles exactly at the zeros $\rho$, of residue $m(\rho)/\rho$. Both are proved there [Expository].
- **(I6) Prime number theorem.** $R(x)=O(x\exp(-c\sqrt{\log x}))$, [Theorem C of the PNT companion](04-truncated-explicit-formula-pnt.md#theorem-c-the-prime-number-theorem-with-classical-error-term) [Expository]. We use only $R(x)=O(x/\log^3x)$.

The last two inputs assume RH. They are used only in Lemma 8 and Lemma 9.

- **(I7) Schoenfeld.** If RH holds, then $\lvert\theta(x)-x\rvert<T(x):=\frac1{8\pi}\sqrt x\log^2x$ for $x\ge599$ [Schoenfeld1976, Theorem 10, (6.3), p. 337] [Paper].
- **(I8) Nicolas.** If RH holds, then for $x\ge10^9$
$$\log f(x)\ge-\frac{2+W(x)}{\sqrt x\log x}+\frac{0.055}{\sqrt x\log^2x},\qquad W(x)=\sum_\rho\frac{x^{i\Im\rho}}{\rho(1-\rho)},\quad\lvert W(x)\rvert\le\beta$$
[Nicolas2012, Proposition 2.1, (2.16), with (1.18)–(1.19); arXiv pp. 3 and 8] [Paper]. In particular $M(x)\le e^\gamma\log\theta(x)\exp\bigl((2+\beta)/(\sqrt x\log x)\bigr)$ for $x\ge10^9$.

## Lemmas

**Lemma 1 (the product formula).** *If $n=\prod_pp^{a_p}$, then*
$$\frac{\sigma(n)}n=\prod_{p\mid n}\frac{1-p^{-a_p-1}}{1-p^{-1}}<\prod_{p\mid n}\frac p{p-1}.$$
*If $n$ has exactly $k$ prime factors, then $\prod_{p\mid n}\frac p{p-1}\le M(p_k)$ and $\log n\ge\theta(p_k)$.*

*Proof.* $\sigma$ is multiplicative and $\sigma(p^a)=(p^{a+1}-1)/(p-1)$, which gives the identity; each numerator is $<1$. If $q_1<\cdots<q_k$ are the prime factors of $n$, then $q_i\ge p_i$. Since $t\mapsto t/(t-1)$ decreases, $\prod q_i/(q_i-1)\le\prod_{i\le k}p_i/(p_i-1)=M(p_k)$, and $n\ge q_1\cdots q_k\ge p_1\cdots p_k=e^{\theta(p_k)}$. $\square$

**Lemma 2 (harmonic numbers).** *For $n\ge3$:*

1. *$\exp(H_n)>e^\gamma n$ and $\log H_n>\log\log n>0$;*
2. *$H_n+\exp(H_n)\log H_n\le e^\gamma n\log\log n+4n/\log n$.*

*Proof.* (1) is (I4), $H_n>\log n+\gamma$, with $\log n>1$ for $n\ge3$. For (2) let $\ell=\log n\ge\log3$. By (I4), $H_n<\gamma+\log(n+1)\le\gamma+\ell+\frac1n$, so $\exp(H_n)<e^\gamma(n+1)$, $H_n\le\ell+0.911$ (because $\gamma+\frac13<0.911$), and
$$\log H_n<\log\ell+\log\Bigl(1+\frac{0.911}\ell\Bigr)\le\log\log n+\frac{0.911}\ell.$$
Hence $H_n+\exp(H_n)\log H_n<e^\gamma n\log\log n+B$ with $B=e^\gamma\log\ell+\ell+0.911+0.911e^\gamma(n+1)/\ell$. Using $\log\ell\le\ell/e$, $\ell^2\le\frac4{e^2}n<0.55n$, $\ell\le n/e$ and $n+1\le\frac43n$, one gets $\ell B\le1.655\ell^2+0.911\ell+1.623(n+1)\le0.91n+0.34n+2.17n<4n$. $\square$

`numerics.py` confirms (1) and (2) for $3\le n\le10^6$; the largest value of $\bigl(H_n+e^{H_n}\log H_n-e^\gamma n\log\log n\bigr)/(n/\log n)$ there is $1.98$. Lagarias proves the bound with $7n/\log n$ for $n\ge20$ [Lagarias2002, Lemma 3.2, p. 7].

**Lemma 3 (the maximizers of $\sigma(n)/n^{1+\varepsilon}$).** *Fix $\varepsilon>0$.*

1. *$\varepsilon(p,a)$ is strictly decreasing in $a$ for fixed $p$ and strictly decreasing in $p$ for fixed $a$.*
2. *Put $\varphi_p(a)=\sigma(p^a)/p^{a(1+\varepsilon)}$. Then $\varphi_p(a)>\varphi_p(a-1)$, $=\varphi_p(a-1)$ or $<\varphi_p(a-1)$ according as $\varepsilon<\varepsilon(p,a)$, $\varepsilon=\varepsilon(p,a)$ or $\varepsilon>\varepsilon(p,a)$.*
3. *If $\varepsilon\notin\mathcal E$, then $F_\varepsilon(n)<F_\varepsilon(N_\varepsilon)$ for every $n\ne N_\varepsilon$.*
4. *If $\varepsilon_0\in\mathcal E$, then $n$ maximizes $F_{\varepsilon_0}$ exactly when $a_p(\varepsilon_0)\le v_p(n)\le a_p^-(\varepsilon_0)$ for all $p$, where $a_p^-(\varepsilon_0)=\#\{a\ge1:\varepsilon(p,a)\ge\varepsilon_0\}$.*
5. *As $\varepsilon$ decreases, $N_\varepsilon$ changes only at points of $\mathcal E$, and each change multiplies it by an integer $>1$. List the CA numbers as $C_1<C_2<\cdots$. Then $C_j\to\infty$, and for each $j$ there is $\varepsilon_0\in\mathcal E$ such that $C_j$ and $C_{j+1}$ both maximize $F_{\varepsilon_0}$.*

*Proof.* (1) $p+\cdots+p^a$ increases in $a$ and in $p$, and so does $\log p$.

(2) $\varphi_p(a)/\varphi_p(a-1)=\frac{p^{a+1}-1}{p^a-1}p^{-1-\varepsilon}=\frac{p^{a+1}-1}{p^{a+1}-p}p^{-\varepsilon}$. Since $\frac{p^{a+1}-1}{p^{a+1}-p}=1+\frac1{p+\cdots+p^a}$, the ratio is $>1$, $=1$ or $<1$ according as $\varepsilon\log p$ is $<$, $=$ or $>$ the logarithm of this number, that is, as $\varepsilon<$, $=$ or $>\varepsilon(p,a)$. Rearranging $\frac{p^{a+1}-1}{p^{a+1}-p}>p^\varepsilon$ gives $p^{a+1}<(p^{1+\varepsilon}-1)/(p^\varepsilon-1)$, the form used by Alaoglu and Erdős.

(3) $F_\varepsilon(n)=\prod_p\varphi_p(v_p(n))$, with $\varphi_p(0)=1$. By (1) and (2), $\varphi_p$ is strictly increasing on $\{0,\ldots,a_p(\varepsilon)\}$ and strictly decreasing from there on, because $\varepsilon\ne\varepsilon(p,a)$ for all $a$. So each factor is maximized exactly at $a_p(\varepsilon)$, and $F_\varepsilon(n)\le\prod_p\varphi_p(a_p(\varepsilon))=F_\varepsilon(N_\varepsilon)$ with equality only if $v_p(n)=a_p(\varepsilon)$ for all $p$.

(4) Now $\varphi_p$ is constant exactly across the steps $a$ with $\varepsilon(p,a)=\varepsilon_0$; these $a$ form the range $a_p(\varepsilon_0)<a\le a_p^-(\varepsilon_0)$. Argue as in (3).

(5) $a_p(\varepsilon)$ is a nonincreasing step function of $\varepsilon$ that jumps only at points of $\mathcal E$. The set $\mathcal E\cap[\eta,\infty)$ is finite for each $\eta>0$, because $\varepsilon(p,a)\le1/((p+\cdots+p^a)\log p)\le1/(p^a\log2)$. Let $\varepsilon_0\in\mathcal E$, and let $\varepsilon_+>\varepsilon_0>\varepsilon_-$ be so close to $\varepsilon_0$ that $[\varepsilon_-,\varepsilon_+]\cap\mathcal E=\{\varepsilon_0\}$. Then $a_p(\varepsilon_+)=a_p(\varepsilon_0)$ and $a_p(\varepsilon_-)=a_p^-(\varepsilon_0)$. By (4), $N_{\varepsilon_+}$ and $N_{\varepsilon_-}$ both maximize $F_{\varepsilon_0}$, and $N_{\varepsilon_-}/N_{\varepsilon_+}=\prod_pp^{a_p^-(\varepsilon_0)-a_p(\varepsilon_0)}>1$. These are consecutive CA numbers, and every pair of consecutive CA numbers arises in this way. Finally $C_j\to\infty$ because $a_p(\varepsilon)\ge1$ for all $p$ with $\varepsilon(p,1)>\varepsilon$, a set that grows without bound as $\varepsilon\downarrow0$. $\square$

When two critical values $\varepsilon(p,a)=\varepsilon(q,b)$ coincide, the step multiplies by $pq$. Alaoglu and Erdős report Siegel's result that three critical values cannot coincide, so the quotient of consecutive CA numbers is a prime or a product of two primes [AlaogluErdos1944, p. 455]. In the range of our computation no two critical values coincide (a check in `numerics.py`). Nothing below depends on this.

**Lemma 4 (between consecutive CA numbers; Robin).** *Let $3\le N<N'$ both maximize $F_{\varepsilon_0}$ for some $\varepsilon_0>0$. Then $G(n)\le\max(G(N),G(N'))$ for every $N\le n\le N'$.*

*Proof.* Let $C=F_{\varepsilon_0}(N)=F_{\varepsilon_0}(N')$. For all $n$, $\sigma(n)/n\le Cn^{\varepsilon_0}$, so $G(n)\le Ch(\log n)$ with $h(t)=e^{\varepsilon_0t}/\log t$ for $t>1$. Since $(\log h)''(t)=(1+\log t)/(t^2\log^2t)>0$, $\log h$ is convex, and $h$ attains its maximum on $[\log N,\log N']$ at an endpoint. At the endpoints $Ch(\log N)=G(N)$ and $Ch(\log N')=G(N')$. $\square$

Nicolas and Sondow describe this as the first step of Robin's proof [NicolasSondow2014, arXiv p. 4]. A related comparison gives Akbary and Friggstad's theorem that a least counterexample to Robin's inequality, if one exists, is superabundant [AkbaryFriggstad2009, Theorem 3].

**Lemma 5 (Mertens' theorem with prime powers).** *Let $L(x)=\sum_{n\le x}\Lambda(n)/(n\log n)$ and, for $x>1$,*
$$J(x)=\int_x^\infty R(t)\Bigl(\frac1{\log t}+\frac1{\log^2t}\Bigr)\frac{dt}{t^2}.$$
*The integral converges absolutely, $J(x)=O(1/\log^3x)$ for $x\ge2$, and for $x\ge2$*
$$L(x)=\log\log x+\gamma+\frac{R(x)}{x\log x}-J(x).$$

*Proof.* By (I6), $\lvert R(t)\rvert\le Ct/\log^3t$ for $t\ge2$, so the integrand of $J$ is at most $2C/(t\log^4t)$, which gives absolute convergence and $J(x)=O(\log^{-3}x)$. Let $w(t)=(1+\log t)/(t^2\log^2t)=-\frac d{dt}\frac1{t\log t}$. Stieltjes integration by parts against $\psi$ (which vanishes on $[1,2)$) gives
$$L(x)=\int_{[2,x]}\frac{d\psi(t)}{t\log t}=\frac{\psi(x)}{x\log x}+\int_2^x\psi(t)w(t)\,dt.$$
Insert $\psi(t)=t+R(t)$ and use $\int tw(t)\,dt=\log\log t-1/\log t$:
$$L(x)=\log\log x+\frac{R(x)}{x\log x}+c_0-J(x),\qquad c_0=\frac1{\log2}-\log\log2+\int_2^\infty R(t)w(t)\,dt.$$
It remains to show $c_0=\gamma$. By the identity just proved, $c_0=\lim_{x\to\infty}(L(x)-\log\log x)$. Let $P(x)=\log M(x)=\sum_{p\le x}\sum_{k\ge1}\frac1{kp^k}$. Then $0\le P(x)-L(x)=\sum_{p\le x,\,p^k>x}\frac1{kp^k}\le\sum_{p^k>x,\,k\ge2}p^{-k}$, a tail of a convergent series, so $P(x)-L(x)\to0$. By (I1), $P(x)-\log\log x\to\gamma$. $\square$

**Lemma 6 (an upper bound for Nicolas's $f$).** *For $x\ge3$, $\log f(x)\le J(x)$.*

*Proof.* Here $\theta(x)\ge\log6>1$. Since $\log(1+u)\le u$, we get $\log\theta(x)\le\log x+\theta(x)/x-1$, and the right side is positive. A second use gives
$$\log\log\theta(x)\le\log\log x+\frac{\theta(x)-x}{x\log x}\le\log\log x+\frac{R(x)}{x\log x},$$
because $\theta\le\psi$. Also $\log M(x)=P(x)\ge L(x)$ (proof of Lemma 5). Hence, by Lemma 5,
$$\log f(x)=\gamma+\log\log\theta(x)-P(x)\le\gamma+\log\log x+\frac{R(x)}{x\log x}-L(x)=J(x).\qquad\square$$

**Lemma 7 (the oscillation lemma; Nicolas's method).** *Let $b>1-\Theta$. Then $J(x)<-x^{-b}$ for arbitrarily large $x$.*

*Proof.* Suppose instead that $J(t)\ge-t^{-b}$ for all $t\ge X_0$. Let
$$K(x)=\int_x^\infty R(t)\frac{dt}{t^2},\qquad\phi(t)=\frac1{\log t}+\frac1{\log^2t},\qquad\phi_1(t)=\frac1{\phi(t)}=\frac{\log^2t}{1+\log t}.$$
Both $J$ and $K$ are absolutely continuous, with $J'=-Rt^{-2}\phi$ and $K'=-Rt^{-2}=J'\phi_1$ almost everywhere. For $x\ge2$, integrating by parts on $[x,T]$ and letting $T\to\infty$ (where $J(T)\phi_1(T)=O(1/\log^2T)\to0$ by Lemma 5) gives
$$K(x)=J(x)\phi_1(x)+\int_x^\infty J(t)\phi_1'(t)\,dt.$$
Now $0\le\phi_1(t)\le\log t$ and $0\le\phi_1'(t)=\frac1t\bigl(1-(1+\log t)^{-2}\bigr)\le\frac1t$. So for $x\ge X_0$,
$$K(x)\ge-x^{-b}\log x-\int_x^\infty t^{-b-1}\,dt=-x^{-b}\Bigl(\log x+\frac1b\Bigr).$$
Choose $b'$ with $1-\Theta<b'<\min(b,1)$. Then $A(x)=x^{-b'}+K(x)\ge0$ for all $x\ge X_1$.

*The Mellin transform of $K$.* For $\Re s=\sigma>0$, Fubini's theorem applies, because $\int_1^\infty\lvert R(t)\rvert t^{-2}\int_1^tx^{-\sigma-1}\,dx\,dt\le\sigma^{-1}\int_1^\infty\lvert R(t)\rvert t^{-2}\,dt<\infty$. It gives
$$\int_1^\infty K(x)x^{-s-1}\,dx=\int_1^\infty\frac{R(t)}{t^2}\cdot\frac{1-t^{-s}}s\,dt=\frac{K(1)+\Phi(s+1)}s,$$
using (I5) with $w=s+1$. Letting $w\downarrow1$ along the reals in (I5) and using dominated convergence and the holomorphy of $\Phi$ at $1$, we get $K(1)=-\Phi(1)$. Hence
$$H(s):=\int_1^\infty A(x)x^{-s-1}\,dx=\frac1{s+b'}+\frac{\Phi(s+1)-\Phi(1)}s\qquad(\Re s>0).$$

*Applying Landau.* Substitute $x=e^t$, so that $H(s)=\int_0^\infty A(e^t)e^{-st}\,dt$ with $A(e^t)\ge0$ for $t\ge\log X_1$ and $A$ bounded. The function $H$ is meromorphic on $\Re s>-b'$. On the real ray $(-b',\infty)$ it is holomorphic: $\Phi(s+1)$ is holomorphic at the real points of $(1-b',\infty)\subset(0,\infty)$, the quotient by $s$ has a removable singularity at $s=0$, and the pole of $1/(s+b')$ is the endpoint $-b'$. By (I5), $H$ has no poles in $\Re s>-b'$. But by the definition of $\Theta$ there is a zero $\rho$ with $\Re\rho>1-b'$. It is not real (Landau companion (Z2)), and at $s=\rho-1$ the term $\Phi(s+1)/s$ has a pole of residue $m(\rho)/(\rho(\rho-1))\ne0$, while the other terms are holomorphic there. This is a contradiction. $\square$

Nicolas proves the same oscillation, $J(x)=\Omega_\pm(x^{-b})$ for $1-\Theta<b<\frac12$, by applying Landau's method to $J$ directly [Nicolas1983, Proposition 3, p. 386]. We pass to $K$ so that the transform is meromorphic and the Landau companion's Theorem 2 applies verbatim.

**Lemma 8 (primes in short intervals under RH).** *Assume RH. For $t\ge15000$ there is a prime in $(t,1.1t]$; for $t\ge10^9$ there is a prime in $(t,1.01t]$.*

*Proof.* By (I7), for $t\ge599$ and $h>0$, $\theta(t+h)-\theta(t)>h-T(t+h)-T(t)\ge h-2T(t+h)$, because $T$ is increasing. With $h=0.1t$ and $t=15000$ the right side is $1500-964.0>0$. With $h=0.01t$ and $t=10^9$ it is $10^7-1.087\cdot10^6>0$. Since $T(ct)/t$ decreases for $t>e^4$, the same holds for all larger $t$. $\square$

Schoenfeld also proves, without RH, that $(x,x+x/16597)$ contains a prime for $x\ge2010760$ [Schoenfeld1976, abstract, p. 337]. Lemma 8 is needed for smaller $t$ as well.

## Gronwall's theorem

**Theorem 1 (Gronwall 1913).** $\displaystyle\limsup_{n\to\infty}\frac{\sigma(n)}{n\log\log n}=e^\gamma.$ [Expository]

*Proof of $\le$.* Let $\delta\in(0,\frac12)$. By (I1) and (I2) there is $Y\ge563$ such that, for $y\ge Y$, $M(y)\le(1+\delta)e^\gamma\log y$ and $\log\theta(y)\ge\log y+\log(1-\frac1{2\log y})\ge(1-\delta)\log y$. Let $n\ge3$ have $k$ prime factors. By Lemma 1, $\sigma(n)/n<M(p_k)$ and $\log\log n\ge\log\theta(p_k)$. If $p_k\ge Y$, then
$$\frac{\sigma(n)}{n}<(1+\delta)e^\gamma\log p_k\le\frac{1+\delta}{1-\delta}e^\gamma\log\theta(p_k)\le\frac{1+\delta}{1-\delta}e^\gamma\log\log n.$$
If $p_k<Y$, then $\sigma(n)/n<M(Y)$, a constant, and $G(n)<M(Y)/\log\log n$. Hence $\limsup G(n)\le\frac{1+\delta}{1-\delta}e^\gamma$ for every $\delta$. $\square$

*Proof of $\ge$.* For a prime $x$ and an integer $m\ge1$, let $n=\bigl(\prod_{p\le x}p\bigr)^m$. By Lemma 1,
$$\frac{\sigma(n)}n=M(x)\prod_{p\le x}(1-p^{-m-1})\ge M(x)\Bigl(1-\sum_{j\ge2}j^{-m-1}\Bigr)\ge M(x)\Bigl(1-\frac1m\Bigr),$$
since $\sum_{j\ge2}j^{-m-1}\le\int_1^\infty t^{-m-1}\,dt$. By (I3), $\log n=m\theta(x)\le mx\log4$, so $\log\log n\le\log x+\log m+\log\log4$. Take $m=\lceil\log x\rceil$. Then $\log\log n=\log x\,(1+o(1))$, and by (I1)
$$G(n)\ge\Bigl(1-\frac1m\Bigr)\frac{M(x)}{\log x\,(1+o(1))}\to e^\gamma\qquad(x\to\infty).\qquad\square$$

Gronwall's own extremal sequence is $(p_1\cdots p_n)^{[\log p_n]}$ [Gronwall1913, (23)–(25), pp. 118–119], essentially the one used here. The upper bound is approached only slowly: at the last CA number before $x=10^9$ in Example 3, $G(N)$ is still $2.1\cdot10^{-6}$ below $e^\gamma$.

## If RH fails: large values of $\sigma(n)$

**Theorem 2 (Robin; Nicolas's method).** *Suppose RH is false, so $\Theta>\frac12$, and let $1-\Theta<b<\frac12$.*

1. *(Nicolas) $M(x)\ge e^\gamma\log\theta(x)\exp(x^{-b})$ for arbitrarily large $x$.*
2. *(Robin) $\sigma(n)\ge e^\gamma n\log\log n\,\bigl(1+\frac1{12}(\log n)^{-b}\bigr)$ for infinitely many $n$. In particular Robin's inequality fails for infinitely many $n$.*
3. *Lagarias's inequality fails for infinitely many $n$.* [Expository]

*Proof.* (1) By Lemma 7, $J(x)<-x^{-b}$ for arbitrarily large $x$. By Lemma 6, $\log f(x)\le J(x)<-x^{-b}$ at those $x$, and $M(x)=e^\gamma\log\theta(x)/f(x)$.

(2) For $x$ as in (1), define
$$n_x=\prod_{p\le\sqrt x}p^{a_p}\prod_{\sqrt x<p\le x}p,\qquad a_p=\Bigl\lceil\frac{2\log x}{\log p}\Bigr\rceil.$$
Then $p^{a_p}\ge x^2$ and $a_p\log p<2\log x+\log p\le\frac52\log x$ for $p\le\sqrt x$. By Lemma 1 and $\prod(1-t_i)\ge1-\sum t_i$,
$$\frac{\sigma(n_x)}{n_x}\ge M(x)\Bigl(1-\sum_{p\le\sqrt x}x^{-2}-\sum_{m>\sqrt x}m^{-2}\Bigr)\ge M(x)\Bigl(1-\frac2{\sqrt x}\Bigr)\qquad(x\ge16).$$
Since $\pi(\sqrt x)\le\sqrt x$, $\log n_x\le\theta(x)+\frac52\sqrt x\log x$, and so $\log\log n_x\le\log\theta(x)+\frac52\sqrt x\log x/\theta(x)$. For $x\ge563$, (I2) and (I3) give $0.92x\le\theta(x)\le1.39x$; hence $\frac12\log x\le\log\theta(x)\le1.02\log x$ once $x$ is large. With (1) and $e^u\ge1+u$,
$$\frac{\sigma(n_x)}{n_x}-e^\gamma\log\log n_x\ge e^\gamma\Bigl[\log\theta(x)\Bigl(x^{-b}-\frac2{\sqrt x}-\frac{2x^{-b}}{\sqrt x}\Bigr)-\frac{2.72\log x}{\sqrt x}\Bigr]\ge e^\gamma\log x\Bigl(\frac{x^{-b}}2-\frac{6.8}{\sqrt x}\Bigr),$$
which is at least $\frac14e^\gamma x^{-b}\log x$ for all large $x$ (in particular $x\ge563$), because $b<\frac12$. Also $\log\log n_x\le2\log x$ and $\log n_x\ge\theta(x)\ge x/2$, so $x^{-b}\ge(2\log n_x)^{-b}\ge(\log n_x)^{-b}/\sqrt2$. Dividing,
$$\frac{\sigma(n_x)}{e^\gamma n_x\log\log n_x}\ge1+\frac{x^{-b}}8\ge1+\frac{(\log n_x)^{-b}}{12}.$$
As $x\to\infty$ along the sequence of (1), $n_x\to\infty$.

(3) By Lemma 2(2), $H_n+e^{H_n}\log H_n\le e^\gamma n\log\log n+4n/\log n$. For $n=n_x$, the estimate in (2) gives $\sigma(n)-e^\gamma n\log\log n\ge\frac14e^\gamma nx^{-b}\log x$, while $4n/\log n\le8n/x$. For large $x$ the first quantity is larger, since $x^{1-b}\log x\to\infty$. $\square$

Part (1) is one half of Nicolas's Theorem 3(c), $\log f(x)=\Omega_\pm(x^{-b})$ [Nicolas1983, Thm 3(c), p. 376]. Part (2) is Robin's proposition in §4 of his paper, in the form quoted by Lagarias: $\sigma(n)\ge e^\gamma n\log\log n+Cn\log\log n/(\log n)^\beta$ infinitely often, for any $1-\Theta<\beta<\frac12$ [Lagarias2002, Proposition 3.2, p. 6]. We could not obtain an open copy of Robin's paper (see the source register), so no page numbers inside it are given.

## If RH holds: Robin's inequality

**Lemma 9 (the large-prime case; explicit).** *Assume RH. Let $N=N_\varepsilon$ be a CA number whose largest prime factor $x$ satisfies $x\ge10^9$. Then $\sigma(N)<e^\gamma N\log\log N$.* [Expository]

*Proof.* Write $L=\log x$, $X=\sqrt x$, and let $x^+$ be the next prime after $x$. Since $x\mid N$ and $x^+\nmid N$, $\varepsilon(x,1)>\varepsilon\ge\varepsilon(x^+,1)$. In particular $\varepsilon<\varepsilon(x,1)<10^{-10}<\varepsilon(2,2)$. So $a_2\ge2$, and the largest prime $y$ with $a_y(\varepsilon)\ge2$ exists. Let $y^+$ be the next prime. By Lemma 3(1), $a_p\ge2$ exactly for $p\le y$, so $\varepsilon(y,2)>\varepsilon\ge\varepsilon(y^+,2)$. Every numerical constant below is checked by `explicit_lemma_check.py`; each is the value at the left endpoint of a function that is monotone on the range used.

*Step 1: where $y$ lies.* If $y^+\le X-1$, then $y^+(y^++1)<x$. So $\varepsilon(y^+,2)>\log(1+1/x)/\log y^+>\varepsilon(x,1)>\varepsilon$, which contradicts $\varepsilon\ge\varepsilon(y^+,2)$. Hence $y^+>X-1$. By Bertrand, $y\ge y^+/2>15000$, so Lemma 8 applies and gives $y^+\le1.1y$. Thus $y\ge(X-1)/1.1\ge0.9X$. In the other direction, $\varepsilon(y,2)<1/(y^2\log y)$ and $\varepsilon(x^+,1)>1/((x^++1)\log x^+)$ (from $\log(1+u)>u/(1+u)$). By Lemma 8, $x^+\le1.01x$. Hence
$$y^2<\frac{1.0101\,x\,(L+0.01)}{\log y}\le\frac{1.0101\,x\,(L+0.01)}{L/2-0.1054},\qquad\text{so}\qquad y<1.43X\quad\text{and}\quad\log y\le\frac L2+0.3577.$$

*Step 2: the two sides.* By Lemma 1, the factors with $y<p\le x$ (where $a_p=1$) give
$$\frac{\sigma(N)}N\le M(x)\prod_{y<p\le x}(1-p^{-2})\le M(x)e^{-S},\qquad S=\sum_{y<p\le x}p^{-2}.$$
By (I8), $M(x)\le e^\gamma L_\theta\,e^{(2+\beta)/(XL)}$ with $L_\theta=\log\theta(x)$. Since $a_p\ge2$ for $p\le y$, $\log N\ge\theta(x)+\theta(y)$, so $\log\log N\ge L_\theta+\log(1+u)$ with $u=\theta(y)/\theta(x)$. It therefore suffices to show
$$L_\theta\bigl(e^A-1\bigr)<\log(1+u),\qquad A=\frac{2+\beta}{XL}-S.$$
If $A\le0$ this is clear. Otherwise, since $e^A-1\le Ae^A$ and $\log(1+u)\ge u-u^2/2$, it suffices to show $L_\theta Ae^A<u(1-u/2)$.

*Step 3: $\theta(x)$, $\theta(y)$ and $u$.* By (I7), $\lvert\theta(x)/x-1\rvert\le T(x)/x\le5.5\cdot10^{-4}$, so $L(1-2.7\cdot10^{-5})\le L_\theta\le L(1+2.7\cdot10^{-5})$. Also $\theta(y)\ge y(1-T(y)/y)\ge0.975y$, because $T(y)/y\le0.025$ for $y\ge0.9X\ge28460$. Writing $c=y/X$, we get $u\ge\frac{0.975}{1+5.5\cdot10^{-4}}\cdot\frac cX$ and $u\le2\cdot10^{-4}$, so $u(1-u/2)\ge0.974\,c/X$.

*Step 4: a lower bound for $S$.* Let $g(t)=1/(t^2\log t)$. Stieltjes integration by parts with $\theta=t+E$, $\lvert E\rvert<T$ on $[y,x]$, gives
$$S=\int_{(y,x]}g\,d\theta=\int_y^xg(t)\,dt+\Bigl[gE\Bigr]_y^x-\int_y^xE(t)g'(t)\,dt.$$
For the main term, $\int_y^\infty g=\frac1{y\log y}-\int_y^\infty\frac{dt}{t^2\log^2t}\ge\frac1{y\log y}\bigl(1-\frac1{\log y}\bigr)$ and $\int_x^\infty g\le\frac1{xL}$. For the error, $\lvert g'(t)\rvert\le(2+1/\log y)/(t^3\log t)$ and $T(t)g(t)=\frac1{8\pi}t^{-3/2}\log t$ decreases. Together with $\int_y^\infty t^{-5/2}\log t\,dt=\frac23y^{-3/2}(\log y+\frac23)$, the error is at most
$$\frac{y^{-3/2}}{8\pi}\Bigl[2\log y+\frac23\Bigl(2+\frac1{\log y}\Bigr)\Bigl(\log y+\frac23\Bigr)\Bigr]\le\frac{0.087}{y\log y}\qquad(y\ge28460).$$
Since $1/\log y\le0.098$, $S\ge\frac{0.815}{y\log y}-\frac1{xL}$. With $L/\log y\ge2/(1+0.7154/L)\ge1.933$ from Step 1, this gives
$$LS\ge\frac{1.575}{cX}-\frac1x.$$

*Step 5: conclusion.* Here $0<A\le(2+\beta)/(XL)\le3.2\cdot10^{-6}$, so $e^A\le1+4\cdot10^{-6}$. Using Step 3 and Step 4,
$$L_\theta Ae^A\le e^A\Bigl[(1+2.7\cdot10^{-5})\frac{2+\beta}X+\frac1x\Bigr]-(1-2.7\cdot10^{-5})\frac{1.575}{cX}\le\frac1X\Bigl(2.0465-\frac{1.57495}c\Bigr).$$
So it suffices that $2.0465<0.974\,c+1.57495/c$. By the AM–GM inequality the right side is at least $2\sqrt{0.974\cdot1.57495}=2.477$ for every $c>0$; no bound on $c$ is needed here (the bounds $0.9\le c\le1.43$ of Step 1 were used only for $y\ge28460$ and for $\log y$). $\square$

The proof has $0.43$ to spare, about $17\%$ of the right side. The heuristic of the Motivation is visible in it: $2+\beta$ on the left, and $c+2/c\ge2\sqrt2$ on the right, with $c=y/\sqrt x$ near $\sqrt2$.

**Certificate C (colossally abundant numbers with largest prime factor below $10^9$).** `ca_certificate.py` lists the critical values $\varepsilon(p,a)>\varepsilon(1000000007,1)$ in decreasing order. These are $50{,}847{,}534$ values with $a=1$ and $4{,}956$ with $a\ge2$; the largest prime with $a\ge2$ is $44021$. It multiplies by one prime at each value and tests $\sigma(N)<e^\gamma N\log\log N$, with relative safety $10^{-10}$, at all $50{,}852{,}490$ intermediate numbers. These include every CA number from $55440$ up to the last one whose largest prime factor, $999999937$, is below $10^9$. All pass. The largest ratio $\sigma(N)/(e^\gamma N\log\log N)$ is $0.999998793$. The computation is in double precision with exactly rounded chunk sums (`math.fsum`). The smallest relative margin $1-\sigma(N)/(e^\gamma N\log\log N)$ is $1.2\cdot10^{-6}$, far above a crude rounding bound of about $5\cdot10^{-9}$ for $5\cdot10^7$ accumulated terms. It is a computation certificate, not interval arithmetic [Checked].

**Theorem 3 (Robin 1984).** *If RH holds, then $\sigma(n)<e^\gamma n\log\log n$ for every $n>5040$.* [Expository; uses (I7), (I8) and Certificates A and C]

*Proof.* **Certificate A** (`numerics.py`, Example 1) checks $5040<n\le10^6$ exhaustively. Now let $n\ge55440$. By Lemma 3(5), $n$ lies between two consecutive CA numbers $C_j\le n\le C_{j+1}$ with $C_j\ge55440$, and both maximize a common $F_{\varepsilon_0}$. Every CA number $\ge55440$ satisfies $G<e^\gamma$: by Certificate C if its largest prime factor is below $10^9$, and by Lemma 9 otherwise. Lemma 4 gives $G(n)\le\max(G(C_j),G(C_{j+1}))<e^\gamma$. $\square$

This is the structure of Robin's proof, as summarized by Nicolas and Sondow: the interpolation Lemma 4; a computation for $5041\le n<55440$ and for CA numbers with largest prime factor below $20000$; and an estimate of the Mertens product under RH beyond that [NicolasSondow2014, arXiv p. 4]. The large-prime step here uses Nicolas's later estimate (I8), which is stated for $x\ge10^9$. That is why our computation must reach $10^9$.

## Lagarias's criterion and the equivalence

**Theorem 4 (Lagarias 2002).** [Expository]

1. *If Robin's inequality holds for every $n>5040$, then Lagarias's inequality holds for every $n\ge1$, with equality only at $n=1$.*
2. *If Lagarias's inequality holds for every $n\ge1$, then RH holds.*

*Consequently RH, Robin's criterion and Lagarias's criterion are equivalent.*

*Proof.* (1) For $n>5040$, Lemma 2(1) gives $\sigma(n)<e^\gamma n\log\log n<\exp(H_n)\log H_n<H_n+\exp(H_n)\log H_n$. For $1\le n\le5040$ use **Certificate D** (`numerics.py`, Example 2): exact harmonic numbers and 50-digit evaluation of the right side show strict inequality for $2\le n\le5040$ (minimum relative slack $0.0114$) and equality at $n=1$. (2) is Theorem 2(3), in contrapositive form. For the equivalence: RH implies Robin (Theorem 3), Robin implies Lagarias (part 1), and Lagarias implies RH (part 2). $\square$

The logic deserves a remark. Robin implies Lagarias by an elementary argument plus a finite check. The converse, Lagarias implies Robin, is proved here, as in Lagarias's paper [Lagarias2002, §3, pp. 6–8], by passing through RH: Lagarias implies RH (Theorem 2, which needs the zeros), and RH implies Robin (Theorem 3, which needs explicit RH bounds). We know of no proof that avoids $\zeta$.

## Relation to Chapter 1 and to the archive

Chapter 1 checks that the archive's final theorem `riemannHypothesis : RiemannHypothesis` (`src/Main.lean:4`) states Mathlib's `RiemannHypothesis` (`Mathlib/NumberTheory/LSeries/RiemannZeta.lean:185`), the statement about the zeros of `riemannZeta` read in [§1.2.1](01-statement-and-fidelity.md#121-the-definition) [Lean, read]. Robin's and Lagarias's criteria are equivalent to *that same proposition*. They are not different conjectures, but the equivalence is a theorem of analytic number theory, proved on this page, and not a definitional unfolding. Our search of the archive found the following.

- **Nothing in the archive states or consumes these criteria.** A case-insensitive search of `src/` for `robin`, `lagarias`, `gronwall`, `superabundant` and `colossal` finds no such object. The only `Gronwall` hit, `GronwallZero.eq_zero_of_deriv_le_mul` (`Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfDerivLeMul.lean:8`), is Grönwall's differential inequality. The main proof never passes through $\sigma(n)$: `riemannHypothesis` is a terminal theorem, obtained from `UpperTheory.EveryCharacter` by `rhOfAll` (Chapter 1, [§1.4.2](01-statement-and-fidelity.md#142-from-one-half-plane-to-five-theorems)).
- **The archive's $\sigma$ is a different object.** `ArithmeticFunction.sigma` appears only through the Eisenstein coefficients $240\sigma_3(n)$ and $-504\sigma_5(n)$ in `e4Z` and `e6Z` (`ReciprocityTheory/DualLattices/Eisenstein4CoeffBound.lean:8,10`). These are divisor power sums used for modular forms, not $\sigma_1(n)/n$.
- **Shared elementary inputs.** The archive's $\theta(x)\le x\log4$ (`ChebyshevThetaBound.intersectionNumber_baseChange`, `GroundTheory/HeightsAndTheta/Heights/RemainderTerms/Elementary.lean:157`) is input (I3). Its Landau-type statement `Formalism.LandauStep` (`Formalism/Statement.lean:32`) is a windowed relative of the Landau principle (I5) used in Lemma 7; see the [Landau companion](03-landau-oscillation.md#how-chapter-3-localizes-the-global-theorem).
- **Outside the archive.** Jonas Whidden's `kimihiro64/Robin1984` formalizes Robin's and Lagarias's equivalences with Mathlib's `RiemannHypothesis`. Andrew Sutherland combined it with the archive and checked the resulting unconditional divisor-sum inequalities with independent kernels [Community]. Chapter 1 records this check in [§1.6](01-statement-and-fidelity.md#16-public-verification-status), and Chapter 16 lists the inequalities among the consequences that become unconditional ([Proposition 16.1](16-open-problems-and-what-remains.md#164-conditional-consequences-what-does-and-does-not-follow-if-everycharacter-stands)). This page supplies the mathematics behind that step: if the archive's theorem is accepted, then Theorem 3 gives Robin's inequality for all $n>5040$, and Theorem 4(1) gives Lagarias's inequality for all $n$. We have not read the Lean proofs in `Robin1984`.

## Remarks

1. **Robin's unconditional bound.** For $n\ge3$, $\sigma(n)\le e^\gamma n\log\log n+c^*n/\log\log n$ with $c^*=(\frac73-e^\gamma\log\log12)\log\log12=0.6482136\ldots$, the value that makes the bound an equality at $n=12$ [Robin1984, Théorème 2, as quoted in Lagarias2002, (2.2), p. 3, and Briggs2006, pp. 251–252]. Lagarias prints the strict form with $0.6482$. Since $0.6482<c^*$, that form fails at $n=12$ by a hair: its right side is $27.99982<28=\sigma(12)$ (`numerics.py`). Briggs states the bound with the exception $n=12$, and Akbary and Friggstad print $0.6483$, which is correct with strict inequality [AkbaryFriggstad2009, Theorem 1]. Nothing on this page uses the bound.
2. **Nicolas's criterion for $\varphi$.** RH holds if and only if $N_k/\varphi(N_k)>e^\gamma\log\log N_k$ for every primorial $N_k=p_1\cdots p_k$. If RH is false, the inequality holds for infinitely many $k$ and fails for infinitely many $k$ [Nicolas1983, Théorème 2, pp. 375–376] [Paper]. Since $N_k/\varphi(N_k)=M(p_k)$ and $\log N_k=\theta(p_k)$, the inequality says $f(p_k)<1$; Theorem 2(1) is a quantitative form of its failure in the other direction. Under RH, $\bigl(N_k/\varphi(N_k)-e^\gamma\log\log N_k\bigr)\sqrt{\log N_k}$ has $\limsup e^\gamma(2+\beta)=3.6444$ [Nicolas2012, Theorem 1.1] [Paper]. Example 4 shows $f(x)<1$ numerically.
3. **Ramanujan's constant.** In the unpublished part of *Highly composite numbers*, Ramanujan showed under RH that $\limsup\,(\sigma(N)/N-e^\gamma\log\log N)\sqrt{\log N}\le-e^\gamma(2\sqrt2-4-\gamma+\log4\pi)=-1.393$ [Ramanujan1997, (382), p. 143] [Paper]. The annotators note a sign error in this group of formulas in the manuscript [Ramanujan1997, p. 152]. The constant is $e^\gamma(2\sqrt2-2-\beta)$, the margin $2\sqrt2-(2+\beta)$ of Lemma 9 times $e^\gamma$. The normalized gaps $1.34$–$1.49$ of Example 3 are of this size.
4. **Numerical verifications.** Briggs computed CA numbers up to about $10^{10^{10}}$ and found no counterexample, and no number close to one [Briggs2006, p. 253; conclusion, p. 255] [Paper]. Akbary and Friggstad proved that the least counterexample, if any, is superabundant [AkbaryFriggstad2009, Theorem 3] [Paper]. Choie, Lichiardopol, Moree and Solé proved Robin's inequality for several families of $n>5040$, among them the odd $n$ and the $n$ not divisible by the fifth power of any prime, and showed that RH is equivalent to Robin's inequality for all $n$ divisible by the fifth power of a prime [CLMS2007, Theorems 1.1–1.6, pp. 358–359] [Paper]. None of these is used above.
5. **Superabundant versus colossally abundant.** Every CA number is superabundant (it maximizes $\sigma(n)/n^{1+\varepsilon}$, hence beats every smaller $m$ in $\sigma(m)/m$), but not conversely. Among the $31$ superabundant numbers up to $10^6$, only $10$ are CA. $10080$ is the first superabundant number that is not CA, and $G(10080)=1.7558$ is the largest value of $G$ on $(5040,10^5]$.

## Notes

- **Status.** Theorems 1–4 and Lemmas 1–9 are textbook proofs written for this page [Expository]. Their external inputs are labeled: (I1), (I2), (I7) and (I8) are [Paper] with page numbers; (I3) and (I4) are [Lean] (Mathlib, pinned commit `0df444a`); (I5) and (I6) are proved on other pages of this book. Certificates A, C and D are computations [Checked], and Theorems 3 and 4 use them.
- **What was not read.** We could not find an open copy of Robin's 1984 paper. Its theorem numbers are taken from Lagarias, Briggs, Akbary–Friggstad and Nicolas–Sondow, and are marked as quoted. We did not read Broughan's monograph, which has a chapter on Robin's theorem.
- **Possible strengthening.** Lowering the threshold $10^9$ in Lemma 9 would need a version of (I8) for smaller $x$. Raising it would only lengthen Certificate C.
