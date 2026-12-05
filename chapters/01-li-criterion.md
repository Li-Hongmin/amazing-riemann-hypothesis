# Li's criterion: the Keiper–Li coefficients and the Bombieri–Lagarias theorem

<a id="li-criterion"></a>

> **[Expository]** Classical companion to Chapter 1. It defines the Keiper–Li coefficients $\lambda_n=\sum_\rho[1-(1-1/\rho)^n]$, proves that the sum converges when the zeros are paired as $\{\rho,1-\rho\}$, and proves the identity $\frac{d}{dz}\log\xi\bigl(\frac z{z-1}\bigr)=\sum_{n\ge0}\lambda_{n+1}z^n$. It then proves in full the Bombieri–Lagarias theorem for general multisets of complex numbers and deduces Li's criterion: the Riemann hypothesis holds if and only if $\lambda_n\ge0$ for every $n\ge1$, and also if and only if $\lambda_n\ge0$ for all large $n$. The Hadamard input is taken from the book's [Hadamard factorization companion](ENTIRE_EXPONENTIAL_TYPE_HADAMARD_FACTORIZATION_TEXTBOOK_EN.md), applied to $\xi(\frac12+\sqrt w)$. The arithmetic formula for $\lambda_n$ and its asymptotics under RH are quoted [Paper]. Four independent computations and an anti-control illustrate the theorem. The archive neither states nor uses $\lambda_n$; see [the comparison section](#li-and-the-archive).

## Motivation

Chapter 1 checks that the archive's final theorem is Mathlib's `RiemannHypothesis`. The [Robin–Lagarias companion](01-robin-lagarias-criteria.md#robin-lagarias) rewrites that statement as an inequality about divisor sums. Li's criterion rewrites it as the positivity of a single sequence of real numbers, built from the zeros alone.

The idea is a change of variable. The Möbius map $s=z/(z-1)$ sends the unit disk $|z|<1$ onto the half-plane $\operatorname{Re}s<\frac12$, and the unit circle onto the critical line. Put $\Phi(z)=\xi\bigl(z/(z-1)\bigr)$. Since the zeros of $\xi$ are symmetric about the critical line, RH says exactly that $\Phi$ has no zeros in the open unit disk, that is, that $\log\Phi$ is holomorphic in $|z|<1$. Keiper and Li studied the Taylor coefficients of $\log\Phi$ at $0$:
$$
\log\xi\Bigl(\frac z{z-1}\Bigr)=-\log2+\sum_{n\ge1}\frac{\lambda_n}{n}z^n .
$$
A zero $\rho$ of $\xi$ is a zero of $\Phi$ at $z=1/w_\rho$ with $w_\rho=1-1/\rho$, and it contributes $1-w_\rho^n$ to $\lambda_n$. On the line $|w_\rho|=1$ and the contribution has nonnegative real part. Off the line one of $\rho,1-\rho$ has $|w_\rho|>1$, and its contribution $-w_\rho^n$ eventually dominates everything else and makes $\lambda_n$ negative.

Li proved the criterion in 1997 [Li1997]. Keiper had studied the same numbers in 1992 in his work on power series expansions of $\xi$ [Keiper1992]. Bombieri and Lagarias showed in 1999 that the criterion is a statement about any multiset of complex numbers with a mild density condition, and gave an arithmetic formula for $\lambda_n$ [BL1999]. Lagarias proved the asymptotics of $\lambda_n$ under RH in 2007 [Lagarias2007].

## Examples

All numbers below come from the no-argument script `scripts/numerics.py` in the run directory listed in the [source register](../sources/SOURCES.md#ch01-li-criterion-sources) (pure Python with mpmath, one thread, about 7 s CPU). The script uses A. M. Odlyzko's table of the first $10^5$ zeros, accurate to about $3\cdot10^{-9}$ [Odlyzko-zeros1]. The computations are a certificate for the numbers shown, not part of any proof.

**1. The first twenty coefficients, two ways.** Route A sums over zeros. For $\rho=\frac12+i\gamma$ the pair $\rho,\overline\rho$ contributes $4\sin^2(n\theta/2)$ with $\theta=2\arctan\frac1{2\gamma}$. The script sums over the first $99{,}999$ zeros and adds the tail $\int_T^\infty4\sin^2(n\theta(t)/2)\,dN_0(t)$, where $T=74920.54$ and $N_0(t)=\frac t{2\pi}\log\frac t{2\pi}-\frac t{2\pi}+\frac78$, with the boundary correction $-f(T)(N(T)-N_0(T))$. Route B uses no zeros. It takes the Taylor coefficients of $\Phi'/\Phi$ at $0$ by the trapezoid rule on $|z|=\frac12$ with $160$ nodes and $45$ digits, using $\frac{\xi'}{\xi}(s)=\frac1s+\frac1{s-1}-\frac12\log\pi+\frac12\psi(\frac s2)+\frac{\zeta'}{\zeta}(s)$. Repeating Route B on $|z|=0.4$ with $200$ nodes changes no coefficient by more than $10^{-39}$.

| $n$ | $\lambda_n$ (Route B) | A − B |
|---|---|---|
| 1 | 0.023095708966121033814 | $-2.5\cdot10^{-13}$ |
| 2 | 0.092345735228046670386 | $-1.0\cdot10^{-12}$ |
| 3 | 0.20763892055432480379 | $-2.2\cdot10^{-12}$ |
| 4 | 0.36879047949224163859 | $-4.0\cdot10^{-12}$ |
| 5 | 0.57554271446117745243 | $-6.2\cdot10^{-12}$ |
| 6 | 0.82756601228237929743 | $-8.8\cdot10^{-12}$ |
| 7 | 1.1244601175709594906 | $-1.2\cdot10^{-11}$ |
| 8 | 1.4657556771470606327 | $-1.5\cdot10^{-11}$ |
| 9 | 1.8509160483825341553 | $-1.9\cdot10^{-11}$ |
| 10 | 2.2793393631931577437 | $-2.3\cdot10^{-11}$ |
| 11 | 2.7503608382201960604 | $-2.8\cdot10^{-11}$ |
| 12 | 3.2632553206246198481 | $-3.3\cdot10^{-11}$ |
| 13 | 3.8172400578479459871 | $-3.8\cdot10^{-11}$ |
| 14 | 4.4114776786805985121 | $-4.3\cdot10^{-11}$ |
| 15 | 5.0450793720267934585 | $-4.8\cdot10^{-11}$ |
| 16 | 5.7171082488687926394 | $-5.4\cdot10^{-11}$ |
| 17 | 6.4265828721172029011 | $-5.9\cdot10^{-11}$ |
| 18 | 7.1724809382917229593 | $-6.4\cdot10^{-11}$ |
| 19 | 7.9537430943119003048 | $-7.0\cdot10^{-11}$ |
| 20 | 8.7692768720932151296 | $-7.5\cdot10^{-11}$ |

Route B reproduces the closed form $\lambda_1=1+\frac{\gamma_0}2-\frac12\log4\pi=0.023095708966121033814\ldots$ derived after Proposition 6 ($\gamma_0$ is Euler's constant) to all printed digits. With only the first $1000$ zeros and the same tail model, Route A is already correct to about $6\cdot10^{-8}$ at $n=20$. Maślanka tabulated $\lambda_1,\dots,\lambda_{15}$ to twelve significant digits [Maslanka2004a, table, arXiv p. 7]; every entry agrees with the table above to a relative error below $2\cdot10^{-12}$, the size of his last printed digit. The OEIS expansions of $\lambda_1$ and $\lambda_2$ (A074760, A104539; 22 digits each) agree to the last digit [OEIS]. A third route, the arithmetic formula of Remark 3 (Route D), agrees with Route B to $4\cdot10^{-42}$.

**2. Growth and the constant $c$.** Under RH Lagarias proves $\lambda_n=\frac n2\log n+cn+O(\sqrt n\log n)$ with $c=\frac12(\gamma_0-1-\log2\pi)=-1.1303307\ldots$ (Remark 3). Route A gives, for example, $\lambda_{1000}=2326.0532$, $\lambda_{10^4}=34736.580$ and $\lambda_{3\cdot10^4}=120740.30$. A least-squares fit of $\lambda_n-\frac n2\log n$ against $cn+d$ over $18$ values $1000\le n\le30000$ returns $c=-1.13017$ and $d=0.265$. For every $n$ in the sample, $|\lambda_n-\frac n2\log n-cn|\le0.04\sqrt n\log n$ with the exact $c$; the deviation changes sign several times ($+0.034$ at $n=2000$, $-0.013$ at $n=10^4$ in these units).

**3. A toy multiset.** Take $R=\{\frac14+i,\frac14-i\}$. Then $w=1-1/\rho=(13+16i)/17$ and $|w|^2=25/17>1$, so Theorem 8 predicts negative values. Indeed $\lambda_1(R)=8/17$, $\lambda_2(R)=2.602$, $\lambda_5(R)=3.399$, and $\lambda_6(R)=-1.688$ is the first negative value.

**4. Anti-control: one pair moved off the line.** Replace the first pair $\frac12\pm i\gamma_1$ ($\gamma_1=14.1347\ldots$) by the four points $\frac12\pm\delta\pm i\gamma_1$, which keeps both symmetries of $Z$. The coefficients change by the exact finite amount $\Delta_n$ contributed by these points. The script scans $n$ upward. It evaluates the zero sum exactly wherever $\frac n2\log n+cn+\Delta_n$ falls below $2\%$ of the main term plus $20$. On a grid of step $500$ up to $5\cdot10^4$, the true $\lambda_n$ stays within $9\%$ of that margin.

| $\delta$ | $\lvert w\rvert$ for $\beta=\frac12-\delta$ | first $n$ with $\lambda_n<0$ | $\lambda_n$ (true) | perturbed value |
|---|---|---|---|---|
| 0.45 | 1.0022498 | 3907 | 11743.29 | $-3.77$ |
| 0.25 | 1.0012501 | 7638 | 25509.99 | $-416.1$ |
| 0.10 | 1.0005000 | 21321 | 82158.96 | $-119.0$ |
| 0.05 | 1.0002500 | 46022 | 195057.26 | $-1174.7$ |

Halving $\delta$ roughly doubles the first failing index, as the heuristic after Theorem 9 predicts. Moving the tenth zero ($\gamma=49.77$) instead, with $\delta=0.45$, the model $2|w|^n=\frac n2\log n+cn$ puts the first failure near $n\approx6.5\cdot10^4$; for the hundredth zero ($\gamma=236.5$) it is near $n\approx1.9\cdot10^6$. An off-line zero at height $\gamma$ is first visible to $\lambda_n$ only for $n$ of order $\gamma^2$, which is why Li's criterion has not been a practical way to search for counterexamples.

## Definitions

Write $\Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2)$ and $\Lambda(s)=\Gamma_{\mathbb R}(s)\zeta(s)$; in Mathlib, $\Lambda$ is `completedRiemannZeta` (`Mathlib/NumberTheory/LSeries/RiemannZeta.lean:68`) and $\Lambda_0(s)=\Lambda(s)+\frac1s+\frac1{1-s}$ is the entire function `completedRiemannZeta₀` (`:64`, entire by `differentiable_completedZeta₀`, `:90`). Riemann's $\xi$-function is
$$
\xi(s)=\tfrac12 s(s-1)\Lambda(s)=\tfrac12\bigl(s(s-1)\Lambda_0(s)+1\bigr).
$$
The second expression shows that $\xi$ is entire, with $\xi(0)=\xi(1)=\frac12$.

**Zeros.** $Z$ denotes the multiset of zeros of $\xi$, each repeated according to its order. For $\rho\in Z$ write $\rho=\beta+i\gamma$. Lemma 1 shows $0<\beta<1$, so $\rho\ne0,1$, and we may put
$$
w_\rho=1-\frac1\rho=\frac{\rho-1}{\rho},\qquad \tau_n(\rho)=1-w_\rho^{\,n}\quad(n\ge1).
$$
A direct computation gives the identity that drives everything below:
$$
|w_\rho|^2=\frac{(\beta-1)^2+\gamma^2}{\beta^2+\gamma^2}=1+\frac{1-2\beta}{|\rho|^2}.\tag{1}
$$
Thus $|w_\rho|=1$ when $\beta=\frac12$, $|w_\rho|>1$ when $\beta<\frac12$, and $|w_\rho|<1$ when $\beta>\frac12$.

**Pairs.** The map $\rho\mapsto1-\rho$ is an involution of $Z$ without fixed points (Lemma 1(3) below shows $\frac12\notin Z$). A *pair* is an orbit $\{\rho,1-\rho\}$. Sums "over pairs" add the two terms of each orbit first. Since $\{|\operatorname{Im}\rho|\le T\}$ is stable under $\rho\mapsto1-\rho$, a sum over pairs is the same as the symmetric limit $\lim_{T\to\infty}\sum_{|\gamma|\le T}$.

**Definition (Keiper–Li coefficients).** For $n\ge1$,
$$
\lambda_n=\sum_{\text{pairs}}\bigl(\tau_n(\rho)+\tau_n(1-\rho)\bigr)=\lim_{T\to\infty}\sum_{|\gamma|\le T}\Bigl[1-\Bigl(1-\frac1\rho\Bigr)^{n}\Bigr].
$$
Lemma 5 proves that the sum over pairs converges absolutely, that $\lambda_n$ is real, and that $\lambda_n=\sum_{\rho\in Z}\operatorname{Re}\tau_n(\rho)$ with absolute convergence.

**The Möbius variable.** Put $s(z)=\dfrac{z}{z-1}$ and $\Phi(z)=\xi\bigl(s(z)\bigr)$. The map $s$ is an involution of the Riemann sphere, it sends $0\mapsto0$, $1\mapsto\infty$, $\infty\mapsto1$, and
$$
|z|<1\iff|s|<|s-1|\iff\operatorname{Re}s<\tfrac12 .\tag{2}
$$
$\Phi$ is holomorphic on $\mathbb C\setminus\{1\}$, $\Phi(0)=\frac12$, and $\Phi(z)=0$ exactly when $s(z)\in Z$, that is, when $z=\rho/(\rho-1)=1/w_\rho$ for some $\rho\in Z$. Because $\xi(s)=\xi(1-s)$ and $1-s(z)=1/(1-z)$, also $\Phi(z)=\xi\bigl(1/(1-z)\bigr)$, the form used by Keiper and Li.

## Lemmas

**Lemma 1 (the function $\xi$).** [Expository; inputs [Lean] from Mathlib]
1. $\xi(1-s)=\xi(s)$ and $\xi(\overline s)=\overline{\xi(s)}$.
2. Every zero $\rho$ of $\xi$ satisfies $0<\operatorname{Re}\rho<1$. For $s\ne1$, $\xi(s)=0$ if and only if $\zeta(s)=0$ and $s$ is not a trivial zero $-2,-4,\dots$. Hence Mathlib's `RiemannHypothesis` (`RiemannZeta.lean:185`) holds if and only if every $\rho\in Z$ has $\operatorname{Re}\rho=\frac12$.
3. $\xi$ has no real zeros; in fact $\xi(\sigma)>0$ for real $\sigma$.

*Proof.* (1) The first identity is `completedRiemannZeta₀_one_sub` (`RiemannZeta.lean:100`) together with the invariance of $s(s-1)$; the second holds because $\Lambda_0$ is real on $(1,\infty)$, where $\Lambda(\sigma)=\pi^{-\sigma/2}\Gamma(\sigma/2)\zeta(\sigma)$, so the entire functions $\Lambda_0(s)$ and $\overline{\Lambda_0(\overline s)}$ agree on $(1,\infty)$ and hence everywhere.

(2) Let $\operatorname{Re}s\ge1$, $s\ne1$. Then $\zeta(s)\ne0$ by `riemannZeta_ne_zero_of_one_le_re` (`Mathlib/NumberTheory/LSeries/Nonvanishing.lean:411`), and $\Gamma_{\mathbb R}(s)$ is finite and nonzero, so $\Lambda(s)\ne0$ and $\xi(s)\ne0$; also $\xi(1)=\frac12$. If $\operatorname{Re}s\le0$, then $\xi(s)=\xi(1-s)\ne0$ by (1). In the open strip, $\Gamma_{\mathbb R}$ is finite and nonzero and $s(s-1)\ne0$, so $\xi(s)=0\iff\zeta(s)=0$. Outside the strip the zeros of $\zeta$ are $-2,-4,\dots$: for $\operatorname{Re}s\le0$, $s\ne0$, the identity $\zeta=\Lambda/\Gamma_{\mathbb R}$ (`riemannZeta_def_of_ne_zero`, `:154`) and $\Lambda(s)=\Lambda(1-s)\ne0$ show that $\zeta(s)=0$ exactly at the poles of $\Gamma_{\mathbb R}$ other than $0$, and $\zeta(0)=-\frac12$ (`riemannZeta_zero`, `:151`). Mathlib's statement quantifies over zeros of $\zeta$ that are not $-2(n+1)$ and not $1$, which are exactly the zeros of $\xi$.

(3) By (1) it suffices to take $\sigma\ge\frac12$. For $\sigma\ge1$ this is (2) with $\xi(\sigma)$ real and $\xi(1)>0$, by continuity and the absence of zeros. For $\frac12\le\sigma<1$, Lemma 2 gives $\zeta(\sigma)=\frac{\sigma}{\sigma-1}-\sigma\int_1^\infty\{x\}x^{-\sigma-1}dx<0$, while $\Gamma_{\mathbb R}(\sigma)>0$ and $\sigma(\sigma-1)<0$, so $\xi(\sigma)>0$. $\square$

**Lemma 2 (an integral formula and a growth bound).** [Expository]
1. For $\operatorname{Re}s>0$, $s\ne1$: $\zeta(s)=\dfrac{s}{s-1}-s\displaystyle\int_1^\infty\{x\}x^{-s-1}\,dx$. Consequently $|\zeta(s)|\le 1+3|s|$ when $\operatorname{Re}s\ge\frac12$ and $|s-1|\ge1$.
2. There are constants $A,C$ with $|\xi(s)|\le A\exp\bigl(C|s|\log(|s|+2)\bigr)$ for all $s\in\mathbb C$.

*Proof.* (1) For $\operatorname{Re}s>1$, partial summation gives $\sum_{n\le N}n^{-s}=N^{1-s}+s\int_1^N\lfloor x\rfloor x^{-s-1}dx$; letting $N\to\infty$ and writing $\lfloor x\rfloor=x-\{x\}$ gives the formula. The right side is holomorphic on $\operatorname{Re}s>0$, $s\ne1$, because the integral converges absolutely and locally uniformly there, so the identity theorem extends the formula. With $\sigma=\operatorname{Re}s\ge\frac12$ the integral is at most $\int_1^\infty x^{-\sigma-1}dx=1/\sigma\le2$, and $|s/(s-1)|\le|s|$ when $|s-1|\ge1$.

(2) $\xi$ is bounded on $|s|\le3$. Let $|s|\ge3$ and $\sigma=\operatorname{Re}s\ge\frac12$; then $|s-1|\ge1$. We have $|\pi^{-s/2}|\le1$, $|\Gamma(s/2)|\le\Gamma(\sigma/2)$ from the Euler integral, and for $x=\sigma/2\ge\frac14$, $\Gamma(x)\le\max(\Gamma(\tfrac14),\,2(2x/e)^x)\le 4e^{x\log(2x+2)}$ (use $t^xe^{-t/2}\le(2x/e)^x$ in $\Gamma(x+1)=\int_0^\infty t^xe^{-t}dt$ and $\Gamma(x)=\Gamma(x+1)/x$ for $x\ge1$). Together with (1) and $|s(s-1)|\le2|s|^2$ this gives $\log|\xi(s)|\le C_1|s|\log(|s|+2)$. If $\sigma<\frac12$ use $\xi(s)=\xi(1-s)$ and $|1-s|\le|s|+1$. $\square$

**Lemma 3 (Jensen count for $\xi$).** [Expository] The series $\sum_{\rho\in Z}|\rho|^{-2}$ converges. More precisely $\sum_{\rho\in Z}|\rho-\frac12|^{-2}<\infty$.

*Proof.* By Lemma 1(1), $u\mapsto\xi(\frac12+u)$ is even, so $F(w)=\xi(\frac12+\sqrt w)$ (either root) is an entire function of $w$: substitute $u^2=w$ in the even power series. Lemma 2(2) gives $\log|F(w)|\le C_2|w|^{1/2}\log(|w|+2)+C_3$. The zeros of $F$ are $w_\rho^{F}=(\rho-\frac12)^2$, one for each pair, and the order of $F$ at $w_0\ne0$ equals the order of $\xi$ at $\frac12\pm\sqrt{w_0}$ because $u\mapsto u^2$ is locally biholomorphic away from $0$. $F(0)=\xi(\frac12)>0$ by Lemma 1(3). The [disk Jensen formula](DISK_JENSEN_FORMULA_AND_ZERO_COUNT_TEXTBOOK_EN.md#the-disk-formula-and-the-inner-count), applied exactly as in the [Jensen lemma of the Hadamard companion](ENTIRE_EXPONENTIAL_TYPE_HADAMARD_FACTORIZATION_TEXTBOOK_EN.md#jensen-gives-a-linear-count-and-two-sum-bounds) with circles of radius $R\in[2t,3t]$, gives for the number $n_F(t)$ of zeros of $F$ in $|w|\le t$:
$$
n_F(t)\log2\le C_2(3t)^{1/2}\log(3t+2)+C_3-\log F(0)\le C_4\,t^{1/2}\log(t+2)\qquad(t\ge1).
$$
Summing over dyadic annuli $2^j<|w|\le2^{j+1}$, which contribute at most $n_F(2^{j+1})/2^j\le C_5\,2^{-j/2}(j+2)$, gives $\sum_{F(w)=0}|w|^{-1}<\infty$. Each pair contributes $2|\rho-\frac12|^{-2}=2/|w^F_\rho|$ to $\sum_\rho|\rho-\frac12|^{-2}$. Finally $|\rho|\le2|\rho-\frac12|$ except for the finitely many $\rho$ with $|\rho-\frac12|<\frac12$. $\square$

**Lemma 4 (product and logarithmic derivative of $\xi$).** [Expository] With $F$ as in Lemma 3,
$$
F(w)=F(0)\prod_{\text{pairs}}\Bigl(1-\frac{w}{(\rho-\frac12)^2}\Bigr),\qquad
\frac{\xi'}{\xi}(s)=\sum_{\text{pairs}}\Bigl(\frac1{s-\rho}+\frac1{s-(1-\rho)}\Bigr),
$$
where the product converges absolutely and locally uniformly on $\mathbb C$, and the series converges absolutely and locally uniformly on $\mathbb C\setminus Z$.

*Proof.* $F$ has exponential type: $|F(w)|\le A'e^{|w|}$, because $C_2|w|^{1/2}\log(|w|+2)\le|w|+C$. The [Hadamard factorization for entire functions of exponential type](ENTIRE_EXPONENTIAL_TYPE_HADAMARD_FACTORIZATION_TEXTBOOK_EN.md#proof-of-the-factorization-expository) gives $a,b\in\mathbb C$ with $F(w)=e^{aw+b}\prod_k E_1(w/w_k)$, where $(w_k)$ lists the zeros of $F$ and $E_1(x)=(1-x)e^{x}$. By Lemma 3, $\sum_k|w_k|^{-1}<\infty$, so $\prod_kE_1(w/w_k)=e^{w\sum_k1/w_k}P(w)$ with $P(w)=\prod_k(1-w/w_k)$ absolutely convergent. Hence $F=e^{a'w+b}P$ with $a'=a+\sum_k1/w_k$. We show $a'=0$.

For $r>0$ different from every $|w_k|$, put $J(r)=\frac1{2\pi}\int_0^{2\pi}\log|F(re^{i\varphi})|\,e^{-i\varphi}\,d\varphi$. The series $\log|P|=\sum_k\log|1-w/w_k|$ converges uniformly on $|w|=r$, so $J(r)$ may be computed term by term. The term $\operatorname{Re}(a'w+b)$ contributes $a'r/2$. Expanding $\log|1-w/w_k|=-\operatorname{Re}\sum_{m\ge1}(w/w_k)^m/m$ for $r<|w_k|$, and $\log|1-w/w_k|=\log(r/|w_k|)-\operatorname{Re}\sum_{m\ge1}(w_k/w)^m/m$ for $r>|w_k|$, the $k$-th term contributes $-r/(2w_k)$ or $-\overline{w_k}/(2r)$. Therefore
$$
\Bigl|J(r)-\frac{a'r}{2}\Bigr|\le\frac12\sum_{|w_k|>r}\frac r{|w_k|}+\frac12\sum_{|w_k|<r}\frac{|w_k|}r .
$$
Divide by $r$. The first sum becomes $\sum_{|w_k|>r}|w_k|^{-1}\to0$. The second becomes $\sum_{|w_k|<r}|w_k|^{-1}(|w_k|/r)^2$, which tends to $0$ by dominated convergence, with dominating series $\sum|w_k|^{-1}$. So $J(r)=a'r/2+o(r)$. On the other hand $|J(r)|\le\frac1{2\pi}\int|\log|F||=\frac1{2\pi}\int\bigl(2\log^+|F|-\log|F|\bigr)\le2\max_{|w|=r}\log^+|F|-\log|F(0)|$, because the mean of $\log|F|$ over the circle is at least $\log|F(0)|$ by Jensen's formula. Lemma 3's growth bound makes the right side $O(r^{1/2}\log r)=o(r)$. Hence $a'=0$ and $F=F(0)P$.

The logarithmic derivative of $P$ is $\sum_k1/(w-w_k)$, absolutely and locally uniformly convergent off the zeros since $|w-w_k|\ge|w_k|/2$ for $|w_k|\ge2|w|$. With $u=s-\frac12$ and $v=\rho-\frac12$, $\xi(s)=F(u^2)$ and
$\frac{\xi'}{\xi}(s)=2u\frac{F'}{F}(u^2)=\sum_{\text{pairs}}\frac{2u}{u^2-v^2}=\sum_{\text{pairs}}\Bigl(\frac1{u-v}+\frac1{u+v}\Bigr)$, and $u+v=s-(1-\rho)$. $\square$

**Lemma 5 (convergence of the Keiper–Li sums).** [Expository] Let $X=\max_{\rho\in Z}|\rho|^{-1}$. It is finite because $0\notin Z$ and a compact disk meets only finitely many zeros (for $\zeta$ this is `IsCompact.inter_riemannZetaZeros_finite`, `Mathlib/NumberTheory/LSeries/ZetaZeros.lean:66`). For $n\ge1$ and $\rho\in Z$,
$$
\bigl|\tau_n(\rho)-n/\rho\bigr|\le\tbinom n2(1+X)^{n}|\rho|^{-2}.\tag{3}
$$
Consequently the sum over pairs defining $\lambda_n$ converges absolutely; $\sum_{\rho}\operatorname{Re}\tau_n(\rho)$ converges absolutely; the two sums are equal; and $\lambda_n\in\mathbb R$.

*Proof.* With $x=1/\rho$, $\tau_n-nx=-\sum_{k\ge2}\binom nk(-x)^k$, whose modulus is at most $(1+|x|)^n-1-n|x|\le\binom n2|x|^2(1+|x|)^{n-2}$ by Taylor's formula for $(1+t)^n$. For a pair, $\frac1\rho+\frac1{1-\rho}=\frac1{\rho(1-\rho)}$, which is $O(|\rho|^{-2})$; with (3) and Lemma 3 the sum over pairs converges absolutely. Next, $\operatorname{Re}(1/\rho)=\beta/|\rho|^2\in(0,|\rho|^{-2})$ by Lemma 1(2), so $\sum_\rho|\operatorname{Re}\tau_n(\rho)|<\infty$ by (3). Since $Z=\overline Z$ (Lemma 1(1)) and $\tau_n(\overline\rho)=\overline{\tau_n(\rho)}$, the symmetric partial sums $\sum_{|\gamma|\le T}\tau_n(\rho)$ are real and equal $\sum_{|\gamma|\le T}\operatorname{Re}\tau_n(\rho)$; letting $T\to\infty$ gives both remaining claims. $\square$

**Proposition 6 (the Keiper–Li generating function).** [Expository] For $|z|<r_0$, where $r_0=\frac1{2(1+X)}$,
$$
\frac{\Phi'(z)}{\Phi(z)}=\frac{d}{dz}\log\xi\Bigl(\frac z{z-1}\Bigr)=\sum_{n\ge0}\lambda_{n+1}z^n,
\qquad\text{equivalently}\qquad
\log\xi\Bigl(\frac z{z-1}\Bigr)=-\log2+\sum_{n\ge1}\frac{\lambda_n}{n}z^n .
$$

*Proof.* By the chain rule and $s'(z)=-1/(z-1)^2$, Lemma 4 gives $\Phi'/\Phi(z)=\sum_{\text{pairs}}\bigl(g_\rho(z)+g_{1-\rho}(z)\bigr)$ with $g_\rho(z)=\frac{1}{s(z)-\rho}\cdot\frac{-1}{(z-1)^2}$. Since $s(z)-\rho=\rho(1-w_\rho z)/(z-1)$,
$$
g_\rho(z)=\frac{1/\rho}{(1-z)(1-w_\rho z)}=\frac{1/\rho}{(1-z)^2}-\frac{1}{\rho^2}\cdot\frac{z}{(1-z)^2(1-w_\rho z)} .
$$
For $|z|\le r_0$ we have $|w_\rho z|\le(1+X)r_0=\frac12$ and $|1-z|\ge\frac12$, so the last term is at most $16r_0|\rho|^{-2}$. Hence $g_\rho+g_{1-\rho}=\frac{1}{\rho(1-\rho)}(1-z)^{-2}+O(|\rho|^{-2})$ uniformly on $|z|\le r_0$, and the series over pairs converges uniformly there. By Weierstrass's theorem its Taylor coefficients are the sums of the Taylor coefficients of the terms. Expanding both geometric series,
$$
g_\rho(z)=\frac1\rho\sum_{n\ge0}z^n\sum_{j=0}^{n}w_\rho^{\,j}=\sum_{n\ge0}\frac{1-w_\rho^{\,n+1}}{\rho(1-w_\rho)}z^n=\sum_{n\ge0}\tau_{n+1}(\rho)\,z^n,
$$
because $\rho(1-w_\rho)=1$. Summing over pairs gives the first identity. The second follows by integration from $0$, with $\Phi(0)=\xi(0)=\frac12$. $\square$

In particular $\lambda_1=\Phi'(0)/\Phi(0)=-\frac{\xi'}{\xi}(0)=\frac{\xi'}{\xi}(1)$. From $\frac{\xi'}{\xi}(s)=\frac1s+\frac1{s-1}-\frac12\log\pi+\frac12\psi(\frac s2)+\frac{\zeta'}{\zeta}(s)$, $\frac{\zeta'}{\zeta}(s)=-\frac1{s-1}+\gamma_0+O(s-1)$ and $\psi(\frac12)=-\gamma_0-2\log2$ (here $\gamma_0$ is Euler's constant),
$$
\lambda_1=\sum_\rho\frac1\rho=1+\frac{\gamma_0}2-\frac12\log4\pi=0.0230957089\ldots
$$

**Lemma 7 (simultaneous Dirichlet approximation).** [Expository] For real $\alpha_1,\dots,\alpha_k$ there are infinitely many integers $q\ge1$ with $\cos(2\pi q\alpha_j)\ge\frac12$ for every $j$.

*Proof.* Let $Q\ge6$. The $Q^k+1$ points $(\{n\alpha_1\},\dots,\{n\alpha_k\})$, $0\le n\le Q^k$, lie in $Q^k$ boxes of side $1/Q$, so two of them, $n<n'$, share a box; $q=n'-n\in[1,Q^k]$ has $\|q\alpha_j\|\le1/Q\le\frac16$, where $\|\cdot\|$ is the distance to $\mathbb Z$, and then $\cos(2\pi q\alpha_j)\ge\cos(\pi/3)=\frac12$. If the integers $q=q(Q)$ so obtained for $Q=6,7,\dots$ are unbounded, we are done. Otherwise one value $q$ occurs for infinitely many $Q$, so $\|q\alpha_j\|=0$ for all $j$, and every multiple of $q$ works. $\square$

## The Bombieri–Lagarias theorem

**Theorem 8 (Bombieri–Lagarias).** [Expository proof; statement [Paper]: see Remark 1] Let $R$ be a multiset of nonzero complex numbers such that every bounded set contains finitely many elements of $R$ (counted with multiplicity) and
$$
\sum_{\rho\in R}\frac{1+|\operatorname{Re}\rho|}{(1+|\rho|)^2}<\infty .\tag{4}
$$
Then $\lambda_n(R)=\sum_{\rho\in R}\operatorname{Re}\bigl[1-(1-1/\rho)^n\bigr]$ converges absolutely for every $n\ge1$, and the following are equivalent:

(a) $\operatorname{Re}\rho\ge\frac12$ for every $\rho\in R$;

(b) $\lambda_n(R)\ge0$ for every $n\ge1$;

(c) $\lambda_n(R)\ge0$ for every sufficiently large $n$;

(d) for every $\varepsilon>0$ there is $c(\varepsilon)$ with $\lambda_n(R)\ge-c(\varepsilon)e^{\varepsilon n}$ for all $n\ge1$.

If (a) fails, let $M=\max_{\rho\in R}|1-1/\rho|$; then $M>1$, the maximum is attained, and $\lambda_n(R)\le-\frac12\mu M^n+o(M^n)$ for infinitely many $n$, where $\mu\ge1$ is the number of $\rho\in R$ (with multiplicity) at which the maximum is attained.

*Proof.* Write $w_\rho=1-1/\rho$ again; (1) holds for every $\rho\ne0$.

*Convergence.* Only finitely many $\rho$ have $|\rho|<1$. For $|\rho|\ge1$, (3) holds with $X=1$, and $|\operatorname{Re}(n/\rho)|=n|\operatorname{Re}\rho|/|\rho|^2\le4n(1+|\operatorname{Re}\rho|)/(1+|\rho|)^2$, while $|\rho|^{-2}\le4/(1+|\rho|)^2$. By (4) both bounds are summable.

*(a)$\Rightarrow$(b).* If $\operatorname{Re}\rho\ge\frac12$ then $|w_\rho|\le1$ by (1), so $\operatorname{Re}(1-w_\rho^n)\ge1-|w_\rho|^n\ge0$ for each term. *(b)$\Rightarrow$(c)$\Rightarrow$(d)* is trivial; in (d) the finitely many $n$ excluded in (c) are absorbed into $c(\varepsilon)$.

*(c)$\Rightarrow$(a) and (d)$\Rightarrow$(a).* Suppose $\operatorname{Re}\rho_0<\frac12$ for some $\rho_0\in R$, so $\varepsilon_0=|w_{\rho_0}|^2-1>0$. If $|w_\rho|^2\ge1+\varepsilon_0$ then by (1) $\varepsilon_0|\rho|^2\le1-2\operatorname{Re}\rho\le1+2|\rho|$, which bounds $|\rho|$; so only finitely many $\rho$ have $|w_\rho|\ge|w_{\rho_0}|$ and $M=\max|w_\rho|$ is attained. Let $w_1,\dots,w_k$ be the distinct values of $w_\rho$ with $|w_\rho|=M$ and $\mu_j$ the number of $\rho$ with $w_\rho=w_j$ (note $\rho=1/(1-w_\rho)$ is determined by $w_\rho$). Choose $1<M''<M$ such that no $|w_\rho|$ lies in $[M'',M)$; this is possible because only finitely many $|w_\rho|$ exceed $(1+M)/2$.

Fix $r<1$. Only finitely many $\rho$ have $(1+|\rho|^{-1})r>\frac{1+r}2$; for the others $|1-w_\rho z|\ge\frac{1-r}2$ on $|z|\le r$. Put $g_\rho(z)=\frac{1/\rho}{(1-z)(1-w_\rho z)}$ as in Proposition 6 and $h_\rho=\frac12(g_\rho+g_{\overline\rho})$, where $g_{\overline\rho}(z)=\overline{g_\rho(\overline z)}$ has the conjugate Taylor coefficients. The decomposition in the proof of Proposition 6 gives
$h_\rho(z)=\operatorname{Re}(1/\rho)(1-z)^{-2}+O_r(|\rho|^{-2})$ on $|z|\le r$ for all but finitely many $\rho$. Since $\sum|\operatorname{Re}(1/\rho)|$ and $\sum|\rho|^{-2}$ converge by (4), $G(z)=\sum_{\rho\in R}h_\rho(z)$ converges uniformly on $|z|\le r$ after removing finitely many terms, each of which is meromorphic. Hence $G$ is meromorphic on $|z|<1$. Its poles are the points $1/w_\rho$ and $1/\overline{w_\rho}$ with $|w_\rho|>1$. The residue of $g_\rho$ at $1/w_\rho$ is $\frac{1/\rho}{(1-1/w_\rho)(-w_\rho)}=\frac{1/\rho}{1-w_\rho}=1$, and similarly for $g_{\overline\rho}$; so every pole of $G$ is simple with residue a positive half-integer. Near $z=0$ the same argument with $r$ small and (3) shows, exactly as in Proposition 6, that $G(z)=\sum_{n\ge0}\lambda_{n+1}(R)z^n$; the coefficient of $z^n$ in $h_\rho$ is $\operatorname{Re}\tau_{n+1}(\rho)$.

The poles of $G$ in the disk $|z|<1/M''$ are exactly the points $1/w_j$ and $1/\overline{w_j}$ on the circle $|z|=1/M$. The set $\{w_j\}$ is not necessarily closed under conjugation, but after symmetrizing, the principal parts sum to $\sum_j\frac{\mu_j}2\bigl(\frac1{z-1/w_j}+\frac1{z-1/\overline{w_j}}\bigr)$. Since $\frac1{z-1/w}=-\sum_{n\ge0}w^{n+1}z^n$, the function
$$
H(z)=G(z)+\sum_{n\ge0}\Bigl(\sum_j\mu_j\operatorname{Re}w_j^{\,n+1}\Bigr)z^n
$$
is holomorphic on $|z|<1/M''$. Fix $\nu\in(M'',M)$. Cauchy's estimate on the circle $|z|=1/\nu$ bounds its coefficients by $O(\nu^n)$, so
$$
\lambda_{n+1}(R)=-M^{n+1}\sum_{j=1}^k\mu_j\cos\bigl((n+1)\theta_j\bigr)+O(\nu^{n}),\qquad w_j=Me^{i\theta_j}.
$$
By Lemma 7 there are infinitely many $N=n+1$ with $\cos(N\theta_j)\ge\frac12$ for all $j$. For them $\lambda_N(R)\le-\frac12\mu M^N+O(\nu^N)$ with $\mu=\sum_j\mu_j$, which is negative for large $N$ and, since $\nu<M$, smaller than $-c\,e^{\varepsilon N}$ for any $c$ once $\varepsilon<\log M$. This contradicts (c) and (d). $\square$

**Remark 1 (the published form).** [Paper] Bombieri and Lagarias state the theorem for a multiset $R$ with $1\notin R$ and condition (4), with the sums $\sum_\rho\operatorname{Re}[1-(1-1/\rho)^{-n}]$; their condition (a) is $\operatorname{Re}\rho\le\frac12$, and their (c) is our (d) [BL1999, Theorem 1, preprint p. 3]. The substitution $\rho\mapsto1-\rho$ turns one form into the other, since $1-\frac1{1-\rho}=\bigl(1-\frac1\rho\bigr)^{-1}$ and (4) is invariant up to constants. Their proof is direct: they isolate the finitely many $\rho$ of maximal $|1-1/\rho|^{-1}$, bound the rest of the sum by $O(n^2(1+t-\delta)^n)$, and finish with Dirichlet's simultaneous approximation [BL1999, preprint pp. 3–4]. They also point out the function-theoretic reading: condition (a) says that $\frac{d}{dz}\log f(1/(1-z))$ is holomorphic in the unit disk, for $f(z)=\prod(1-z/\rho)$ when this product makes sense [BL1999, (2.3)–(2.4), preprint p. 3]. The proof above follows that reading. It needs no product: the meromorphic function $G$ is built directly from the sum, and Lemma 7 replaces the direct tail estimate. Li's criterion for $\zeta$ is their Corollary 1 [BL1999, preprint p. 4].

## Li's criterion

**Theorem 9 (Li's criterion).** [Expository proof; statement [Paper]: Li1997, quoted from BL1999, preprint p. 1, and Corollary 1, p. 4] The following are equivalent:

(a) the Riemann hypothesis, in Mathlib's form `RiemannHypothesis`;

(b) $\lambda_n\ge0$ for every $n\ge1$;

(c) $\lambda_n\ge0$ for all sufficiently large $n$.

Under RH, in fact $\lambda_n>0$ for every $n$. If RH fails, $\lambda_n<-cM^n$ for infinitely many $n$, where $M=\max_\rho|1-1/\rho|>1$ and $c>0$.

*Proof.* Apply Theorem 8 to $R=Z$. Zeros of $\xi$ are isolated, and (4) holds because $\operatorname{Re}\rho\in(0,1)$ and $\sum|\rho|^{-2}<\infty$ (Lemma 3). Lemma 5 shows $\lambda_n(Z)=\lambda_n$. Condition (a) of Theorem 8 says $\beta\ge\frac12$ for all $\rho\in Z$; since $1-\rho\in Z$ as well, this is $\beta=\frac12$ for all $\rho$, which by Lemma 1(2) is Mathlib's `RiemannHypothesis`.

For strict positivity under RH: each $w_\rho=e^{i\theta_\rho}$ with $\theta_\rho=2\arctan\frac1{2\gamma}\in(0,\pi)$ for $\gamma>0$, so each conjugate pair contributes $2(1-\cos n\theta_\rho)=4\sin^2(n\theta_\rho/2)\ge0$, and the contribution is positive once $\gamma>n/(2\pi)$, since then $0<n\theta_\rho<2\pi$. $\square$

The proof of (c)$\Rightarrow$(a) also shows *where* to look. Writing $\rho=\beta+i\gamma$ with $\beta=\frac12-\delta$, (1) gives $\log|w_\rho|\approx\delta/\gamma^2$. The off-line term $-|w_\rho|^n\cos(n\theta)$ must overcome $\lambda_n$, which under RH is about $\frac n2\log n$ (Remark 3), so a zero at height $\gamma$ and distance $\delta$ from the line first makes $\lambda_n$ negative for $n$ of the order of $(\gamma^2/\delta)\log(\gamma^2/\delta)$. Example 4 tests this.

## Remarks

**Remark 2 (Li's derivative formula).** [Paper] Li defines the coefficients by
$$
\lambda_n=\frac1{(n-1)!}\frac{d^n}{ds^n}\bigl[s^{n-1}\log\xi(s)\bigr]_{s=1}
$$
and proves $\lambda_n=\sum_\rho[1-(1-1/\rho)^n]$ and the criterion [Li1997]. We could not obtain Li's paper (the publisher's open-archive copy refuses scripted access), so the definition and the statement are quoted as restated in [BL1999, preprint p. 1] and [Lagarias2007, (1.1)–(1.3), p. 1690]; Lagarias's (1.4) is our Proposition 6. Keiper's numbers $\lambda_m^{\mathrm K}$, defined by $\log(2\xi(1/s))=\sum_k\lambda^{\mathrm K}_k(1-s)^k$ [Keiper1992, (20), p. 767], are $\lambda_m^{\mathrm K}=\lambda_m/m$: his formula $\lambda^{\mathrm K}_m=\frac1m\sum_\rho[1-(\rho/(\rho-1))^m]$ [Keiper1992, (34), p. 769] is our Definition after $\rho\mapsto1-\rho$, and his expansion is Proposition 6 with $z=1-s$. Keiper observed that RH implies $\lambda^{\mathrm K}_m>0$ for all $m$ (the easy direction of Theorem 9) and that RH holds if and only if the Taylor coefficients of $\xi'(1/s)/\xi(1/s)$ at $s=1$ stay bounded, by $\sum_\rho|\rho|^{-2}=0.04619141793224206762862\ldots$ [Keiper1992, (36), p. 769]. Under RH that sum equals $2\lambda_1$, since $\operatorname{Re}(1/\rho)=\frac12|\rho|^{-2}$ on the line; `numerics.py` confirms the agreement to $5\cdot10^{-25}$.

**Remark 3 (the arithmetic formula and the asymptotics).** [Paper] Bombieri and Lagarias express $\lambda_n$ through $\zeta(j)$ and the regularized sums $L_j=\frac1{(j-1)!}\lim_{N\to\infty}\bigl(\sum_{m\le N}\frac{\Lambda(m)(\log m)^{j-1}}m-\frac{(\log N)^j}j\bigr)$: $\lambda_n=1-\frac n2(\log4\pi+\gamma_0)-\sum_{j=1}^n(-1)^{j-1}\binom njL_j-\sum_{j=2}^n(-1)^{j-1}\binom nj(1-2^{-j})\zeta(j)$ [BL1999, Theorem 2, preprint p. 8]. In the notation of [Lagarias2007, (1.11), (4.11)–(4.13), pp. 1693, 1709], with $\eta_j$ defined by $-\frac{\zeta'}{\zeta}(s+1)=\frac1s+\sum_{j\ge0}\eta_js^j$, and with $\eta_{j-1}=(-1)^{j-1}L_j$, the same formula reads
$$
\lambda_n=1-\frac n2\bigl(\gamma_0+\log4\pi\bigr)+\sum_{j=2}^n(-1)^j\binom nj\Bigl(1-\frac1{2^j}\Bigr)\zeta(j)-\sum_{j=1}^n\binom nj\eta_{j-1}.
$$
Here $\eta_j=\frac{(-1)^j}{j!}\lim_{N\to\infty}\bigl(\sum_{m\le N}\frac{\Lambda(m)(\log m)^j}{m}-\frac{(\log N)^{j+1}}{j+1}\bigr)$, so $\eta_0=-\gamma_0$. The first sum is the archimedean term $S_\infty(n)$ and the last is the finite-prime term $S_f(n)$. `numerics.py` evaluates this formula with $\eta_0,\dots,\eta_{19}$ from a Cauchy integral (Route D) and matches Route B to $4\cdot10^{-42}$ for $n\le20$. *A misprint.* (4.13) of [Lagarias2007, p. 1709] prints $S_f(n)=\sum_j(-1)^{j-1}\binom nj\eta_{j-1}$ next to the definition (4.12) above. Taken together, these two displays give $\lambda_2=0.46744$ instead of $0.09235$; the formula is correct without the factor $(-1)^{j-1}$, equivalently with $\eta_j$ replaced by $(-1)^j\eta_j$. Coffey states the formula in the correct form, with the same $\eta_j$ and the non-alternating sum $-\sum_{m=1}^n\binom nm\eta_{m-1}$ [Coffey2005, Theorem 1, (10), arXiv p. 5]. Maślanka quotes Bombieri–Lagarias's Theorem 2 in the same non-alternating form, with the same $\eta_j$ [Maslanka2004a, (2.4), arXiv p. 2; (3.6), arXiv p. 5]. Comparing with Bombieri–Lagarias's own display, the factor $(-1)^{j-1}$ belongs to $L_j$; (4.13) carries it over to $\eta_{j-1}=(-1)^{j-1}L_j$, where it no longer belongs. It is a misprint, not a different convention.

Lagarias proves $S_\infty(n)=\frac n2\log n+\frac12(\gamma_0-1-\log2\pi)n+O(1)$ unconditionally, and that under RH $S_f(n)=O(\sqrt n\log n)$, so that
$$
\lambda_n=\frac n2\log n+\frac{\gamma_0-1-\log2\pi}{2}\,n+O(\sqrt n\log n)
$$
[Lagarias2007, (1.12)–(1.13), p. 1693; Theorem 1.1, (1.18), p. 1694]. He also shows that if RH holds up to height $T$, the bound on $S_f(n)$ holds for $n\le T^2/(2(\log T)^2)$ [Lagarias2007, p. 1694]. Keiper had proposed the same main terms in 1992 under RH and an assumption of evenly distributed zeros [Keiper1992, (37), p. 769], and Voros derived the dichotomy "tempered growth under RH, exponentially growing oscillation otherwise" by a saddle-point argument that he presents as heuristic [Voros2006, Theorem, (17)–(18), arXiv p. 6]. Example 2 fits the constant $c$ to four digits; the oscillating remainder $\lambda_n-\frac n2\log n-cn$ is what Keiper plotted for $n\le7000$ [Keiper1992, Figure 1, p. 769].

**Remark 4 (numerical work).** [Paper] Keiper computed high-precision expansion coefficients of $\xi$ with Mathematica and plotted $\lambda_m$ against its conjectured main term up to $m=7000$ [Keiper1992, §§2–5, pp. 765–770]. Maślanka computed over three thousand $\lambda_n$ from the Stieltjes constants and tabulated $\lambda_1,\dots,\lambda_{15}$ and $\lambda_{100},\lambda_{500},\lambda_{1000},\lambda_{2000},\lambda_{3000}$ to twelve digits [Maslanka2004a, table, arXiv p. 7]; all twenty agree with Routes A and B to a relative error below $4\cdot10^{-12}$. He also separated $\lambda_n$ into a smooth trend and small oscillations and remarked that a direct search for counterexamples with Li's criterion is hopeless, because a zero off the line at height $T$ affects only $n$ of order $T^2$ [Maslanka2004a, §4, arXiv p. 9]; see also [Maslanka2004b], whose printed value $\lambda_1=0.0234967\ldots$ [Maslanka2004b, p. 105] is a misprint for $0.0230957\ldots$. Coffey proved the lower bound $\sum_{m=2}^n(-1)^m\binom nm(1-2^{-m})\zeta(m)\ge\frac n2\log n+\frac{\gamma_0-1}2n+\frac12$ for the zeta-value sum in the archimedean term [Coffey2005, Theorem 2, (20), arXiv p. 8], and reduced RH to a conjecture on the size and signs of the $\eta_j$ [Coffey2005, Conjecture 1, arXiv p. 14].

<a id="li-and-the-archive"></a>

## Li's criterion and the archive

Chapter 1 checks that the archive's final theorem `riemannHypothesis : RiemannHypothesis` (`src/Main.lean:4`) states Mathlib's `RiemannHypothesis` (`Mathlib/NumberTheory/LSeries/RiemannZeta.lean:185`). Lemma 1(2) shows that this statement is the statement "every zero of $\xi$ has real part $\frac12$", which is hypothesis (a) of Theorem 9. So Li's criterion is one more equivalent form of the archive's final statement.

- **The archive does not state or use the criterion.** [Lean, read] A case-insensitive search of `src/` finds no Li coefficient, no Keiper or Bombieri–Lagarias object, and no Hadamard product for $\xi$; the hits for `liCoeff` are all `CapelliCoeff…`, and the hits for `hadamard` concern Hadamard's determinant inequality. The main proof does not consume Theorem 9 or any of its lemmas.
- **The closest archive objects.** [Lean, read] `completedRiemannZeta` occurs only in `Development/AutomorphicArithmetic/CharacterBoxes/ClaimStrip.lean:91,99` and `RiemannHypothesisOfEveryCharacter.lean:222`, where `completedRiemannZeta_one_sub` reflects a zero across the critical line, the same step as Lemma 1(2). The archive's zero sums are local and finite: `GlobalTheory.T.logDeriv_riemannZeta_local_zero_sum` (`Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LogDerivRiemannZetaLocalZeroSumStatement.lean:6`) bounds $\zeta'/\zeta(s)+\frac1{s-1}$ minus the sum over zeros within distance $\frac56$ of $\frac32+it$. This is the local substitute for the global partial-fraction expansion of Lemma 4, and the page does not use it.
- **Pinned Mathlib.** Mathlib provides $\Lambda$, $\Lambda_0$, the functional equation, nonvanishing on $\operatorname{Re}s\ge1$ and discreteness of the zeros (`ZetaZeros.lean`), all used in Lemma 1. It has no Hadamard product for $\xi$; the page takes that from the book's [Hadamard companion](ENTIRE_EXPONENTIAL_TYPE_HADAMARD_FACTORIZATION_TEXTBOOK_EN.md) through Lemmas 3–4.
- **A consequence.** [Expository] If the archive's `riemannHypothesis` is accepted, Theorem 9 gives $\lambda_n>0$ for every $n\ge1$. This composite statement is not formalized anywhere.

## What this page does not do

- It does not prove Lagarias's asymptotic formula or Bombieri–Lagarias's arithmetic formula; Remark 3 quotes them and checks the arithmetic formula numerically for $n\le20$.
- Routes A–D are floating-point computations without interval arithmetic. Route A assumes that the first $10^5$ zeros are simple and on the critical line, which is known from published verifications far beyond this height, and it models the tail by the smooth zero density.
- The anti-control changes a known zero set by hand; it is an illustration of Theorem 8, not a statement about $\zeta$.
