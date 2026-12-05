# Dirichlet's theorem on primes in progressions, in density form

> **Status.** Classical companion to Chapter 4. The two density statements of this page are proved in the pinned archive as `Formalism.HF.apLogDensity` (`src/Formalism/DirichletDensity/DirichletDensityProofs/APLogDensity.lean:103–167`) and `Formalism.HF.logToDir` (`…/LogToDir.lean:96–195`); both proof bodies are read here at R3, and Theorems 11 and 12 follow their route [Lean, read]. The nonvanishing $L(1,\chi)\ne0$ is the pinned Mathlib theorem `DirichletCharacter.LFunction_apply_one_ne_zero` [Lean]; Mathlib proves it by a different route, and the textbook proofs of Theorems 8 and 9 below are the classical ones of Dirichlet, Serre and Tao [Paper]. The numerical examples are reproduced by `check.py` in the run directory listed under the sources. [Sources and declaration map](../sources/SOURCES.md#ch04-dirichlet-density-sources)

## Motivation

The sieve of Chapter 4 works with prime sets $\{q\ \text{prime}: q\equiv a_0 \pmod{m_0}\}$ (§4.3.2, `PPset`) and with primes whose Legendre symbols against three fixed primes are prescribed (the host-field primes of §4.3.3). Both kinds of set are infinite, and each carries its expected share of all primes. That is Dirichlet's theorem. In the form proved by Dirichlet in 1837 it says that a progression $a, a+N, a+2N,\dots$ with $\gcd(a,N)=1$ contains infinitely many primes. The density form says more: as $s\to1^+$,

$$
(s-1)\sum_{p\equiv a\ (N)}\frac{\log p}{p^{s}}\ \longrightarrow\ \frac{1}{\varphi(N)},
\qquad
\frac{\sum_{p\equiv a\ (N)}p^{-s}}{\log\frac{1}{s-1}}\ \longrightarrow\ \frac{1}{\varphi(N)} .
$$

The first limit is the archive's `APLogDensity`, the second is its `DirDensity` with $\delta=1/\varphi(N)$. Every primitive residue class receives the same proportion $1/\varphi(N)$ of the primes, measured with the weights $p^{-s}$.

The proof has three parts.

1. *Orthogonality of characters* turns the indicator of the class $a \bmod N$ into a finite linear combination of Dirichlet characters $\chi$. The sum over primes in the class becomes a combination of the logarithmic derivatives $-L'/L(s,\chi)$.
2. *Behaviour at $s=1$.* The principal character contributes a simple pole $1/(s-1)$, inherited from $\zeta(s)$. Every other character contributes a bounded term, provided that $L(1,\chi)\ne0$. This nonvanishing is the heart of the theorem. For complex characters it follows from the positivity of the product $\prod_\chi L(s,\chi)$; for real characters it needs a second positivity argument.
3. *From logarithmic to Dirichlet density* is a Tauberian step of the mildest kind: one integrates the asymptotic $g(s)\sim\delta/(s-1)$ for $g=-f'$.

Throughout, $s$ is a **real** variable. No contour integration and no complex continuation is used. The only analytic facts needed near $s=1$ are continuity and one derivative, and both come from Abel summation.

## Examples

All numbers below are reproduced by `check.py` (standard library only, 26 s CPU, 324 assertions).

**Example 1 (counts modulo $4$, $5$ and $12$).** Exact counts of primes $p\le x$ in each primitive class:

| $x$ | $p\equiv1\ (4)$ | $p\equiv3\ (4)$ | $1\ (5)$ | $2\ (5)$ | $3\ (5)$ | $4\ (5)$ | $1\ (12)$ | $5\ (12)$ | $7\ (12)$ | $11\ (12)$ |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| $10^3$ | 80 | 87 | 40 | 47 | 42 | 38 | 36 | 44 | 44 | 42 |
| $10^5$ | 4783 | 4808 | 2387 | 2412 | 2402 | 2390 | 2374 | 2409 | 2410 | 2397 |
| $10^7$ | 332180 | 332398 | 166104 | 166212 | 166230 | 166032 | 166011 | 166169 | 166183 | 166214 |

At $x=10^7$ every share lies within $0.0003$ of $1/2$ or $1/4$. The non-primitive classes hold one prime each: $2$ modulo $4$; $5$ modulo $5$; $2$ and $3$ modulo $12$.

**Example 2 (the values $L(1,\chi)$).** For each non-principal character of modulus $4$, $5$ or $12$, the series $\sum\chi(n)/n$ was summed to $10^6$ with an Euler–Maclaurin tail and compared with the formula $L(1,\chi)=-\frac1N\sum_{a=1}^{N}\chi(a)\,\psi(a/N)$, with the digamma function $\psi$ evaluated by Gauss's closed form at rational points; the two agree to $10^{-9}$ (`check.py`):

| modulus | character | $L(1,\chi)$ | closed form |
| --- | --- | --- | --- |
| $4$ | $\chi_{-4}$ (values $1,-1$ on $1,3$) | $0.785398\ldots$ | $\pi/4$ |
| $5$ | $\chi_5$ (Legendre symbol) | $0.430409\ldots$ | $\frac{2}{\sqrt5}\log\frac{1+\sqrt5}{2}$ |
| $5$ | $\chi$ with $\chi(2)=i$ | $0.864806+0.204153\,i$ | — |
| $12$ | $\chi_{-4}$ induced | $1.047198\ldots$ | $\pi/3$ |
| $12$ | $\chi_{-3}$ induced | $0.906900\ldots$ | $\pi/(2\sqrt3)$ |
| $12$ | $\chi_{12}$ (values $1,-1,-1,1$ on $1,5,7,11$) | $0.760346\ldots$ | $\log(2+\sqrt3)/\sqrt3$ |

None is close to $0$; the smallest is $L(1,\chi_5)\approx0.43$. The character with $\chi(2)=-i$ has the complex-conjugate value. The induced characters modulo $12$ differ from the primitive ones by one Euler factor, for example $L(1,\chi_{-4}\ \mathrm{mod}\ 12)=(1+\tfrac13)\tfrac\pi4$.

**Example 3 (the logarithmic density at $s=1.001$ and $s=1.0001$).** Write $D_a(s)=(s-1)\sum_{p\equiv a}\log p/p^{s}$. Computing the full prime sum from the characters (identity (2) below) and subtracting prime powers gives:

| $N$, class | $D_a(1.1)$ | $D_a(1.01)$ | $D_a(1.001)$ | $D_a(1.0001)$ | target |
| --- | --- | --- | --- | --- | --- |
| $4$, $a=1$ | 0.40651 | 0.48908 | 0.49889 | 0.49989 | $0.5$ |
| $4$, $a=3$ | 0.44915 | 0.49440 | 0.49943 | 0.49994 | $0.5$ |
| $5$, $a=1$ | 0.19564 | 0.24371 | 0.24936 | 0.24994 | $0.25$ |
| $5$, $a=2$ | 0.24574 | 0.24942 | 0.24994 | 0.24999 | $0.25$ |
| $12$, $a=1$ | 0.18453 | 0.24214 | 0.24920 | 0.24992 | $0.25$ |
| $12$, $a=11$ | 0.20140 | 0.24458 | 0.24945 | 0.24995 | $0.25$ |

The error is linear in $s-1$. Its slope is predicted by the proof: $(D_a(s)-1/\varphi(N))/(s-1)$ tends to
$c_a=\frac{1}{\varphi(N)}\bigl(-\gamma-\sum_{p\mid N}\frac{\log p}{p-1}+\sum_{\chi\ne\chi_0}\chi^{-1}(a)\bigl(-\tfrac{L'}{L}(1,\chi)\bigr)\bigr)-\sum_{k\ge2,\ p^k\equiv a}\frac{\log p}{p^k}$, where $\gamma$ is Euler's constant.
At $s=1.0001$ the measured slopes agree with $c_a$ to three decimals in all ten classes, for example $c_1=-1.112$ and $c_3=-0.567$ modulo $4$.

**Example 4 (the Dirichlet density converges slowly).** Write $R_a(s)=\sum_{p\equiv a}p^{-s}\big/\log\frac1{s-1}$. Then

| $N$, class | $R_a(1.01)$ | $R_a(1.001)$ | $R_a(1.0001)$ | target |
| --- | --- | --- | --- | --- |
| $4$, $a=1$ | 0.3775 | 0.4169 | 0.4375 | $0.5$ |
| $5$, $a=1$ | 0.1747 | 0.1990 | 0.2117 | $0.25$ |
| $5$, $a=2$ | 0.3048 | 0.2865 | 0.2773 | $0.25$ |
| $12$, $a=1$ | 0.1644 | 0.1919 | 0.2063 | $0.25$ |

At $s=1.0001$ the error is still $0.04$–$0.06$. The proof explains why: $\sum_{p\equiv a}p^{-s}=\frac1{\varphi(N)}\log\frac1{s-1}+C_a+o(1)$ with a constant $C_a$ of size about $1/2$, and it is divided by $\log\frac1{s-1}\approx9.2$. The logarithmic density of Example 3 converges like $s-1$ instead.

## Definitions

Fix an integer $N\ge1$. Write $G=(\mathbb Z/N\mathbb Z)^\times$ and $\varphi(N)=\lvert G\rvert$.

**Definition 1 (Dirichlet characters).** A *character* of a finite abelian group $G$ is a homomorphism $\chi:G\to\mathbb C^\times$. A *Dirichlet character modulo $N$* is a character of $G$, extended to all integers by $\chi(n)=\chi(n \bmod N)$ if $\gcd(n,N)=1$ and $\chi(n)=0$ otherwise. It is completely multiplicative and periodic modulo $N$. The *principal character* $\chi_0$ is $1$ on $G$. Since $\chi(g)^{\lvert G\rvert}=1$, every value on $G$ is a root of unity, so $\lvert\chi(n)\rvert\le1$ and the complex conjugate of $\chi$ equals the inverse character $\chi^{-1}$, defined by $\chi^{-1}(n)=\chi(n)^{-1}$ on $G$ and $0$ elsewhere. A character is *real* if all its values are real, that is $\chi=\chi^{-1}$, and *complex* otherwise.

In Mathlib a Dirichlet character is a multiplicative character of `ZMod N`, `DirichletCharacter ℂ N`.

**Definition 2 ($L$-series).** For real $s>1$, $L(s,\chi)=\sum_{n\ge1}\chi(n)n^{-s}$; the series converges absolutely. Lemma 4 extends $L(s,\chi)$ to $s>0$ when $\chi\ne\chi_0$.

**Definition 3 (densities).** Let $S$ be a set of natural numbers and $\delta\in\mathbb R$. Sums over $p$ run over primes. Following `Formalism.HF.LogDensity` and `Formalism.HF.DirDensity` (`src/Formalism/DirichletDensity/Statement.lean:10–20`) [Lean, read]:

- $S$ has *logarithmic density* $\delta$ if $(s-1)\sum_{p\in S}\log p\,p^{-s}\to\delta$ as $s\to1^+$;
- $S$ has *Dirichlet density* $\delta$ if $\sum_{p\in S}p^{-s}\big/\log\frac1{s-1}\to\delta$ as $s\to1^+$.

Only the primes in $S$ matter. In Lean the sums are `tsum`s of `Set.indicator` functions over $\mathbb N$, and the limit is along the filter `𝓝[>] 1` of real numbers. For $s>1$ both series converge, so the `tsum` is an honest sum. Serre calls the Dirichlet density simply the *density* [Serre1973, VI §4.1, p. 73]. The name "logarithmic density" is the archive's and is not standard; in the literature the phrase often means something else, namely the average $\frac{1}{\log x}\sum_{n\le x,\ n\in S}\frac1n$.

**Definition 4 (the two archive statements).** `APLogDensity` (`Statement.lean:36–38`): for every $N\ge1$ and every unit $a\in\mathbb Z/N\mathbb Z$, the set $\{p:p\equiv a \bmod N\}$ has logarithmic density $1/\varphi(N)$. `LogToDir` (`:40`): logarithmic density $\delta$ implies Dirichlet density $\delta$ [Lean, read].

## Lemmas

### Characters of a finite abelian group

**Lemma 1 (extension).** *Let $H\le G$ be a subgroup of a finite abelian group and $g\in G$. Every character of $H$ has exactly $[H\langle g\rangle:H]$ extensions to $H\langle g\rangle$.*

*Proof.* Let $n\ge1$ be least with $g^n\in H$; then $n=[H\langle g\rangle:H]$, and every element of $H\langle g\rangle$ is uniquely $hg^k$ with $h\in H$, $0\le k<n$. An extension $\chi'$ of $\chi$ is determined by $w=\chi'(g)$, which must satisfy $w^n=\chi(g^n)$; there are exactly $n$ such $w\in\mathbb C$. Conversely, for each such $w$ put $\chi'(hg^k)=\chi(h)w^k$. If $k+k'\ge n$ then $hg^k\cdot h'g^{k'}=(hh'g^n)g^{k+k'-n}$ and $\chi(hh'g^n)w^{k+k'-n}=\chi(h)\chi(h')w^{k+k'}$, so $\chi'$ is multiplicative. $\square$

**Lemma 2 (orthogonality).** *Let $\widehat G$ be the set of characters of $G$. Then $\lvert\widehat G\rvert=\lvert G\rvert$, and*
$$
\sum_{g\in G}\chi(g)=\begin{cases}\lvert G\rvert,&\chi=\chi_0,\\0,&\chi\ne\chi_0,\end{cases}
\qquad
\sum_{\chi\in\widehat G}\chi(g)=\begin{cases}\lvert G\rvert,&g=1,\\0,&g\ne1.\end{cases}
$$

*Proof.* Adjoining generators one at a time, starting from $H=\{1\}$, Lemma 1 shows that the trivial character has exactly $\lvert G\rvert$ extensions to $G$, so $\lvert\widehat G\rvert=\lvert G\rvert$. If $\chi\ne\chi_0$, pick $h$ with $\chi(h)\ne1$; substituting $g\mapsto hg$ gives $\sum_g\chi(g)=\chi(h)\sum_g\chi(g)$, so the sum is $0$. If $g\ne1$, let $m>1$ be the order of $g$; the character of $\langle g\rangle$ sending $g$ to $e^{2\pi i/m}$ extends to some $\psi\in\widehat G$ with $\psi(g)\ne1$ by Lemma 1. Since $\chi\mapsto\psi\chi$ permutes $\widehat G$, $\sum_\chi\chi(g)=\psi(g)\sum_\chi\chi(g)$, so the sum is $0$. $\square$

**Lemma 3 (detecting a class).** *Let $\gcd(a,N)=1$. For every integer $n$,*
$$
\frac{1}{\varphi(N)}\sum_{\chi \bmod N}\chi^{-1}(a)\,\chi(n)=\begin{cases}1,&n\equiv a \pmod N,\\0,&\text{otherwise.}\end{cases}
$$

*Proof.* If $\gcd(n,N)>1$, all terms vanish and $n\not\equiv a$. Otherwise $\chi^{-1}(a)\chi(n)=\chi(a^{-1}n)$, and the second relation of Lemma 2 applies with $g=a^{-1}n$. $\square$

In Mathlib the second relation is `DirichletCharacter.sum_char_inv_mul_char_eq` (`Mathlib/NumberTheory/DirichletCharacter/Orthogonality.lean:80`) [Lean]. Example 1 illustrates Lemma 3 modulo $12$: the four characters take the values $(1,1,1,1)$, $(1,1,-1,-1)$, $(1,-1,1,-1)$, $(1,-1,-1,1)$ on $1,5,7,11$, and the sum $\frac14\sum_\chi\chi(7)\chi(n)$ is $1$ for $n\equiv7$ and $0$ for the other three classes. The check script verifies both relations for all characters of modulus $4$, $5$ and $12$.

### $L(s,\chi)$ and $\zeta(s)$ near $s=1$

All three lemmas in this subsection rest on one formula. Let $c:\mathbb N\to\mathbb C$, let $A(t)=\sum_{n\le t}c(n)$, and let $f$ be continuously differentiable on $[y,x]$ with $1\le y<x$. Then (**Abel summation**)
$$
\sum_{y<n\le x}c(n)f(n)=A(x)f(x)-A(y)f(y)-\int_y^x A(t)f'(t)\,dt .
\tag{AS}
$$
It follows from writing $c(n)=A(n)-A(n-1)$ and $f(x)-f(n)=\int_n^x f'$.

**Lemma 4 ($L(s,\chi)$ for $s>0$).** *Let $\chi\ne\chi_0$ and $A(t)=\sum_{n\le t}\chi(n)$.*

1. *$\lvert A(t)\rvert\le N$ for all $t$.*
2. *If $f\ge0$ is decreasing and continuously differentiable on $[y,\infty)$, then $\bigl\lvert\sum_{y<n\le x}\chi(n)f(n)\bigr\rvert\le2Nf(y)$ for all $x>y\ge1$. In particular $\sum_{n>y}\chi(n)n^{-\sigma}$ converges for every $\sigma>0$ and has absolute value at most $2Ny^{-\sigma}$.*
3. *The function $L(s,\chi)=s\int_1^\infty A(t)t^{-s-1}\,dt$ is continuously differentiable on $(0,\infty)$, equals $\sum_n\chi(n)n^{-s}$ there, and for $s>1$ its derivative is $L'(s,\chi)=-\sum_n\chi(n)\log n\,n^{-s}$.*

*Proof.* (1) By Lemma 2 the sum of $\chi$ over any $N$ consecutive integers is $0$, so $A(t)$ is a sum over fewer than $N$ consecutive integers. (2) In (AS), $\lvert A\rvert\le N$ and $-f'\ge0$ give the bound $Nf(x)+Nf(y)+N(f(y)-f(x))=2Nf(y)$. (3) Apply (AS) with $y\to1^-$, $f(t)=t^{-s}$: $\sum_{n\le x}\chi(n)n^{-s}=A(x)x^{-s}+s\int_1^xA(t)t^{-s-1}dt$. For $s>0$ the first term tends to $0$ and the integral converges absolutely, which proves the formula. On $s\ge\delta>0$ the $s$-derivative $-A(t)t^{-s-1}\log t$ of the integrand is dominated by $Nt^{-\delta-1}\log t$, which is integrable; so the integral is continuously differentiable in $s$. For $s>1$ the series $\sum\chi(n)\log n\,n^{-s}$ converges uniformly on $s\ge s_0>1$, so termwise differentiation is allowed. $\square$

**Lemma 5 ($\zeta$ near $1$).** *For $s>1$, $\zeta(s)=\frac{s}{s-1}-s\int_1^\infty\{t\}t^{-s-1}dt$. The function $Z(s)=(s-1)\zeta(s)$ extends to a continuously differentiable function on $(0,\infty)$ with $Z(1)=1$. Consequently, as $s\to1^+$,*
$$
\frac1{s-1}\le\zeta(s)\le\frac{s}{s-1},\qquad -\frac{\zeta'}{\zeta}(s)=\frac{1}{s-1}+O(1).
$$

*Proof.* Apply (AS) to $c\equiv1$, $A(t)=\lfloor t\rfloor=t-\{t\}$, $f(t)=t^{-s}$, and let $x\to\infty$: $\zeta(s)=s\int_1^\infty\lfloor t\rfloor t^{-s-1}dt=\frac{s}{s-1}-sI(s)$ with $I(s)=\int_1^\infty\{t\}t^{-s-1}dt$. The integral $I$ converges for $s>0$, is continuously differentiable there by domination, and $0\le I(s)\le1/s$. So $Z(s)=s-s(s-1)I(s)$ is $C^1$ with $Z(1)=1$; the two-sided bound follows from $0\le sI(s)\le1$. Finally $\zeta'/\zeta=Z'/Z-1/(s-1)$, and $Z'/Z$ is bounded near $1$ because $Z(1)\ne0$. $\square$

The same partial summation gives the truncated form $\sum_{n\le x}n^{-s}=\zeta(s)-\frac{x^{1-s}}{s-1}+O\bigl(\frac{|s|}{\sigma}x^{-\sigma}\bigr)$ for $\sigma>0$, which is [Tao2014, §2, eq. (21)]. For the principal character, the Euler product (Lemma 6 below) gives $L(s,\chi_0)=\zeta(s)\prod_{p\mid N}(1-p^{-s})$ for $s>1$, hence
$$
-\frac{L'}{L}(s,\chi_0)=-\frac{\zeta'}{\zeta}(s)-\sum_{p\mid N}\frac{\log p}{p^{s}-1}=\frac1{s-1}+O_N(1)\qquad(s\to1^+).
\tag{1}
$$

**Lemma 6 (Euler product and logarithm).** *For $s>1$ and every $\chi$,*
$$
L(s,\chi)=\exp\Bigl(\sum_p\sum_{k\ge1}\frac{\chi(p)^k}{k\,p^{ks}}\Bigr),
\qquad
-\frac{L'}{L}(s,\chi)=\sum_{n\ge1}\frac{\Lambda(n)\chi(n)}{n^{s}},
$$
*where $\Lambda$ is the von Mangoldt function. In particular $L(s,\chi)\ne0$ for $s>1$, and $L(s,\chi^{-1})=\mathrm{conj}\,L(s,\chi)$.*

*Proof.* The double series converges absolutely, since $\sum_p\sum_k p^{-ks}\le\sum_n n^{-s}$. For $\lvert z\rvert<1$, $\exp(\sum_k z^k/k)=(1-z)^{-1}$. Hence the exponential of the partial sum over $p\le P$ is $\prod_{p\le P}(1-\chi(p)p^{-s})^{-1}=\sum_{n:\ p\mid n\Rightarrow p\le P}\chi(n)n^{-s}$, by complete multiplicativity and absolute convergence. Letting $P\to\infty$ gives the first identity. The double series may be differentiated termwise in $s$ (uniform convergence on $s\ge s_0>1$), which gives the second, since $\chi(p)^k=\chi(p^k)$ and $\Lambda(p^k)=\log p$. The last claim holds because all coefficients of $L(s,\chi^{-1})$ are the conjugates of those of $L(s,\chi)$ and $s$ is real. $\square$

## Theorems and proofs

### Nonvanishing at $s=1$

**Proposition 7 (the product of all $L$-functions).** *For real $s>1$, $P(s)=\prod_{\chi \bmod N}L(s,\chi)$ is real and $P(s)\ge1$.*

*Proof.* By Lemma 6, $P(s)=\exp\bigl(\sum_p\sum_k\frac{1}{kp^{ks}}\sum_\chi\chi(p^k)\bigr)$. By Lemma 2 the inner sum is $\varphi(N)$ when $p^k\equiv1 \pmod N$ and $0$ otherwise. So the exponent is a nonnegative real number. $\square$

This is [Serre1973, VI, Prop. 13, p. 72] and [TaoNotes1, (78)]. Section [4] of `check.py` evaluates $P(s)$ at $s=1.5,1.1,1.01,1.001$ for $N=4,5,12$: it is real, at least $1$, and $(s-1)P(s)$ tends to $\prod_{\chi\ne\chi_0}L(1,\chi)\cdot\varphi(N)/N$, for instance $0.3927=\frac12\cdot\frac\pi4$ for $N=4$.

**Theorem 8 ($L(1,\chi)\ne0$ for complex $\chi$).** *If $\chi$ is a complex character modulo $N$, then $L(1,\chi)\ne0$.*

*Proof.* Suppose $L(1,\chi)=0$. Then also $L(1,\chi^{-1})=\mathrm{conj}\,L(1,\chi)=0$ by Lemma 6 and continuity (Lemma 4), and $\chi^{-1}\ne\chi$ because $\chi$ is complex. By Lemma 4 there is $M\ge1$ with $\lvert L(s,\psi)\rvert\le M$ and $\lvert L'(s,\psi)\rvert\le M$ for all $\psi\ne\chi_0$ and $1\le s\le2$. For $1<s\le2$ the mean value theorem gives $\lvert L(s,\chi)\rvert\le M(s-1)$ and $\lvert L(s,\chi^{-1})\rvert\le M(s-1)$. Every other non-principal factor is at most $M$, and $0<L(s,\chi_0)\le\zeta(s)\le s/(s-1)$ by Lemma 5. Hence
$$
1\le P(s)\le\frac{s}{s-1}\cdot M^2(s-1)^2\cdot M^{\varphi(N)-3}\ \longrightarrow\ 0\qquad(s\to1^+),
$$
a contradiction. $\square$

The same argument shows that at most one character modulo $N$ can have $L(1,\chi)=0$ [TaoNotes1, Prop. 76]. A real character has no partner, so it needs another argument. Dirichlet's own §10 is this product argument for his "third class" (complex) of series; for the "second class" (real characters, §11) he used the class number of binary quadratic forms [Dirichlet1837, §§10–11].

**Theorem 9 ($L(1,\chi)\ne0$ for real $\chi\ne\chi_0$; in fact $L(1,\chi)>0$).** *Let $\chi\ne\chi_0$ be real. Then for all $x\ge1$,*
$$
\frac12\log x\ \le\ \sum_{n\le x}\frac{a_n}{\sqrt n}\ \le\ 2\sqrt x\,L(1,\chi)+10N+1,
\qquad a_n=\sum_{d\mid n}\chi(d).
$$
*In particular $L(1,\chi)>0$.*

*Proof.* *Positivity of the coefficients.* The function $n\mapsto a_n$ is multiplicative, and at a prime power $a_{p^k}=1+\chi(p)+\dots+\chi(p)^k$. Since $\chi(p)\in\{0,1,-1\}$, this equals $1$, $k+1$, or $1$ or $0$ according as $k$ is even or odd. So $a_n\ge0$ for all $n$, and $a_n\ge1$ when $n=m^2$ is a square. Hence
$$
G(x):=\sum_{n\le x}\frac{a_n}{\sqrt n}\ \ge\ \sum_{m\le\sqrt x}\frac1m\ \ge\ \log\sqrt x .
$$

*A square-root sum.* For $z\ge1$, (AS) with $c\equiv1$ and $f(t)=t^{-1/2}$ gives
$$
\sum_{m\le z}\frac1{\sqrt m}=2\sqrt z+c_0+E(z),\qquad c_0=-1-\tfrac12\int_1^\infty\{t\}t^{-3/2}dt\in[-2,-1],
$$
$$
E(z)=-\{z\}z^{-1/2}+\tfrac12\int_z^\infty\{t\}t^{-3/2}dt,\qquad \lvert E(z)\rvert<z^{-1/2}.
$$

*The hyperbola method.* Put $y=\sqrt x$. Write $G(x)=\sum_{dm\le x}\chi(d)/\sqrt{dm}$ and split the pairs $(d,m)$ into those with $d\le y$ and those with $d>y$; the latter have $m<x/y=y$. The first part is
$$
\sum_{d\le y}\frac{\chi(d)}{\sqrt d}\sum_{m\le x/d}\frac1{\sqrt m}
=2\sqrt x\sum_{d\le y}\frac{\chi(d)}{d}+c_0\sum_{d\le y}\frac{\chi(d)}{\sqrt d}+\sum_{d\le y}\frac{\chi(d)}{\sqrt d}E(x/d).
$$
By Lemma 4(2), $\bigl\lvert\sum_{d\le y}\chi(d)/d-L(1,\chi)\bigr\rvert\le2N/y$, so the first term is $2\sqrt xL(1,\chi)$ up to $4N$. The second is at most $2N$ in absolute value: $\lvert c_0\rvert\le2$, and (AS) from $y=1^-$ with $f(t)=t^{-1/2}$ gives $\bigl\lvert\sum_{d\le y}\chi(d)d^{-1/2}\bigr\rvert\le Nf(y)+N(f(1)-f(y))=N$. The third is at most $\sum_{d\le y}d^{-1/2}(d/x)^{1/2}\le y/\sqrt x=1$. The second part is
$$
\Bigl\lvert\sum_{m<y}\frac1{\sqrt m}\sum_{y<d\le x/m}\frac{\chi(d)}{\sqrt d}\Bigr\rvert\le\sum_{m<y}\frac1{\sqrt m}\cdot\frac{2N}{\sqrt y}\le2\sqrt y\cdot\frac{2N}{\sqrt y}=4N .
$$
Altogether $\lvert G(x)-2\sqrt xL(1,\chi)\rvert\le10N+1$. Combining with $G(x)\ge\frac12\log x$ and letting $x\to\infty$ shows $L(1,\chi)>0$. $\square$

This is the proof of [TaoNotes1, Theorem 73, eq. (83) and Remark 78]. Serre proves the same theorem by combining Proposition 7 with Landau's theorem on Dirichlet series with nonnegative coefficients [Serre1973, VI, Thm. 1, p. 73; Prop. 7, §2.3]. Section [3] of `check.py` checks the two bounds at $x=10^5$ for the five real characters of moduli $4$, $5$ and $12$: $G(10^5)$ ranges from $271.9$ ($\chi_5$) to $660.8$ ($\chi_{-4}$ mod $12$) and lies within $1.5$ of $2\sqrt xL(1,\chi)$, far inside the allowance $10N+1$.

**Corollary 10 (the pinned statement).** *For every non-principal Dirichlet character $\chi$, $L(1,\chi)\ne0$.* This is `DirichletCharacter.LFunction_apply_one_ne_zero` (`Mathlib/NumberTheory/LSeries/Nonvanishing.lean:406–407`, Michael Stoll and David Loeffler) [Lean]. Here `LFunction χ` is the entire continuation for $\chi\ne1$, and it agrees with Lemma 4 at $s=1$ because both are continuous on $s\ge1$ and agree for $s>1$.

### The logarithmic density

**Theorem 11 (`APLogDensity`).** *Let $N\ge1$ and $\gcd(a,N)=1$. Then*
$$
\lim_{s\to1^+}(s-1)\sum_{p\equiv a\ (N)}\frac{\log p}{p^{s}}=\frac1{\varphi(N)} .
$$

*Proof.* *Step 1 (all prime powers).* For $s>1$, Lemma 3 and Lemma 6 give
$$
\sum_{n\equiv a\ (N)}\frac{\Lambda(n)}{n^s}=\frac1{\varphi(N)}\sum_{\chi}\chi^{-1}(a)\Bigl(-\frac{L'}{L}(s,\chi)\Bigr).
\tag{2}
$$
Multiply by $s-1$ and let $s\to1^+$. The term of $\chi_0$ tends to $1/\varphi(N)$ by (1). For $\chi\ne\chi_0$, $L(\cdot,\chi)$ is $C^1$ near $1$ (Lemma 4) and $L(1,\chi)\ne0$ (Theorems 8 and 9), so $-L'/L(s,\chi)$ stays bounded and $(s-1)$ times it tends to $0$. Hence $(s-1)\sum_{n\equiv a}\Lambda(n)n^{-s}\to1/\varphi(N)$.

*Step 2 (remove the higher prime powers).* The terms with $n=p^k$, $k\ge2$, are nonnegative and
$$
0\le\sum_{\substack{p^k\equiv a\\k\ge2}}\frac{\log p}{p^{ks}}\le\sum_p\frac{\log p}{p(p-1)}<\infty
$$
for every $s\ge1$. Multiplied by $s-1$, they tend to $0$. What remains is $(s-1)\sum_{p\equiv a}\log p\,p^{-s}$. $\square$

**How the archive proves Theorem 11 [Lean, read].** `Formalism.HF.apLogDensity` (`APLogDensity.lean:103–167`) follows the same two steps but takes Step 1 from Mathlib. Mathlib's `ArithmeticFunction.vonMangoldt.residueClass a` is $n\mapsto\Lambda(n)$ on the class of $a$ and $0$ elsewhere (`Mathlib/NumberTheory/LSeries/PrimesInAP.lean`, Michael Stoll). It is defined at `:88–89`. Its `LFunctionResidueClassAux a` is the right side of (2) minus $\varphi(N)^{-1}/(s-1)$ (`:259–262`). `eqOn_LFunctionResidueClassAux` (`:304–326`) is identity (2) on $\Re s>1$. `continuousOn_LFunctionResidueClassAux` (`:289–300`) is continuity on $\Re s\ge1$, which is where `LFunction_ne_zero_of_one_le_re` enters. In the archive:

1. `apld_tsum_residueClass_eq` (`APLogDensity.lean:20–37`) converts the complex identity into the real identity $\sum_n\mathrm{residueClass}(a,n)n^{-x}=\Re\,\mathrm{Aux}(x)+\varphi(N)^{-1}/(x-1)$ for real $x>1$, using `apld_term_lemma` (`:12–18`) to match `LSeries.term` with the real summand.
2. `residue_class_l_function_tendsto` (`:51–65`) shows $(x-1)\Re\,\mathrm{Aux}(x)\to0$: continuity of $\mathrm{Aux}$ at $1$ within $\Re s\ge1$, composed with $x\mapsto x$, times $x-1\to0$.
3. The theorem splits each summand as $P_x(n)+Q_x(n)$ with $P$ supported on primes and $Q$ on non-primes (`:106–112`). `apld_prime_part_eq` (`:84–97`) identifies $P_x$ with the indicator of $\{p\equiv a\}$ times $\log p\,p^{-x}$, via `vonMangoldt_apply_prime`.
4. Step 2 is done with Mathlib's `summable_residueClass_non_primes_div` (`PrimesInAP.lean:181`): the bound $\sum_nQ_x(n)\le B=\sum_{n\ \text{not prime}}\mathrm{residueClass}(a,n)/n$ (`:125–129`, using `apld_nonprime_le`, `:73–82`) and the squeeze $0\le(x-1)\sum Q_x\le(x-1)B$ (`:154–161`).
5. The limit of $(x-1)\Re\,\mathrm{Aux}(x)+\varphi(N)^{-1}-(x-1)\sum Q_x$ is $1/\varphi(N)$, and it equals $(x-1)\sum P_x$ for $x>1$ by `hsplit` (`:130–147`, a `field_simp` computation).

Our Step 2 bounds all prime powers $p^k$, $k\ge2$, by $\sum_p\log p/(p(p-1))$; the archive bounds the slightly larger non-prime part by $B$. Both are finite constants multiplied by $s-1$.

### From logarithmic to Dirichlet density

**Theorem 12 (`LogToDir`).** *Let $S$ be a set of natural numbers with logarithmic density $\delta$. Then $S$ has Dirichlet density $\delta$.*

*Proof.* For $s>1$ put $f(s)=\sum_{p\in S}p^{-s}$ and $g(s)=\sum_{p\in S}\log p\,p^{-s}$. Both series converge. On $s>y>1$ the termwise derivatives $-\log p\,p^{-s}$ are dominated by $\log n\,n^{-y}$, which is summable, so $f$ is differentiable with $f'=-g$.

Let $\varepsilon>0$. By hypothesis there is $x_0>1$ with $\delta-\varepsilon\le(t-1)g(t)\le\delta+\varepsilon$ for $1<t\le x_0$. Consider
$$
h_\pm(t)=f(t)+(\delta\pm\varepsilon)\log(t-1),\qquad h_\pm'(t)=-g(t)+\frac{\delta\pm\varepsilon}{t-1}.
$$
On $(1,x_0]$, $h_+'\ge0$ and $h_-'\le0$. So for $1<s<x_0$, $h_+(s)\le h_+(x_0)$ and $h_-(s)\ge h_-(x_0)$; that is, with $\Lambda(s)=\log\frac1{s-1}$,
$$
h_-(x_0)+(\delta-\varepsilon)\Lambda(s)\ \le\ f(s)\ \le\ h_+(x_0)+(\delta+\varepsilon)\Lambda(s).
$$
Divide by $\Lambda(s)$, which tends to $+\infty$ as $s\to1^+$. The constants $h_\pm(x_0)$ disappear in the limit, so $\limsup f/\Lambda\le\delta+\varepsilon$ and $\liminf f/\Lambda\ge\delta-\varepsilon$. As $\varepsilon$ was arbitrary, $f(s)/\Lambda(s)\to\delta$. $\square$

**How the archive proves Theorem 12 [Lean, read].** `dirichlet_density_of_log_density` (`LogToDir.lean:96–189`) is this proof with $e=\varepsilon/4$. `summable_log_div_rpow` (`:13–30`) gives the dominating series via $\log n\le n^{\eta}/\eta$ (`Real.log_le_rpow_div`). `hasDerivAt_F` (`:57–81`) differentiates the `tsum` with `hasDerivAt_tsum_of_isPreconnected`, from the termwise derivative `hasDerivAt_term` (`:32–48`). `tendsto_log_inv_sub_one` (`:83–94`) is $\Lambda(s)\to\infty$. The monotonicity steps are `hmono` and `hanti` (`:133–156`, via `monotoneOn_of_hasDerivWithinAt_nonneg`). The constants are absorbed at `:172–189` by requiring $\lvert C_\pm\rvert/\Lambda(x)<e$, which yields $\lvert f/\Lambda-\delta\rvert<2e<\varepsilon$.

**Corollary 13 (Dirichlet's theorem).** *Let $\gcd(a,N)=1$. The primes $p\equiv a \pmod N$ have Dirichlet density $1/\varphi(N)$ [Serre1973, VI §4.1, Thm. 2, p. 73]; the sum $\sum_{p\equiv a}1/p$ diverges; and there are infinitely many such primes.*

*Proof.* The first claim is Theorems 11 and 12. For the second, suppose $\sum_{p\equiv a}1/p<\infty$. Since $(s-1)\log p\le p^{s-1}$ (from $e^u\ge1+u$), every term of $(s-1)\sum_{p\equiv a}\log p\,p^{-s}$ is at most $1/p$, and each term tends to $0$ as $s\to1^+$. By dominated convergence the sum tends to $0$, contradicting Theorem 11. The third claim follows from the second, or from the first since a finite set has Dirichlet density $0$. $\square$

The divergence argument is exactly the archive's `GlobalTheory.not_summable_one_div_primes_eq_neg_one` (`src/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NotSummableInvPrimesCongrNegOne.lean:27–65`) for the class $a=-1$, read at R3: `sub_one_mul_log_div_rpow_le` (`:11–25`) is the inequality $(x-1)\log n/n^{x}\le1/n$, and `tendsto_tsum_of_dominated_convergence` gives the limit $0$ [Lean, read]. In Mathlib the Euclid form is `Nat.forall_exists_prime_gt_and_eq_mod` (`PrimesInAP.lean:443`) and the divergence is `not_summable_residueClass_prime_div` (`:379`) [Lean].

**Corollary 14 (primes with prescribed Legendre symbols; `HostDensityArith`).** *Let $q_0,q_1,q_2$ be distinct primes congruent to $3 \bmod 4$, and let $e_0,e_1,e_2\in\{\pm1\}$. The set of primes $p\notin\{q_0,q_1,q_2\}$ with $\bigl(\frac{p}{q_i}\bigr)=e_i$ for $i=0,1,2$ has logarithmic density and Dirichlet density $1/8$.*

*Proof.* Put $M=q_0q_1q_2$. Whether $p$ belongs to the set depends only on $p \bmod M$, and the admissible residues form a set $A$ of units modulo $M$. By the Chinese remainder theorem, $\mathbb Z/M\mathbb Z\cong\prod_i\mathbb Z/q_i\mathbb Z$, and for each odd prime $q_i$ exactly $(q_i-1)/2$ nonzero residues have Legendre symbol $e_i$. So $\lvert A\rvert=\prod_i\frac{q_i-1}2=\varphi(M)/8$. The logarithmic density of a finite disjoint union of classes is the sum of the densities, so Theorem 11 gives $\lvert A\rvert/\varphi(M)=1/8$, and Theorem 12 gives the Dirichlet density. $\square$

This is `Formalism.HF.P.hda_log` with `hostDensityArith_of` (`src/Formalism/DirichletDensity/DirichletDensityProofs/HostDensityArith.lean:53–219`) [Lean, read]: `hda_card_qc` (`:21–51`) is the half-and-half count from `quadraticChar_sum_zero`, the map `F` (`:102–118`) is the Chinese-remainder bijection, and `h8` (`:152–153`) is $8\lvert A\rvert=\varphi(M)$. The hypothesis $q_i\equiv3 \bmod 4$ (`Hyp3`) is used only to exclude $q_i=2$. `HostDensity` (`HostDensity.lean:56–65`) then transfers the result to Frobenius elements of the triquadratic CM field $E=\mathbb Q(\sqrt{-q_0},\sqrt{-q_1},\sqrt{-q_2})$ through `frob_iff_chi` (`:29–50`), which rests on the archive's `hostFrob` (read at R2 here). This is the Chebotarev density theorem for $E/\mathbb Q$, obtained from Dirichlet's theorem because $E$ is abelian.

## Remarks

**Counter-controls.**

1. *The class must be primitive.* If $\gcd(a,N)>1$, every $n\equiv a$ is divisible by $\gcd(a,N)$, so the class contains at most one prime and has density $0$, not $1/\varphi(N)$. Example 1 shows the single primes $2,3$ in the classes $2,3 \bmod 12$. The Lean statement carries the hypothesis `IsUnit a` for this reason, and Lemma 3 fails for such $a$ because $\chi(a)=0$ for all $\chi$.
2. *The limit cannot be replaced by a truncation.* At $s=1.001$, the truncated sum $(s-1)\sum_{p\le10^7,\ p\equiv1\ (4)}\log p\,p^{-s}$ is $0.0069$, while the full sum is $0.4989$ (`check.py`). Since $p^{-s}=p^{-1}e^{-(s-1)\log p}$, most of the weight sits at $\log p$ of order $1/(s-1)=1000$, far beyond $10^7$. The density statement is about the analytic continuation to $s=1$, not about any finite range of primes.
3. *Densities do not control finite counts.* Both classes modulo $4$ have density $1/2$. Yet $\pi(x;4,3)\ge\pi(x;4,1)$ for every $x<26861$, the first prime with $\pi(p;4,1)>\pi(p;4,3)$ is $p=26861$ (counts $1473$ against $1472$), and among the primes $p\le10^7$ the class $3$ is strictly ahead at $664228$ of $664578$ of them (`check.py`; the first crossing was found by Leech [Leech1957]). This is Chebyshev's bias.
4. *Dirichlet density is weaker than logarithmic density and converges more slowly.* Theorem 12 only goes one way, and Example 4 shows that the error decays like $1/\log\frac1{s-1}$. Serre notes that a set of primes may have a Dirichlet density but no natural density, for instance the primes whose first decimal digit is $1$, with Dirichlet density $\log_{10}2$ [Serre1973, VI §4.5, p. 76; Bombieri's proof is cited there and not reproduced] [Paper].
5. *The density identity cannot prove the nonvanishing by itself for real $\chi$.* Suppose, contrary to Theorem 9, that a real $\chi_1$ had $L(s,\chi_1)=c(s-1)+o(s-1)$ near $1$ with $c\ne0$. Then $-(s-1)L'/L(s,\chi_1)\to-1$, and (2) would give the class $a$ the limit $(1-\chi_1(a))/\varphi(N)$, which is $0$ or $2/\varphi(N)$. Both are nonnegative, so no contradiction arises. For a complex $\chi$ the conjugate pair would give the class $a=1$ the limit $(1-2)/\varphi(N)<0$, which is impossible for a sum of positive terms. This is Proposition 7 in another guise, and it explains why real characters need Theorem 9 [Expository].

**Mathlib's route to Corollary 10.** Mathlib proves the nonvanishing on the whole closed half-plane $\Re s\ge1$, which is needed for the prime number theorem in progressions. For a non-quadratic $\chi$, or for $s\ne1$, it uses the $3$–$4$–$1$ product $\lvert L(\chi_0,1+x)^3L(\chi,1+x+iy)^4L(\chi^2,1+x+2iy)\rvert\ge1$ (`norm_LFunction_product_ge_one`, `Nonvanishing.lean:308`), the same inequality as in the zero-free-region companion. For a quadratic $\chi$ at $s=1$ it argues by contradiction: if $L(1,\chi)=0$, then $F=\zeta\cdot L(\cdot,\chi)$ would be entire, with the nonnegative coefficients $\sum_{d\mid n}\chi(d)$ (`zetaMul_nonneg`, `:106`). A Dirichlet series with nonnegative coefficients that extends to an entire function is positive on the real line (`LSeries_positive_of_differentiable_of_eqOn`, `Mathlib/NumberTheory/LSeries/Positivity.lean:107`). But $F(-2)=0$ because $\zeta(-2)=0$ (`F_neg_two`, `Nonvanishing.lean:190`). Theorem 9 uses the same nonnegative coefficients but needs only partial sums up to $x$ instead of the entire continuation.

**Where Chapter 4 uses the theorem.** The prime sets of the two-stage sieve (§4.3.2) are progressions modulo multiples of $8$. Chapter 4 counts them with quantitative estimates, such as the relative prime number theorem in a progression of [§4.10.27](04-auxiliary-prime-pairs-and-host-fields.md#p13-siegel-relative-pnt), of which Theorem 11 is the qualitative shadow. The Siegel lower bound of §4.10.25 uses the same positivity as Theorem 9, the nonnegative coefficients of a product of $\zeta$ with real $L$-functions, in quantitative form. The density statements of this page are not used in Chapter 4's host-field argument. Their only archive consumer is the non-vanishing of a twisted Eisenstein $L$-series on the edge $\Re s=1$: `GlobalTheory.EisM.lseries_ne_zero_edge` (`src/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LseriesNeZeroReGeOneOfPositivity.lean:21–116`, body read at R2 except the last step `:95–116`, read at R3) needs infinitely many primes $p\equiv-1 \bmod M$ with $\sum1/p=\infty$, and applies Corollary 13 through `GlobalTheory.T.not_summable_inv_primes_congr_neg_one` at `:111`. The export-closure tool places `Formalism.HF.apLogDensity`, the corollary and `lseries_ne_zero_edge` on the dependency graph of `riemannHypothesis`, through the Eisenstein eigenfunctional `ordinaryEisensteinEigenfunctional_exists` and the Kato unit law. `Formalism.HF.logToDir`, `dirichlet_density_of_log_density` and `Formalism.HF.Final.hostDensity` are not in the export [Lean]. Mathlib's `LFunction_apply_one_ne_zero` is in the export directly, through `Deduction.poleData_char`.

## Sources and reading boundary

- **Archive (A2), R3:** `Statement.lean:10–40`; `DirichletDensityProofs/APLogDensity.lean:12–167`; `LogToDir.lean:10–197`; `HostDensityArith.lean:10–219`; `HostDensity.lean:11–67`; `NotSummableInvPrimesCongrNegOne.lean:11–65` and its statement wrapper; `LseriesNeZeroReGeOneOfPositivity.lean:85–116`. R2: `hostFrob`, the rest of `lseries_ne_zero_edge`.
- **Pinned Mathlib `0df444a…`, statements and the cited bodies:** `PrimesInAP.lean` (residue-class functions, auxiliary function, Dirichlet's theorem), `Nonvanishing.lean` (nonvanishing on $\Re s\ge1$), `Positivity.lean`, `DirichletCharacter/Orthogonality.lean`.
- **Classical sources [Paper]:** Dirichlet 1837 (English translation by R. Stephan), Serre's *Course in Arithmetic* Ch. VI, Tao's 254A Notes 1 and Notes 2, Leech 1957. Exact pages, hashes and the run directory are in [SOURCES](../sources/SOURCES.md#ch04-dirichlet-density-sources).
