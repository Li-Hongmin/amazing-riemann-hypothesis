# 11.2.1.1 Von Staudt–Clausen and the Kummer congruences

**[Lean, read] for Theorem 1, the pinned forms of Corollaries 2–3 and the character-product result. [Expository] for the exact-denominator corollary, Kummer's congruence and the worked examples.** This companion to [§11.2.1](11-the-window-bound-vwin.md#1121-involution-splitting-length_eq_add_eigen-why-ℓ2-breaks-it-and-bernoulli-primes-ℓ37691) explains the denominators of the rational numbers $B_k$ and the residues of $B_k/k$. It then shows how the generalized Bernoulli values in [§11.1.2](11-the-window-bound-vwin.md#1112-plus-versus-minus-vandivers-shadow-and-why-three-methods-are-needed) yield one nonzero integer through a product over characters.

## Motivation

The Bernoulli numbers are rational. Their denominators are small and completely understood, while their numerators carry deep arithmetic. Two facts organise everything in this companion.

1. **Denominators (von Staudt and Clausen, 1840).** $B_{2k}+\sum_{(p-1)\mid2k}1/p$ is an integer. The denominator of $B_{2k}$ is the product of the primes in the sum. It is squarefree and divisible by $6$. For generalized Bernoulli values, the multiplier $N\cdot\operatorname{primorial}(k+1)$ gives algebraic integers. A product over characters selected by their kernels gives the rational integer used in the prime-by-prime bound.
2. **Normalized numerators (Kummer, 1851).** For a prime $p$ and indices $k\ge2$ with $(p-1)\nmid k$, the residue of the $p$-integral rational $B_k/k$ depends only on $k$ modulo $p-1$. In particular, divisibility of its reduced numerator by $p$ is periodic on these classes. The finite test for irregular primes uses even $k$ from $2$ to $p-3$, where $k$ is a $p$-adic unit. The primes $37$ and $691$ in §11.2.1 illustrate that test.

Both facts come out of one tool, the power-sum formula of Faulhaber, by reading it modulo powers of $p$. The first uses the formula at $n=p$ and an induction. The second uses it at $n=p^N$ with $N$ large, together with the permutation $a\mapsto ca$ of $\mathbb Z/p^N$.

## First examples

With the convention $B_1=-\tfrac12$ fixed below, the first Bernoulli numbers are

| $n$ | $0$ | $1$ | $2$ | $3$ | $4$ | $5$ | $6$ | $7$ | $8$ | $9$ | $10$ | $11$ | $12$ |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| $B_n$ | $1$ | $-\tfrac12$ | $\tfrac16$ | $0$ | $-\tfrac1{30}$ | $0$ | $\tfrac1{42}$ | $0$ | $-\tfrac1{30}$ | $0$ | $\tfrac5{66}$ | $0$ | $-\tfrac{691}{2730}$ |

Read the denominators against the rule "primes $p$ with $(p-1)\mid 2k$":

| $2k$ | primes $p$ with $(p-1)\mid 2k$ | product | $\operatorname{den}(B_{2k})$ | $B_{2k}+\sum 1/p$ |
|---|---|---|---|---|
| $2$ | $2,3$ | $6$ | $6$ | $\tfrac16+\tfrac12+\tfrac13=1$ |
| $4$ | $2,3,5$ | $30$ | $30$ | $-\tfrac1{30}+\tfrac{31}{30}=1$ |
| $6$ | $2,3,7$ | $42$ | $42$ | $\tfrac1{42}+\tfrac{21+14+6}{42}=1$ |
| $8$ | $2,3,5$ | $30$ | $30$ | $1$ |
| $10$ | $2,3,11$ | $66$ | $66$ | $\tfrac5{66}+\tfrac{33+22+6}{66}=1$ |
| $12$ | $2,3,5,7,13$ | $2730$ | $2730$ | $\tfrac{-691+1365+910+546+390+210}{2730}=1$ |

The numerators are a different story. $691$ is prime, and it is the only prime dividing the numerator of $B_{12}$. Further out,
$$
B_{32}=-\frac{7709321041217}{510}=-\frac{37\cdot 683\cdot 305065927}{510},\qquad 510=2\cdot3\cdot5\cdot17,
$$
and the denominator again matches the rule, since $(p-1)\mid 32$ exactly for $p\in\{2,3,5,17\}$. The three prime factors of the numerator are all irregular primes. These values, and every numerical claim in this companion, are rechecked with exact rational arithmetic in the run directory's `evidence/bernoulli_check.py`.

## Definition and conventions

**Definition.** The Bernoulli numbers $B_n\in\mathbb Q$ are defined by the exponential generating function
$$
\frac{t}{e^t-1}=\sum_{n\ge0}B_n\frac{t^n}{n!}.
$$
Equivalently, $B_0=1$ and $\sum_{j=0}^{n-1}\binom nj B_j=0$ for $n\ge2$ (multiply out $\bigl(\sum_n B_nt^n/n!\bigr)(e^t-1)=t$ and compare coefficients). This gives $B_1=-\tfrac12$ and $B_n=0$ for odd $n\ge3$, because $t/(e^t-1)+t/2$ is an even function of $t$.

This is the pinned Mathlib convention: `bernoulli n = (-1)^n * bernoulli' n`, `bernoulli_one : bernoulli 1 = -1/2`, `bernoulli_eq_zero_of_odd`, and `bernoulliPowerSeries_mul_exp_sub_one : bernoulliPowerSeries A * (exp A - 1) = X` ([`Mathlib/NumberTheory/Bernoulli.lean:197–216,268–272`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/Bernoulli.lean#L197-L216)). Washington uses $B_1=-\tfrac12$ in the generating function on printed p. 6 of the second edition. In Theorem 1 the $j=1$ term is $-p^{2k-1}/2$. The generalized Bernoulli calculation below uses the same sign in the Bernoulli polynomial. [Literature record](../sources/SOURCES.md#ch11-von-staudt-kummer-sources)

**Notation.** For a prime $p$ write $v_p$ for the $p$-adic valuation on $\mathbb Q$ and $\mathbb Z_{(p)}=\{x\in\mathbb Q: v_p(x)\ge0\}$ for the ring of $p$-integral rationals. A congruence $x\equiv y \pmod{p^m}$ between elements of $\mathbb Q$ means $v_p(x-y)\ge m$. For $n\ge1$ and $k\ge0$ put
$$
S_k(n)=\sum_{a=0}^{n-1}a^k\qquad(0^0=1).
$$
Write $\operatorname{primorial}(n)=\prod_{p\le n}p$ for the product of the primes up to $n$, and $\varepsilon_k(p)=1$ if $(p-1)\mid k$ and $0$ otherwise.

## Lemmas

**Lemma 1 (Faulhaber's formula).** For all $n\ge1$ and $k\ge0$,
$$
S_k(n)=\frac1{k+1}\sum_{j=0}^{k}\binom{k+1}{j}B_j\,n^{k+1-j}.
\tag{1}
$$

*Proof.* Summing the geometric series $\sum_{a=0}^{n-1}e^{at}=\dfrac{e^{nt}-1}{e^t-1}=\dfrac{e^{nt}-1}{t}\cdot\dfrac{t}{e^t-1}$ and expanding both factors,
$$
\sum_{k\ge0}S_k(n)\frac{t^k}{k!}=\Bigl(\sum_{i\ge1}\frac{n^i t^{i-1}}{i!}\Bigr)\Bigl(\sum_{j\ge0}B_j\frac{t^j}{j!}\Bigr).
$$
The coefficient of $t^k$ on the right is $\sum_{j=0}^{k}\dfrac{n^{k+1-j}B_j}{(k+1-j)!\,j!}$. Multiplying by $k!$ and using $\dfrac{k!}{(k+1-j)!\,j!}=\dfrac1{k+1}\binom{k+1}{j}$ gives (1). For $k=1$ this reads $S_1(n)=\tfrac12(n^2-n)$, which checks the sign of $B_1$. $\square$

This is `sum_range_pow` in the pinned Mathlib ([`Bernoulli.lean:295–298`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/Bernoulli.lean#L295-L298)), with the same indexing.

**Lemma 2 (power sums of units).** Let $p$ be prime and $l\ge1$. Then
$$
\sum_{v=1}^{p-1}v^l\equiv-\varepsilon_l(p)\pmod p .
$$

*Proof.* The group $\mathbb F_p^\times$ is cyclic of order $p-1$; let $g$ generate it. The sum is $\sum_{i=0}^{p-2}g^{il}$ in $\mathbb F_p$. If $g^l=1$, that is if $(p-1)\mid l$, every term is $1$ and the sum is $p-1=-1$. Otherwise $g^l\ne1$ and the geometric sum equals $(g^{l(p-1)}-1)/(g^l-1)=0$. $\square$

**Lemma 3 (two bookkeeping identities).** (a) For every prime $p$ and every integer $d\ge2$, $v_p(d+1)\le d-1$. (b) For integers $0\le r\le n$,
$$
\frac1{n+1}\binom{n+1}{r}=\frac1{n+1-r}\binom nr .
$$

*Proof.* (a) Put $v=v_p(d+1)$, so $p^v\le d+1$. If $v\ge d$ then $2^d\le p^v\le d+1$, which fails for $d\ge2$. (b) Both sides equal $\dfrac{n!}{r!\,(n+1-r)!}$. $\square$

**Lemma 4 (Voronoi's permutation identity).** Let $n\ge1$, let $c\ge1$ be coprime to $n$, and let $k\ge2$. For $0\le a<n$ write $ca=nq_a+r_a$ with $0\le r_a<n$. Then $a\mapsto r_a$ is a permutation of $\{0,1,\dots,n-1\}$, and there is an integer $R$ with
$$
(c^k-1)\,S_k(n)=k\,n\sum_{a=0}^{n-1}r_a^{\,k-1}q_a+n^2R .
\tag{2}
$$

*Proof.* Multiplication by $c$ is a bijection of $\mathbb Z/n$, so the residues $r_a$ are a permutation of the residues $a$. Expand $(ca)^k=(r_a+nq_a)^k$ by the binomial theorem:
$$
(ca)^k=r_a^{\,k}+k\,r_a^{\,k-1}nq_a+\sum_{i=2}^{k}\binom ki r_a^{\,k-i}n^iq_a^{\,i}.
$$
Sum over $a$. On the left we get $c^kS_k(n)$, the first terms on the right sum to $S_k(n)$ by the permutation property, and the last sum is $n^2R$ with $R=\sum_a\sum_{i\ge2}\binom ki r_a^{\,k-i}n^{i-2}q_a^{\,i}\in\mathbb Z$. $\square$

## Theorem 1: von Staudt–Clausen

**Theorem 1 (von Staudt–Clausen).** Let $k\ge1$.

1. For every prime $p$, the rational number $B_{2k}+\varepsilon_{2k}(p)/p$ is $p$-integral.
2. $B_{2k}+\displaystyle\sum_{p\ \mathrm{prime},\ (p-1)\mid 2k}\frac1p\in\mathbb Z$. The sum is finite, since $(p-1)\mid 2k$ forces $p\le 2k+1$.

*Proof of 1.* Fix the prime $p$ and argue by strong induction on $k\ge1$. Apply (1) with $n=p$ and exponent $2k$, and separate the top term $j=2k$, for which $\binom{2k+1}{2k}/(2k+1)=1$:
$$
S_{2k}(p)=pB_{2k}+\sum_{j=0}^{2k-1}\binom{2k+1}{j}\frac{B_j\,p^{2k+1-j}}{2k+1}.
$$
By Lemma 2 (the term $a=0$ contributes $0$ since $2k\ge1$) there is an integer $T$ with $S_{2k}(p)=pT-\varepsilon_{2k}(p)$. Dividing by $p$,
$$
B_{2k}+\frac{\varepsilon_{2k}(p)}p=T-\sum_{j=0}^{2k-1}\binom{2k+1}{j}\frac{B_j\,p^{2k-j}}{2k+1}.
\tag{3}
$$
It remains to show that each term of the sum is $p$-integral.

- $j=0$: the term is $p^{2k}/(2k+1)$, and $v_p(2k+1)\le 2k-1$ by Lemma 3(a) with $d=2k$.
- $j=1$: the term is $(2k+1)\cdot(-\tfrac12)\cdot p^{2k-1}/(2k+1)=-p^{2k-1}/2$. For odd $p$ this is $p$-integral, and for $p=2$ it is the integer $-2^{2k-2}$.
- odd $j\ge3$: $B_j=0$.
- $j=2m$ with $1\le m\le k-1$: put $d=2k-2m\ge2$. By Lemma 3(b) with $n=2k$, $r=2m$,
$$
\binom{2k+1}{2m}\frac{B_{2m}p^{2k-2m}}{2k+1}=\binom{2k}{2m}\cdot\bigl(pB_{2m}\bigr)\cdot\frac{p^{d-1}}{d+1}.
$$
By the induction hypothesis $B_{2m}+\varepsilon_{2m}(p)/p$ is $p$-integral, hence so is $pB_{2m}=p\bigl(B_{2m}+\varepsilon_{2m}(p)/p\bigr)-\varepsilon_{2m}(p)$. The factor $p^{d-1}/(d+1)$ is $p$-integral by Lemma 3(a). A product of $p$-integral numbers is $p$-integral.

So the right side of (3) is $p$-integral, which proves 1 for $k$.

*Proof of 2.* Put $S=B_{2k}+\sum_{(p-1)\mid2k}1/p$ and fix any prime $q$. Then
$$
S=\Bigl(B_{2k}+\frac{\varepsilon_{2k}(q)}q\Bigr)+\sum_{p\ne q,\ (p-1)\mid 2k}\frac1p ,
$$
where the first bracket is $q$-integral by 1 and each remaining $1/p$ is $q$-integral. So $v_q(S)\ge0$ for every prime $q$, and a rational number with no prime in its denominator is an integer. $\square$

The proof is Rado's (1934) and is the one formalized in the pinned Mathlib: Lemma 2 is `sum_pow_add_indicator_eq_zero` (line 425), Lemma 3(a) is `factorization_succ_le_sub_one` (494), Lemma 3(b) is `choose_two_mul_succ_mul_div_eq` (514), the term analysis is `pIntegral_faulhaber_sum` (569–594), equation (3) is `bernoulli_add_indicator_eq_sub` (621–638), the strong induction is `not_dvd_den_bernoulli_add_indicator` (640–649), and the passage from one prime to all primes is `not_dvd_den_vonStaudt_sum` and `vonStaudt_clausen` (652–674). Mathlib's statement restricts the sum to primes $p<2k+2$, which is the finiteness remark in part 2.

## Corollaries

**Corollary 1 (exact denominator) [Expository].** For $k\ge1$ and every prime $p$,
$$
v_p(B_{2k})=\begin{cases}-1,&(p-1)\mid 2k,\\ \ge0,&\text{otherwise}.\end{cases}
$$
Hence $\operatorname{den}(B_{2k})=\prod_{(p-1)\mid 2k}p$ exactly. In particular the denominator is squarefree, $6\mid\operatorname{den}(B_{2k})$ for every $k\ge1$, and $B_{2k}\ne0$.

*Proof.* By Theorem 1(2), $B_{2k}=T-\varepsilon_{2k}(p)/p-\sum_{q\ne p,(q-1)\mid2k}1/q$ with $T\in\mathbb Z$. Everything except $-\varepsilon_{2k}(p)/p$ is $p$-integral. If $\varepsilon_{2k}(p)=1$, then $B_{2k}$ is a $p$-integral number plus $-1/p$, so $v_p(B_{2k})=-1$; otherwise $v_p(B_{2k})\ge0$. The primes $2$ and $3$ satisfy $(p-1)\mid2k$ for every $k$. $\square$

**Corollary 2 ($pB_j$ is $p$-integral) [Lean, read].** For every prime $p$ and every $j\ge0$, $pB_j\in\mathbb Z_{(p)}$.

*Proof.* $j=0$: $p$. $j=1$: $-p/2$, which is $p$-integral for every $p$. Odd $j\ge3$: $0$. Even $j\ge2$: Corollary 1 gives $v_p(B_j)\ge-1$. $\square$

This is `GlobalTheory.EisCong.prime_mul_bernoulli_mem` in the archive (`src/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimeMulBernoulliMem.lean:88–110`), stated for $B_{k+2}$ inside any field $K$ of characteristic $0$, with "$p$-integral" meaning membership in the subring `pInt p K` of elements $x$ such that $Dx$ is integral over $\mathbb Z$ for some $D$ not divisible by $p$ (lines 11–31). Its proof is exactly the case split above, with `Bernoulli.vonStaudt_clausen` supplying the even case and `bernoulli_eq_zero_of_odd` the odd case.

**Corollary 3 (primorial clears all denominators up to a given index) [Lean, read].** For $0\le j\le k$,
$$
\operatorname{primorial}(k+1)\cdot B_j\in\mathbb Z .
$$

*Proof.* If $j$ is even and $j\ge2$, Corollary 1 says the denominator of $B_j$ is a product of distinct primes $p$ with $(p-1)\mid j$, so $p\le j+1\le k+1$ and each such $p$ divides $\operatorname{primorial}(k+1)$. If $j=1$ then $k\ge1$ and $2\mid\operatorname{primorial}(k+1)$ clears $-\tfrac12$. The remaining $B_j$ are $1$ or $0$. $\square$

This is `UpperTheory.V.Bern.b_primden` (`src/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/BernoulliNumbers/Primden.lean:6–38`), whose proof separates even indices, odd indices above one and index one and feeds the integer `den N k = N * primorial (k + 1)` of `MapGenBChar.lean:29`.

**Definition (regular and irregular primes).** A prime $p\ge5$ is *regular* if $p$ divides the numerator of none of $B_2,B_4,\dots,B_{p-3}$, and *irregular* otherwise. (For such $p$ and $2\le 2k\le p-3$ one has $(p-1)\nmid 2k$, so $B_{2k}$ is $p$-integral by Corollary 1 and "divides the numerator" means $v_p(B_{2k})\ge1$.) By Kummer's criterion, $p$ is regular if and only if $p$ does not divide the class number of $\mathbb Q(\zeta_p)$; this companion does not prove that, and §11.1.2 cites Herbrand–Ribet for the refined eigenspace statement.

## Theorem 2: Kummer's congruence

**Theorem 2 (Kummer) [Expository].** Let $p$ be a prime and let $k,k'\ge2$ be integers with
$$
(p-1)\nmid k\qquad\text{and}\qquad k\equiv k'\pmod{p-1}.
$$
Then $B_k/k$ and $B_{k'}/k'$ are $p$-integral, and
$$
\frac{B_k}{k}\equiv\frac{B_{k'}}{k'}\pmod p .
$$

Only even $k$ carry content: if $k$ is odd then $k'$ is odd (as $p-1$ is even when $p$ is odd, and $p=2$ is excluded by $(p-1)\nmid k$), and both sides vanish. For even $k$ the hypothesis $(p-1)\nmid k$ forces $p\ge5$. So in the proof we assume $p\ge5$ and $k,k'$ even.

The proof approximates $B_k$ $p$-adically by $S_k(p^N)/p^N$ and then uses Lemma 4 with $n=p^N$. Two lemmas prepare this.

**Lemma 5 ($p$-adic approximation of $B_k$ by power sums).** Let $p$ be an odd prime, $k\ge1$ and $N\ge1$. Then
$$
v_p\Bigl(\frac{S_k(p^N)}{p^N}-B_k\Bigr)\ge N-1 .
$$

*Proof.* In (1) with $n=p^N$ the term $j=k$ equals $p^NB_k$. For $j<k$ put $i=k+1-j\in\{2,\dots,k+1\}$; by Lemma 3(b), $\binom{k+1}{j}/(k+1)=\binom kj/i$. Hence
$$
\frac{S_k(p^N)}{p^N}-B_k=\sum_{i=2}^{k+1}\binom{k}{k+1-i}\,B_{k+1-i}\,\frac{p^{N(i-1)}}{i}.
$$
By Corollary 2, $v_p(B_{k+1-i})\ge-1$. For odd $p$ and $i\ge2$ one has $v_p(i)\le i-2$: for $i=2$ both sides are $0$, and for $i\ge3$, $v_p(i)\le\log_3 i\le i-2$ because $3^{i-2}\ge i$. So each term has valuation at least $N(i-1)-1-(i-2)=(N-1)(i-1)\ge N-1$. $\square$

Lemma 5 is the finite form of the $p$-adic limit formula $B_k=\lim_{N\to\infty}S_k(p^N)/p^N$ in $\mathbb Q_p$.

**Lemma 6 (periodicity of the Voronoi sum).** Let $p$ be an odd prime, $N\ge1$, $n=p^N$, and $c\ge1$ coprime to $p$. With $q_a,r_a$ as in Lemma 4 put
$$
\mu_N(k)=\sum_{a=0}^{n-1}r_a^{\,k-1}q_a\in\mathbb Z\qquad(k\ge2).
$$
If $k\equiv k'\pmod{p-1}$ with $k,k'\ge2$, then $\mu_N(k)\equiv\mu_N(k')\pmod p$.

*Proof.* Since $r_a\equiv ca\pmod{p^N}$, we have $r_a\equiv ca\pmod p$. If $p\mid a$, then $p\mid r_a$ and $r_a^{\,k-1}\equiv0\equiv r_a^{\,k'-1}\pmod p$ because both exponents are at least $1$. If $p\nmid a$, then $r_a$ is a unit modulo $p$ and $r_a^{\,k-1}\equiv r_a^{\,k'-1}\pmod p$ by Fermat's little theorem, since $k-1\equiv k'-1\pmod{p-1}$. The integers $q_a$ do not depend on $k$. $\square$

*Proof of Theorem 2.* Assume $p\ge5$ and $k,k'$ even. Let $g$ be a primitive root modulo $p$ and take $c=g$ in Lemmas 4 and 6. Since $(p-1)\nmid k$, $g^k\not\equiv1\pmod p$, and $g^{k'}\equiv g^k\pmod p$ because $k'\equiv k\pmod{p-1}$. So $g^k-1$ and $g^{k'}-1$ are integers not divisible by $p$.

Choose $N\ge2+\max\bigl(v_p(k),v_p(k')\bigr)$ and put $n=p^N$. Dividing (2) by $n$,
$$
(g^k-1)\frac{S_k(p^N)}{p^N}=k\,\mu_N(k)+p^NR .
$$
Therefore
$$
(g^k-1)\frac{B_k}{k}-\mu_N(k)=\frac{g^k-1}{k}\Bigl(B_k-\frac{S_k(p^N)}{p^N}\Bigr)+\frac{p^N R}{k}.
$$
By Lemma 5 the first term on the right has valuation at least $(N-1)-v_p(k)\ge1$, and the second has valuation at least $N-v_p(k)\ge2$. Hence
$$
(g^k-1)\frac{B_k}{k}\equiv\mu_N(k)\pmod p .
\tag{4}
$$
In particular $(g^k-1)B_k/k$ is $p$-integral, and since $g^k-1$ is a $p$-adic unit, so is $B_k/k$. The same holds for $k'$ with the same $N$ and the same $g$. Combining the two instances of (4) with Lemma 6 and $g^k\equiv g^{k'}$,
$$
(g^k-1)\frac{B_k}{k}\equiv\mu_N(k)\equiv\mu_N(k')\equiv(g^{k'}-1)\frac{B_{k'}}{k'}\equiv(g^k-1)\frac{B_{k'}}{k'}\pmod p .
$$
Cancel the unit $g^k-1$. $\square$

**Remarks.**

1. The integrality statement in Theorem 2 is Adams' theorem in its weakest form: if $(p-1)\nmid k$ then $v_p(B_k)\ge v_p(k)$. The proof gives it because (4) was obtained modulo $p$ after dividing by $k$, which is why $N$ had to exceed $v_p(k)+1$.
2. For positive even indices there is a stronger congruence. If $k\equiv k'\pmod{(p-1)p^e}$ with $(p-1)\nmid k$, then
$$
(1-p^{k-1})\frac{B_k}{k}\equiv(1-p^{k'-1})\frac{B_{k'}}{k'}\pmod{p^{e+1}}.
$$
The Euler factors $1-p^{k-1}$ are congruent to $1$ modulo $p$ for $k\ge2$. Washington's Corollary 5.14 gives both forms for positive even indices, using $p$-adic $L$-functions. Theorem 2 includes the zero case of odd indices. [Washington, second edition, p. 61](../sources/SOURCES.md#ch11-von-staudt-kummer-sources)
3. For $p=2$ and $p=3$ the hypothesis $(p-1)\nmid k$ never holds for even $k$, and indeed $v_2(B_{2k})=v_3(B_{2k})=-1$ for all $k\ge1$ by Corollary 1.
4. **Passing from $B_k/k$ to $B_k$ [Expository].** Under Theorem 2 the normalized residue is either zero at both indices or nonzero at both. If additionally $p\nmid k$ and $p\nmid k'$, multiplication by each index is multiplication by a unit, so $p$ divides the reduced numerator of $B_k$ exactly when it divides that of $B_{k'}$. In general $v_p(B_k)=v_p(k)+v_p(B_k/k)$, with $v_p(0)=+\infty$. If the normalized residue is zero, divisibility propagates to the unnormalized numerators even at indices divisible by $p$. If the normalized residue is nonzero and $p\mid k$, the factor $k$ itself makes the numerator of $B_k$ divisible by $p$.

## Examples

1. **The denominators $2730$ and $510$.** The primes $p$ with $(p-1)\mid12$ are $2,3,5,7,13$, whose product is $2730=\operatorname{den}(B_{12})$, and $B_{12}+\tfrac12+\tfrac13+\tfrac15+\tfrac17+\tfrac1{13}=1$. The primes with $(p-1)\mid32$ are $2,3,5,17$, with product $510=\operatorname{den}(B_{32})$. Note that $7\nmid\operatorname{den}(B_{32})$ although $7\mid\operatorname{den}(B_{12})$: $6\mid12$ but $6\nmid32$.
2. **$691\mid B_{12}$.** The numerator of $B_{12}$ is $-691$, a prime, so $691$ is irregular, with irregular index $12\le 691-3$. By Theorem 2 with $p=691$, every $k\ge2$ with $k\equiv12\pmod{690}$ has $v_{691}(B_k/k)\ge1$. Adding $v_{691}(k)\ge0$ gives divisibility of the numerator of $B_k$ throughout this class. The value $\zeta(-11)=691/32760$ in §11.2.1 comes from $-B_{12}/12$.
3. **$37\mid B_{32}$ and the pair $(37,32)$.** The numerator of $B_{32}$ is $-37\cdot683\cdot305065927$. Since $32\le 37-3=34$, the prime $37$ is irregular, and it is the smallest irregular prime: for every prime $p<37$ none of the numerators of $B_2,B_4,\dots,B_{p-3}$ is divisible by $p$ (checked in `evidence/bernoulli_check.py`). Smaller indices already produce irregular primes larger than $37$, for instance $3617\mid B_{16}$ and $103\mid B_{24}$. The other two factors are also irregular, with $683\mid B_{32}$ and $305065927\mid B_{32}$, since $32\le p-3$ for both.
4. **A Kummer congruence by hand.** Take $p=7$, $k=2$, $k'=8$. Then $(p-1)=6\nmid2$ and $8\equiv2\pmod 6$. We have $B_2/2=\tfrac1{12}$ and $B_8/8=-\tfrac1{240}$. Modulo $7$, $12\equiv5$ and $5\cdot3=15\equiv1$, so $\tfrac1{12}\equiv3$; and $240=34\cdot7+2$, so $-\tfrac1{240}\equiv-\tfrac12\equiv-4\equiv3$. Both residues are $3$, as Theorem 2 predicts.
5. **Kummer propagates irregularity.** With $p=37$, $k=32$ and $k'=68=32+36$, Theorem 2 gives $B_{68}/68\equiv B_{32}/32\equiv0\pmod{37}$, so $37$ divides the numerator of $B_{68}$. The script confirms $37\mid\operatorname{num}(B_{68})$ by direct computation, and checks $B_k/k\equiv B_{k'}/k'\pmod p$ for all $p\in\{5,7,11,13,37\}$ and all $2\le k<k'\le70$ with $k\equiv k'\pmod{p-1}$ and $(p-1)\nmid k$.

6. **The indices $2$ and $10$ modulo $4$.** Take $p=5$. Both indices are $2$ modulo $p-1=4$, and $4\nmid2$. The reduced fractions $B_2=1/6$ and $B_{10}=5/66$ have numerators $1$ and $5$. After division by the indices the fractions are $1/12$ and $1/132$. Both denominators are $2$ modulo $5$, so both residues are $3$. Their difference is $5/66$. Thus Theorem 2 gives the observed equality of normalized residues. Here $v_5(2)=0$ and $v_5(10)=1$, which explains the different numerator divisibilities before division.

## Generalized Bernoulli values and the character product

Clearing the rational coefficients of a generalized Bernoulli value leaves a sum weighted by roots of unity. To apply prime factorization in $\mathbb Z$ we need one further operation.

**Definition [Lean, read].** Write $B_k(x)=\sum_{j=0}^k\binom{k}{j}B_j x^{k-j}$ for the Bernoulli polynomial. For a character $\chi$ of level $N$, let $d$ be its conductor and $\chi^\circ$ its primitive character modulo $d$, extended by zero on nonunits. The archive uses
$$
\operatorname{genB}(k,\chi)=N^{k-1}\sum_{a=1}^N\chi(a)B_k(a/N),
\qquad
B^{\mathrm{prim}}_{k,\chi}=\operatorname{genB}(k,\chi^\circ).
$$
In the second sum the level is $d$. For a primitive $\psi$ the value denoted $B_{e+1,\psi}$ in §11.1.2 is this sum at $k=e+1$. The archive's factor at level $N$ is
$$
D(N,k)=N\operatorname{primorial}(k+1),\qquad
\alpha_\chi=D(N,k)B^{\mathrm{prim}}_{k,\chi}.
$$
The lemma `b_primeq` identifies `Bprim` with `genB` for primitive characters and keeps `Bprim` and the primitive values unchanged under raising the ambient level. [Pinned declarations](../sources/SOURCES.md#ch11-bernoulli-character-product)

**Example (a quartic character modulo $5$) [Expository].** The generator $2$ of $(\mathbb Z/5\mathbb Z)^\times$ has successive powers $1,2,4,3$. Setting $\chi(2)=i$ therefore gives $\chi(1)=1$, $\chi(4)=-1$, $\chi(3)=-i$, and $\chi(5)=0$. The character is primitive because it is nontrivial and the level is prime. By the polynomial definition,
$$
B_3(x)=x^3-\tfrac32x^2+\tfrac12x,\qquad
25B_3(a/5)=\frac{a(2a-5)(a-5)}{10}.
$$

| $a$ | $1$ | $2$ | $3$ | $4$ | $5$ |
|---|---:|---:|---:|---:|---:|
| $\chi(a)$ | $1$ | $i$ | $-i$ | $-1$ | $0$ |
| $25 B_3(a/5)$ | $6/5$ | $3/5$ | $-3/5$ | $-6/5$ | $0$ |

The five weighted terms sum to $(12+6i)/5$. Since $D(5,3)=5\cdot 2\cdot 3=30$, the cleared value is $72+36i$. It lies in $\mathbb Z[i]$, and its nonzero imaginary part places it outside $\mathbb Z$. For the two quartic characters the cleared values are $72+36i$ and $72-36i$, so the product is $72^2+36^2=6480$. In this two-character example the product is the field norm from $\mathbb Q(i)$ to $\mathbb Q$. The complex absolute value of either individual factor is $\sqrt{6480}$.

**Lemma (clearing the coefficients) [Lean, read].** Both $D(N,k)\operatorname{genB}(k,\chi)$ and $\alpha_\chi$ are algebraic integers.

*Proof.* At level $d$, which can be $N$ for the original character, expand
$$
D(d,k)d^{k-1}B_k(a/d)=
\sum_{j=0}^k \binom{k}{j}\bigl(\operatorname{primorial}(k+1)B_j\bigr)d^j a^{k-j}.
$$
Each term is an integer by Corollary 3. Every character value on a unit is a root of unity and hence is integral over $\mathbb Z$. On a nonunit the value is zero. The reduction map on units from level $N$ to the conductor is surjective, so every nonzero primitive value occurs among the original character values. The algebraic integers form a ring, so the weighted sum with these integer coefficients is integral. For the primitive sum, $d\mid N$ supplies the additional integer multiplier $N/d$ to pass from $D(d,k)$ to $D(N,k)$. This is the chain `b_expand`, `b_denint`, `b_denchar`, `b_primval` and `b_primmem`. $\square$

**Proposition (a nonzero integer from the character product) [Lean, read].** Let $N\ge1$ and $k\ge1$. Select a set $P$ of subgroups of $(\mathbb Z/N\mathbb Z)^\times$ such that for each $H\in P$ one has $-1\in H$ exactly when $k$ is even. For a field $F$ let $S_F$ be the characters with values in $F$ whose unit-group kernels lie in $P$. If $F$ has characteristic zero and contains a primitive root of unity of order equal to the exponent of $(\mathbb Z/N\mathbb Z)^\times$, then a single integer $M\ne0$, independent of $F$, satisfies
$$
M=\prod_{\chi\in S_F}\alpha_\chi,\qquad
\log|M|\le |S_{\mathbb C}|\log\!\bigl(16N^{k+1}k!\bigr).
$$

*Proof.* Let $h$ be the exponent of the unit group. The character values lie in $K=\mathbb Q(\zeta_h)$ under the complex embedding. An injective map of coefficient fields preserves the character kernel and the conductor. The conductor is determined by the divisors of $N$ through which the character factors, and factorization through a divisor is tested on the kernel of reduction of units. For $\sigma\in\operatorname{Gal}(K/\mathbb Q)$ the primitive character of $\sigma\circ\chi$ is obtained by applying $\sigma$ to the primitive values of $\chi$. The rational polynomial coefficients then give $\sigma(\alpha_\chi)=\alpha_{\sigma\circ\chi}$. Because kernels are preserved, $\sigma$ permutes $S_K$. The product is fixed by every $\sigma$ and hence belongs to $\mathbb Q$. It is integral over $\mathbb Z$ by the lemma and closure under multiplication. A rational algebraic integer lies in $\mathbb Z$, giving $M$.

Every such field $F$ admits a map $K\to F$ by sending $\zeta_h$ to a primitive $h$th root in $F$. All character values in $F$ are zero or $h$th roots of unity, so the map identifies $S_K$ with $S_F$ and carries the same product to $M$ in $F$. These steps are supplied by `b_condmap`, `b_primmap`, `b_charbij` and `b_ratprod`.

For nonvanishing, the kernel condition gives $\chi(-1)=(-1)^k$, and the primitive character has the same parity (`b_parity`). The input `b_nzC` supplies $B^{\mathrm{prim}}_{k,\chi}\ne0$ in this parity for $k\ge1$. Its primitive branch combines the special-value formula at $1-k$ with the functional equation in absolute value and nonvanishing for the inverse primitive character at $k$. At $k=1$ the odd parity excludes the trivial character. Since $D(N,k)>0$ all factors are nonzero. An empty product is $1$.

Finally `b_denupper` gives the ordinary complex absolute-value bound $|\alpha_\chi|\le\operatorname{bnd}(N,k)=16N^{k+1}k!$, with $\operatorname{bnd}(N,k)\ge1$. It uses the bound for `genB` at the conductor, $d\le N$, the primorial bound $\operatorname{primorial}(k+1)\le4^{k+1}$, and $4\le 2\pi$. Multiplying the complex bounds gives $0<|M|\le\operatorname{bnd}(N,k)^{|S_{\mathbb C}|}$. Taking real logarithms proves the inequality. This assembly is `b_prodint` in `Prodint.lean`. The bound on each factor is for one complex absolute value. A field norm multiplies the images under all embeddings of a specified field. $\square$ [Declaration and input boundaries](../sources/SOURCES.md#ch11-bernoulli-character-product)

**The valuation budget [Lean, read].** The caller `prodVal` uses $w(\ell)=v_\ell(M)$. For any finite set of primes the sum of $w(\ell)\log\ell$ is at most $\log|M|$, by factorization of the nonzero integer $M$ (`b_sumval`). Over the algebraic closure of $\mathbb Q_\ell$ the same product is $M$. Each factor is integral and has $\ell$-adic absolute value at most $1$, so each $-\log|\alpha_\chi|_\ell$ is nonnegative. Their sum is $-\log|M|_\ell=v_\ell(M)\log\ell$. This bounds the sum over any subset of the characters, which is the input used by `primeBound_of` for the good odd primes of §11.1.2. [Consumer map](../sources/SOURCES.md#ch11-bernoulli-character-product)

## Notes

**What the archive states, and what it does not.** The pinned Mathlib theorem `Bernoulli.vonStaudt_clausen` ([`Mathlib/NumberTheory/Bernoulli.lean:665–674`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/Bernoulli.lean#L665-L674)) is Theorem 1(2) in the form $B_{2k}+\sum_{p<2k+2,\ p\ \mathrm{prime},\ (p-1)\mid2k}1/p\in\operatorname{range}(\mathbb Z\to\mathbb Q)$, including $k=0$. The archive (A2) does not restate it; it calls it in two places and derives two consequences, which are Corollaries 2 and 3 above: `prime_mul_bernoulli_mem` and `b_primden`. Corollary 1 and Theorem 2 are classical [Expository] arguments here, as is the deduction about numerator divisibility. The ordinary Bernoulli congruence has no matching production body in the pinned sources used for this section. A2 does contain two congruences of Kummer type for *twisted* Bernoulli values rather than for $B_k/k$: `UpperTheory.V.Stk.twistedBernoulliValue_congr_pow_mul_first` (`StickelbergerElements/TwistedBernoulliValueCongrPowMulFirst.lean:7–9`), which expands a weight-$(e+1)$ Stickelberger coefficient as $b^e$ times the weight-one coefficient plus $M/d_{e+1}$ times an integer, where $d_k=2k\cdot\operatorname{primorial}(k+1)$ (`SamePrimesMulPow.lean:21`), and `GlobalTheory.EisCongGen.smF_congr_gen` (`FoundationProofs/ExistsIntModLevelPrimePowEqAddMul.lean:212`), a congruence modulo $p^{n-1}$ between weight-$1$ and weight-$j$ Eisenstein-type coefficients at level $Np^n$ for $p\ne2$. Their statement-level source records and denominator inputs are listed in the ledger. [Twisted statements](../sources/SOURCES.md#ch11-von-staudt-kummer-sources)

**Where Chapter 11 consumes this.** The earlier export-closure check (`evidence/closure-result.txt`) records the route from `b_primden` to `ThmBcFree`. At the direct call level the path goes through `b_denint`, `b_denchar` and `b_primmem` into `b_prodint`, then `UpperTheory.V.Odd.prodVal`, `primeBound_of` and `thmBcFree_of`. The deep Euler-system and special-value inputs retain their cited reading boundaries. The same earlier closure records the paths from the two twisted congruences in the preceding note. The quotations of $B_{12}$ and $B_{32}$ in §11.2.1 are Examples 1–3. [Source ledger](../sources/SOURCES.md#ch11-von-staudt-kummer-sources)

**Literature.** Clausen and von Staudt published the denominator theorem independently in 1840. Kummer's congruences date to 1851. Mathlib credits Rado's 1934 proof of the denominator theorem, which Theorem 1 follows. Washington, *Introduction to Cyclotomic Fields*, second edition, gives the denominator theorem in Theorem 5.10 (printed p. 56) and the two congruence forms for even indices in Corollary 5.14 (printed p. 61). The hand proof here uses the permutation identity of Lemma 4 at level $p^N$. The Ireland–Rosen entry records the second-edition table of contents and the limits of the page evidence. [Editions, pages and links](../sources/SOURCES.md#ch11-von-staudt-kummer-sources)
