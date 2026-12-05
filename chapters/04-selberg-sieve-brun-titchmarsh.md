# The Selberg upper-bound sieve and the Brun–Titchmarsh inequality

**[Expository].** A companion to the prime-counting background of [Chapter 4, outline P13](../notes/outline.md#chapters). The source register gives the classical references and the exact comparison with the pinned Lean archive. [Sources](../sources/SOURCES.md#ch04-selberg-brun-titchmarsh-sources)

## Motivation

To bound the primes in one reduced progression, write its integers as $a+qn$. For each prime $p\nmid q$, divisibility by $p$ removes one residue class of $n$. A prime larger than the sifting limit survives every removal. Inclusion–exclusion counts the survivors exactly, but can require counts at moduli much larger than the length of the interval. Selberg replaces inclusion–exclusion by the square of a shorter divisor sum. The square is $1$ at every survivor and is nonnegative elsewhere. A finite quadratic minimization chooses the weights, and their support controls how many remainder terms enter.

In P13, [§4.9](04-auxiliary-prime-pairs-and-host-fields.md#49-counting-enough-candidates-before-the-sieve) needs a lower bound to supply enough candidates for its auxiliary prime pairs. An upper bound answers a complementary question about how many primes can lie in a short window in a single class. This question also occurs in an archived prime mean-square argument, whose actual call is described below. The [Pólya–Vinogradov companion](04-polya-vinogradov.md) studies cancellation in one character sum. The [analytic large-sieve companion](04-analytic-large-sieve.md) studies a mean square across frequencies and leads to the comparison at the end of this page.

## Examples

**All primes and two optimal weights.** Modulo $1$ there is just one class. With cutoff $z=3$, sieve by $2$ and $3$ using the weight
$$
W(n)=\bigl(1+u\,\mathbf 1_{2\mid n}+v\,\mathbf 1_{3\mid n}\bigr)^2.
$$
On a block of six consecutive integers, two have neither divisor, two have only $2$, one has only $3$, and one has both. The average is
$$
\frac{2+2(1+u)^2+(1+v)^2+(1+u+v)^2}{6}.
$$
Setting its two derivatives to zero gives $3+3u+v=0$ and $2+u+2v=0$. The quadratic part is positive definite since it contains positive multiples of $u^2$ and $v^2$ plus a square. Thus $u=-4/5$, $v=-3/5$ uniquely minimize the average, to $2/5$. For example, complete blocks and rounding from the divisor counts give $\pi(x)\le 2x/5+12$ for $x\ge1$ through Theorem 2 with $z=3$. Growing the cutoff will give $\pi(x)\le(2+o(1))x/\log x$.

**A hand calculation at $x=10^4$.** Take $q=3$, $a=1$, and $z=10$. The divisors allowed for the weights are $1,2,5,7,10$. The formula in Theorem 1 gives $G_3(10)=1+1+1/4+1/6+1/4=8/3$. In order of these divisors, the weights are $1,-15/16,-15/16,-7/16,15/16$. For example, the numerator for $d=2$ in that formula is $-2(1+1/4)=-5/2$, which divided by $8/3$ gives $-15/16$. The other numerators are $1\cdot G_3(10)$, $-(5/4)(1+1)$, $-7/6$ and $10/4$, for $d=1,5,7,10$, respectively.

The following table gives the counts $A_m$ of multiples of $m$ among $1,4,\ldots,10000$. To check a row, write the multiple as $mj$ and count the integers $1\le j\le\lfloor10000/m\rfloor$ with $j\equiv m^{-1}\pmod 3$. For $m=70$ this means $j=1,4,\ldots,142$.

| $m$ | 1 | 2 | 5 | 7 | 10 | 14 | 35 | 70 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $A_m$ | 3334 | 1667 | 667 | 476 | 334 | 238 | 95 | 48 |
| Coefficient of $A_m$ in $256\sum W(n)$ | 256 | -255 | -255 | -175 | 255 | 210 | 210 | -210 |

Here the sum of the weights ranges over the progression. The last row groups $256\lambda_d\lambda_e$ by $m=[d,e]$. For $m=10$, for instance, the contributing ordered pairs are $(1,10),(2,5),(2,10),(5,10)$ and their reverses, together with $(10,10)$. The dot product gives $\sum W(n)=160027/128=1250.2109375$. The prime $7$ lies in the class and is at most $10$, so adding $1$ and rounding down gives $\pi(10000;3,1)\le1251$. The actual count is $611$. One way to reproduce it is to mark the multiples starting at $p^2$ for each prime $p\le100$ in the list $2,\ldots,10000$, then tally unmarked entries congruent to $1$ modulo $3$. The ten successive blocks of length $1000$ give $80,68,59,64,59,54,60,51,57,59$. A composite in the list always has a prime factor at most $100$, so this gives an exact count.

## Definitions

Let $\mathcal P$ be a finite set of primes and $P=\prod_{p\in\mathcal P}p$. Let $(a_n)_{n\ge1}$ be a finitely supported sequence of nonnegative real numbers and $X\ge0$. For each $m\mid P$ suppose
$$
A_m=\sum_{m\mid n}a_n=Xg(m)+r_m,
\qquad
g(m)=\prod_{p\mid m}g(p),\qquad 0<g(p)<1\quad(p\in\mathcal P).
$$
Empty products are $1$. A prime with an empty forbidden set can be omitted from $\mathcal P$. The sifted sum is $S=\sum_{(n,P)=1}a_n$. For a real cutoff $z\ge1$, let $D=\{d:d\mid P,\ d\le z\}$. Write $(d,e)$ and $[d,e]$ for gcd and lcm. Define
$$
h(d)=\prod_{p\mid d}\frac{g(p)}{1-g(p)},\qquad
G(z)=\sum_{d\in D}h(d),\qquad
G_d(t)=\sum_{\substack{m\mid P,\ m\le t\\(m,d)=1}} h(m).
$$
The function $\mu$ is the Möbius function, so $\mu(d)=(-1)^k$ for a product of $k$ distinct primes and $\mu(d)=0$ on integers divisible by a prime square. On $D$ it takes values in $\{1,-1\}$.

For prime counting, use $u\ge0$ for the left endpoint, $y>0$ for the length, $q\ge1$ for the integer modulus, and $a$ for a reduced residue class. Set
$$
\Pi(u,y;q,a)=\#\{p\text{ prime}:u<p\le u+y,\ p\equiv a\pmod q\},
\qquad
\pi(x;q,a)=\Pi(0,x;q,a).
$$
We use $\varphi$ for Euler's totient and natural logarithms throughout.

## The diagonalization and the upper bound

**Lemma 1 (diagonalizing the main term).** For real weights $(\lambda_d)_{d\in D}$ with $\lambda_1=1$, set $b_\ell=\sum_{\ell\mid d,\ d\in D}g(d)\lambda_d$. Then
$$
\sum_{d,e\in D}\lambda_d\lambda_e g([d,e])
   =\sum_{\ell\in D}\frac{b_\ell^2}{h(\ell)},
\qquad
\sum_{\ell\in D}\mu(\ell)b_\ell=1.
$$

*Proof.* Multiplicativity on squarefree divisors gives $g([d,e])=g(d)g(e)/g((d,e))$. For $v\mid P$,
$$
\frac1{g(v)}
 =\prod_{p\mid v}\left(1+\frac{1-g(p)}{g(p)}\right)
 =\sum_{\ell\mid v}\frac1{h(\ell)}.
$$
Insert this identity at $v=(d,e)$ and sum first over $\ell$, obtaining the diagonal form. The constraint follows by expanding $\sum_\ell\mu(\ell)b_\ell$ and using $\sum_{\ell\mid d}\mu(\ell)=\mathbf 1_{d=1}$. This last identity follows by multiplying $1-1$ over the prime factors of $d$. The transformation is invertible:
$$
g(d)\lambda_d=\sum_{\substack{\ell\in D\\d\mid\ell}}\mu(\ell/d)b_\ell.
$$
Indeed, after expansion the coefficient of $g(k)\lambda_k$ is $\sum_{d\mid\ell\mid k}\mu(\ell/d)=\mathbf 1_{k=d}$. All these intermediate divisors lie in $D$. $\square$

**Theorem 1 (Selberg's $\Lambda^2$ upper-bound sieve).** The unique weights minimizing the main quadratic form with $\lambda_1=1$ are
$$
\lambda_d=\mu(d)\frac{h(d)}{g(d)}\frac{G_d(z/d)}{G(z)}\qquad(d\in D).
$$
They satisfy $|\lambda_d|\le1$, and
$$
S\le \frac{X}{G(z)}+
        \sum_{d,e\in D}|\lambda_d\lambda_e|\,|r_{[d,e]}|
  \le \frac{X}{G(z)}+\sum_{\substack{m\mid P\\m\le z^2}}3^{\omega(m)}|r_m|,
$$
where $\omega(m)$ is the number of distinct prime factors of $m$.

*Proof.* On $(n,P)=1$ the sum $\sum_{d\in D,\ d\mid n}\lambda_d$ equals $1$. At other $n$ its square is nonnegative. Multiplying the resulting pointwise upper bound by $a_n$ and summing shows that
$$
S\le \sum_{d,e\in D}\lambda_d\lambda_e A_{[d,e]}.
$$
For the main quadratic form, Lemma 1 and Cauchy–Schwarz give
$$
1=\left(\sum_{\ell\in D}\mu(\ell)b_\ell\right)^2
 \le G(z)\sum_{\ell\in D}\frac{b_\ell^2}{h(\ell)}.
$$
Equality requires $b_\ell=c\mu(\ell)h(\ell)$, and the constraint fixes $c=1/G(z)$. Inverting with $\ell=dm$ and $(d,m)=1$ gives the claimed weights. For a direct expression of the cost of any other normalized weights, the diagonal form is
$$
\frac1{G(z)}
 +\sum_{\ell\in D}\frac{(b_\ell-\mu(\ell)h(\ell)/G(z))^2}{h(\ell)}.
$$

Since $h(d)/g(d)=\prod_{p\mid d}(1+h(p))=\sum_{t\mid d}h(t)$, the product $(h(d)/g(d))G_d(z/d)$ sums $h(tm)$ over $t\mid d$, $m\mid P$, $m\le z/d$ and $(m,d)=1$. The products $tm$ are distinct because $\gcd(tm,d)=t$, and $tm\le z$. Their total contribution is at most $G(z)$. This proves $|\lambda_d|\le1$. Each prime factor of the squarefree lcm $m=[d,e]$ occurs in $d$ alone, in $e$ alone, or in both. Thus there are at most $3^{\omega(m)}$ contributing ordered pairs, with $m\le z^2$. This proves the remainder estimate. $\square$

**A general lower bound for the denominator.** For $t\ge1$ put $P_t=\prod_{p\in\mathcal P,\ p\le t}p$ and $V_t=\prod_{p\mid P_t}(1-g(p))^{-1}$. The sum of $h(d)$ over all $d\mid P_t$ equals $V_t$. Since the sum over divisors containing a fixed $p$ equals $V_t h(p)/(1+h(p))=V_tg(p)$, one has
$$
\sum_{d\mid P_t}h(d)\log d=V_t\sum_{p\mid P_t}g(p)\log p .
$$
When $z>1$, discard the terms with $d>z$, whose mass is at most the left side divided by $\log z$. This gives
$$
G(z)\ge V_t\left(1-\frac{\sum_{p\mid P_t}g(p)\log p}{\log z}\right).
$$
This bound is useful when the weighted sum of prime logarithms is below $\log z$. The single-progression case has a stronger bound that is uniform in the omitted primes.

## The main term for one progression

**Lemma 2 (a uniform lower bound for $G_q$).** For every integer $q\ge1$ and real $z\ge1$, put
$$
G_q(z)=\sum_{\substack{d\le z\\(d,q)=1}}\frac{\mu(d)^2}{\varphi(d)}.
$$
Then $G_q(z)\ge(\varphi(q)/q)\sum_{n\le z}1/n\ge(\varphi(q)/q)\log z$.

*Proof.* For a positive integer $n$, let $d(n)=\prod_{p\mid n,\ p\nmid q}p$. If $n\le z$, then $d(n)\le z$. For each fixed squarefree $d$ coprime to $q$, sum $1/n$ over all $n$ with $d(n)=d$ by taking the geometric series over the exponents of the finitely many possible prime factors:
$$
\sum_{d(n)=d}\frac1n
 =\prod_{p\mid q}\left(1-\frac1p\right)^{-1}
   \prod_{p\mid d}\frac1{p-1}
 =\frac{q}{\varphi(q)\varphi(d)}.
$$
The first product allows exponents starting at zero, and the second starts at one. These full sums dominate the corresponding sums with $n\le z$. Finally $\sum_{n\le z}1/n\ge\int_1^{\lfloor z\rfloor+1}dt/t\ge\log z$. $\square$

**Theorem 2 (a finite interval bound).** Let $u\ge0$, $y>0$, $q\ge1$, and $(a,q)=1$. With $Y=y/q$, for every real $z>1$,
$$
\Pi(u,y;q,a)\le \frac{Y}{G_q(z)}+\lfloor z\rfloor^2+\lfloor z\rfloor
 \le\frac{y}{\varphi(q)\log z}+z^2+z.
$$

*Proof.* Apply Theorem 1 to the indicator of the integers in $(u,u+y]$ that are congruent to $a$ modulo $q$, and sieve with the primes $p\le z$ not dividing $q$. For each $m\mid P$, the Chinese remainder theorem makes $m\mid n$ and $n\equiv a\pmod q$ a single residue class $b$ modulo $qm$. Its count is
$$
A_m=\left\lfloor\frac{u+y-b}{qm}\right\rfloor
     -\left\lfloor\frac{u-b}{qm}\right\rfloor
     =\frac{Y}{m}+r_m,\qquad |r_m|<1.
$$
Thus $g(p)=1/p$ and $h(d)=1/\varphi(d)$ on $D$. The eligible squarefree $d\le z$ are exactly the elements of $D$, so $G(z)=G_q(z)$. Sum the error over the at most $\lfloor z\rfloor^2$ ordered pairs in Theorem 1, spending $|\lambda_d|\le1$. Every prime in the class above $z$ is counted by the sifted sum, and at most $\lfloor z\rfloor$ more primes are at or below $z$. Lemma 2 gives the last inequality. $\square$

For $q=1$ the weights specialize explicitly to
$$
\lambda_d=\mu(d)\frac{d}{\varphi(d)G_1(z)}
       \sum_{\substack{m\le z/d\\(m,d)=1}}\frac{\mu(m)^2}{\varphi(m)}
       \qquad(d\le z,\ d\text{ squarefree}).
$$
At $z=3$, $G_1(3)=1+1+1/2=5/2$, and this gives $\lambda_2=-4/5$ and $\lambda_3=-3/5$ as in the first example. The optimum is for the main quadratic form. The interval discrepancy is controlled separately by the remainder bound.

## Brun–Titchmarsh and the interval constant

**Corollary 3 (uniform asymptotic upper bound).** For $u\ge0$, $y>q\ge1$ and $(a,q)=1$, as $Y=y/q\to\infty$,
$$
\Pi(u,y;q,a)\le
 \left(2+O\left(\frac{\log\log Y}{\log Y}\right)\right)
 \frac{y}{\varphi(q)\log Y},
$$
with an absolute implied constant. In particular, for $q<x$ and $(a,q)=1$,
$$
\pi(x;q,a)\le (2+o(1))\frac{x}{\varphi(q)\log(x/q)}
 \qquad(x/q\to\infty).
$$

*Proof.* Put $L=\log Y$. When $L\ge8$, take $z=\sqrt Y/L>1$. Divide the upper bound in Theorem 2 by $y/(\varphi(q)L)$. Since $\varphi(q)\le q$, the resulting factor is at most
$$
\frac{2}{1-2\log L/L}+\frac1L+\frac1{\sqrt Y}.
$$
Here $\log z=L/2-\log L$, the term $1/L$ comes from $z^2$, and $1/\sqrt Y$ comes from $z$. The excess of the first term over $2$ is $(4\log L/L)/(1-2\log L/L)$. This gives the stated uniform error. The exact finite bound of Theorem 2 also applies for $1<Y<e^8$, where one can use the count at most $Y+1$ from the progression itself. Taking $u=0$ and $y=x$ gives the second display, and $q=1$ gives the all-primes estimate. $\square$

**Corollary 4 (an absolute constant in the archive range).** There is an absolute real $C>0$ such that, for all integers $q\ge1$, all reduced classes $a$, and all real $u\ge0$, $y\ge2q$,
$$
\Pi(u,y;q,a)\le C\,\frac{y}{\varphi(q)\log(y/q)}.
$$

*Proof.* With $Y=y/q\ge2$, set $z=Y^{1/4}$ in Theorem 2. The main term becomes $4y/(\varphi(q)\log Y)$. The two errors sum to at most $2\sqrt Y$. Since $\log Y=\int_1^Y dt/t \le \int_1^Y dt/\sqrt t \le2\sqrt Y$, their sum is at most $4Y/\log Y\le4y/(\varphi(q)\log Y)$. Hence $C=8$ works. The uniform interval form is what permits an arbitrary $u$. The estimate at $u=0$ by itself cannot bound a difference of two prime counts by subtracting their upper bounds. $\square$

## Remarks and archive correspondence

**The exact A2 statement.** A single $C\in\mathbb R$ with $C>0$ precedes the quantifiers $\forall(q,a:\mathbb N)\ \forall(x,y:\mathbb R)$. The hypotheses are $1\le q$, $(a,q)=1$, $0\le x$ and $2q\le y$. The conclusion bounds the real cast of the cardinality of `primesIoc x (x + y)` filtered by $p\equiv a\pmod q$, by $Cy/(\varphi(q)\log(y/q))$. In this range the natural floors in `primesIoc` encode exactly $x<p\le x+y$. Thus $x=u$ in Corollary 4 and $y$ keeps its role as length. The left endpoint may be zero and the length may be exactly $2q$.

The body `GlobalTheory.Lin.brun_titchmarsh_const` takes $C=48$. It counts the primes above $Q=\lfloor\sqrt{\lfloor y/q\rfloor}\rfloor+1$ with the one-forbidden-class arithmetic large-sieve inequality and adds at most $Q$ small primes. The large-prime bound contributes $40$ to the constant after changing from $\log Q$ to $\log(y/q)$. The small-prime bound contributes $8$. The wrapper `GlobalTheory.T.brunTitchmarsh_exists_const` forwards this existential result. Corollary 4 supplies the same quantified statement with an independent classical proof. [A2 declarations and line references](../sources/SOURCES.md#ch04-selberg-brun-titchmarsh-sources)

**The direct consumer.** In `GlobalTheory.PrimeMeanValue.prime_mean_value`, the wrapper supplies a witness $B$ passed to `window`. The latter groups primes by their class modulo $q$ after character orthogonality. A window $(x,xe^{1/T}]$ is contained in $(x,x+2x/T]$ for $T\ge1$. For a nonempty window and a prime $n$ in it with $n>N\ge(2qT)^2$, one has $n\le3x$, $(n,q)=1$ and $2x/T\ge2q$. The call counts the class of $n$ in the enlarged window. The inequalities $x<n$ and $n\le(2x/(Tq))^2$ then bound $\varphi(q)$ times its cardinality by $4Bn/(T\log n)$. The proof uses this local squared-sum bound inside the integral furnished by Gallagher's lemma. These are source-level edges in `GlobalInterpolation`. P13's candidate lower bound is the relative progression estimate described in §4.9. [A2 call sites](../sources/SOURCES.md#ch04-selberg-brun-titchmarsh-sources)

**The constant $2$ from the large-sieve route.** The analytic large-sieve companion develops the additive and Farey-point estimates. Applying the Montgomery–Vaughan local-spacing refinement of that analytic principle gives an arithmetic sieve with a sharper treatment of the errors. Their Theorem 2 gives
$$
\Pi(u,y;q,a)<\frac{2y}{\varphi(q)\log(y/q)}
 \qquad(u\ge0,\ y>q,\ (a,q)=1).
$$
The original statement has $u>0$. For $u=0$, take a sufficiently small positive left endpoint and keep the length $y$ fixed, so the integer points are unchanged. This comparison uses the local-spacing inequality and arithmetic estimate of the original paper in addition to the ingredients of the companion. The companion's displayed global spacing bounds alone do not supply this refinement. [Analytic large-sieve companion](04-analytic-large-sieve.md#large-sieve-theorem) · [Montgomery–Vaughan (1973), Theorems 1–2, pp. 119–121](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=3)
