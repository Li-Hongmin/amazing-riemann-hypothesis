<a id="bombieri-vinogradov"></a>

# The Bombieri–Vinogradov theorem

This companion to Chapter 4 proves the Bombieri–Vinogradov theorem: primes are equidistributed in progressions to moduli up to almost $x^{1/2}$, on average over the modulus. It is the mean-value counterpart of the single-modulus estimates in Chapter 4. Three earlier pages supply the inputs, and nothing proved there is proved again here.

- The multiplicative large sieve is [Theorem 12 of the large-sieve companion](04-analytic-large-sieve.md#the-multiplicative-large-sieve). That page derives it from the additive large sieve through Gauss sums of primitive characters.
- The bound $\sqrt q\log q$ for interval sums of a primitive character is [Theorem 1 of the Pólya–Vinogradov companion](04-polya-vinogradov.md#the-theorem-for-primitive-characters).
- The Siegel–Walfisz theorem, with its relative normalization, is the theorem of [§4.10.27](04-auxiliary-prime-pairs-and-host-fields.md#p13-siegel-relative-pnt). It rests on Siegel's lower bound from [§4.10.25](04-auxiliary-prime-pairs-and-host-fields.md#41025-the-siegel-lower-bound-from-biquadratic-product-series).

The new material is Vaughan's identity, a large sieve inequality for bilinear forms cut off by the hyperbolic condition $mn\le y$, and the assembly of the theorem. The classical proofs are written out for this book [Expository]. The final teaching section follows the pinned archive’s separate thin-set estimates to their direct consumers.

## Motivation: the generalized Riemann hypothesis on average

Write $\psi(y;q,a)=\sum_{n\le y,\ n\equiv a\bmod q}\Lambda(n)$. For one modulus $q$ and a reduced class $a$, the prime number theorem in progressions says $\psi(y;q,a)\sim y/\varphi(q)$. How large may $q$ be compared with $y$? The [Siegel–Walfisz theorem](04-auxiliary-prime-pairs-and-host-fields.md#p13-siegel-relative-pnt) allows $q\le(\log y)^A$ for each fixed $A$, with an error that saves every power of $\log y$. The generalized Riemann hypothesis would give the error $O(y^{1/2}(\log y)^2)$ for each $q\le y^{1/2}$, and Tao states this comparison explicitly [TaoLargeSieve2015, §3]. Summed over $q\le Q$, that is $O(Qy^{1/2}(\log y)^2)$, which is $o(y)$ as long as $Q\le y^{1/2}(\log y)^{-3}$.

The Bombieri–Vinogradov theorem proves this consequence of the generalized Riemann hypothesis unconditionally for the sum over $q$, up to three more powers of the logarithm. Individual moduli may still behave badly. What is excluded is that many moduli do.

The proof has three parts.

1. The error for one modulus is a sum over characters. After reduction to primitive characters, the sum over $q\le Q$ becomes a sum over primitive characters of conductor at most $Q$, weighted by $1/\varphi(q)$.
2. Characters of conductor at most a power of $\log x$ are handled one at a time by Siegel–Walfisz.
3. For larger conductors, Vaughan's identity writes $\Lambda$ as a short sum, two sums whose inner variable runs over a long interval ("Type I"), and a bilinear sum with both variables long ("Type II"). Pólya–Vinogradov bounds the first kind and the multiplicative large sieve the second. The weight $1/\varphi(q)\approx1/q$ then pays for the factor $Q^2$ in the large sieve.

## Examples

**Example 1 (Vaughan's identity at $x=10^4$).** Take $U=V=10=x^{1/4}$. Lemma 2 below writes $\Lambda=a_1+a_2+a_3+a_4$ with
$$
a_1(n)=\Lambda(n)\mathbf 1_{n\le 10},\qquad a_2(n)=\sum_{\substack{d\mid n\\ d\le10}}\mu(d)\log\frac nd,\qquad a_3(n)=-\sum_{\substack{r\mid n\\ r\le100}}c(r),\qquad a_4(n)=\sum_{\substack{mk=n\\ m>10,\ k>10}}\Lambda(m)\varepsilon(k),
$$
where $c(r)=\sum_{dm=r,\ d\le10,\ m\le10}\mu(d)\Lambda(m)$ and $\varepsilon(k)=\sum_{d\mid k,\ d>10}\mu(d)$. Every value is an integer combination of the numbers $\log p$. The run's `verify.py` checks the identity coefficient by coefficient, exactly, for every $n\le10^4$. It also records the size of each piece.

| Piece | Range of the variables | Pairs with nonzero weight | $S_i(10^4)=\sum_{n\le 10^4}a_i(n)$ |
| --- | --- | --- | --- |
| $S_1$ | $n\le10$ | $7$ prime powers | $7.8320$ |
| $S_2$ (Type I) | $d\le10$, $k\le10^4/d$ | $24427$ | $15263.0883$ |
| $S_3$, part $r\le10$ (Type I) | $r\le10$, $k\le10^4/r$ | $14427$ | together with the next row: $-1537.4452$ |
| $S_3$, part $10<r\le100$ (Type II) | $10<r\le100$, $k\le10^4/r$ | $6197$ | |
| $S_4$ (Type II) | $10<m\le1000$, $10<k\le1000$ | $4364$ | $-3720.0784$ |

The function $c$ is nonzero at $26$ values of $r$, six of them at most $10$. The four sums add up to $\psi(10^4)=10013.3967$. The largest piece, $S_2$, is about $1.5$ times the total. The identity does not produce small pieces; it produces pieces with structure. In $S_2$ and in the first part of $S_3$ the inner variable $k$ runs over a full interval with smooth weights $\log k$ or $1$, so a character sum over $k$ is controlled by Pólya–Vinogradov. In the Type II pieces both variables exceed $10$, and that is where the large sieve applies.

**Example 2 (why $Q$ stops at $x^{1/2}$).** Let $E(x,q)=\max_{(a,q)=1}\lvert\psi(x;q,a)-x/\varphi(q)\rvert$. A residue class $a\bmod q$ contains at most $x/q+1$ integers up to $x$, each with $\Lambda(n)\le\log x$. Hence
$$
E(x,q)\le\Bigl(\frac xq+1\Bigr)\log x+\frac x{\varphi(q)},\qquad \sum_{q\le Q}E(x,q)\le x(1+\log Q)\log x+Q\log x+ex(1+\log Q)
$$
by Lemma 1(b) below. This trivial bound is $O(x(\log x)^2)$ for every $Q\le x$. The Bombieri–Vinogradov bound $x^{1/2}Q(\log x)^5$ is smaller only when $Q<x^{1/2}(\log x)^{-3}$. At $Q=x^{1/2}$ it is $x(\log x)^5$, which says nothing. The obstruction sits in the proof: the large sieve costs $Q^2$, and after division by $q\asymp Q$ the cost $Q x^{1/2}$ remains.

The full range $Q=x$ is not just out of reach; the corresponding statement is false. For $x/2<q\le x$ with $q\ge3$, choose a prime $p$ with $q/2<p<q$ (Bertrand). Then $p\nmid q$, so $(p,q)=1$, and $\psi(x;q,p)\ge\log p\ge\log(x/4)$. Since $x/\varphi(q)\le 2q/\varphi(q)$ there, Lemma 1(b) gives
$$
\sum_{q\le x}E(x,q)\ \ge\ \sum_{x/2<q\le x}\Bigl(\log\frac x4-\frac x{\varphi(q)}\Bigr)\ \ge\ \Bigl(\frac x2-1\Bigr)\log\frac x4-2ex .
$$
The right side is positive for $x\ge3\cdot10^5$ and is asymptotic to $\tfrac12x\log x$. So no bound $o(x\log x)$ holds at $Q=x$. At $x=10^4$, `verify.py` computes the values below. They use the endpoint $y=x$ only, which is a lower bound for the quantity in the theorem.

| $Q$ | $\sum_{q\le Q}E(10^4,q)$ | $x^{1/2}Q(\log x)^5$ |
| --- | --- | --- |
| $10$ | $263.5$ | $6.6\cdot10^7$ |
| $100=x^{1/2}$ | $4087.3$ | $6.6\cdot10^8$ |
| $1000$ | $31582.4$ | $6.6\cdot10^9$ |
| $10^4=x$ | $148999.5$ | $6.6\cdot10^{10}$ |

The moduli $5000<q\le10^4$ alone contribute $52264\approx0.57\,x\log x$. The theorem is an asymptotic statement. At $x=10^4$ the actual sums are far below its bound, and $(\log x)^5\approx6.6\cdot10^4$ dwarfs $x^{1/2}=100$.

**Example 3 (what an exceptional zero would do).** This is a model calculation with a hypothetical zero, not a claim about actual zeros. Suppose a primitive real character $\chi_1$ modulo $q_1$ had a real zero $\beta$, and that for every $q$ divisible by $q_1$ the classical main term $\bigl(y-\chi_1(a)y^\beta/\beta\bigr)/\varphi(q)$ described $\psi(y;q,a)$ up to an error $R(y;q,a)$. Then each such $q$ has a reduced class $a$ with $\chi_1(a)=1$, namely $a=1$, so $E(x,q)\ge x^\beta/(\beta\varphi(q))-\lvert R(x;q,1)\rvert$. Since $\varphi(kq_1)\le kq_1$,
$$
\sum_{\substack{q\le Q\\ q_1\mid q}}\frac{x^\beta}{\beta\varphi(q)}\ \ge\ \frac{x^\beta}{q_1}\sum_{k\le Q/q_1}\frac1k\ \ge\ \frac{x^\beta\log(Q/q_1)}{q_1}.
$$
Take $q_1=(\log x)^3$ and $Q=x^{1/2}(\log x)^{-9}$, the range in which Theorem 7 with $A=9$ asserts the bound $O(x(\log x)^{-4})$. Place the zero at the Landau–Page distance $1-\beta=1/(q_1^{1/2}(\log q_1)^2)$ with constant $1$. Then $(1-\beta)\log x=(\log x)^{-1/2}/(9(\log\log x)^2)$ tends to $0$, so $x^\beta\sim x$, and the displayed lower bound is about $\tfrac12x(\log x)^{-2}$. Its ratio to $x(\log x)^{-4}$ grows like $\tfrac12(\log x)^2$, so no fixed constant absorbs it. `verify.py` evaluates both sides in logarithmic scale: at $\log x=10^4,10^6,10^8$ the ratio is $e^{17.7}$, $e^{26.9}$ and $e^{36.1}$. A sequence of such zeros, one at each scale, would contradict Theorem 7. Landau–Page alone does not exclude this situation. Siegel's bound $1-\beta\ge c(\epsilon)q_1^{-\epsilon}$ does: it gives $(1-\beta)\log x\ge c(\epsilon)(\log x)^{1-3\epsilon}$, so $x^{\beta-1}$ beats every power of $\log x$. This is the only place where the proof below needs Siegel's theorem, and it is the source of the ineffective constants.

## Definitions and notation

Throughout, $x\ge2$, $\Lambda$ is the von Mangoldt function and $\psi(z)=\sum_{n\le z}\Lambda(n)$. Characters are extended by zero off the units. For a character $\chi$ modulo $q$ put
$$
\psi(y,\chi)=\sum_{n\le y}\Lambda(n)\chi(n),\qquad \Psi(y,\chi)=\psi(y,\chi)-\delta(\chi)y,\qquad \Psi^{\max}(x,\chi)=\sup_{1\le y\le x}\lvert\Psi(y,\chi)\rvert,
$$
where $\delta(\chi)=1$ if $\chi$ is principal and $\delta(\chi)=0$ otherwise. For $q\ge1$ put
$$
E(y,q)=\max_{(a,q)=1}\Bigl\lvert\psi(y;q,a)-\frac y{\varphi(q)}\Bigr\rvert,\qquad E^{\max}(x,q)=\sup_{1\le y\le x}E(y,q).
$$
A character modulo $q$ is primitive if it is not induced from a proper divisor of $q$. Every character $\chi$ modulo $q$ is induced by a unique primitive character $\chi^\ast$ modulo a divisor $q^\ast\mid q$. The only primitive character modulo $1$ is the trivial one, and for $q\ge2$ every primitive character is nonprincipal. $\sum^{\ast}_{\chi\bmod q}$ is a sum over primitive characters modulo $q$, and there are at most $\varphi(q)$ of them. For an arithmetic function $f$ supported on a finite set, $\lVert f\rVert=(\sum\lvert f(n)\rvert^2)^{1/2}$. $\tau(n)$ is the number of divisors, $\tau_4(n)$ the number of ordered factorizations $n=n_1n_2n_3n_4$, and $\omega(n)$ the number of prime factors. Dirichlet convolution is written $f\ast g$, with $1$ the constant function, $L(n)=\log n$, and $\delta$ the identity ($\delta(1)=1$, $\delta(n)=0$ for $n>1$). For a set $I$, $f_{I}=f\mathbf 1_I$, so $\mu_{\le U}=\mu\mathbf 1_{[1,U]}$ and $\Lambda_{>V}=\Lambda\mathbf 1_{(V,\infty)}$.

## Lemmas

**Lemma 1 (elementary bounds) [Expository].**

- (a) $\psi(z)\le3z$ for all real $z\ge1$, and $\sum_{n\le z}\Lambda(n)^2\le 3z\log z$.
- (b) For $k,q\ge1$, $\varphi(kq)\ge\varphi(k)\varphi(q)$. For $z\ge1$, $\sum_{k\le z}1/\varphi(k)\le e(1+\log z)$ and $\sum_{q\le z}q/\varphi(q)\le ez$.
- (c) $\tau(n)^2\le\tau_4(n)$, and $\sum_{n\le z}\tau(n)^2\le z(1+\log z)^3$ for $z\ge1$.

*Proof.* (a) Let $\theta(z)=\sum_{p\le z}\log p$. We show $\theta(n)\le n\log4$ for integers $n\ge1$ by induction. The cases $n=1,2$ are clear, and for even $n>2$, $\theta(n)=\theta(n-1)$. If $n=2m+1$ with $m\ge1$, every prime in $(m+1,2m+1]$ divides $\binom{2m+1}{m}$. This binomial coefficient equals $\binom{2m+1}{m+1}$, and the two are terms of the expansion of $2^{2m+1}$, so $\binom{2m+1}m\le4^m$. Hence $\theta(2m+1)\le\theta(m+1)+m\log4\le(2m+1)\log4$. Now $\psi(z)=\sum_{k\ge1}\theta(z^{1/k})$, and only $k\le\log_2z$ contribute for $k\ge2$. So
$$
\psi(z)\le\log4\,\bigl(z+\sqrt z\log_2z\bigr)\le\log4\,(1+1.07)\,z\le3z,
$$
because $\log_2z/\sqrt z$ attains its maximum $2/(e\log2)<1.07$ at $z=e^2$. Finally $\sum_{n\le z}\Lambda(n)^2\le\log z\cdot\psi(z)$.

(b) Every prime factor of $kq$ divides $k$ or $q$, and each factor $1-1/p$ is at most $1$, so
$$
\varphi(kq)=kq\prod_{p\mid kq}\Bigl(1-\frac1p\Bigr)\ge k\prod_{p\mid k}\Bigl(1-\frac1p\Bigr)\cdot q\prod_{p\mid q}\Bigl(1-\frac1p\Bigr)=\varphi(k)\varphi(q).
$$
Both sides of $k/\varphi(k)=\sum_{d\mid k}\mu(d)^2/\varphi(d)$ are multiplicative and agree at prime powers, where both equal $1+1/(p-1)$. Exchanging the sums,
$$
\sum_{k\le z}\frac1{\varphi(k)}=\sum_{d\le z}\frac{\mu(d)^2}{d\varphi(d)}\sum_{m\le z/d}\frac1m\le(1+\log z)\prod_p\Bigl(1+\frac1{p(p-1)}\Bigr),
$$
and the product is at most $\exp\sum_{n\ge2}\frac1{n(n-1)}=e$. In the same way $\sum_{q\le z}q/\varphi(q)=\sum_{d\le z}\frac{\mu(d)^2}{\varphi(d)}\lfloor z/d\rfloor\le ez$.

(c) Both sides are multiplicative. At $p^e$ they are $(e+1)^2$ and $\binom{e+3}3$, and $6(e+1)\le(e+2)(e+3)$ for all $e\ge0$. For the sum, $\sum_{n\le z}\tau_j(n)=\sum_{d\le z}\tau_{j-1}(d)\lfloor z/d\rfloor\le z\sum_{d\le z}\tau_{j-1}(d)/d$. The last sum is at most $(\sum_{n\le z}1/n)^{j-1}\le(1+\log z)^{j-1}$, because expanding the power produces every ordered factorization of every $d\le z$ into $j-1$ factors. Take $j=4$. $\square$

`verify.py` checks (a) at every integer $z\le10^5$ (the largest ratio $\psi(z)/z$ there is $1.0388$), and (b) and (c) for $z\le10^4$.

**Lemma 2 (Vaughan's identity) [Expository].** Let $U,V\ge1$. Then
$$
\Lambda=\Lambda_{\le V}+\mu_{\le U}\ast L-\mu_{\le U}\ast\Lambda_{\le V}\ast1+\Lambda_{>V}\ast\varepsilon,\qquad \varepsilon=\mu_{>U}\ast1 .
$$
The four terms have the following ranges and sizes.

1. $\Lambda_{\le V}$ is supported on $n\le V$.
2. $(\mu_{\le U}\ast L)(n)=\sum_{d\mid n,\ d\le U}\mu(d)\log(n/d)$, a sum over $d\le U$ in which the cofactor $k=n/d$ carries the weight $\log k$.
3. $\mu_{\le U}\ast\Lambda_{\le V}\ast1=c\ast1$, where $c=\mu_{\le U}\ast\Lambda_{\le V}$ is supported on $r\le UV$ and satisfies $\lvert c(r)\rvert\le\log r$.
4. $\varepsilon(k)=\sum_{d\mid k,\ d>U}\mu(d)$ vanishes for $k\le U$ and satisfies $\lvert\varepsilon(k)\rvert\le\tau(k)$. Hence $(\Lambda_{>V}\ast\varepsilon)(n)=\sum_{mk=n,\ m>V,\ k>U}\Lambda(m)\varepsilon(k)$.

*Proof.* We use $\mu\ast1=\delta$ and $\Lambda\ast1=L$. The first gives $\mu_{\le U}\ast1+\mu_{>U}\ast1=\delta$, so
$$
\Lambda_{>V}=\Lambda_{>V}\ast\mu_{\le U}\ast1+\Lambda_{>V}\ast\varepsilon .
$$
By the second, $\Lambda_{>V}\ast1=L-\Lambda_{\le V}\ast1$, so $\Lambda_{>V}\ast\mu_{\le U}\ast1=\mu_{\le U}\ast L-\mu_{\le U}\ast\Lambda_{\le V}\ast1$. Add $\Lambda_{\le V}$ to both sides. For the ranges: $c(r)$ vanishes unless $r=dm$ with $d\le U$ and $m\le V$, and $\lvert c(r)\rvert\le\sum_{m\mid r}\Lambda(m)=\log r$. If $1<k\le U$, all divisors of $k$ are at most $U$, so $\varepsilon(k)=-\sum_{d\mid k}\mu(d)=0$; and $\varepsilon(1)=0$. In general $\lvert\varepsilon(k)\rvert$ is at most the number of divisors of $k$. $\square$

This is the decomposition of [Vaughan1977]. Tao states it in the same convolution form [TaoLargeSieve2015, Lemma 18, (32)] and uses $U=V=x^{1/5}$; we use $U=V=x^{1/4}$.

**Twisting.** A Dirichlet character is completely multiplicative, so $(f\ast g)\chi=(f\chi)\ast(g\chi)$. Applying Lemma 2 and summing over $n\le y$ gives, for every character $\chi$ and every $y\ge1$,
$$
\psi(y,\chi)=S_1+S_2+S_3+S_4,
$$
$$
S_1=\sum_{n\le\min(y,V)}\Lambda(n)\chi(n),\qquad S_2=\sum_{d\le U}\mu(d)\chi(d)\sum_{k\le y/d}\chi(k)\log k,
$$
$$
S_3=-\sum_{r\le UV}c(r)\chi(r)\sum_{k\le y/r}\chi(k),\qquad S_4=\sum_{\substack{mk\le y\\ m>V,\ k>U}}\Lambda(m)\varepsilon(k)\chi(m)\chi(k).
$$
We split $S_3=S_3'+S_3''$ according to $r\le U$ or $U<r\le UV$. The pieces $S_2$ and $S_3'$ are Type I sums: the outer variable is at most $U$, and the inner sum runs over a complete interval with weight $\log k$ or $1$. The pieces $S_3''$ and $S_4$ are Type II sums, in which both variables are long.

**Lemma 3 (Type I sums) [Expository].** Let $\chi$ be primitive modulo $q\ge3$, let $U=V\ge1$ and $y\ge1$. Then
$$
\lvert S_2\rvert\le2U\sqrt q\log q\,\log y,\qquad \lvert S_3'\rvert\le U\log U\sqrt q\log q .
$$

*Proof.* Put $A(t)=\sum_{k\le t}\chi(k)$. By [Theorem 1 of the Pólya–Vinogradov companion](04-polya-vinogradov.md#the-theorem-for-primitive-characters), $\lvert A(t)\rvert\le\sqrt q\log q$ for all $t$. Partial summation gives, for $z\ge1$,
$$
\sum_{k\le z}\chi(k)\log k=A(z)\log z-\int_1^z\frac{A(t)}t\,dt,
$$
which is at most $2\sqrt q\log q\log z$ in absolute value. Use this with $z=y/d\le y$ and sum over the at most $U$ values $d\le U$ to get the bound for $S_2$; terms with $y/d<1$ vanish. For $S_3'$, use $\lvert A(y/r)\rvert\le\sqrt q\log q$ and $\lvert c(r)\rvert\le\log r\le\log U$ for $r\le U$. $\square$

The next lemma removes the condition $mn\le y$ from a bilinear form. It is the vertical-line form of the truncated Perron formula. On the line $\Re s=0$ the kernel $y^s/s$ is not integrable, and the symmetric combination $\sin(\gamma t)/t$ with $\gamma=\log y$ replaces it. [§4.8.7](04-auxiliary-prime-pairs-and-host-fields.md#487-mellin-inversion-and-the-finite-rectangle) proves the Mellin inversion on a line $\Re s=c>1$ with a different kernel, so we give the short proof here.

**Lemma 4 (truncated discontinuous integral) [Expository].** Let $\gamma>0$, $\lambda\ge0$ with $\lambda\ne\gamma$, and $T>0$. Then
$$
\Bigl\lvert\mathbf 1_{\lambda<\gamma}-\frac1\pi\int_{-T}^{T}\frac{\sin\gamma t}t\,e^{i\lambda t}\,dt\Bigr\rvert\le\frac4{\pi T\lvert\gamma-\lambda\rvert}.
$$
If moreover $\gamma T\ge1$, then $\int_{-T}^T\lvert\sin(\gamma t)/t\rvert\,dt\le2+2\log(\gamma T)$.

*Proof.* The function $t\mapsto\sin(\gamma t)\sin(\lambda t)/t$ is odd, so only $\cos(\lambda t)$ contributes, and
$$
\frac1\pi\int_{-T}^{T}\frac{\sin\gamma t}t\,e^{i\lambda t}\,dt=\frac1\pi\int_0^T\frac{\sin((\gamma+\lambda)t)+\sin((\gamma-\lambda)t)}t\,dt .
$$
For real $c\ne0$, Dirichlet's integral gives $\int_0^\infty\sin(ct)\,dt/t=\frac\pi2\operatorname{sgn}c$. Integration by parts gives $\lvert\int_T^\infty\sin(ct)\,dt/t\rvert\le2/(\lvert c\rvert T)$, since $\int_T^R\frac{\sin ct}t\,dt=\bigl[-\frac{\cos ct}{ct}\bigr]_T^R-\int_T^R\frac{\cos ct}{ct^2}\,dt$. The limit $T\to\infty$ of the right side is $\frac12(\operatorname{sgn}(\gamma+\lambda)+\operatorname{sgn}(\gamma-\lambda))=\mathbf 1_{\lambda<\gamma}$. The truncation error is at most $\frac2\pi\bigl(\frac1{(\gamma+\lambda)T}+\frac1{\lvert\gamma-\lambda\rvert T}\bigr)\le\frac4{\pi T\lvert\gamma-\lambda\rvert}$, since $\gamma+\lambda\ge\lvert\gamma-\lambda\rvert$. For the last claim, $\lvert\sin(\gamma t)/t\rvert\le\min(\gamma,1/\lvert t\rvert)$, and $\int_0^{1/\gamma}\gamma\,dt+\int_{1/\gamma}^T dt/t=1+\log(\gamma T)$. $\square$

**The multiplicative large sieve, as used.** [Theorem 12 of the large-sieve companion](04-analytic-large-sieve.md#the-multiplicative-large-sieve) states that for real $Q\ge1$ and complex $a_n$ supported on an interval $M<n\le M+N$,
$$
\sum_{q\le Q}\frac q{\varphi(q)}\sum^{\ast}_{\chi\bmod q}\Bigl\lvert\sum_na_n\chi(n)\Bigr\rvert^2\le\bigl(\pi(N-1)+Q^2\bigr)\sum_n\lvert a_n\rvert^2 .
$$
That page proves it as follows. The additive large sieve at the $Q^{-2}$-separated Farey points $a/q$ is combined with Gallagher's reduction ([Proposition 11 there](04-analytic-large-sieve.md#large-sieve-gallagher-reduction)), which expands $\chi(n)$ through the Gauss sum of $\overline\chi$ and uses $\lvert\tau(\overline\chi)\rvert^2=q$ for primitive $\chi$. Nothing here depends on its proof. Two features matter below. Only primitive characters appear, which is why the proof of Theorem 7 first passes to primitive characters. And the bound depends on the coefficients only through $\lVert a\rVert$, so it applies equally to $a_n n^{it}$ for every real $t$.

**Lemma 5 (bilinear forms with the hyperbolic cutoff) [Expository].** Let $x\ge2$, $Q\ge1$, $M\ge1$, $N'\ge1$ with $MN'\le x^2$. Let $a_m$ be supported on integers $M<m\le2M$ and $b_n$ on integers $1\le n\le N'$. Then
$$
\sum_{q\le Q}\frac q{\varphi(q)}\sum^{\ast}_{\chi\bmod q}\ \sup_{1\le y\le x}\Bigl\lvert\sum_{mn\le y}a_mb_n\chi(mn)\Bigr\rvert\ \le\ 14\log x\,\bigl(\pi M+Q^2\bigr)^{1/2}\bigl(\pi N'+Q^2\bigr)^{1/2}\lVert a\rVert\,\lVert b\rVert .
$$

*Proof.* Fix $q$ and a primitive $\chi$, and write $F(y)$ for the inner sum. $F$ is constant on each interval $[j,j+1)$, so the supremum over $1\le y\le x$ is a maximum over the half-integers $y=j+\frac12$ with $1\le j\le x$. Fix such a $y$ and put $\gamma=\log y$, $T=x^2$. For every integer $n'\ge1$ we have $\lvert\log(y/n')\rvert\ge1/(4x)$. If $n'\le y-\frac12$, then $\log(y/n')\ge\log\frac y{y-1/2}\ge\frac1{2y}$. If $n'\ge y+\frac12$, then $\log(n'/y)\ge\log(1+\frac1{2y})\ge\frac1{2y+1}$. In both cases the bound is at least $1/(4x)$, since $y\le x+\frac12$ and $x\ge2$. Lemma 4 with $\lambda=\log(mn)$ therefore gives
$$
F(y)=\frac1\pi\int_{-T}^{T}\frac{\sin\gamma t}t\,\mathcal A(\chi,t)\,\mathcal B(\chi,t)\,dt+\rho,\qquad \mathcal A(\chi,t)=\sum_ma_m\chi(m)m^{it},\quad \mathcal B(\chi,t)=\sum_nb_n\chi(n)n^{it},
$$
with $\lvert\rho\rvert\le\frac{16x}{\pi T}\sum_m\lvert a_m\rvert\sum_n\lvert b_n\rvert$. Since $\lvert\sin(\gamma t)/t\rvert\le K(t):=\min(\log(x+\frac12),1/\lvert t\rvert)$ for every admissible $y$,
$$
\sup_{1\le y\le x}\lvert F(y)\rvert\le\frac1\pi\int_{-T}^{T}K(t)\,\lvert\mathcal A(\chi,t)\rvert\,\lvert\mathcal B(\chi,t)\rvert\,dt+\frac{16}{\pi x}\sum_m\lvert a_m\rvert\sum_n\lvert b_n\rvert .
$$
Multiply by $q/\varphi(q)$ and sum over $q\le Q$ and primitive $\chi$. Inside the integral apply Cauchy–Schwarz to the sum over $(q,\chi)$, and then the multiplicative large sieve to the coefficients $a_mm^{it}$ and $b_nn^{it}$. The integers $M<m\le2M$ form an interval of length $N_0\le M+1$, and those in $[1,N']$ an interval of length at most $N'$. This gives
$$
\sum_{q\le Q}\frac q{\varphi(q)}\sum^{\ast}_\chi\lvert\mathcal A(\chi,t)\rvert\lvert\mathcal B(\chi,t)\rvert\le(\pi M+Q^2)^{1/2}(\pi N'+Q^2)^{1/2}\lVert a\rVert\lVert b\rVert
$$
for every $t$. Lemma 4, with $\log(x+\frac12)$ in place of $\gamma$, gives $\int_{-T}^TK\le2+2\log(x^2\log(x+\frac12))\le2+6\log x\le9\log x$, using $\log(x+\frac12)\le x$ and $x\ge2$. For the remainder, the number of pairs $(q,\chi)$ weighted by $q/\varphi(q)$ is at most $\sum_{q\le Q}q\le Q^2$. Cauchy–Schwarz gives $\sum\lvert a_m\rvert\le(2M)^{1/2}\lVert a\rVert$ and $\sum\lvert b_n\rvert\le N'^{1/2}\lVert b\rVert$, and $(MN')^{1/2}\le x$. The remainders therefore add up to at most $\frac{16\sqrt2}\pi Q^2\lVert a\rVert\lVert b\rVert\le\frac{7.3}{\log2}\log x\,Q^2\lVert a\rVert\lVert b\rVert$. Since $Q^2\le(\pi M+Q^2)^{1/2}(\pi N'+Q^2)^{1/2}$ and $\frac9\pi+\frac{7.3}{\log2}<14$, the lemma follows. $\square$

## The key mean-value estimate

**Proposition 6 [Expository].** There is an absolute constant $C_0$ such that for $x\ge64$ and $1\le Q\le x$,
$$
\sum_{2\le q\le Q}\frac q{\varphi(q)}\sum^{\ast}_{\chi\bmod q}\Psi^{\max}(x,\chi)\ \le\ C_0(\log x)^4\bigl(x+Qx^{7/8}+Q^2x^{1/2}+Q^{5/2}x^{1/4}\bigr).
$$

*Proof.* For $q\ge2$ a primitive $\chi$ is nonprincipal, so $\Psi^{\max}(x,\chi)=\sup_{1\le y\le x}\lvert\psi(y,\chi)\rvert$. Take $U=V=x^{1/4}\ge2$ in Lemma 2 and bound the supremum of each piece separately. We write $\mathcal W$ for the weighted sum $\sum_{2\le q\le Q}\frac q{\varphi(q)}\sum^{\ast}_\chi$. Since there are at most $\varphi(q)$ primitive characters modulo $q$, $\mathcal W$ of a bound $B_q$ depending only on $q$ is at most $\sum_{q\le Q}qB_q$.

*The piece $S_1$.* $\lvert S_1\rvert\le\psi(V)\le3x^{1/4}$ by Lemma 1(a). Its contribution is at most $3x^{1/4}Q^2$.

*Type I.* By Lemma 3 with $\log U\le\log x$ and $\log y\le\log x$, $\lvert S_2\rvert+\lvert S_3'\rvert\le3x^{1/4}\sqrt q\log q\log x$. Primitive characters modulo $q\ge2$ exist only for $q\ge3$, so Lemma 3 applies. With $\log q\le\log x$, the contribution is at most
$$
\sum_{q\le Q}q\cdot3x^{1/4}q^{1/2}(\log x)^2\le3Q^{5/2}x^{1/4}(\log x)^2 .
$$

*Type II, the piece $S_3''$.* Split $U<r\le UV$ into the blocks $M<r\le2M$ with $M=2^jU$, $0\le j<J$, where $J$ is the least integer with $2^JU\ge UV$. Then $J\le\frac{\log x}{4\log2}+1\le\log x$. In each block put $a_r=-c(r)\mathbf 1_{U<r\le UV}$ and $b_k=1$ for $1\le k\le x/M$. Every pair $(r,k)$ with $rk\le y\le x$ and $r>M$ has $k<x/M$, so the block's part of $S_3''$ equals $\sum_{rk\le y}a_rb_k\chi(rk)$, and $M\cdot x/M=x\le x^2$. Lemma 2 gives $\lvert c(r)\rvert\le\log r\le\log x$, so $\lVert a\rVert^2\le2M(\log x)^2$; also $\lVert b\rVert^2\le x/M$. Using $\sqrt{u+v}\le\sqrt u+\sqrt v$,
$$
(\pi M+Q^2)^{1/2}(\pi x/M+Q^2)^{1/2}\le\pi x^{1/2}+\sqrt\pi\,Q\bigl(M^{1/2}+x^{1/2}M^{-1/2}\bigr)+Q^2 .\tag{$\dagger$}
$$
Lemma 5 bounds the block by $14\sqrt2(\log x)^2\bigl(\pi x+\sqrt\pi Qx^{1/2}M^{1/2}+\sqrt\pi QxM^{-1/2}+Q^2x^{1/2}\bigr)$. Over the blocks, $\sum_jM^{1/2}\le3.5(UV)^{1/2}=3.5x^{1/4}$ and $\sum_jM^{-1/2}\le3.5U^{-1/2}=3.5x^{-1/8}$ (geometric series with ratio $\sqrt2$). There are at most $\log x$ blocks, so the contribution of $S_3''$ is at most
$$
14\sqrt2\,(\log x)^3\bigl(\pi x+Q^2x^{1/2}\bigr)+14\sqrt2\cdot3.5\sqrt\pi\,(\log x)^2\bigl(Qx^{3/4}+Qx^{7/8}\bigr).
$$

*Type II, the piece $S_4$.* Since $k>U$ and $mk\le x$, only $V<m<x/U$ occur. Split into the blocks $M<m\le2M$ with $M=2^iV$, $0\le i<I$, where $I$ is the least integer with $2^IV\ge x/U$. Then $I\le\frac{\log x}{2\log2}+1\le\log x$, since $x\ge64$. In each block put $a_m=\Lambda(m)\mathbf 1_{V<m<x/U}$ and $b_k=\varepsilon(k)\mathbf 1_{U<k\le x/M}$. As before, the block's part of $S_4$ equals $\sum_{mk\le y}a_mb_k\chi(mk)$. Lemma 1(a) gives $\lVert a\rVert^2\le\sum_{m\le2M}\Lambda(m)^2\le6M\log x$, since $2M\le2x/U\le x$. Lemma 2 and Lemma 1(c) give $\lVert b\rVert^2\le\sum_{k\le x/M}\tau(k)^2\le(x/M)(1+\log x)^3\le2.6(x/M)(\log x)^3$, since $1+\log x\le1.37\log x$ for $x\ge64$. Hence $\lVert a\rVert\lVert b\rVert\le4x^{1/2}(\log x)^2$. By Lemma 5 and $(\dagger)$, the block is at most $56(\log x)^3\bigl(\pi x+\sqrt\pi Qx^{1/2}M^{1/2}+\sqrt\pi QxM^{-1/2}+Q^2x^{1/2}\bigr)$. Over the blocks, $\sum_iM^{1/2}\le3.5(x/U)^{1/2}=3.5x^{3/8}$ and $\sum_iM^{-1/2}\le3.5V^{-1/2}=3.5x^{-1/8}$. The contribution of $S_4$ is at most
$$
56(\log x)^4\bigl(\pi x+Q^2x^{1/2}\bigr)+56\cdot7\sqrt\pi\,(\log x)^3Qx^{7/8}.
$$

*Total.* For each $y\le x$ we have $\lvert\psi(y,\chi)\rvert\le\lvert S_1\rvert+\lvert S_2\rvert+\lvert S_3'\rvert+\lvert S_3''\rvert+\lvert S_4\rvert$. The supremum over $y$ of the sum is at most the sum of the suprema, and each was bounded above. Collect terms, using $x^{1/4}Q^2\le x^{1/2}Q^2$, $Qx^{3/4}\le Qx^{7/8}$ and $\log x\ge1$. $\square$

The proof shows where each term comes from. The term $x$ is the diagonal of the large sieve. The term $Q^2x^{1/2}$ is its $Q^2$ factor. The term $Qx^{7/8}$ comes from the unbalanced Type II blocks, where one variable is as short as $x^{1/4}$. The term $Q^{5/2}x^{1/4}$ comes from Pólya–Vinogradov in the Type I sums. Other choices of $U$ and $V$ move these exponents. We need only $Qx^{7/8}$ and $Q^{5/2}x^{1/4}$ to be smaller than $Q^2x^{1/2}$ once divided by $Q$, for $Q$ near $x^{1/2}$.

## The theorem

**Theorem 7 (Bombieri–Vinogradov) [Expository].** For every $A>0$ there is a constant $C_A$ such that for all $x\ge2$ and all $Q$ with $x^{1/2}(\log x)^{-A}\le Q\le x^{1/2}$,
$$
\sum_{q\le Q}\ \max_{(a,q)=1}\ \sup_{1\le y\le x}\ \Bigl\lvert\psi(y;q,a)-\frac y{\varphi(q)}\Bigr\rvert\ \le\ C_A\,x^{1/2}Q(\log x)^5 .
$$
In particular, for every $B>0$,
$$
\sum_{q\le x^{1/2}(\log x)^{-B-5}}E^{\max}(x,q)\ \le\ C_{B+5}\,x(\log x)^{-B}.
$$
The constant $C_A$ cannot be computed from the proof.

The left side is at least $\sum_{q\le Q}E^{\max}(x,q)$, and in fact equals it, because the maximum over finitely many $a$ commutes with the supremum over $y$.

*Proof.* Fix $A>0$. All constants below depend only on $A$.

*Step 1 (characters).* For $(a,q)=1$, orthogonality gives $\sum_{\chi\bmod q}\overline{\chi}(a)\chi(n)=\varphi(q)\mathbf 1_{n\equiv a\bmod q}$, and $\sum_\chi\overline\chi(a)\delta(\chi)=1$. Hence
$$
\psi(y;q,a)-\frac y{\varphi(q)}=\frac1{\varphi(q)}\sum_{\chi\bmod q}\overline\chi(a)\Psi(y,\chi),\qquad E^{\max}(x,q)\le\frac1{\varphi(q)}\sum_{\chi\bmod q}\Psi^{\max}(x,\chi).
$$
Conversely, if $\chi$ is any character modulo $q$, then $\Psi(y,\chi)=\sum_{(a,q)=1}\chi(a)\bigl(\psi(y;q,a)-y/\varphi(q)\bigr)$, because $\sum_{(a,q)=1}\chi(a)=\varphi(q)\delta(\chi)$. Therefore
$$
\lvert\Psi(y,\chi)\rvert\le\varphi(q)E(y,q).\tag{1}
$$

*Step 2 (primitive characters).* Let $\chi$ modulo $q$ be induced by $\chi^\ast$ modulo $q^\ast$. They agree on integers prime to $q$, and $\delta(\chi)=\delta(\chi^\ast)$. A prime power $n=p^k$ with $(n,q)>1$ has $p\mid q$. So, for $1\le y\le x$,
$$
\lvert\Psi(y,\chi)-\Psi(y,\chi^\ast)\rvert\le\sum_{p\mid q}\ \sum_{k:\ p^k\le y}\log p\le\omega(q)\log x\le\frac{\log q}{\log2}\log x .
$$
Summing over $q\le Q\le x$ gives a total of at most $2Q(\log x)^2$. Each primitive $\chi^\ast$ modulo $q^\ast$ induces exactly one character modulo each multiple $q$ of $q^\ast$. Regrouping by $q^\ast$ and applying Lemma 1(b),
$$
\sum_{q\le Q}E^{\max}(x,q)\le2Q(\log x)^2+\sum_{q^\ast\le Q}\ \sum^{\ast}_{\chi\bmod q^\ast}\Psi^{\max}(x,\chi)\sum_{k\le Q/q^\ast}\frac1{\varphi(kq^\ast)}
\le2Q(\log x)^2+e(1+\log Q)\sum_{q^\ast\le Q}\frac1{\varphi(q^\ast)}\sum^{\ast}_{\chi\bmod q^\ast}\Psi^{\max}(x,\chi).
$$

*Step 3 (small conductors: Siegel–Walfisz).* Put $Q_0=(\log x)^A$. Suppose $\log x\ge2^{A+1}$, and let $\chi$ be primitive modulo $q^\ast\le Q_0$. For $1\le y\le x^{1/2}$, Lemma 1(a) gives $\lvert\Psi(y,\chi)\rvert\le\psi(y)+y\le4x^{1/2}$. For $x^{1/2}<y\le x$ we have $\log y\ge\frac12\log x\ge2^A$. Hence $q^\ast\le(\log x)^A\le2^A(\log y)^A\le(\log y)^{A+1}$. [The Siegel–Walfisz theorem of §4.10.27](04-auxiliary-prime-pairs-and-host-fields.md#p13-siegel-relative-pnt), with exponent $A+1$, gives constants $b,C>0$ such that
$$
E(y,q^\ast)\le\frac y{\varphi(q^\ast)}\,Ce^{-b\sqrt{\log y}}\le\frac{Cx}{\varphi(q^\ast)}e^{-b\sqrt{(\log x)/2}} .
$$
By (1), $\lvert\Psi(y,\chi)\rvert\le Cxe^{-b\sqrt{(\log x)/2}}$. There are at most $\varphi(q^\ast)$ primitive characters modulo $q^\ast$, so the small conductors contribute at most
$$
e(1+\log x)\,Q_0\bigl(4x^{1/2}+Cxe^{-b\sqrt{(\log x)/2}}\bigr)\le C'x(\log x)^{-A}.
$$
This is the only use of Siegel–Walfisz, and through it of Siegel's theorem.

*Step 4 (large conductors: the large sieve).* Cover $Q_0<q^\ast\le Q$ by the intervals $R<q^\ast\le2R$ with $R=2^jQ_0$ and $R<Q$. There are at most $\log_2x^{1/2}+1\le\log x$ of them. In such an interval $q^\ast\ge2$ and $1/\varphi(q^\ast)\le\frac1R\cdot\frac{q^\ast}{\varphi(q^\ast)}$. Proposition 6, applied with $2R\le2x^{1/2}\le x$ in place of $Q$ and $x\ge64$, bounds the interval by
$$
\frac{C_0}R(\log x)^4\bigl(x+2Rx^{7/8}+4R^2x^{1/2}+6R^{5/2}x^{1/4}\bigr)\le C_0(\log x)^4\Bigl(\frac xR+2x^{7/8}+10Rx^{1/2}\Bigr),
$$
using $R^{3/2}x^{1/4}\le Rx^{1/2}$ for $R\le x^{1/2}$. Summing the geometric series in $R$ and multiplying by $e(1+\log Q)\le2e\log x$, the large conductors contribute at most
$$
2eC_0(\log x)^5\Bigl(\frac{2x}{Q_0}+2x^{7/8}\log x+20Qx^{1/2}\Bigr).
$$

*Step 5 (assembly).* Since $Q\ge x^{1/2}(\log x)^{-A}$, we have $x(\log x)^{-A}\le x^{1/2}Q$ and $x/Q_0\le x^{1/2}Q$. Also $x^{7/8}\log x\le x^{1/2}Q$ as soon as $x^{1/8}\ge(\log x)^{A+1}$. Also $2Q(\log x)^2\le x^{1/2}Q$ for large $x$. So the bound $C_Ax^{1/2}Q(\log x)^5$ holds for all $x\ge x_A$, where $x_A$ is the largest of these thresholds, $64$, and $e^{2^{A+1}}$. For $2\le x<x_A$, use $E^{\max}(x,q)\le\sup_{y\le x}(\psi(y)+y)\le4x$, so the left side is at most $4xQ\le4x_A^{1/2}(\log2)^{-5}\,x^{1/2}Q(\log x)^5$. For the second statement take $A=B+5$ and $Q=x^{1/2}(\log x)^{-B-5}$. $\square$

**Where the ineffectivity enters.** Every constant above is explicit except the pair $(b,C)$ from Siegel–Walfisz. [§4.10.27](04-auxiliary-prime-pairs-and-host-fields.md#p13-siegel-relative-pnt) explains that this pair inherits the ineffectivity of Siegel's lower bound. Tao notes that if the moduli divisible by a single exceptional modulus are excluded, the Landau–Page theorem gives effective constants [TaoLargeSieve2015, Remark 15]. Example 3 shows why the exceptional modulus cannot simply be ignored.

## Remarks: mean squares, the Elliott–Halberstam conjecture and the boundary

**The Barban–Davenport–Halberstam theorem (cited, not proved here).** The classical statement is: for every $A>0$ and $x(\log x)^{-A}\le Q\le x$,
$$
\sum_{q\le Q}\ \sum_{\substack{a\bmod q\\ (a,q)=1}}\Bigl(\psi(x;q,a)-\frac x{\varphi(q)}\Bigr)^2\ \ll_A\ xQ\log x .
$$
It reaches moduli up to $x$, but only for the mean square over all classes $a$, at one value $y=x$. Theorem 7 controls the worst class and all $y\le x$, but only for $Q$ below $x^{1/2}$. The two statements do not imply each other. Davenport and Halberstam proved a mean-square bound of this kind [DavenportHalberstam1966], and the result is usually credited jointly with Barban. Tao proves a weakened form, with the saving $(\log x)^{-A}$ against $x^2$ and the range $Q\le x(\log x)^{-B}$, as [TaoLargeSieve2015, Theorem 13]. This page does not prove the theorem. The displayed form is recorded only as background.

**The Elliott–Halberstam conjecture (open).** Call $\theta\in(0,1)$ a level of distribution for $\Lambda$ if
$$
\sum_{q\le x^{\theta}}E(x,q)\ \ll_{A,\theta}\ x(\log x)^{-A}\qquad\text{for every }A>0 .
$$
Theorem 7 shows that every $\theta<1/2$ is a level of distribution. The Elliott–Halberstam conjecture [ElliottHalberstam1970] asserts that every $\theta<1$ is. This is the wording of [TaoLargeSieve2015, Exercise 22], which also records that no level of distribution at or above $1/2$ is known. Example 2 shows that $\theta=1$ itself is impossible: at $Q=x$ the sum is at least of order $x\log x$. How close to $Q=x$ statements of this kind can survive is the subject of the limitation results of Friedlander and Granville [FriedlanderGranville1989]; this page uses none of their results. Nothing on this page proves or assumes the Elliott–Halberstam conjecture.

**Why the large sieve is the right tool here.** The large-sieve companion compares the multiplicative large sieve with §4.7, which bounds off-diagonal character sums by complete periods. In Proposition 6 the same comparison is decisive. Replacing the large sieve in Lemma 5 by Schur's test with trivial off-diagonal bounds would give a factor $Q^2\lvert T\rvert$ in place of $Q^2$, with $\lvert T\rvert\asymp Q^2$ characters. The term $Q^2x^{1/2}$ of Proposition 6 would become $Q^4x^{1/2}$. After division by $q\asymp Q$ this is $o(x)$ only for $Q<x^{1/6}$, far short of $x^{1/2}$.

## From average distribution to the archive’s thin-set inputs

Theorem 7 serves problems that use many progressions and may choose a different residue class and stopping point in each. The archive begins with one progression and seeks auxiliary primes that pass a finite list of character tests throughout a window. It also needs decay for each primitive character of a chosen host at later scales. The first task uses a mean square of Jacobi twists. The second uses a single-character explicit formula and a tail integral.

### Two small calculations

**Example 4 (BV indices and weights).** At $y=x=5$ and $Q=3$, the BV sum has one term each for $q=1,2,3$, with weight $1$. At this endpoint the discrepancies for $q=1,2$ have absolute values $5-\log 60$ and $5-\log 15$. For $q=3$, class $1$ receives the prime power $4$, while class $2$ receives $2,5$. The endpoint maximum is $5/2-\log 2$, since $0<5/2-\log 10<5/2-\log 2$. These endpoint values are lower bounds for the terms with a supremum over $y$. In the intermediate sum of Proposition 6, modulus $2$ has no primitive character. Modulus $3$ contributes its one primitive character with weight $3/2$ and endpoint twisted sum $\log 2-\log 10=-\log 5$.

**Example 5 (a thin row and its correlation).** Take $U=64$, $m_0=8$, $a_0=3$, $Z=3$, $y=2$ and $\kappa(n)=1$. The prime indices satisfying $8<q\le64$ and $q\equiv3\bmod 8$ are $11,19,43,59$. The coefficient of $2$ is $a=\log 2$, that of $3$ is $b=(2/3)\log 3$, and that of $1$ is zero. On this progression $(2/q)=-1$, and $(3/q)=-(q/3)$ takes values $+1,-1,-1,+1$ in the displayed order. The four sums are $-a+b,-a-b,-a-b,-a+b$. The unnormalized mean square is $4(a^2+b^2)$ because the correlation between $2$ and $3$ sums to zero. Here $q>Z^2$ for each index. The calculation exhibits the finite algebra. The asymptotic theorem below fixes $Z$ as a power of $Y^K$ and requires a large-$Y$ threshold.

### Definitions and quantifiers

- **BV.** At fixed $x,Q$ the indices are the integer moduli $1\le q\le Q$. Each summand is the absolute discrepancy of the hard-cutoff $\Lambda(n)$ sum from $y/\varphi(q)$, maximized over the reduced classes and $1\le y\le x$. Theorem 7 bounds the unnormalized sum by $C_A\sqrt x\,Q(\log x)^5$ for $\sqrt x/(\log x)^A\le Q\le\sqrt x$, giving arbitrary logarithmic savings for $Q\le\sqrt x/(\log x)^{B+5}$ by positivity. Its conclusion includes every modulus. The cited effective variant can omit multiples of an exceptional conductor. Proposition 6 is an intermediate sum over pairs $(q,\chi)$ with $2\le q\le Q$ and primitive $\chi$, weighted by $q/\varphi(q)$, with a separate supremum for each pair.
- **The thin mean square.** Fix $0<\varepsilon\le1$, $K\ge1$ and a sufficiently large base scale $Y$. Choose $U>0$, $m_0>0$ divisible by $8$, and $(a_0,m_0)=1$ subject to
  $$
  \tfrac14(\log Y)^2\log m_0\le\log U,\qquad
  Y^{\varepsilon/6}\le\log U\le Y^{\varepsilon/5}(\log Y)^2 .
  $$
  These are the conditions of `admitted` at positive scales. Write $Z=(Y^K)^{400}$, $L_Z=\lfloor Z\rfloor$ and let $P$ be the `PPset` of primes $\sqrt U<q\le U$ in the class $a_0\bmod m_0$. Put
  $$
  c_y(n)=\Lambda(n)\min(1,y/n),\qquad S_q(y;\kappa)=\sum_{1\le n\le L_Z}c_y(n)\kappa(n)\Bigl(\frac n q\Bigr).
  $$
  Only the quadratic character occurs at each $q$. The input $\kappa:\mathbb N\to\mathbb C$ is common to all $q$ and satisfies $|\kappa(n)|\le1$. It may be chosen independently at each $y$ and need not be multiplicative. `MeanSq` bounds $\sum_{q\in P}|S_q(y;\kappa)|^2$ by $Cy\log y\,|P|$ at each $y\in[Y,Y^K]$. Division by $|P|$ is possible when $P$ is nonempty. The exceptional index $n_*$ is a possible **denominator** $s$ in the auxiliary sum of $(q/s)$. Every $q\in P$ remains in the mean square.
- **The single-character input.** For $N\ge1$, `PI.psi0` is exactly $\Psi(u,\chi)$ defined above. Write $\operatorname{NoExc}(b,\chi)$ for $L(\beta,\chi)\ne0$ throughout $1-b<\beta<1$ on the real axis. The premise is demanded when $\chi^2=1$ and $\chi\ne1$. With $\ell_\chi=L'(1,\chi)/L(1,\chi)$ in the nonprincipal branch and $\gamma$ Euler's constant, put
  $$
  G_0(\chi,y)=\sum_{n\le y}\Lambda(n)\chi(n)(y/n-1)+y\ell_\chi\quad(\chi\ne1).
  $$
  In the principal branch use $\sum_{n\le y}\Lambda(n)(y/n-1)-y(\log y-1-\gamma)$. A primitive principal character has level $1$. The smoothed estimate is pointwise in $\chi$, with $y\ge e^{x^{\varepsilon/3}}/3$ and $\log N\le A x^{\varepsilon/5}(\log x)^2$.

The definitions are `MeanSquareBounds/PrimeSetTwoBounds.lean:13–27,69–72`, `Formalism/GL3MeanSquares/SecondEstimateOfIntervalHypothesis.lean:14–26,50–51` and `Formalism/PeriodIntegrals/ExplicitFormula.lean:9–11`. The source register gives the A2 pin and directory prefixes for the shorter paths below.

### The thin mean square

**Lemma 8 (reciprocity separates the pair indices) [Lean, read].** Suppose $8\mid m_0$, $(a_0,m_0)=1$, and each prime $q\in P$ lies in the class $a_0\bmod m_0$ and exceeds $L_Z^2$. For $1\le n,n'\le L_Z$, put
$$
s(n,n')=\prod_{\substack{p\nmid m_0\\v_p(nn')\ \mathrm{odd}}}p .
$$
The absolute correlation $\big|\sum_{q\in P}(n/q)(n'/q)\big|$ equals $\big|\sum_{q\in P}(q/s(n,n'))\big|$.

*Proof.* Multiplicativity puts $nn'$ in the numerator. Every prime factor of $nn'$ is below $q$, so its symbol is a sign and even powers disappear. For $p\mid m_0$, $(p/q)$ is constant on the progression by quadratic reciprocity and the supplementary law at $2$. For every remaining prime to odd exponent, reciprocity changes $(p/q)$ to $(q/p)$ times a sign determined by $q\bmod4$. These signs combine to one sign independent of $q$. The remaining product is $(q/s(n,n'))$. The empty product gives $s=1$. The archive takes the sign $1$ when the set of qualifying primes is empty. This is `jacobi_class` and `abs_pair_sum_eq`. $\square$

**Lemma 9 (one possible exceptional denominator) [Lean, read].** For each $\varepsilon,A,B>0$, beyond a threshold in $Y$ uniform in admissible $(U,m_0,a_0)$, there is an index $n_*$ such that
$$
\Big|\sum_{q\in P}\Big(\frac q s\Big)\Big|\le Y^{-B}|P|
$$
for all odd squarefree $1<s\le Y^A$ coprime to $m_0$ with $s\ne n_*$. This is `twistK`. The inputs are the relative prime number theorem in progressions, the Dirichlet zero-free region with its real exception, and $|P|\ge U^{9/10}$ from `count_a`. The last inequality follows from the relative theorem and the real-zero separation bound at exponent $1$. [Counting proof and inputs](04-auxiliary-prime-pairs-and-host-fields.md#494-conditional-counting-proposition-lean-read)

*Proof.* Write $M=m_0s$, $\mathcal B=\{b\bmod M:b\equiv a_0\bmod m_0,\ (b,s)=1\}$, and $J_s(b)=(b/s)$. By the Chinese remainder theorem, $\mathcal B$ runs over all units at $s$. Group the primes of $P$ by $b\in\mathcal B$. Nonunits at $s$ contribute zero. Each grouped count equals $\pi(U;M,b)$ minus its segment at $\sqrt U$ and below. The total removed segment is at most $\sqrt U$. The relative theorem gives $\lvert\pi(U;M,b)-H(b)\rvert\le kH(b)$, where
$$
H(b)=\frac{\operatorname{li}_2(U)-\Re\chi_e(b)\operatorname{li}_2(U^\beta)}{\varphi(M)},\qquad
\operatorname{li}_2(t)=\int_2^t\frac{dv}{\log v}.
$$
Omit the second numerator term when the option is empty. The option, fixed for $M$, is a real nonprincipal character and a real zero $1-1/(8\log M)<\beta<1$ when present. Put $u=\log U$ and $k=A_0(e^{-c_3u/\log M}+e^{-\sqrt{c_3u}})$. The range condition is $C_0\log M\log(\log M+2)\le u$. For $|k|\le1/2$, the inequality $|H(b)|\le\pi(U;M,b)+|k||H(b)|$ gives $\sum_{b\in\mathcal B}|H(b)|\le2(|P|+\sqrt U)$. Replacing the grouped counts by $H(b)$ therefore costs at most $2|k|(|P|+\sqrt U)+\sqrt U$.

The constant part of the weighted main term cancels. Multiplication by a unit $v\equiv1\bmod m_0$ with $J_s(v)=-1$ permutes $\mathcal B$ and reverses the sign of its $J_s$ sum. Choose a nonsquare at one prime of $s$ and $1$ at the rest to obtain $v$. The exceptional part cancels whenever $\chi_e$ and $J_s$ differ on the units $v\equiv1\bmod m_0$. Such a $v$ has $J_s(v)\chi_e(v)\ne1$, so the complex sum of $J_s(b)\chi_e(b)$ vanishes by the same permutation before one takes its real part. For matching restrictions, suppose $|\operatorname{li}_2(U^\beta)|\le r\operatorname{li}_2(U)$ with $0\le r\le1/2$. Then $H(b)\ge \operatorname{li}_2(U)/(2\varphi(M))$ and the exceptional part costs at most $2r\sum_b|H(b)|$. The resulting bound is $(4r+2|k|)(|P|+\sqrt U)+\sqrt U$ (`twist_one`).

Set $D=m_0Y^A$. A matching pair with $\beta>1-c_0/\log D$ can occur for at most one $s$. The archive's `page_across` lifts the two characters to the product of their levels, at most $D^2$, and applies uniqueness in the zero-free region. The real zeros persist on lifting by the Euler-factor formula, and the characters agree on the common units. Distinct odd squarefree $s_1,s_2$ coprime to $m_0$ cannot have equal Jacobi restrictions there. Choose a nonsquare at a prime in their symmetric difference and $1$ at every other prime, with $v\equiv1\bmod m_0$. The Chinese remainder theorem gives contradictory values. The archive chooses the unique offending $s$ if one exists and $0$ otherwise, before the universal quantifier over $s$. For every remaining matching pair take $r=4u e^{-c_0u/\log D}$, using $\beta\ge1/2$, $\operatorname{li}_2(U^\beta)\le2U^\beta$ and $\operatorname{li}_2(U)\ge U/(2\log U)$ for $U\ge4$.

Set $L=\log Y$, $\ell_0=\log m_0$, $\ell=\log D=\ell_0+AL$. Admissibility gives $u\ge L^2\ell_0/4$, $u\ge e^{\varepsilon L/6}$, $\ell_0\le4Y^{\varepsilon/5}$ and $\log u\le(\varepsilon/5+2)L$ for large $Y$. For large $L$ the second bound gives $u\ge AL^3/4$. Adding this to the first gives $u/\ell\ge L^2/8$. Since $\log(\log M+2)=O_{\varepsilon,A}(L)$, the range condition holds uniformly. The bounds for $u/\ell,\log u$ and $\sqrt u$ give $4r\le Y^{-B}/8$ and $2|k|\le Y^{-B}/8$ by taking $Y$ larger. Finally $\sqrt U\le U^{-2/5}|P|\le (Y^{-B}/4)|P|$. Substituting gives at most $Y^{-B}|P|$. These are the comparisons in `final_ineqK` and the end of `twistK`. $\square$

**Theorem 10 (uniform constant for the thin mean square) [Lean, read].** There exists an absolute $C_{\rm m}>0$ such that for every $0<\varepsilon\le1$ and $K\ge1$ there is a threshold $Y_0$. For each $Y\ge Y_0$ and the admissible progression data above, suppose every prime dividing $m_0$ is at most $Y^{\varepsilon/5}$ or greater than $Z=(Y^K)^{400}$. Then for every $y\in[Y,Y^K]$ and every allowed $\kappa$,
$$
\sum_{q\in P}|S_q(y;\kappa)|^2\le C_{\rm m}\,y\log y\,|P|.
$$

*Proof.* To get the finite inequality of `meanSq_abs`, put $c_n=c_y(n)$, expand $S_q\overline{S_q}$, exchange finite sums and bound $|\kappa(n)\overline{\kappa(n')}|\le1$. The result is bounded by
$$
\sum_{n,n'\le L_Z}c_nc_{n'}\Big|\sum_{q\in P}(n/q)(n'/q)\Big|.
$$
The $q$-sum stays inside the absolute value. Let $A_p=\sum_{p^j\le L_Z,\ j\ge1}c_{p^j}$ and $R_0$ be the total weight of prime powers with even exponent or base prime dividing $m_0$. Set $B_0\ge\max_p A_p$. By Lemma 8 use the trivial bound $|P|$ for $s(n,n')=1$ and for $s(n,n')=\max(n_*,2)$, and any supplied bound $\delta|P|$ for the other $s$. Replacing $n_*$ by $\max(n_*,2)$ preserves the assertion because $s>1$ is odd.

Only prime powers carry weight. If $s=1$ and the two bases coincide, charge the pair to $\sum_p A_p^2$. If the bases differ, both powers belong to the $R_0$ group, giving $R_0^2$. For a prime exceptional $s=r$, either both bases are $r$, or one is $r$ and the other power belongs to the $R_0$ group. These ordered pairs cost at most $B_0^2+2B_0R_0$. A composite exceptional $s$ can only arise from two distinct odd-exponent bases outside $m_0$ whose product is $s$. The two orders cost at most $2B_0^2$. Thus
$$
\sum_{q\in P}|S_q(y;\kappa)|^2
\le |P|\left(\sum_p A_p^2+R_0^2+2B_0^2+2B_0R_0+\delta\Big(\sum_{n\le L_Z}c_n\Big)^2\right).
$$

Now choose the parameters of `meanSqK`. For large $Y$, $1600K\log Y\le Y^{\varepsilon/6}\le\log U$. Hence $L_Z^2\le Z^2=Y^{800K}\le\sqrt U<q$. Apply Lemma 9 with $A=800K$, $B=K+1$ and $\delta=Y^{-(K+1)}$. For $w=Y^{\varepsilon/5}\le y^{1/5}$, each prime $p\mid m_0$ occurring at $p\le L_Z$ is at most $w$. The suppliers give absolute constants with
$$
R_0\le C_1(\sqrt y+w\log y),\quad A_p\le C_2\log y,\quad
\sum_p A_p^2\le C_3y\log y,\quad \sum_{n\le L_Z}c_n\le C_4 y\log Z .
$$
For $p\le y$, count at most $\log y/\log p$ unattenuated powers and bound the geometric tail of $\sum_j\min(1,y/p^j)$ by $2$. For $p>y$ the sum is at most $2y/p$ and $\log p/p$ decreases past $e$. Multiplication by $\log p$ gives $C_2=3$ for $y\ge3$. For the squares, up to $\sqrt y$ there are at most $\sqrt y$ terms and $\log y\le2\sqrt y$. Between $\sqrt y$ and $y$, bound one factor of $\log y$ by $2\log p$ and use $\sum_{p\le t}\log p\le t\log4$. Above $y$, square $2y\log p/p$ and apply the same prime-log bound in dyadic blocks to get $\sum_{p>y}(\log p)^2/p^2\ll(\log y)/y$. For $R_0$, overcount the even powers by summing $\Lambda(j)\min(1,y/j^2)$, using $\Lambda(j^2)=\Lambda(j)$. The Chebyshev bound and summation by parts give $O(\sqrt y)$. The bases dividing $m_0$ contribute at most $w$ copies of $C_2\log y$. Finally $c_n\le y\Lambda(n)/n$, and the Mertens bound $\sum_{n\le Z}\Lambda(n)/n\ll\log Z$ gives the last estimate.

For the assembly put $L=\log y\ge1$. The inequality $a\log y\le y^a$ gives $L\le2\sqrt y$ and $wL\le4\sqrt y$ (use $a=3/10$ for the latter). Thus $R_0\le5C_1\sqrt y$ and the first four terms of the finite bound cost at most $(C_3+25C_1^2+4C_2^2+20C_1C_2)yL$. Enlarge the threshold so $(\log Z)^2=(400K\log Y)^2\le Y$. Then
$$
Y^{-(K+1)}(C_4y\log Z)^2\le C_4^2 y\,(yY\,Y^{-(K+1)})\le C_4^2 y\le C_4^2 yL .
$$
The sum of the five constants works for all $\varepsilon,K$. The thresholds come before $U,m_0,a_0,y,\kappa$. $\square$

### From a sharp sum to a smoothed single-character bound

**Lemma 11 (the sharp bound) [Lean, read].** Given $b>0$, there are $C,c>0$, chosen before $N,\chi,\lambda,u$, such that for each primitive $\chi\bmod N$, each $\lambda\ge\max(1,\log N)$ and each $u\ge e$, the real nonprincipal exclusion $\operatorname{NoExc}(b,\chi)$ when applicable gives
$$
|\Psi(u,\chi)|\le Cu(\log u+\lambda)^2
\exp\left(-\frac{c\log u}{\lambda+\sqrt{\log u}}\right).
$$

*Proof.* The Dirichlet region supplies $c_1>0$ such that a zero in $\Re\rho>1-c_1/\log(N(|\Im\rho|+2))$ must be the real zero of a nonprincipal character with $\chi^2=1$. With $d=\min(c_1,b)$, a zero with $\Re\rho<1$ to the right of $1-d/(\lambda+\log(|\Im\rho|+3))$ would be in that region and in $(1-b,1)$ on the real axis. The exclusion rules it out (`pt_zero_free`).

The primitive functional equation takes a zero $\rho$ in $0<\Re\rho<1$ to $1-\rho$ for $\chi^{-1}$. Inversion preserves the levels through which a character factors, hence preserves primitivity. The Gamma factor in the open strip is nonzero, and the equation for the completed functions transfers the zero. If $\chi^{-1}$ is nonprincipal with square $1$, it equals $\chi$ and inherits the exclusion. Applying the region to $1-\rho$ gives
$\Re\rho\ge d/(3\lambda)$ for $|\Im\rho|\le2$, since $\log(|\Im\rho|+3)\le2$ there. This is the bound used near the origin of the zero sum.

Write $m_\rho$ for the multiplicity and $\mathcal Z_\chi(T)$ for the zeros in the open strip with $|\Im\rho|<T$. The archived unit-window count bounds the multiplicity in $|\Im\rho-t|\le1$ by $C_{\rm w}\log(N(|t|+2))$. To estimate $\sum_{\rho\in\mathcal Z_\chi(T)}m_\rho/|\rho|$, group by $j=\lfloor|\Im\rho|\rfloor$. Each group fits in the two windows centered at $j,-j$. For $|\Im\rho|\le2$ use $1/|\rho|\le 3\lambda/d$ and otherwise use $1/|\rho|\le2/(j+1)$. Thus the group has a reciprocal-weight bound given by the window count times $(3\lambda/d)\mathbf 1_{j\le2}+2/(j+1)$. The indicator sums over at most three groups, and the harmonic sum is at most $2+\log T$. Also $\lambda+\log(\lfloor T\rfloor+2)\le3(\lambda+\log T)$ for $T\ge1$. This gives $C_2(\lambda+\log T)^2$ for the weighted zero sum, with $C_2=6C_{\rm w}(9/d+4)$ as in `pt_zero_sum`.

Put $v=\log u$, $T=e^{\sqrt v}$ and $c=\min(d/3,1)$. Now $2\le T\le u$. For every zero in $\mathcal Z_\chi(T)$, $\log(|\Im\rho|+3)\le\sqrt v+2$, and the region gives $|u^\rho|\le W=u e^{-cv/(\lambda+\sqrt v)}$. Also $W\ge1$ and $T^{-1}\le W/u$. The explicit formula with constant $C_7$ bounds the norm of $\Psi(u,\chi)+\sum_\rho m_\rho u^\rho/\rho$ by $C_7$ times
$$
u\log^2(NuT)/T + \log(Nu) + \sum_{\rho\in\mathcal Z_\chi(1)}m_\rho/|\rho| .
$$
The first two terms are at most $4W(v+\lambda)^2$ and $W(v+\lambda)^2$. The height-$1$ zero term is at most $C_2W(v+\lambda)^2$. The sum at height $T$ with numerators $u^\rho$ also costs at most $C_2W(v+\lambda)^2$. The triangle inequality gives $C=C_7(5+C_2)+C_2$. This is the assembly in `pt_core` and `psi_thin`. $\square$

**Theorem 12 (the smoothed bound) [Lean, read].** Fix $\varepsilon,A,c',b>0$. There is $x_0$ such that for every $x\ge x_0$, every primitive $\chi\bmod N$ with $\log N\le A x^{\varepsilon/5}(\log x)^2$ and with $\operatorname{NoExc}(b,\chi)$ when real nonprincipal, and every $y\ge e^{x^{\varepsilon/3}}/3$, one has
$$
|G_0(\chi,y)|\le y\exp(-c'x^{\varepsilon/8}).
$$

*Proof.* The identity `g_integral` is
$$
G_0(\chi,y)=-y\int_y^\infty\Psi(u,\chi)\frac{du}{u^2}.
$$
For the finite-interval calculation let $A_\chi(t)=\sum_{n\le t}\Lambda(n)\chi(n)$. Integrating the finite step sum on $[y,T]$ gives, for $T\ge y\ge1$,
$$
\int_y^T A_\chi(u)\frac{du}{u^2}
=\sum_{y<n\le T}\frac{\Lambda(n)\chi(n)}{n}
-\frac{A_\chi(T)}{T}+\frac{A_\chi(y)}y .
$$
For a nonprincipal character the log-derivative series at $1$ tends to $-\ell_\chi$, and $A_\chi(T)/T\to0$. For the primitive principal character subtract $\log T-\log y$ from the integral. The inherited constant is $\lim_{T\to\infty}\int_1^T(\psi(u)-u)du/u^2=-1-\gamma$. Subtract the finite interval $[1,y]$ and multiply by $-y$ to get the displayed principal $G_0$. In both branches `GIntegral.lean` ensures absolute integrability for each fixed $N$ with Siegel–Walfisz at $u\ge\max(2,e^N)$ and the majorant $O(1/(u\log^2 u))$. The bounded initial interval supplies the rest of the integral. The threshold $e^N$ is used for this identity at fixed $N$. Uniform decay in the allowed levels comes from Lemma 11.

For that uniform bound let $\lambda=\max(1,\log N)$. For large $x$, $\lambda\le(A+1)x^{\varepsilon/5}(\log x)^2$ and $y\ge e$. With $v=\log u$, the integral divided by its factor $y$ is bounded by $C$ times the integral on $v>\log y$ of
$$
(v+\lambda)^2\exp(-cv/(\lambda+\sqrt v)).
$$
Here $\log y\ge x^{\varepsilon/3}/2$ for large $x$. Since $(61/100)(\varepsilon/3)=\varepsilon/5+\varepsilon/300$, the extra power absorbs $(\log x)^2$ and the fixed constants, giving $\lambda\le v^{61/100}$. Thus $(v+\lambda)^2\le4v^2$ and $\lambda+\sqrt v\le2v^{61/100}$. Bound by $4v^2 e^{-(c/2)v^{39/100}}$. Of the two equal exponential factors in this last expression, one is bounded above by $\exp(-(c/8)x^{13\varepsilon/100})$ on the whole interval. The other gives a finite integral on $(0,\infty)$ by the Gamma substitution. Enlarge $x_0$ to absorb the resulting constant and realize any $c'>0$, since $13/100-1/8=1/200>0$. All these thresholds depend only on the four fixed inputs. This is `int_thin` followed by `thin`. $\square$

### How the three consumers use the bounds

**1. The raw host (`thinH`) [Lean, read].** A host $H$ has base level $H.\mathrm{QS}$ and auxiliary primes $H.q,H.d$, with total level $H.\mathrm{condN}=H.\mathrm{QS}\,H.q\,H.d$. A character in `IsCharE` is a primitive representative of a host character. Its level $N$ divides $H.\mathrm{condN}$ by the conductor of the corresponding ambient Dirichlet character. Hence the host's log-level cap with $A=2$ passes to $N$. The witness $c'=1$ is independent of the host. Fix the upper bound $B$ on the odd part of $H.\mathrm{QS}$ and $0<\varepsilon<1/52$ before choosing $x_0$. For all nonprincipal characters of levels $\le8\lfloor B\rfloor$, continuity and $L(1,\chi)\ne0$ give a common real interval of nonvanishing of width $b_s>0$ by finite minima (`small_zeros`). Choose $b=\min(b_s,1/400)$ for Theorem 12.

When $\chi^2=1$ its values are real, since they are signs on units and zero off units. If an auxiliary prime divides $N$, the assumed `RealBox` yields nonvanishing for $\beta>1-1/400$. Otherwise $N\mid8\,\operatorname{oddpart}(H.\mathrm{QS})$. Indeed every prime dividing $N$ divides the host level, the odd exponents of a primitive quadratic conductor are at most one, and the exponent at $2$ is at most three. For these exponent bounds, if $N=p^2k$ for odd $p$, every unit congruent to $1$ modulo $pk$ is a square modulo $N$. A square root of $1+pkt$ is $1+pkt(p+1)/2$. If $N=16k$, the analogous square root of $1+8kt$ is $1+4kt$. A quadratic character would factor through the smaller level, contrary to primitivity (`real_cond`). With neither auxiliary prime dividing $N$, the small-level bound applies. Finally the host sum `gChi` agrees with $G_0$ because $y/n-1\ge0$ on the finite sum's support, where its positive part is used. This gives a single $x_0(B,\varepsilon)$ for all qualifying hosts, all their primitive characters and all $y\ge e^{x^{\varepsilon/3}}/3$.

**2. The scale-dependent host (`thinChoice_host`) [Lean, read].** Fix $0<\varepsilon<1/52$ and take $c'=1/2$ before the bound $C_o$ is specified. A scale $s$ has $s.\mathrm{eps}=\varepsilon$ and base variable $s.x$. The rank frame has odd parameter $o$, group order $\mathrm{ord}=R.n$, and exponent parameter $e_R$. The host assumptions include $o\le C_o$, $H.\mathrm{QS}\le C_o R.n$, and the log-level cap with $A=3$. The archive uses $2^{e_R}\mid H.\mathrm{QS}$ and $R.n\le o\,2^{e_R}$. Cancelling $2^{e_R}$ gives $\operatorname{oddpart}(H.\mathrm{QS})\le C_o^2$ (`oddQS_le`). Use the finite-level interval for levels $\le\lceil8C_o^2\rceil$, with $b=\min(1/400,b_s)$. For any host primitive representative, `realClass` transports the divisor cap and the same split into the small-level and auxiliary-prime cases. It invokes `real_cond` after turning a real character on units into one with square $1$. Thus Theorem 12 supplies a threshold depending on $\varepsilon,C_o$ before the host, ranks, character and $y$ are chosen. The equivalence `thinScales_iff_hostBound` uses equality of the ambient unit evaluations to identify `IsCharH` with `IsCharE`. It carries this same bound into `ThinOK` with $s.\mathrm{eps}=\varepsilon$. The `RankVal` argument is available in the interface and is unused by this local proof.

**3. From a mean square to a share of auxiliary primes (`stage`) [Lean, read].** Fix $0<\varepsilon\le1/4$, $\tau,\eta>0$, $K\ge1$ and a size limit $R$ for a finite list $\Xi$ of primitive characters of levels $f\le F$. After the threshold choose admissible data satisfying the prime-factor condition of Theorem 10 and $1\le F\le\sqrt U$. The exceptional primes to count are those for which some $\xi\in\Xi$ and some nonzero $M$ fail `BoxAll`. This predicate requires that every primitive $\psi$ agreeing with $n\mapsto\xi(n)(n/q)$ on $(n,M)=1$ is nonprincipal, has level $\le FU$, has no zero with $\Re s>1-1/400$, $|\Im s|\le FU$, and satisfies $|L'(1,\psi)/L(1,\psi)|\le C\log Y$ and $|G_\psi(y)|\le y^{1/2+\tau}$ for all $y\in[Y,Y^K]$. Here $G_\psi$ is the nonprincipal formula for $G_0$ above. The constant $C$ is fixed by `box_of_S` before $\varepsilon,\tau,K,\eta,R$.

First derive uniformity in the window (`bad_share`). The continuous piecewise linear $S_q(y;\kappa)$ has right derivative
$$
D_q(v)=\sum_{v<n\le L_Z}\frac{\Lambda(n)}n\,\kappa(n)(n/q).
$$
For $v>0$, $vD_q(v)=S_q(v;\kappa\mathbf 1_{n>v})$. This truncated $\kappa$ is allowed, so Theorem 10 bounds $\sum_q|D_q(v)|^2\le C_{\rm m}|P|\log v/v$. On a block $[V,W]\subseteq[Y,Y^K]$ with $W\le2V$, write $S_q(w_q)=S_q(V)+\int_V^{w_q}D_q(v)dv$ at an arbitrary point $w_q$ in the block for each $q$. Squaring by Cauchy–Schwarz and extending the nonnegative derivative integral up to $W$ gives
$$
\sum_{q\in P}|S_q(w_q)|^2
\le2\sum_{q\in P}|S_q(V)|^2+2V\int_V^W\sum_{q\in P}|D_q(v)|^2\,dv
\le4C_{\rm m} V\log(2V)|P|.
$$
The last estimate uses $(W-V)/V\le1$. For each prime with a witness $w_q$ where $|S_q(w_q)|>w_q^{1/2+\tau}/2$, the square is at least $V^{1+2\tau}/4$. Use arbitrary block points for the other primes. Dividing yields at most $(32C_{\rm m}/\tau)V^{-\tau}|P|$ witnesses for the block, using $\log(2V)\le2V^\tau/\tau$ for $V\ge2$. Assign each failing prime to a block containing one witness. The blocks have lower endpoints $2^jY$ and last endpoint clipped at $Y^K$. The geometric sum bounds the total fraction by $(32C_{\rm m}/\tau)Y^{-\tau}/(1-2^{-\tau})$.

Now consider any failure for a specific $\xi,q,M$. Since $q>\sqrt U\ge F$, $q$ is coprime to $f$ and, after increasing the threshold, $q$ is odd. Its quadratic character times $\xi$ gives a primitive nonprincipal $\psi$ at level $fq\le FU$ by the product of primitive characters of coprime levels. The product agrees on all integers, including nonunits. Any primitive representative agreeing on $(n,M)=1$ equals this one. To see uniqueness, lift the two representatives to the product of their levels times $M$, where their values agree on units, descend the equality at the product of their levels, and factor through the gcd. Primitivity forces equal levels and equal characters (`ind_unique`).

The log bounds give $Y^{\varepsilon/6}\le\log(FU)\le Y^{\varepsilon/4}$ for large $Y$, using $\log(FU)\le(3/2)\log U$. If $\psi$ passes the zero-free box and $|S_q(y;\xi)|\le y^{1/2+\tau}/2$ on the window, `box_of_S` yields the entire `BoxAll` condition. Its local proof uses the log-derivative input and splits $G_\psi$ as minus the finite $S_q$ minus $y$ times the log-derivative tail at $Z$. The tail costs at most $Y^\varepsilon\le y^{1/2+\tau}/2$ after the threshold. Hence every failure is in the box-failure set $B_1$ or one of the window-failure sets $B_{2,\xi}$.

The independent zero-count input bounds $|B_1|\le |C_b|(FU)^{1/4}\le |C_b|U^{3/8}$. The count $|P|\ge U^{9/10}>0$ absorbs this into $\eta|P|/2$ once $U^{21/40}\ge2|C_b|/\eta$. For each $\xi$, take the `bad_share` threshold at fraction $\eta/(2(R+1))$ using $|\xi(n)|\le1$. A union over at most $R$ choices costs at most $\eta|P|/2$. The threshold in $Y$ is the maximum of the required thresholds, taken before $U,F,m_0,a_0,\Xi$ and any failing subset. Thus $P$ is nonempty and every subset of failures has size at most $\eta|P|$. For $0<\eta<1$ the complement of the full failure set supplies primes that pass all tests. In this deduction the primes rejected by $B_1$ are actual indices $q\in P$. The exceptional Jacobi denominator $n_*$ was already paid for in Theorem 10.

### Why the maximum matters

**Counterexample to interchanging maximum and average [Expository].** For two indices $q_1,q_2$ and two times $t_1,t_2$, let $f_{q_i}(t_j)=1$ when $i=j$ and zero otherwise. At each time the average of the squares is $1/2$, while the average of the separate maxima of the squares is $1$. With $r$ indices and $r$ times the ratio is $r$. This also holds for continuous functions by placing triangular peaks of height $1$ on disjoint subintervals. The example is a finite quantifier test. BV takes separate maxima inside the sum from the outset. The thin proof instead uses the derivative estimate to control independent witnesses before counting failures. Neither pointwise averaging alone nor a single time shared by all moduli yields that conclusion.

The actual call paths are `PI.psi0` through `psi_thin`, `g_integral` and `int_thin` to `thin`, then to the two host interfaces, and `twistK` through the correlations in `meanSq_abs` to `meanSqK`, then to `stage` via `bad_share` and the independent counting and box inputs. These paths use no BV average. In particular `g_integral` uses a fixed-level Siegel–Walfisz estimate and `twistK` uses the relative progression theorem at each refined level $m_0s$. The source comparison at the fixed A2 pin found no counterpart of Theorem 7. [Source register and declaration map](../sources/SOURCES.md#ch04-bombieri-vinogradov-sources)

**Reading boundary.** [Lean, read] is local source proof reading. The deep explicit-formula contour and zero-count proofs behind `explicitFormula_closed` and `zerosWindow_closed`, the Dirichlet zero-free region, the relative progression theorem and its real-zero separation, the log-derivative series and the principal integral constant, and the analytic supplies beneath the box and zero-count wrappers are inputs here. The source register records further elementary and structural inputs at their scope. The edition remains a living draft with independent review of this addition pending. The status reflects source reading and a book build.

## Source map and reading boundary

| Statement on this page | Status | Source |
|---|---|---|
| Lemma 1 (Chebyshev-type bound, sums of $1/\varphi$ and $\tau^2$) | [Expository], full proofs here | classical; numerical checks in the run's `verify.py` |
| Lemma 2 (Vaughan's identity) and the twisted decomposition | [Expository], full proof here | [Vaughan1977]; [TaoLargeSieve2015, Lemma 18]; [Davenport1980, Ch. 24, pp. 138–142] |
| Lemma 3 (Type I sums) | [Expository], proof here from the published Pólya–Vinogradov bound | [Pólya–Vinogradov companion, Theorem 1](04-polya-vinogradov.md#the-theorem-for-primitive-characters) |
| Lemma 4 (truncated discontinuous integral) | [Expository], full proof here | classical; compare [§4.8.7](04-auxiliary-prime-pairs-and-host-fields.md#487-mellin-inversion-and-the-finite-rectangle) |
| Multiplicative large sieve | consumed, not reproved | [Large-sieve companion, Theorem 12](04-analytic-large-sieve.md#the-multiplicative-large-sieve) |
| Lemma 5, Proposition 6, Theorem 7 | [Expository], full proofs here | [Bombieri1965]; [Vinogradov1965]; [Davenport1980, Ch. 28, pp. 161–168]; [TaoLargeSieve2015, Theorems 16–17] |
| Siegel–Walfisz for $q\le(\log x)^{A+1}$ | consumed, not reproved | [§4.10.27](04-auxiliary-prime-pairs-and-host-fields.md#p13-siegel-relative-pnt), resting on [§4.10.25](04-auxiliary-prime-pairs-and-host-fields.md#41025-the-siegel-lower-bound-from-biquadratic-product-series) |
| Examples 1–3 | [Expository]; exact or floating-point checks | the run's `verify.py` |
| Barban–Davenport–Halberstam; Elliott–Halberstam | cited background; the conjecture is open | [DavenportHalberstam1966]; [ElliottHalberstam1970]; [TaoLargeSieve2015, Theorem 13, Exercise 22]; [FriedlanderGranville1989] |

The proof-body references, archive version and inherited inputs for the thin-set section are recorded in the [declaration map](../sources/SOURCES.md#ch04-bombieri-vinogradov-sources).
