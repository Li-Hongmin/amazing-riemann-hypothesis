<a id="bombieri-vinogradov"></a>

# The Bombieri–Vinogradov theorem

This companion to Chapter 4 proves the Bombieri–Vinogradov theorem: primes are equidistributed in progressions to moduli up to almost $x^{1/2}$, on average over the modulus. It is the mean-value counterpart of the single-modulus estimates in Chapter 4. Three earlier pages supply the inputs, and nothing proved there is proved again here.

- The multiplicative large sieve is [Theorem 12 of the large-sieve companion](04-analytic-large-sieve.md#the-multiplicative-large-sieve). That page derives it from the additive large sieve through Gauss sums of primitive characters.
- The bound $\sqrt q\log q$ for interval sums of a primitive character is [Theorem 1 of the Pólya–Vinogradov companion](04-polya-vinogradov.md#the-theorem-for-primitive-characters).
- The Siegel–Walfisz theorem, with its relative normalization, is the theorem of [§4.10.27](04-auxiliary-prime-pairs-and-host-fields.md#p13-siegel-relative-pnt). It rests on Siegel's lower bound from [§4.10.25](04-auxiliary-prime-pairs-and-host-fields.md#41025-the-siegel-lower-bound-from-biquadratic-product-series).

The new material is Vaughan's identity, a large sieve inequality for bilinear forms cut off by the hyperbolic condition $mn\le y$, and the assembly of the theorem. All proofs on this page are classical and written out for this book [Expository]. The pinned archive contains no statement of this kind; the reading boundary is recorded in the last section.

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

**What the pinned archive contains [Lean, read, statement level].** The A2 archive was searched for `Bombieri`, `Vaughan`, `BarbanDavenport`, `ElliottHalberstam` and `levelOfDistribution`, and none occurs. The directories `src/Development/AutomorphicArithmetic/MeanSquareBounds` and `src/Development/AutomorphicArithmetic/CharacterBoxes` contain the archive's nearest relatives. The statements read for this page are:

- `psi_thin` (`MeanSquareBounds/PsiThin.lean:385–388`) bounds a single twisted sum. For a primitive character $\chi$ modulo $N$ with $\log N\le\lambda$ and no real zero within $c_0$ of $1$ (the hypothesis `NoExc`, `PrimeSetTwoBounds.lean:71–72`), it gives $\lVert\psi_0(\chi,u)\rVert\le Cu(\log u+\lambda)^2\exp\bigl(-c\log u/(\lambda+\sqrt{\log u})\bigr)$. Here `PI.psi0` (`src/Formalism/PeriodIntegrals/ExplicitFormula.lean:9–11`) is our $\Psi(u,\chi)$ at a single $u$. This is a per-character zero-free-region estimate with the exceptional zero excluded by hypothesis. It plays the role of the input of Step 3, not of the mean value.
- `thin` (`MeanSquareBounds/Thin.lean:10–13`) derives from it, through `int_thin`, a bound for the smoothed sum `G0` (`PrimeSetTwoBounds.lean:69`) at a single character. Its consumers are `thinH` (`MeanSquareBounds/GaussSumFunctionEq.lean:55–60`) and `thinChoice_host` (`CharacterBoxes/ThinChoice.lean:49–53`).
- `meanSqK` (`MeanSquareBounds/meanSqK.lean:51–54`), through `meanSq_abs` (`MeanSqAbs.lean:8–14`) and the predicate `MeanSq` (`PrimeSetTwoBounds.lean:26–27`), is an average over moduli. It bounds $\sum_{q\in P}\lvert\sum_n c_y(n)\kappa(n)(n/q)\rvert^2$, where $P$ is a set of primes in one progression. The Jacobi symbols $(n/q)$ form a family of real characters, and the off-diagonal terms are bounded by character sums over $q\in P$, not by a large sieve. Its consumer is `stage` (`StagePow.lean:50–54`).

None of these is a Bombieri–Vinogradov-type statement, and none uses Vaughan's identity or a large sieve. The archive never needs equidistribution on average over moduli up to $x^{1/2}$. Its moduli are either bounded by $\exp$ of a small power of the scale, with the exceptional zero excluded by hypothesis, or form the thin prime sets of §4.7. These are statement-level reads; the proof bodies were not read for this page, and no [Lean] tag on this page asserts more than the quoted statements. SHA-256 values of the read files are in the run's `evidence/lean-read/sha256.txt`. Sources and credits are recorded in the [source register](../sources/SOURCES.md#ch04-bombieri-vinogradov-sources).
