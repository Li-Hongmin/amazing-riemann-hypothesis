# Kloosterman sums and the Weil bound

## Motivation

Chapter 5 reads the main estimate of the Lean archive as a balance. A signal of size $x/m$ is played against a cost of size $m$, and the choice $m\asymp\sqrt x$ gives the exponent $1/2$. [The toy optimization in §5.2.2](05-the-square-root-barrier-core-gm.md#522-toy-optimization-xmm-at-12-versus-xmm2-at-23) shows why the exponent is $1/2$ and not $2/3$. The [Gauss-sum companion](05-gauss-jacobi-fermat.md) gives a finite model where the square root is an identity: every Gauss sum of a nontrivial character has modulus exactly $\sqrt q$.

The Kloosterman sum

$$
K(a,b;p)=\sum_{x=1}^{p-1}e\Bigl(\frac{ax+bx^{-1}}{p}\Bigr),\qquad e(t)=e^{2\pi it},
$$

is the first natural sum where no identity of that kind is available. Its $p-1$ terms are roots of unity, so trivially $\lvert K\rvert\le p-1$. Heuristically the terms behave like random signs, which suggests size $\sqrt p$. For $p=13$ one finds $K(1,1;13)\approx5.26$, and for $p=23$ one finds $K(1,1;23)\approx-7.46$. The ratio $K/\sqrt p$ moves around, so there is no formula for $\lvert K\rvert$ to prove. Weil's theorem says that it always stays in $[-2,2]$:

$$
\lvert K(a,b;p)\rvert\le2\sqrt p\qquad(p\nmid ab).
$$

Kloosterman introduced these sums in 1926 in his work on representations by quaternary quadratic forms. Elementary methods give the exponent $3/4$; Estermann proved such a bound for every modulus. Weil derived the exponent $1/2$ in 1948 from the Riemann hypothesis for curves over finite fields. [Weil 1948, p. 207](../sources/SOURCES.md#ch05-kloosterman-weil-sources)

This page proves the bound completely. Both of the book's routes to the square root are used, each for the part it does well. Exact identities, as on the [Hasse–Davenport page](05-hasse-davenport-lifting.md), show that the sums over all extensions $\mathbb F_{q^m}$ come from one quadratic polynomial $1+Kt+qt^2$. Stepanov's multiplicity method, in the form of [Theorem 6.3 of Chapter 6](06-stepanovs-method-and-multiplicity.md#642-linear-independence-of-frobenius-powers-and-the-stepanovbombieri-theorem), bounds the number of points on an Artin–Schreier curve. An averaging argument then turns a bound with any constant into the sharp constant $2$.

**Status.** The theorems and proofs on this page are classical and are written here as [Expository]. The two inputs taken from other pages are the Stepanov–Bombieri bound (Theorem 6.3, [Expository] in Chapter 6) and the genus formula for wild covers in the [Riemann–Hurwitz companion](06-riemann-hurwitz.md#function-fields-and-the-characteristic-boundary). The Sato–Tate law at the end is stated only [Paper]. Neither the pinned Mathlib nor the Lean archive A2 defines Kloosterman or Salié sums; the A2 declarations whose names contain "Kloosterman" are different objects and are described in the last section, [Lean, read]. The numbers on this page are reproduced by the run's `verify.py`. [Source register](../sources/SOURCES.md#ch05-kloosterman-weil-sources)

## Three worked examples [Expository]

**$K(1,1;5)$ by hand.** The inverses modulo $5$ are $1^{-1}=1$, $2^{-1}=3$, $3^{-1}=2$ and $4^{-1}=4$. Hence $x+x^{-1}$ takes the values $2,0,0,3$ for $x=1,2,3,4$, and

$$
K(1,1;5)=2+e(2/5)+e(3/5)=2+2\cos(4\pi/5)=\frac{3-\sqrt5}{2}\approx0.382 .
$$

This is real, as Lemma 1 below explains. The polynomial $1+Kt+5t^2$ has discriminant $K^2-20<0$, so its two inverse roots $\alpha,\beta$ are complex conjugates with $\alpha\beta=5$. Theorem 3 predicts that over $\mathbb F_{25}$ the sum is $K_2=-(\alpha^2+\beta^2)=2\cdot5-K^2=(13+3\sqrt5)/2\approx9.854$. A direct summation over the $24$ units of $\mathbb F_{25}$ gives the same value.

**A table against $2\sqrt p$.** The script evaluates $K(1,1;p)$ for every prime $p<60$ and writes $K=2\sqrt p\cos\theta_p$ with $0\le\theta_p\le\pi$.

| $p$ | 5 | 7 | 11 | 13 | 17 | 19 | 23 | 29 | 31 | 37 | 41 | 43 | 47 | 53 | 59 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| $K(1,1;p)$ | 0.382 | 2.049 | −2.358 | 5.260 | −3.959 | 0.895 | −7.458 | −5.151 | 0.522 | 0.035 | 4.025 | −1.278 | −5.435 | −9.027 | 5.030 |
| $2\sqrt p$ | 4.47 | 5.29 | 6.63 | 7.21 | 8.25 | 8.72 | 9.59 | 10.77 | 11.14 | 12.17 | 12.81 | 13.11 | 13.71 | 14.56 | 15.36 |
| $\theta_p$ (degrees) | 85.1 | 67.2 | 110.8 | 43.2 | 118.7 | 84.1 | 141.0 | 118.6 | 87.3 | 89.8 | 71.7 | 95.6 | 113.4 | 128.3 | 70.9 |

For $p=2$ and $p=3$ the values are $1$ and $-1$. Over all primes $p<400$ and all $n\not\equiv0$, the largest value of $\lvert K(1,n;p)\rvert/2\sqrt p$ is $0.99742$, at $p=211$, $n=171$. The bound is nearly attained, and it is never exceeded.

**Over extensions.** Fix $q=7$ and $K=K(1,1;7)\approx2.0489$. Theorem 3 gives $K_m=-(\alpha^m+\beta^m)$ with $\alpha+\beta=-K$ and $\alpha\beta=7$. The script compares this with direct sums over $\mathbb F_{49}$, $\mathbb F_{343}$ and $\mathbb F_{2401}$: both give $9.8019$, $-34.4258$ and $1.9220$. It also counts the points of the curve $y^7-y=x+1/x$ over the same fields. Theorem 4 predicts $N_m=7^m+1+\sum_{c=1}^{6}K_m(c,c)$, and both sides give $2$, $100$, $422$ and $2564$ for $m=1,2,3,4$.

## Definitions and conventions

Let $k=\mathbb F_q$ with $q=p^f$, and let $\psi:(k,+)\to\mathbb C^\times$ be a nontrivial additive character. For $a,b\in k$ the *Kloosterman sum* is

$$
K(a,b)=K(a,b;q)=\sum_{x\in k^\times}\psi\bigl(ax+bx^{-1}\bigr).
$$

For $m\ge1$ let $k_m=\mathbb F_{q^m}$ and $\psi_m=\psi\circ\mathrm{Tr}_{k_m/k}$, and write $K_m(a,b)$ for the same sum over $k_m^\times$ with $\psi_m$. Thus $K_1=K$. The *canonical* character is $\psi_0(z)=e(\mathrm{Tr}_{k/\mathbb F_p}(z)/p)$. By the [trace-duality lemma of §5.3.1.7](05-the-square-root-barrier-core-gm.md#5317-trace-pairings-and-the-additive-input-to-gauss-sums) every nontrivial $\psi$ equals $z\mapsto\psi_0(uz)$ for one $u\in k^\times$, and then $K^{\psi}(a,b)=K^{\psi_0}(ua,ub)$. Transitivity of the trace gives $\psi_0\circ\mathrm{Tr}_{k_m/k}=e(\mathrm{Tr}_{k_m/\mathbb F_p}(\cdot)/p)$.

For an integer $c\ge1$ the classical sum is $S(a,b;c)=\sum_{x}e((ax+b\bar x)/c)$, over $x$ modulo $c$ prime to $c$, where $x\bar x\equiv1\pmod c$. For a prime $c=p$ this is $K(a,b;p)$ with $\psi=\psi_0$.

When $q$ is odd let $\chi$ be the quadratic character of $k^\times$, extended by $\chi(0)=0$. The *Salié sum* is

$$
\mathrm{Sa}(a,b)=\sum_{x\in k^\times}\chi(x)\,\psi\bigl(ax+bx^{-1}\bigr),
$$

and $g=\sum_x\chi(x)\psi(x)$ is the quadratic Gauss sum.

## Lemma 1. Symmetries and degenerate values [Expository]

1. $K(a,b)=K(b,a)$, and $K(ua,u^{-1}b)=K(a,b)$ for $u\in k^\times$. Hence $K(a,b)=K(1,ab)$ when $a\ne0$.
2. $K(a,b)$ is a real number.
3. $K(0,0)=q-1$, and $K(a,0)=K(0,b)=-1$ for $a,b\ne0$.
4. If $\psi=\psi_0$ and $c\in\mathbb F_p^\times$, the automorphism $\sigma_c$ of $\mathbb Q(e(1/p))$ with $\sigma_c(e(1/p))=e(c/p)$ sends $K(a,b)$ to $K(ca,cb)=K(a,c^2b)$.

**Proof.** (1) Substitute $x\mapsto x^{-1}$ and $x\mapsto u^{-1}x$; both permute $k^\times$. (2) The values of $\psi$ are roots of unity, so $\overline{\psi(z)}=\psi(-z)$. Hence the conjugate of $K(a,b)$ is $K(-a,-b)$, which equals $K(a,b)$ after $x\mapsto-x$. (3) $\sum_{x\ne0}\psi(ax)=0-\psi(0)=-1$ for $a\ne0$. (4) $\sigma_c$ raises each value $\psi_0(z)$ to the power $c$, and $\psi_0(z)^c=\psi_0(cz)$. Then apply (1) with $u=c$. $\square$

## Lemma 2. Twisted multiplicativity [Expository]

Let $c=c_1c_2$ with $\gcd(c_1,c_2)=1$, and let $\bar c_2c_2\equiv1\pmod{c_1}$ and $\bar c_1c_1\equiv1\pmod{c_2}$. Then

$$
S(a,b;c_1c_2)=S(a\bar c_2,b\bar c_2;c_1)\,S(a\bar c_1,b\bar c_1;c_2).
$$

**Proof.** Since $\bar c_2c_2+\bar c_1c_1\equiv1\pmod{c_1c_2}$, we have $e(n/c_1c_2)=e(n\bar c_2/c_1)\,e(n\bar c_1/c_2)$ for every integer $n$. By the Chinese remainder theorem, the units $x$ modulo $c$ correspond to pairs of units $(x_1,x_2)$ modulo $c_1$ and $c_2$, with $\bar x$ corresponding to $(\bar x_1,\bar x_2)$. Apply the identity to $n=ax+b\bar x$. The first factor depends only on $x_1$ and the second only on $x_2$, so the double sum factors. $\square$

For example $S(1,1;15)=S(2,2;3)\,S(2,2;5)=-2.618\ldots$. The script checks the identity for $570$ cases with $c_1,c_2<16$.

## Theorem 1. Salié sums [Expository]

Let $q$ be odd, $a,b\in k^\times$, and $n=ab$.

1. If $n$ is not a square in $k$, then $\mathrm{Sa}(a,b)=0$.
2. If $n=c^2$ with $c\in k^\times$, then $\mathrm{Sa}(a,b)=\chi(a)\,g\,\bigl(\psi(2c)+\psi(-2c)\bigr)$.

In particular $\lvert\mathrm{Sa}(a,b)\rvert\le2\sqrt q$, and for $q=p$ and $\psi=\psi_0$ the value is $\chi(a)\,g\cdot2\cos(4\pi c/p)$.

**Proof.** The substitution $x\mapsto a^{-1}x$ gives $\mathrm{Sa}(a,b)=\chi(a)\,\mathrm{Sa}(1,n)$, because $\chi(a^{-1})=\chi(a)$. Group the terms of $\mathrm{Sa}(1,n)$ by $u=x+n/x$:

$$
\mathrm{Sa}(1,n)=\sum_{u\in k}\psi(u)\,R(u),\qquad R(u)=\sum_{x\ne0,\ x^2-ux+n=0}\chi(x).
$$

If $x$ is a root of $X^2-uX+n$, so is $n/x$, and $\chi(x)\chi(n/x)=\chi(n)$.

(1) If $\chi(n)=-1$, the two roots are distinct, since $x=n/x$ would make $n$ a square, and their characters are opposite. Every $R(u)$ vanishes.

(2) Let $n=c^2$. We claim that $R(u)=\chi(u+2c)+\chi(u-2c)$ for every $u$. For a root $x$ we have $x^2=ux-c^2$, hence

$$
(x+c)^2=(u+2c)\,x .
$$

If $u\ne\pm2c$, then $x\ne-c$, so $\chi(x)=\chi(u+2c)$, and likewise $\chi(x)=\chi(u-2c)$ from $(x-c)^2=(u-2c)x$. The discriminant is $u^2-4c^2=(u-2c)(u+2c)$. If it is a nonzero square, there are two roots, $R(u)=2\chi(u+2c)$ and $\chi(u-2c)=\chi(u+2c)$. If it is a nonsquare, there are no roots and $\chi(u-2c)=-\chi(u+2c)$. Both cases agree with the claim. If $u=2c$, the only root is $x=c$ and $R=\chi(c)=\chi(4c)+\chi(0)$. If $u=-2c$, the only root is $x=-c$ and $R=\chi(-c)=\chi(0)+\chi(-4c)$. This proves the claim. Therefore

$$
\mathrm{Sa}(1,c^2)=\sum_u\psi(u)\chi(u+2c)+\sum_u\psi(u)\chi(u-2c)=\psi(-2c)g+\psi(2c)g .
$$

The bound follows from $\lvert g\rvert=\sqrt q$, [Theorem 1 of the Gauss-sum companion](05-gauss-jacobi-fermat.md). $\square$

**Example.** For $p=13$, $g=\sqrt{13}$ because $13\equiv1\pmod4$. With $a=1$, $b=4$ and $c=2$ the theorem gives $\mathrm{Sa}(1,4)=2\sqrt{13}\cos(8\pi/13)\approx-2.5571$, and the direct sum agrees. Since $2$ is not a square modulo $13$, $\mathrm{Sa}(1,2)=0$. The script checks both cases of the theorem for every $a,b\in\mathbb F_p^\times$ and every odd $p<80$; the largest error is $9\cdot10^{-13}$.

**Why Kloosterman sums are harder.** The twist by $\chi$ makes the two roots of $x^2-ux+n$ carry equal or opposite signs, and the sum collapses to Gauss sums. Without the twist the same grouping gives $K(1,n)=\sum_u\psi(u)\bigl(1+\chi(u^2-4n)\bigr)=\sum_u\psi(u)\chi(u^2-4n)$, a mixed sum with a quadratic polynomial inside $\chi$ and no closed form. Salié expanded $S(u,v;q)$ for prime $q$ over all multiplicative characters $\chi$ modulo $q$, as $(q-1)^{-1}$ times a sum of products of two Gauss sums. With $q-1$ products of size $q$ this gives only $\lvert K\rvert\le q$. [Salié 1932, (59), p. 103](../sources/SOURCES.md#ch05-kloosterman-weil-sources)

## Theorem 2. Second and fourth moments [Expository]

For every $q$,

$$
\sum_{n\in k^\times}K(1,n)^2=q^2-q-1 .
$$

If $q$ is odd,

$$
\sum_{n\in k^\times}K(1,n)^4=2q^3-3q^2-3q-1,
$$

and if $q$ is even the fourth moment is $2q^3-2q^2-3q-1$.

**Proof.** First sum over all pairs $(a,b)\in k^2$. Expanding $\lvert K(a,b)\rvert^2$ and $\lvert K(a,b)\rvert^4$ and using $\sum_{a\in k}\psi(az)=q$ for $z=0$ and $0$ otherwise,

$$
\sum_{a,b\in k}\lvert K(a,b)\rvert^2=q^2\,T_2,\qquad\sum_{a,b\in k}\lvert K(a,b)\rvert^4=q^2\,T_4,
$$

where $T_2$ counts $(x_1,x_3)\in(k^\times)^2$ with $x_1=x_3$ and $x_1^{-1}=x_3^{-1}$, and $T_4$ counts $(x_1,x_2,x_3,x_4)\in(k^\times)^4$ with

$$
x_1+x_2=x_3+x_4,\qquad x_1^{-1}+x_2^{-1}=x_3^{-1}+x_4^{-1}.
$$

Clearly $T_2=q-1$. For $T_4$, let $s=x_1+x_2$. If $s\ne0$, the second equation reads $s/(x_1x_2)=s/(x_3x_4)$, so $x_1x_2=x_3x_4$, and $\{x_3,x_4\}$ is the root multiset of the same quadratic $X^2-sX+x_1x_2$. This gives two ordered choices if $x_1\ne x_2$ and one if $x_1=x_2$. If $s=0$, then $x_2=-x_1$ and $x_4=-x_3$, and the second equation holds automatically, which gives $(q-1)^2$ solutions.

For odd $q$, there are $(q-1)(q-2)$ pairs with $s\ne0$, among them the $q-1$ pairs with $x_1=x_2$. So $T_4=2(q-1)(q-2)-(q-1)+(q-1)^2=3(q-1)(q-2)$. For even $q$, $x_1=x_2$ forces $s=0$, and $T_4=2(q-1)(q-2)+(q-1)^2=(q-1)(3q-5)$.

Now remove the pairs with $ab=0$ using Lemma 1(3): they contribute $(q-1)^j+2(q-1)$ for $j=2,4$. By Lemma 1(1) each value $K(1,n)$ with $n\ne0$ occurs for exactly $q-1$ pairs with $ab=n$. Dividing by $q-1$,

$$
\sum_nK(1,n)^2=q^2-(q-1)-2=q^2-q-1,\qquad \sum_nK(1,n)^4=\frac{q^2T_4}{q-1}-(q-1)^3-2,
$$

which is $3q^2(q-2)-(q-1)^3-2=2q^3-3q^2-3q-1$ for odd $q$ and $q^2(3q-5)-(q-1)^3-2=2q^3-2q^2-3q-1$ for even $q$. Lemma 1(2) lets us drop the absolute values. $\square$

**Corollary 1 (exponent $3/4$).** If $ab\ne0$, then $\lvert K(a,b)\rvert<2^{1/4}q^{3/4}$.

**Proof.** $K(a,b)=K(1,ab)$ is one term of the fourth moment, and all terms are nonnegative. $\square$

**Corollary 2 (the order $\sqrt q$ is attained).** For every $q$ there is $n\in k^\times$ with

$$
K(1,n)^2\ge\frac{\sum_nK(1,n)^4}{\sum_nK(1,n)^2}=2q-1-\frac{2q+2}{q^2-q-1}\quad(q\ \text{odd}).
$$

**Proof.** $\sum K^4\le\max_nK^2\cdot\sum K^2$. $\square$

So no bound $\lvert K\rvert\le C\sqrt q$ with $C<\sqrt2$ can hold for all $n$ once $q$ is large. The script confirms both moment identities for all odd primes $p<200$, for $q=9,25,27$ and for $q=2,4,8,16$, and confirms $T_4=3(p-1)(p-2)$ by direct count for $p<30$. For $p=101$ the corollaries give $\lvert K\rvert<37.89$ and $\max\lvert K\rvert\ge14.18$, while the true maximum is $19.29$ and the Weil bound is $20.10$.

Salié quotes Estermann's bound $\lvert S(u,v;q)\rvert\le d\bigl(q/(u,q)\bigr)^{3/4}q^{3/4}(u,q)^{1/4}$ for every modulus $q$, with $d$ the divisor function. Kloosterman's 1926 paper was not read for this page, so the moment argument above is not attributed to it. [Salié 1932, (8), p. 92](../sources/SOURCES.md#ch05-kloosterman-weil-sources)

## Theorem 3. The polynomial $1+Kt+qt^2$ [Expository]

Let $a,b\in k^\times$ and factor $1+K(a,b)\,t+q\,t^2=(1-\alpha t)(1-\beta t)$ over $\mathbb C$. Then for every $m\ge1$

$$
K_m(a,b)=-(\alpha^m+\beta^m),\qquad \alpha+\beta=-K(a,b),\qquad \alpha\beta=q .
$$

The proof follows the [Hasse–Davenport page](05-hasse-davenport-lifting.md) step by step. There a character of monic polynomials records the first and last coefficients, and its generating series is $1+Gt$. Here the character records the first coefficient and the sum of reciprocal roots, and its generating series is $1+Kt+qt^2$.

**Definitions.** Let $\mathcal M^*$ be the set of monic $f\in k[T]$ with $f(0)\ne0$, and $\mathcal P^*$ the monic irreducibles other than $T$. For $f=T^d+c_1T^{d-1}+\cdots+c_d\in\mathcal M^*$ put

$$
s(f)=-c_1,\qquad r(f)=-\frac{c_{d-1}}{c_d}=-\frac{f'(0)}{f(0)},\qquad \lambda(f)=\psi\bigl(a\,s(f)+b\,r(f)\bigr),
$$

with $c_0=1$, and $s(1)=r(1)=0$. If $f=\prod_i(T-x_i)$ over an extension, then $s(f)=\sum_ix_i$ and $r(f)=\sum_ix_i^{-1}$, because $f'/f=\sum_i(T-x_i)^{-1}$.

**Lemma 3.** (a) $\lambda(fg)=\lambda(f)\lambda(g)$ on $\mathcal M^*$. (b) $\sum_{f\in\mathcal M^*}\lambda(f)\,t^{\deg f}=1+K(a,b)\,t+q\,t^2$.

**Proof.** (a) $s$ is additive, as on the Hasse–Davenport page. $r$ is additive because $(fg)'/(fg)=f'/f+g'/g$. Then use additivity of $\psi$.

(b) Degree $1$: $f=T-x$ with $x\ne0$ has $s=x$ and $r=x^{-1}$, so the coefficient is $\sum_{x\ne0}\psi(ax+bx^{-1})=K(a,b)$. Degree $2$: $f=T^2+c_1T+c_2$ with $c_2\ne0$ has $s=-c_1$ and $r=-c_1/c_2$, so the coefficient is

$$
\sum_{c_2\ne0}\ \sum_{c_1\in k}\psi\bigl(-c_1(a+b/c_2)\bigr)=q\cdot\#\{c_2\ne0:\ a+b/c_2=0\}=q,
$$

since exactly $c_2=-b/a$ qualifies. Degree $d\ge3$: the coefficients $c_1$ and $c_{d-1}$ are different coordinates, and $c_1$ runs over $k$ independently of the others. The sum over $c_1$ of $\psi(-ac_1)$ vanishes because $a\ne0$. $\square$

**Proof of Theorem 3.** Unique factorization in $k[T]$ restricts to $\mathcal M^*$, since a factor of $f$ with $f(0)\ne0$ has nonzero constant term. Lemma 5 of the Hasse–Davenport page applies verbatim to $\lambda$ on $\mathcal M^*$ and $\mathcal P^*$: the coefficient of $t^m$ in the logarithmic derivative $D(L)=tL'/L$ of $L=1+Kt+qt^2$ is $\sum_{d\mid m}\sum_{P\in\mathcal P^*,\ \deg P=d}d\,\lambda(P)^{m/d}$. [Lemma 5](05-hasse-davenport-lifting.md#lemma-5-euler-product-and-logarithmic-derivative-expository)

Now sort $k_m^\times$ by minimal polynomials, as in [Lemma 3 of that page](05-hasse-davenport-lifting.md#lemma-3-sorting-k-by-minimal-polynomials-expository). The elements of $k_m^\times$ are exactly the roots of the $P\in\mathcal P^*$ with $\deg P\mid m$, each fibre having $\deg P$ elements. Let $x$ have minimal polynomial $P$ of degree $d$, and let $E=k(x)$. [Lemma 2(4)](05-hasse-davenport-lifting.md#lemma-2-frobenius-orbits-and-minimal-polynomials-expository) gives $\mathrm{Tr}_{k_m/k}(x)=\frac md\,s(P)$. The same lemma applied to $x^{-1}$, whose conjugates are the inverses of the conjugates of $x$, gives $\mathrm{Tr}_{k_m/k}(x^{-1})=\frac md\,\mathrm{Tr}_{E/k}(x^{-1})=\frac md\,r(P)$. Since $a,b\in k$,

$$
\psi_m(ax+bx^{-1})=\psi\Bigl(\frac md\bigl(a\,s(P)+b\,r(P)\bigr)\Bigr)=\lambda(P)^{m/d}.
$$

Summing over the fibres gives $K_m(a,b)=\sum_{d\mid m}\sum_{\deg P=d}d\,\lambda(P)^{m/d}$, the coefficient of $t^m$ in $D(L)$. On the other hand $D(L)=D(1-\alpha t)+D(1-\beta t)=-\sum_{m\ge1}(\alpha^m+\beta^m)t^m$. $\square$

**Remarks.** (1) The Hasse–Davenport relation is the one-root case of the same mechanism. There $L=1+Gt$ has the single inverse root $-G$, and the coefficient of $t^m$ in $D(L)$ gives $G_m=-(-G)^m$.

(2) Theorem 3 turns the Weil bound into a statement about two numbers. The discriminant of $X^2+KX+q$ is $K^2-4q$. Hence $\lvert K\rvert\le2\sqrt q$ holds exactly when $\alpha$ and $\beta$ are complex conjugates, and then $\lvert\alpha\rvert^2=\alpha\beta=q$. Conversely $\lvert\alpha\rvert=\lvert\beta\rvert=\sqrt q$ gives $\lvert K\rvert=\lvert\alpha+\beta\rvert\le2\sqrt q$.

(3) Over $\mathbb F_{q^2}$ the theorem gives $K_2=2q-K^2$. For $q=5$ this is the value $(13+3\sqrt5)/2$ of the first example.

## Lemma 4. Power sums control their roots [Expository]

Let $\gamma_1,\dots,\gamma_r$ be nonzero complex numbers, repetitions allowed, and let $R>0$ and $C$ satisfy

$$
\Bigl\lvert\sum_{j=1}^r\gamma_j^m\Bigr\rvert\le C R^m\qquad\text{for all } m\ge1 .
$$

Then $\lvert\gamma_j\rvert\le R$ for every $j$.

**Proof.** Let $\rho=\max_j\lvert\gamma_j\rvert$, let $J$ be the set of $j$ with $\lvert\gamma_j\rvert=\rho$, and put $z_j=\gamma_j/\rho$ for $j\in J$. Then $\rho^{-m}\sum_j\gamma_j^m=S_m+\epsilon_m$ with $S_m=\sum_{j\in J}z_j^m$ and $\epsilon_m\to0$. The averaging argument in the proof of [Theorem 4(2) of the Gauss-sum companion](05-gauss-jacobi-fermat.md) shows that $\frac1M\sum_{m\le M}\lvert S_m\rvert^2$ tends to the number of pairs $(i,j)\in J^2$ with $z_i=z_j$, which is at least $\lvert J\rvert\ge1$. Hence $\lvert S_m\rvert\ge1/2$ for infinitely many $m$, and for those $m$ with $\lvert\epsilon_m\rvert<1/4$ we get $\rho^m/4\le CR^m$. Letting $m\to\infty$ along them gives $\rho\le R$. $\square$

The constant $C$ disappears in the conclusion. This is how a bound with an unspecified constant becomes the sharp constant $2$ below. Step 3 of [Theorem 6.3](06-stepanovs-method-and-multiplicity.md#642-linear-independence-of-frobenius-powers-and-the-stepanovbombieri-theorem) reaches the same conclusion with poles of a rational function.

## Theorem 4. The Artin–Schreier curve of a Kloosterman sum [Expository]

Let $a,b\in k^\times$, let $\psi=\psi_0$, and let $C_{a,b}$ be the curve over $k$ with affine equation

$$
y^p-y=ax+\frac bx,\qquad x\ne0 .
$$

1. For every $m\ge1$, the number of $(x,y)\in k_m^\times\times k_m$ on $C_{a,b}$ is $q^m-1+\sum_{c\in\mathbb F_p^\times}K_m(ca,cb)$.
2. The function field $k(x,y)$ is a cyclic extension of degree $p$ of $k(x)$ with constant field $k$. Its smooth projective model $\bar C_{a,b}$ has genus $p-1$, and exactly one point above $x=0$ and one above $x=\infty$, both rational over $k$. Every other point of $\bar C_{a,b}$ is a point of the affine curve.
3. Consequently $\#\bar C_{a,b}(k_m)=q^m+1+\sum_{c\in\mathbb F_p^\times}K_m(ca,cb)$.

**Proof.** (1) Write $v=ax+b/x$. By the [finite-field trace test](06-artin-schreier.md#finite-field-trace-test) over $k_m$, the equation $y^p-y=v$ has $p$ solutions in $k_m$ if $\mathrm{Tr}_{k_m/\mathbb F_p}(v)=0$ and none otherwise. By orthogonality on $\mathbb F_p$ this number is $\sum_{c\in\mathbb F_p}e(c\,\mathrm{Tr}_{k_m/\mathbb F_p}(v)/p)=\sum_{c\in\mathbb F_p}\psi_{0,m}(cv)$, where $\psi_{0,m}=\psi_0\circ\mathrm{Tr}_{k_m/k}$. Sum over $x\in k_m^\times$. The term $c=0$ gives $q^m-1$, and the term $c\ne0$ gives $K_m(ca,cb)$.

(2) The function $v$ has a simple pole at $x=\infty$. By the [pole test](06-artin-schreier.md#pole-at-infinity), applied over an algebraic closure $\bar k$, $v\notin\wp(\bar k(x))$. So $X^p-X-v$ is irreducible over $\bar k(x)$ and $k$ is algebraically closed in $k(x,y)$. Above a point $x_0\ne0,\infty$ the polynomial $Y^p-Y-v(x_0)$ has derivative $-1$, so the cover is unramified there and the points above $x_0$ are the affine points.

At $x=\infty$ let $P$ be a point above it, with valuation $v_P$. From $p\,v_P(y)=v_P(y^p-y)=v_P(v)=e\cdot(-1)$, where $e$ is the ramification index, we get $p\mid e$, so $e=p$, the point is unique, and its residue field is $k$. Thus $v_P(y)=-1$, and $\pi=1/y$ is a uniformizer, while $t=1/x$ has $v_P(t)=p$. Multiplying the equation by $t$ gives $t(\pi^{-p}-\pi^{-1})=a+bt^2$. Differentiating with respect to $\pi$ in characteristic $p$,

$$
\frac{dt}{d\pi}\bigl(\pi^{-p}-\pi^{-1}-2bt\bigr)=-t\,\pi^{-2}.
$$

The bracket has order $-p$ and the right side has order $p-2$, so $dt/d\pi$ has order $2p-2$. By the definition of the different exponent in the [Riemann–Hurwitz companion](06-riemann-hurwitz.md#function-fields-and-the-characteristic-boundary), $\delta_P=2(p-1)$. The substitution $x\mapsto1/x$ exchanges $a$ and $b$ and gives the same at $x=0$. The wild Riemann–Hurwitz formula for $x:\bar C_{a,b}\to\mathbb P^1$ of degree $p$ reads $2g-2=p(-2)+2\cdot2(p-1)$, so $g=p-1$. (3) is the sum of (1) and the two rational points at $x=0,\infty$. $\square$

For odd $p$ the genus can also be read from a plane model. Put $w=2ax-(y^p-y)$. Then $w^2=(y^p-y)^2-4ab$, and the right side has $2p$ distinct roots, because $y^p-y=\pm2\sqrt{ab}$ each has $p$ simple roots. This is the [two-sheeted cover](06-riemann-hurwitz.md) of a squarefree polynomial of degree $2p$, of genus $p-1$. Counting its points fibre by fibre over $u=y^p-y$ leads to the sums $\sum_u\psi(cu)\chi(u^2-4ab)=K(ca,cb)$, which is the mixed form of $K$ found after Theorem 1 and the form used by Weil.

## Theorem 5. The Weil bound [Expository]

Let $a,b\in k^\times$. Then the numbers $\alpha,\beta$ of Theorem 3 satisfy $\lvert\alpha\rvert=\lvert\beta\rvert=\sqrt q$. Consequently, for every $m\ge1$,

$$
\lvert K_m(a,b)\rvert\le2q^{m/2},\qquad\text{in particular}\qquad \lvert K(a,b;p)\rvert\le2\sqrt p\quad(p\nmid ab).
$$

**Proof.** By the conventions it suffices to take $\psi=\psi_0$. For $c\in\mathbb F_p^\times$ let $\alpha_c,\beta_c$ be the numbers of Theorem 3 for $(ca,cb)$, so $\alpha_1=\alpha$ and $\beta_1=\beta$. [Theorem 6.3](06-stepanovs-method-and-multiplicity.md#642-linear-independence-of-frobenius-powers-and-the-stepanovbombieri-theorem), applied to the smooth projective geometrically connected curve $\bar C_{a,b}$ of genus $p-1$ over $k_m$, gives $\lvert\#\bar C_{a,b}(k_m)-(q^m+1)\rvert\le2(p-1)q^{m/2}$. By Theorems 4(3) and 3,

$$
\Bigl\lvert\sum_{c\in\mathbb F_p^\times}\bigl(\alpha_c^m+\beta_c^m\bigr)\Bigr\rvert=\Bigl\lvert\sum_{c}K_m(ca,cb)\Bigr\rvert\le2(p-1)q^{m/2}\qquad(m\ge1).
$$

The $2(p-1)$ numbers $\alpha_c,\beta_c$ are nonzero, since $\alpha_c\beta_c=q$. Lemma 4 with $R=\sqrt q$ gives $\lvert\alpha_c\rvert,\lvert\beta_c\rvert\le\sqrt q$ for all $c$, in particular $\lvert\alpha\rvert,\lvert\beta\rvert\le\sqrt q$. Since $\lvert\alpha\rvert\lvert\beta\rvert=q$, both are equal to $\sqrt q$. Then $\lvert K_m\rvert=\lvert\alpha^m+\beta^m\rvert\le2q^{m/2}$. $\square$

**What each ingredient does.** The point count alone bounds only the sum of the $p-1$ conjugates $K(ca,cb)$ of Lemma 1(4). For $q=p=101$ it gives $\lvert\sum_cK(c,c)\rvert\le200\sqrt{101}$, which says nothing about a single term. Theorem 3 isolates one sum as a function of two numbers, and Lemma 4 then extracts their size from the count over all extensions. Only for $p=2$, where $\mathbb F_2^\times$ is trivial, does Theorem 6.3 give $\lvert K\rvert\le2\sqrt q$ directly, for the genus-one curve $y^2+y=ax+b/x$.

**Comparison with Chapter 6.** [Corollary 6.4(2)](06-stepanovs-method-and-multiplicity.md#643-bridge-to-multiplicative-and-additive-character-sums-over-finite-fields) bounds $\sum_x\psi(f(x))$ for a polynomial $f$, whose curve has one pole. Its last step splits the zeta function into Artin $L$-functions and does not prove that splitting. Kloosterman sums have two poles, at $0$ and $\infty$. For them Theorem 3 replaces the splitting by an explicit polynomial identity, so the argument on this page uses Theorem 6.3 only as a point count.

**Numerical check.** For $q=2,3,5,7,4,9$ and $a=b=1$ the script finds $\lvert\alpha\rvert=\lvert\beta\rvert=\sqrt q$ to $10^{-9}$, confirms Theorem 3 for $q^m\le2500$, and counts the points of $\bar C_{1,1}$ directly. For example, for $q=5$ the counts $12,52,72,612$ for $m=1,\dots,4$ lie within $2(p-1)q^{m/2}=17.9,40,89.4,200$ of $q^m+1$. Over $\mathbb F_{25}$ and $\mathbb F_{27}$ the largest $\lvert K(1,n)\rvert$ are $9.854$ and $10.000$, against $10$ and $10.392$.

## Theorem 6. Composite moduli [Expository]

For squarefree $c\ge1$ and all integers $a,b$,

$$
\lvert S(a,b;c)\rvert\le\tau(c)\,\gcd(a,b,c)^{1/2}\,c^{1/2},
$$

where $\tau(c)$ is the number of divisors of $c$.

**Proof.** For a prime $c=p$: if $p\nmid ab$ use Theorem 5. If $p$ divides exactly one of $a,b$, then $\lvert S\rvert=1$ by Lemma 1(3). If $p\mid a$ and $p\mid b$, then $\lvert S\rvert=p-1<2\sqrt p\cdot\sqrt p$. In every case $\lvert S(a,b;p)\rvert\le2\gcd(a,b,p)^{1/2}p^{1/2}$. For squarefree $c$, Lemma 2 factors $S(a,b;c)$ into sums modulo the primes $p\mid c$, with $\gcd(a\bar c_2,b\bar c_2,p)=\gcd(a,b,p)$. Multiply the prime bounds and use $\tau(c)=2^{\omega(c)}$. $\square$

**Counter-controls.** The constant $2$ of Theorem 5 does not survive composite moduli, and the gcd factor cannot be dropped.

- *Squarefree moduli.* The smallest product of two odd primes with $\lvert S(1,1;c)\rvert>2\sqrt c$ is $c=671=11\cdot61$, where $\lvert S(1,1;671)\rvert=56.836>51.807=2\sqrt{671}$. Both prime factors have angles near $0$ or $\pi$, and the product of two numbers of size nearly $2\sqrt p$ has size nearly $4\sqrt c=\tau(c)\sqrt c$.
- *Square factors.* Below $400$ the moduli with $\lvert S(1,1;c)\rvert>2\sqrt c$ are $117,135,144,176,225,279,297,351,387$, for example $\lvert S(1,1;144)\rvert=26>24$. Each of them is divisible by the square of a prime.
- *Common factors.* $S(7,7;49)=14.342>14=2\sqrt{49}$ and $S(5,10;25)=-16.180$, against $2\sqrt{25}=10$. Here $\gcd(a,b,c)=7$ or $5$, and the bound $\tau(c)\gcd(a,b,c)^{1/2}c^{1/2}$ gives $55.6$ and $33.5$. In the extreme case $S(0,0;c)=\varphi(c)$.

The script confirms the bound $\tau(c)\gcd(a,b,c)^{1/2}c^{1/2}$ on $21{,}299$ triples with $c<120$, including prime powers. For prime powers this page proves nothing. Salié expressed $S(u,v;p^m)$, $m>1$, $(uv,p)=1$, through Gauss sums and deduced $\lvert S\rvert<C\sqrt q$, and Estermann proved the divisor bound for all moduli. [Salié 1932, (7)–(7a), p. 92; Estermann 1961](../sources/SOURCES.md#ch05-kloosterman-weil-sources)

## Remarks [Expository]

**Weil's route.** Weil did not use the curve $y^p-y=ax+b/x$. He bounded $\sum_x\psi(x)\chi(x^2-a)$ by $2\sqrt q$, using the Riemann hypothesis for the zeta function of an abelian extension of $k(t)$, and quoted an "elementary transformation" of Davenport that turns this mixed sum into the Kloosterman sum with $4cd=a$. That transformation is the identity $K(1,n)=\sum_u\psi(u)\chi(u^2-4n)$ after Theorem 1, and the curve behind it is the plane model after Theorem 4. [Weil 1948, (5), p. 206, and p. 207](../sources/SOURCES.md#ch05-kloosterman-weil-sources)

**Sato–Tate.** Write $K(a,1;p)=2\sqrt p\cos\theta_{p,a}$ with $\theta_{p,a}\in[0,\pi]$. Katz proved that, as $p\to\infty$, the $p-1$ angles $\theta_{p,a}$ with $a\in\mathbb F_p^\times$ become equidistributed for the measure $\frac2\pi\sin^2\theta\,d\theta$. This is stated here and not proved. [Katz 1988](../sources/SOURCES.md#ch05-kloosterman-weil-sources) [Paper] Theorem 2 is consistent with it: the averages of $(K/\sqrt q)^2$ and $(K/\sqrt q)^4$ over $n$ are $(q^2-q-1)/(q(q-1))\to1$ and $(2q^3-3q^2-3q-1)/(q^2(q-1))\to2$, and $\int_0^\pi(2\cos\theta)^{2j}\frac2\pi\sin^2\theta\,d\theta$ is $1$ for $j=1$ and $2$ for $j=2$. For $p=1009$ the script finds $1.00000$ and $1.99900$. The distribution of $\theta_{p,a}$ for fixed $a$ as $p$ varies is not known. [Open]

**Relation to `core_gm` and to Chapter 6.** The proof body of `core_gm` combines `ch_core`, `ch_top`, `charsA`, `gmA_eq`, `sigA_le` and `hostFactsS`. Its finite Fourier analysis is the character projection of [§5.3.2](05-the-square-root-barrier-core-gm.md#532-subgroup-projection-psia-gma-siga-and-the-two-hypothesis-packages-eath-coreath), and its exponent $1/2$ comes from the balance $x/m+m$. No Kloosterman sum, Salié sum or Weil bound for exponential sums enters it. Chapter 6 reads `each_unit_bound_statement` as a characteristic-zero analogue of Step 1 of Theorem 6.3, the step consumed here. The present page uses that step only for a curve over a finite field and adds no edge to the route. It leaves the hypothesis packages `EAtH` and `CoreAtH` unchanged. Its role is to show the full classical chain in one example: the exact identity gives the form $-(\alpha^m+\beta^m)$, multiplicity gives some square-root bound, and averaging over $m$ gives the sharp constant.

## Reading the formal sources [Lean, read]

**Mathlib.** A text search of the pinned Mathlib tree for "Kloosterman" and "Salié" finds no declaration. The Gauss-sum identities used through Theorem 1 of the Gauss-sum companion are read there.

**The archive A2.** A text search of `lean/src` finds Kloosterman-named declarations of two kinds, neither of which is a finite-field exponential sum.

- `Formalism.FourierDecayAlt.KB.KloostDens` (`Formalism/HermitianCurvature/RealInputsClosedAdmissibleSettings.lean:254`) is a proposition about smooth compactly supported functions $\Psi$ on $n\times n$ complex matrices supported where the determinant is nonzero: if a certain orbital integral `U.PhiTop` of $\Psi$ vanishes on the diagonal cell, it vanishes at every local point. Its proof `Formalism.FourierDecayAlt.P.kloosterman_density` assembles four integral lemmas. This is a "Kloosterman integral" in the sense of relative trace formulas, an archimedean object.
- `Formalism.L2.SG.RowsOther.KppDiag` (`Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RowsOther.lean:21`) bounds the norm of the diagonal part of a family of terms in a Hilbert space by $du\cdot e^{-kf\log k}$. The theorems `kloostermanDiagonal_of_type`, `kloostermanCosetSum_le` and `kloostermanTermA_nonneg` in namespace `Formalism.L2.SG.KappaOffDiagonal` supply it from lattice-label sums and positivity. No character sum appears.

The archive contains no declaration mentioning Stepanov, Hasse–Weil or Salié; its Artin–Schreier declarations concern Witt vectors and local fields, not point counts on curves. For the three names `kloosterman_density`, `kloostermanDiagonal_of_type` and `kloostermanCosetSum_le`, the book's export-closure tool reported that they are absent from its index of the main-theorem export. [Declaration map](../sources/SOURCES.md#ch05-kloosterman-weil-sources)
