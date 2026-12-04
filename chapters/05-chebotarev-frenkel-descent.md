# Chebotarev's minor theorem by descent at $1-\zeta$

## Motivation

The [support companion](FINITE_ABELIAN_FOURIER_SUPPORT_AND_EQUALITY_TEXTBOOK_EN.md) proves that a nonzero function on a finite abelian group $G$ satisfies $|\operatorname{supp}f|\cdot|\operatorname{supp}\widehat f|\ge|G|$. It also shows that equality holds exactly for nonzero multiples of a character times the indicator of a coset of a subgroup. The [prime cyclic companion](PRIME_CYCLIC_FOURIER_UNCERTAINTY_TEXTBOOK_EN.md) proves Tao's stronger bound $|\operatorname{supp}f|+|\operatorname{supp}\widehat f|\ge p+1$ on $\mathbb Z/p\mathbb Z$. Its key input is Chebotarev's theorem that every square minor of the Fourier matrix of prime order is nonzero, proved there by evaluating an integral Vandermonde quotient modulo $p$.

This page gives a second proof of Chebotarev's theorem, following P. E. Frenkel. Instead of dividing the minor by the Vandermonde product, it reduces a hypothetical kernel vector modulo the prime element $1-\zeta$ of $\mathbb Z[\zeta]$ and counts the multiplicity of the root $1$ of a sparse polynomial over $\mathbb F_p$. Two hand calculations come first. On $\mathbb Z/6\mathbb Z$ a subgroup indicator attains equality in the product bound, but the support-sum bound fails, so prime order is needed. At $p=5$ we compute one $3\times3$ minor and see both why it is nonzero and why naive reduction modulo $1-\zeta$ loses this information.

## Two hand calculations [Expository]

Write $\zeta_n=\exp(2\pi i/n)$ and use the averaged forward coefficient
$$
\widehat f(k)=\frac1n\sum_{x=0}^{n-1}f(x)\,\zeta_n^{-kx},
$$
as in the two companions above. The Fourier matrix has row index $k$ and column index $x$, with entries $\zeta_n^{-kx}$.

### A subgroup of $\mathbb Z/6\mathbb Z$: product equality without the sum bound

Let $H=\{0,2,4\}$ and $f=\mathbf 1_H$. Put $\omega=\zeta_6^{-2}$, a primitive cube root of unity. Then
$$
6\widehat f(k)=1+\omega^k+\omega^{2k}=
\begin{cases}3,& k\in\{0,3\},\\ 0,& k\in\{1,2,4,5\}.\end{cases}
$$
For $3\nmid k$ the number $\omega^k$ is a primitive cube root of unity, so $1+\omega^k+\omega^{2k}=0$. Hence $\operatorname{supp}f=\{0,2,4\}$ and $\operatorname{supp}\widehat f=\{0,3\}=H^\perp$. The product of the support sizes is $3\cdot2=6=|G|$, so $f$ is an equality case of the product theorem, and the sum is $3+2=5$. The analogue of Tao's bound at order $6$ would require a sum of at least $7$. The complementary subgroup $K=\{0,3\}$ behaves the same way, since $6\widehat{\mathbf 1_K}(k)=1+(-1)^k$ is $2$ on $\{0,2,4\}$ and $0$ elsewhere. Again the product is $6$ and the sum is $5$.

A modulated coset shows the full shape of the equality cases. Take $g(x)=\zeta_6^{x}\mathbf 1_{1+H}(x)$, so $g$ is supported on $\{1,3,5\}$. With $j=1-k$,
$$
6\widehat g(k)=\sum_{x\in\{1,3,5\}}\zeta_6^{jx}=\zeta_6^{j}\bigl(1+\zeta_6^{2j}+\zeta_6^{4j}\bigr).
$$
The bracket is $3$ when $3\mid j$ and $0$ otherwise. Thus $\widehat g=\tfrac12\delta_1-\tfrac12\delta_4$, because $\zeta_6^{-3}=-1$. The Fourier support $\{1,4\}$ is the coset $1+H^\perp$, as the coset lemma of the support companion predicts.

The failure has a matrix form. Rows $k=0,3$ and columns $x=0,2$ of the order-six Fourier matrix are all ones, because $\zeta_6^{-3\cdot2}=1$. The corresponding $2\times2$ minor is $0$, so Chebotarev's conclusion fails at order $6$. An exact enumeration finds $36$ singular $2\times2$ minors among the $225$. Frenkel's argument fails at its first step: $\Phi_6(X)=X^2-X+1$ gives $(1-\zeta_6)(1-\zeta_6^{5})=\Phi_6(1)=1$, so $1-\zeta_6$ is a unit and there is no residue field to reduce into.

### A $3\times3$ minor at order five

Let $\zeta=\zeta_5$ and $q=\zeta^{-1}$. Take rows $k\in\{0,1,2\}$ and columns $x\in\{0,1,3\}$. Using $q^5=1$, the submatrix and its determinant are
$$
D=\det\begin{pmatrix}1&1&1\\ 1&q&q^3\\ 1&q^2&q\end{pmatrix}
=(q^2-q^5)-(q-q^3)+(q^2-q)
=q^3+2q^2-2q-1 .
$$
Substitute $q=\zeta^4=-1-\zeta-\zeta^2-\zeta^3$, $q^2=\zeta^3$ and $q^3=\zeta^2$ to get
$$
D=1+2\zeta+3\zeta^2+4\zeta^3 .
$$
Since $\Phi_5$ is irreducible of degree $4$, the numbers $1,\zeta,\zeta^2,\zeta^3$ are linearly independent over $\mathbb Q$. Hence $D\ne0$.

Two further views of the same number illustrate the general proofs. First, $D=(q-1)(q^2+3q+1)$. Put $t=1-q$, which is an associate of $1-\zeta$ by Lemma 2 below. Then $q^2+3q+1=5-5t+t^2$. Lemma 2 shows that $5$ has valuation $4$ at $1-\zeta$, so the three terms have valuations $4$, $5$ and $2$. The sum has valuation exactly $2$, and $D$ has valuation $1+2=3=\binom32$. This agrees with the corollary at the end of the next section. Second, reducing the matrix modulo $1-\zeta$ sends every entry to $1$, giving a singular matrix over $\mathbb F_5$. The reduction must therefore be applied to a better-chosen object. Frenkel applies it to the coefficients of a kernel vector after clearing all common factors of $1-\zeta$. In Tao's route, the integral quotient $Q(1,1,1)$ equals $(1\cdot3\cdot2)/(0!\,1!\,2!)=3$, a unit modulo $5$.

## Definitions and normalization

Let $p$ be prime, $\zeta=\zeta_p$ and $\pi=1-\zeta$. We use the ring $\mathbb Z[\zeta]$ of integer polynomial expressions in $\zeta$. The [cyclotomic reduction lemma](PRIME_CYCLIC_FOURIER_UNCERTAINTY_TEXTBOOK_EN.md#reduction-of-cyclotomic-integers-expository) of the prime companion proves that $\Phi_p(X)=1+X+\cdots+X^{p-1}$ is irreducible over $\mathbb Q$. It also gives a ring homomorphism
$$
\varepsilon:\mathbb Z[\zeta]\to\mathbb F_p,\qquad \varepsilon(\zeta)=1,
$$
which sends each integer to its residue. Since $\Phi_p$ is irreducible of degree $p-1$, the numbers $1,\zeta,\ldots,\zeta^{p-2}$ form a basis of $\mathbb Q(\zeta)$ over $\mathbb Q$ and each element of $\mathbb Z[\zeta]$ has unique integer coordinates in this basis.

For a polynomial $g$ over a field and an element $a$, the multiplicity $\operatorname{mult}_a(g)$ is the largest $m$ with $(x-a)^m\mid g$, for $g\ne0$. We write $N(g)$ for the number of nonzero coefficients of $g$. For $c\in\mathbb Z[\zeta]$ nonzero, $v(c)$ is the largest $r\ge0$ with $c\in\pi^r\mathbb Z[\zeta]$. Lemma 2 shows that this is finite.

## Lemmas

### Lemma 1. The residue field at $1-\zeta$ [Expository]

The kernel of $\varepsilon$ is $\pi\mathbb Z[\zeta]$. Hence $\mathbb Z[\zeta]/(\pi)\cong\mathbb F_p$, and $(\pi)$ is a prime ideal.

**Proof.** Since $\varepsilon(\pi)=0$, the ideal $(\pi)$ lies in the kernel. Conversely, write $c=A(\zeta)$ with $A\in\mathbb Z[X]$. Division by the monic polynomial $X-1$ gives $A(X)=A(1)+(X-1)B(X)$ with $B\in\mathbb Z[X]$. Hence $c=A(1)-\pi B(\zeta)$ and $\varepsilon(c)$ is the residue of $A(1)$. If $\varepsilon(c)=0$ then $p\mid A(1)$. The roots of $\Phi_p$ are the $p-1$ distinct numbers $\zeta^j$ with $1\le j\le p-1$, so $\Phi_p(X)=\prod_{j=1}^{p-1}(X-\zeta^j)$. Evaluating at $1$ gives
$$
p=\prod_{j=1}^{p-1}(1-\zeta^j).
$$
The factor $j=1$ is $\pi$, so $p\in(\pi)$ and therefore $c\in(\pi)$. The map $\varepsilon$ is onto because it sends $1$ to $1$. A quotient that is a field means the ideal is prime. $\square$

### Lemma 2. Associates of $1-\zeta$ and finite valuation [Expository]

For $p\nmid b$, the element $1-\zeta^b$ equals $\pi u_b$ with $u_b$ a unit of $\mathbb Z[\zeta]$. Consequently $p=u\,\pi^{p-1}$ for a unit $u$. Every nonzero $c\in\mathbb Z[\zeta]$ has finite $v(c)$, and $v(cd)=v(c)+v(d)$ for nonzero $c,d$.

**Proof.** We may take $1\le b\le p-1$. Then
$$
\frac{1-\zeta^b}{1-\zeta}=1+\zeta+\cdots+\zeta^{b-1}\in\mathbb Z[\zeta].
$$
Choose $b'\ge1$ with $bb'\equiv1\pmod p$. Then $\zeta=(\zeta^b)^{b'}$ and
$$
\frac{1-\zeta}{1-\zeta^b}=1+\zeta^b+\cdots+\zeta^{b(b'-1)}\in\mathbb Z[\zeta].
$$
The two quotients are inverse to each other, so $u_b$ is a unit. Substituting into the product formula for $p$ in Lemma 1 gives $p=\pi^{p-1}\prod_bu_b$.

Suppose $c\ne0$ lies in $\pi^{r(p-1)}\mathbb Z[\zeta]$. Since $\pi^{p-1}$ is $p$ times a unit, $c=p^rd$ with $d\in\mathbb Z[\zeta]$. By uniqueness of coordinates in the basis $1,\ldots,\zeta^{p-2}$, every integer coordinate of $c$ is divisible by $p^r$. A nonzero coordinate bounds $r$, so $v(c)$ is finite.

For additivity write $c=\pi^{v(c)}c'$ and $d=\pi^{v(d)}d'$ with $c',d'\notin(\pi)$. Then $cd=\pi^{v(c)+v(d)}c'd'$, and $c'd'\notin(\pi)$ because $(\pi)$ is prime. If $cd$ were in $\pi^{v(c)+v(d)+1}\mathbb Z[\zeta]$, cancelling the nonzero factor $\pi^{v(c)+v(d)}$ in the domain $\mathbb Z[\zeta]$ would put $c'd'$ in $(\pi)$. $\square$

### Lemma 3. Frenkel's multiplicity bound [Expository]

Let $g\in\mathbb F_p[x]$ be nonzero of degree less than $p$, and let $a\in\mathbb F_p^\times$. Then
$$
\operatorname{mult}_a(g)<N(g).
$$

**Proof.** Induct on $\deg g$. A nonzero constant has multiplicity $0$ at $a$ and one nonzero coefficient. Let $1\le k=\deg g<p$ and assume the claim in degrees below $k$.

If $g(0)=0$, write $g=xg_1$. The factor $x$ does not vanish at $a\ne0$, so $\operatorname{mult}_a(g)=\operatorname{mult}_a(g_1)$. Also $N(g)=N(g_1)$ and $\deg g_1<k$, so the claim for $g_1$ gives it for $g$.

If $g(0)\ne0$, consider the derivative $g'$. Writing $g=\sum_{j=0}^kc_jx^j$, we have $g'=\sum_{j=1}^kjc_jx^{j-1}$. For $1\le j\le k<p$ the integer $j$ is a unit in $\mathbb F_p$, so $jc_j\ne0$ exactly when $c_j\ne0$. Thus $g'\ne0$, $\deg g'<k$ and $N(g')=N(g)-1$, since the nonzero constant term disappears. If $g=(x-a)^mh$ with $m\ge1$, then
$$
g'=(x-a)^{m-1}\bigl(mh+(x-a)h'\bigr),
$$
so $\operatorname{mult}_a(g')\ge\operatorname{mult}_a(g)-1$. This also holds trivially when $m=0$. By induction, $\operatorname{mult}_a(g)\le\operatorname{mult}_a(g')+1<N(g')+1=N(g)$. $\square$

The bound is sharp. For $n<p$ every binomial coefficient $\binom nj$ is a unit modulo $p$, so $(x-1)^n$ has $n+1$ nonzero coefficients and multiplicity $n$ at $1$. The degree hypothesis is necessary: $x^p-1=(x-1)^p$ in $\mathbb F_p[x]$ has two nonzero coefficients and multiplicity $p$ at $1$.

## Chebotarev's theorem by descent [Expository]

**Theorem (Chebotarev).** For prime $p$, every square minor of the Fourier matrix $(\zeta_p^{-kx})_{k,x\in\mathbb Z/p\mathbb Z}$ is nonzero.

**Proof.** Choose $m\ge1$ distinct rows $k_1,\ldots,k_m$ and distinct column representatives $0\le a_1<\cdots<a_m\le p-1$. Put $z_i=\zeta^{-k_i}$. These are $m$ distinct $p$th roots of unity, and the submatrix is $(z_i^{a_j})_{i,j}$. Suppose that it is singular. Then there is a nonzero vector $c\in\mathbb Q(\zeta)^m$ with
$$
\sum_{j=1}^mc_j\,z_i^{a_j}=0\qquad(1\le i\le m).
$$

*Integral and primitive coefficients.* Every element of $\mathbb Q(\zeta)$ is a rational combination of powers of $\zeta$. Multiplying $c$ by a common denominator gives a nonzero kernel vector in $\mathbb Z[\zeta]^m$. By Lemma 2 the finite number $r=\min\{v(c_j):c_j\ne0\}$ is defined, and each $c_j$ lies in $\pi^r\mathbb Z[\zeta]$. Dividing every coordinate by $\pi^r$ gives a new kernel vector in $\mathbb Z[\zeta]^m$ with some coordinate outside $(\pi)$. We keep the name $c$ for it.

*A sparse polynomial with many roots.* Put
$$
g(x)=\sum_{j=1}^mc_jx^{a_j}\in\mathbb Z[\zeta][x],\qquad P(x)=\prod_{i=1}^m(x-z_i).
$$
The polynomial $P$ is monic with coefficients in $\mathbb Z[\zeta]$. Division gives $g=Ph+s$ with $h,s\in\mathbb Z[\zeta][x]$ and $\deg s<m$. The remainder $s$ vanishes at the $m$ distinct numbers $z_i$ in the field $\mathbb Q(\zeta)$, so $s=0$ and $P\mid g$ in $\mathbb Z[\zeta][x]$.

*Reduction at $1-\zeta$.* Apply $\varepsilon$ to the coefficients. Since $\varepsilon(z_i)=1$, we get $\bar P=(x-1)^m$ and $\bar g=(x-1)^m\bar h$ in $\mathbb F_p[x]$. The exponents $a_j$ are distinct and less than $p$, so no two monomials of $g$ merge. Thus
$$
\bar g=\sum_{j=1}^m\varepsilon(c_j)\,x^{a_j}
$$
has degree less than $p$ and at most $m$ nonzero coefficients. By Lemma 1 and the choice of $c$, some $\varepsilon(c_j)$ is nonzero, so $\bar g\ne0$. Then $\operatorname{mult}_1(\bar g)\ge m\ge N(\bar g)$, contradicting Lemma 3 with $a=1$. Hence the submatrix is nonsingular. $\square$

Frenkel's original text phrases the primitive step as infinite descent. Lemma 2 makes the descent finite by bounding the valuation through the coordinates of $c$. The argument uses arbitrary rows and columns. Changing the sign of the phase replaces $\zeta$ by $\zeta^{-1}$, another primitive root, so the theorem holds for either convention.

**Corollary (the exact valuation of a minor).** In the notation of the proof, the minor $D=\det(z_i^{a_j})$ satisfies $v(D)=m(m-1)/2$.

**Proof.** The [Vandermonde quotient lemma](PRIME_CYCLIC_FOURIER_UNCERTAINTY_TEXTBOOK_EN.md#the-vandermonde-quotient-at-coincident-points-expository) of the prime companion writes $D=V(z)\,Q(z)$, where $V(z)=\prod_{i<j}(z_j-z_i)$ and $Q$ has integer coefficients. It also gives $\bigl(\prod_{r=0}^{m-1}r!\bigr)Q(1,\ldots,1)=\prod_{i<j}(a_j-a_i)$. Each factor $z_j-z_i=z_i(z_j/z_i-1)$ is a root of unity times $-(1-\zeta^b)$ with $p\nmid b$. By Lemma 2 it has valuation $1$, so $v(V)=m(m-1)/2$. Since $\varepsilon(z_i)=1$, we have $\varepsilon(Q(z))=Q(1,\ldots,1)\bmod p$. The right side of the displayed identity and the factorials $r!$ with $r<m\le p$ are prime to $p$. Hence $\varepsilon(Q(z))\ne0$, so $Q(z)\notin(\pi)$ and $v(Q(z))=0$. Additivity in Lemma 2 gives the claim. $\square$

The corollary recovers $D\ne0$ and quantifies it. At $p=5$ with $m=3$, the hand calculation found valuation $3$. An exact enumeration in $\mathbb Z[\zeta_p]$ confirms the corollary for all $5$, $19$, $251$ and $3431$ square minors at $p=2,3,5,7$.

## The two support theorems [Expository]

**Theorem 1 (support product and equality).** Let $G$ be a finite abelian group and $f:G\to\mathbb C$ nonzero. Then $|\operatorname{supp}f|\cdot|\operatorname{supp}\widehat f|\ge|G|$. Equality holds exactly when $f=c\,\chi\,\mathbf 1_{a+K}$ for a nonzero constant $c$, a character $\chi$, a point $a$ and a subgroup $K$.

The complete proof is in the [support companion](FINITE_ABELIAN_FOURIER_SUPPORT_AND_EQUALITY_TEXTBOOK_EN.md#theorem-support-product-and-equality-expository). It starts from Parseval and the sup bound $\|\widehat f\|_\infty\le\|f\|_1$ in the averaged normalization. The bound then follows from Cauchy–Schwarz, and the equality analysis saturates each step. The $\mathbb Z/6\mathbb Z$ calculation above shows two extremizers.

**Theorem 2 (Tao).** For prime $p$ and nonzero $f:\mathbb Z/p\mathbb Z\to\mathbb C$, $|\operatorname{supp}f|+|\operatorname{supp}\widehat f|\ge p+1$. Every pair of nonempty sets $A,B$ with $|A|+|B|\ge p+1$ occurs as the exact supports of some $f$.

**Proof of the inequality from the theorem above.** Let $A=\operatorname{supp}f$ with $s=|A|$, and let $Z$ be the set of zero frequencies. If $|Z|\ge s$, choose $s$ rows $R\subseteq Z$. Then the square submatrix with rows $R$ and columns $A$ annihilates the nonzero vector $f|_A$, contradicting Chebotarev's theorem. Hence $|Z|\le s-1$ and $|\operatorname{supp}\widehat f|\ge p-s+1$. $\square$

The exact-support converse, including the boundary case $|A|+|B|=p+1$ and the generic combination for larger pairs, is proved in the [prime companion](PRIME_CYCLIC_FOURIER_UNCERTAINTY_TEXTBOOK_EN.md#proof-of-additive-uncertainty-expository). Its order-five example has supports of sizes $3$ and $3$, so it attains $p+1=6$. The order-six subgroup above is one case of a general obstruction. A finite abelian group of composite order $n$ has a subgroup $K$ of some order $d$ with $1<d<n$. The indicator of $K$ has supports of sizes $d$ and $n/d$, and $(d-1)(n/d-1)>0$ gives $d+n/d<n+1$.

## Notes

**Other proofs and extensions [Paper].** Frenkel credits independent proofs to J. Dieudonné, to R. J. Evans and I. M. Isaacs, and to Tao. He notes that András Biró posed the statement as Problem 3 of the 1998 Schweitzer Competition. He also notes that D. Goldstein, R. M. Guralnick and I. M. Isaacs found the same proof in a more general study. Evans and Isaacs work with generalized Vandermonde determinants. T. Emmrich and S. Kunis follow their proof to obtain real and finite-field versions of Chebotarev's theorem under conditions on the characteristic.

**Donoho–Stark and Meshulam [Paper].** The product inequality on cyclic groups and its cyclic extremizers are due to Donoho and Stark. For a finite abelian group of order $n$ and consecutive divisors $d_1<d_2$ of $n$, Meshulam answered a question of Tao. He proved that $d_1\le k=|\operatorname{supp}f|\le d_2$ implies $|\operatorname{supp}\widehat f|\ge n(d_1+d_2-k)/(d_1d_2)$. At prime $n=p$ the only consecutive divisors are $1$ and $p$, and the bound becomes $p+1-k$, which is Tao's inequality. Tao's paper also records Meshulam's independent discovery of the prime-order inequality.

**Finite fields [Paper] and an open relation.** Both proofs above, and Tao's sparse-polynomial corollary, bound how often a polynomial with few terms vanishes at roots of unity. J. Bi, Q. Cheng and J. M. Rojas describe their coset bound for roots in $\mathbb F_q$ of a polynomial with $t$ terms as a positive-characteristic analogue of the results of Tao and Meshulam. Z. Kelley sharpens that bound and compares it with an earlier finite-field Descartes rule of Canetti, Friedlander, Konyagin, Larsen, Lieman and Shparlinski. We have not located a published argument that derives these support inequalities from Stepanov's auxiliary-polynomial method or from Weil's bound. Any such relation is recorded here as [Open] and is not used.

**What the Chapter 5 proof uses [Lean, read].** The finite Fourier steps in the pinned A2 proof of `UpperTheory.Comparison₂.core_gm` are exact orthogonality identities. `PB.ortho` rewrites conjugation as negation and calls `AddChar.sum_apply_eq_ite`. `colour_sum` expands $\mathbf 1_{\Phi^c}=(1-\mathrm{ch}_C)/2$ and applies `AddChar.sum_eq_ite` twice. `ortho_coset` exchanges the character and inertia sums. `ch_balance` consumes `colour_sum` at `hcol`. `sum_A` and `sum_Th` keep exactly the characters trivial on the atom subgroup, and `core` consumes both. `Deduction.ch_core` calls `core`, and `core_gm` calls `Deduction.ch_core`. None of these bodies uses a support inequality or a Fourier minor. A text search of the A2 sources and of current Mathlib found no formalization of Chebotarev's minor theorem or of a support inequality, so the proofs here are [Expository]. Mathlib does prove that $\zeta-1$ is prime for a primitive prime-power root of unity, through its norm. A2 uses this fact to show that only one prime lies over $p$ in the prime-power cyclotomic integers. That use is outside the P6 path. Theorem 2 and this page supply no input to EAtH, CoreAtH or any arithmetic hypothesis of Chapter 5. [Chapter 5, character balance](05-the-square-root-barrier-core-gm.md#prime-to-character-fourier-identity) · [Declaration map](../sources/SOURCES.md#chebotarev-frenkel-descent-sources)

**Attribution.** P. E. Frenkel, *Simple proof of Chebotarëv's theorem on roots of unity*, arXiv:math/0312398v3 (1 July 2004). Lemma 1 is stated on p. 1 and proved on p. 2. Lemma 2 and the proof of the theorem are on pp. 2–3. The finite valuation, the exact valuation corollary, the two hand calculations and the composite-order discussion are the book's exposition. [Frenkel v3](https://arxiv.org/abs/math/0312398v3) · [Literature and pages](../sources/SOURCES.md#chebotarev-frenkel-descent-sources)
