# The Pólya–Vinogradov inequality

Chapter 4 bounds every partial sum of a nonprincipal Dirichlet character modulo $M$ by $M+1$. [Section 4.10.9.6](04-auxiliary-prime-pairs-and-host-fields.md#41096-failure-examples-and-remarks) notes that this costs nothing downstream, because each consumer only uses the logarithm of the resulting bound or a polynomial in $M$. This companion proves the classical square-root improvement. For every nonprincipal $\chi$ modulo $q$ and every interval it gives
$$
\Bigl|\sum_{M<n\le M+N}\chi(n)\Bigr|\le\frac{2\sqrt6}{3}\sqrt q\log q .
$$
It then checks, consumer by consumer, why the archive does not need the improvement.

**Status.** The trivial bound and its consumers are read in the pinned archive A2 [Lean, read]. No A2 production proof of the Pólya–Vinogradov inequality was found, so the theorem, the Gauss-sum lemmas and the constants are classical proofs [Expository]. Nothing here changes a reading level or an input status of Chapter 4.

## Motivation: what the trivial bound throws away

Let $\chi$ be a nonprincipal character modulo $q$. Orthogonality gives $\sum_{a=0}^{q-1}\chi(a)=0$. An interval sum therefore depends only on the incomplete part of the interval that is left after full periods are removed, and that part has fewer than $q$ terms. The archive proves exactly this. `norm_character_sum_range_le` removes one period at a time by strong induction and bounds $\bigl|\sum_{0\le n<K}\chi(n)\bigr|$ by $q$. Then `norm_character_sum_Icc_le` removes the $n=0$ term and obtains $q+1$ for $\sum_{1\le n\le K}$. [Lean, read] [A2 `LGrowth.lean:10–51`](../sources/SOURCES.md#ch04-polya-vinogradov-sources)

The bound uses only that the values have modulus at most one. If the $q$ values behaved like independent random signs, a sum of length $q$ would typically have size about $\sqrt q$. The Pólya–Vinogradov inequality turns this heuristic into a uniform bound with one extra logarithm. Its proof does not count terms. It expands $\chi$ in additive characters, and the Fourier coefficients of a primitive character all have modulus $q^{-1/2}$.

## Example: the quadratic character modulo $7$

Let $\chi(n)=\bigl(\tfrac n7\bigr)$. The squares modulo $7$ are $1,2,4$, so on $1,\ldots,6$ the values are
$$
1,\ 1,\ -1,\ 1,\ -1,\ -1 .
$$
The partial sums $A(K)=\sum_{n=1}^K\chi(n)$ for $K=0,\ldots,7$ are $0,1,2,1,2,1,0,0$. Every interval sum is $A(M+N)-A(M)$, and $A$ has period $7$. The largest interval sum in absolute value is therefore $\max A-\min A=2$.

Lemma 4 below gives $|\tau(\chi)|=\sqrt7$. The proof of Theorem 1 gives the bound $7^{-1/2}\sum_{a=1}^6 1/\sin(\pi a/7)$. Use $1/\sin(\pi/7)\approx2.3048$, $1/\sin(2\pi/7)\approx1.2790$ and $1/\sin(3\pi/7)\approx1.0257$, each counted twice. This bound is about $3.4845$. Keeping the factor $|\sin(\pi Na/7)|$ and maximizing over the length $N$ gives about $2.7243$. The explicit form $(2/\pi)\sqrt7\log7+(1-(2/\pi)\log2)\sqrt7$ is about $4.7558$, and $\sqrt7\log7\approx5.1484$. The archive's bounds are $7$ and $8$. At this small modulus every bound is a small multiple of the true maximum $2$.

## Definitions

Write $e(x)=e^{2\pi ix}$. A Dirichlet character $\chi$ modulo $q$ is extended by $\chi(n)=0$ when $\gcd(n,q)>1$. The principal character takes the value $1$ on every unit. For integers $M$ and $N\ge0$ put
$$
S_\chi(M,N)=\sum_{M<n\le M+N}\chi(n).
$$

**Primitive characters.** A character $\chi$ modulo $q$ is *primitive* if for every divisor $d\mid q$ with $d<q$ there is an integer $c$ with $\gcd(c,q)=1$, $c\equiv1\pmod d$ and $\chi(c)\ne1$. Every character $\chi$ modulo $q$ is *induced* by a unique primitive character $\chi^\ast$ modulo a divisor $q^\ast\mid q$, the *conductor*. This means that $\chi(n)=\chi^\ast(n)$ whenever $\gcd(n,q)=1$. Montgomery and Vaughan define primitivity by the least quasiperiod and prove that it is equivalent to the condition above. They also prove existence and uniqueness of $\chi^\ast$ [MV Theorems 9.2 and 9.4, pp. 283–284](../sources/SOURCES.md#ch04-polya-vinogradov-sources). The principal character modulo $q$ is induced by the character modulo $1$. If $\chi$ is nonprincipal then so is $\chi^\ast$. Modulo $1$ and modulo $2$ only the principal character exists, so $q^\ast\ge3$. The conjugate $\overline\chi$ is primitive exactly when $\chi$ is, since $\overline{\chi(c)}\ne1$ if and only if $\chi(c)\ne1$. [Chapter 2](02-functional-equations-and-primitive-characters.md#231-conductors-level-change-and-bundled-primitive-characters) develops conductors and level change.

**Gauss sums.** The Gauss sum of $\chi$ modulo $q$ is
$$
\tau(\chi)=\sum_{a\bmod q}\chi(a)\,e(a/q).
$$

## Lemmas

**Lemma 1 (additive orthogonality).** For every integer $k$,
$$
\sum_{n\bmod q}e(kn/q)=\begin{cases}q,&q\mid k,\\0,&q\nmid k.\end{cases}
$$

*Proof.* If $q\mid k$ every term is $1$. Otherwise $z=e(k/q)\ne1$ and $z^q=1$, so the geometric sum $\sum_{n=0}^{q-1}z^n=(z^q-1)/(z-1)$ vanishes. $\square$

**Lemma 2 (geometric sums).** Let $\theta\in\mathbb R\setminus\mathbb Z$, let $M$ be an integer and let $N\ge0$. Then
$$
\Bigl|\sum_{M<n\le M+N}e(n\theta)\Bigr|=\frac{|\sin(\pi N\theta)|}{|\sin(\pi\theta)|}\le\frac1{|\sin(\pi\theta)|}.
$$

*Proof.* The sum equals $e((M+1)\theta)\,(1-e(N\theta))/(1-e(\theta))$. For real $u$ we have $|1-e(u)|=|e(-u/2)-e(u/2)|=2|\sin(\pi u)|$. $\square$

**Lemma 3 (twisted Gauss sums).** Let $\chi$ be primitive modulo $q$. For every integer $n$,
$$
\sum_{a\bmod q}\chi(a)\,e(an/q)=\overline\chi(n)\,\tau(\chi).
$$
Applied to the primitive character $\overline\chi$, this reads $\chi(n)\tau(\overline\chi)=\sum_{a}\overline\chi(a)e(an/q)$.

*Proof.* First let $\gcd(n,q)=1$. As $a$ runs over residues modulo $q$, so does $b=an$. Since $\chi(a)=\chi(b)\overline\chi(n)$, the sum equals $\overline\chi(n)\sum_b\chi(b)e(b/q)=\overline\chi(n)\tau(\chi)$.

Now let $g=\gcd(n,q)>1$, so $\overline\chi(n)=0$. Write $n=gn'$ and $q=gd$, where $d<q$ divides $q$. Primitivity gives a unit $c$ with $c\equiv1\pmod d$ and $\chi(c)\ne1$. Then $(c-1)n/q=((c-1)/d)\,n'$ is an integer, so $e(acn/q)=e(an/q)$ for every $a$. Since $c$ is a unit, $a\mapsto ac$ permutes the residues modulo $q$. Hence
$$
\sum_a\chi(a)e(an/q)=\sum_a\chi(ac)e(acn/q)=\chi(c)\sum_a\chi(a)e(an/q).
$$
As $\chi(c)\ne1$, the sum is $0=\overline\chi(n)\tau(\chi)$. $\square$

Only the divisor $d=q/\gcd(n,q)$ is used in the nonunit case. [Chapter 1](01-statement-and-fidelity.md#1322-producing-odd-theta-inversion-and-primitive-fourier-shifts) records the pinned Mathlib proof of the same vanishing, which finds this divisor through an annihilator of the shifted additive character. The modulo $12$ example below shows that the nonunit case fails without primitivity.

**Lemma 4 ($|\tau(\chi)|=\sqrt q$).** If $\chi$ is primitive modulo $q$, then $|\tau(\chi)|^2=q$.

*Proof.* Sum the squared modulus of Lemma 3 over all $n$ modulo $q$. Since $|\overline\chi(n)|^2$ is $1$ on the $\varphi(q)$ units and $0$ elsewhere, the right side gives $\varphi(q)|\tau(\chi)|^2$. Expanding the left side and applying Lemma 1 gives
$$
\sum_n\Bigl|\sum_a\chi(a)e(an/q)\Bigr|^2=\sum_{a,b}\chi(a)\overline{\chi(b)}\sum_ne\bigl((a-b)n/q\bigr)=q\sum_a|\chi(a)|^2=q\,\varphi(q).
$$
Divide by $\varphi(q)>0$. $\square$

**Lemma 5 (cosecant sums).** For every integer $q\ge2$,
$$
\sum_{a=1}^{q-1}\frac1{\sin(\pi a/q)}\le\frac{2q}{\pi}\log q+\Bigl(1-\frac2\pi\log2\Bigr)q .
$$

*Proof.* First, $\sin^2y\ge y^2\cos y$ for $0<y\le\pi/2$. At $y=\pi/2$ this is clear. On $(0,\pi/2)$ put $\phi(y)=\sin y\tan y-y^2$. Then $\phi(0^+)=0$ and
$$
\phi'(y)=\sin y\,(1+\sec^2y)-2y\ge2\sin y\sec y-2y=2(\tan y-y)\ge0,
$$
using $1+\sec^2y\ge2\sec y$. Hence $\sin y\tan y\ge y^2$, and multiplying by $\cos y>0$ gives the claim. With $y=\pi x$, the derivative of $g(x)=1/\sin(\pi x)-1/(\pi x)$ is $\pi\bigl(y^{-2}-\cos y/\sin^2y\bigr)\ge0$, so $g$ is nondecreasing on $(0,1/2]$. Thus
$$
\frac1{\sin(\pi x)}\le\frac1{\pi x}+g(1/2)=\frac1{\pi x}+1-\frac2\pi\qquad(0<x\le1/2).
$$

The summand is unchanged under $a\mapsto q-a$. Let $m=\lfloor q/2\rfloor\ge1$. The indices $a<q/2$ and $a>q/2$ contribute equally, and an even $q$ adds the single middle term. Hence the sum is at most twice the sum over $1\le a\le m$. Each such $a$ has $a/q\le1/2$, so
$$
\sum_{a=1}^{q-1}\frac1{\sin(\pi a/q)}\le\frac{2q}{\pi}H_m+2m\Bigl(1-\frac2\pi\Bigr),\qquad H_m=\sum_{k=1}^m\frac1k .
$$
For $k\ge2$ we have $1/k\le\int_{k-1}^k dx/x$, so $H_m\le1+\log m\le1+\log(q/2)$. Also $2m\le q$. Substituting gives $(2q/\pi)(\log q+1-\log2)+q(1-2/\pi)$, which is the stated bound. $\square$

## The theorem for primitive characters

**Theorem 1 (primitive Pólya–Vinogradov) [Expository].** Let $\chi$ be a primitive character modulo $q\ge3$. Let $M$ be an integer and $N\ge0$. Then
$$
|S_\chi(M,N)|\le\frac1{\sqrt q}\sum_{a=1}^{q-1}\frac{|\sin(\pi Na/q)|}{\sin(\pi a/q)}\le B(q):=\frac1{\sqrt q}\sum_{a=1}^{q-1}\frac1{\sin(\pi a/q)},
$$
and
$$
B(q)\le\frac2\pi\sqrt q\log q+\Bigl(1-\frac2\pi\log2\Bigr)\sqrt q .
$$
In particular $|S_\chi(M,N)|\le\sqrt q\log q$.

*Proof.* By Lemma 4 applied to $\overline\chi$, $\tau(\overline\chi)\ne0$. Lemma 3 therefore gives, for every $n$,
$$
\chi(n)=\frac1{\tau(\overline\chi)}\sum_{a=1}^{q-1}\overline\chi(a)\,e(an/q).
$$
The term $a=0$ has been dropped because $\overline\chi(0)=0$ for $q>1$. Sum over $M<n\le M+N$ and exchange the finite sums:
$$
S_\chi(M,N)=\frac1{\tau(\overline\chi)}\sum_{a=1}^{q-1}\overline\chi(a)\sum_{M<n\le M+N}e(an/q).
$$
For $1\le a\le q-1$ the number $a/q$ is not an integer. Lemma 2, $|\overline\chi(a)|\le1$ and $|\tau(\overline\chi)|=\sqrt q$ give the first two inequalities. Lemma 5 gives the bound for $B(q)$.

For the last statement, $(1-\frac2\pi\log2)\approx0.5587$ and $1-\frac2\pi\approx0.3634$. Hence $\frac2\pi\log q+0.5587\le\log q$ as soon as $\log q\ge0.5587/0.3634\approx1.537$, that is for $q\ge5$. Every primitive character modulo $3$ or $4$ is nonprincipal and takes values $\pm1$ on two units. Its interval sums are $0$ or $\pm1$, while $\sqrt3\log3\approx1.90$ and $2\log4\approx2.77$. $\square$

Montgomery and Vaughan obtain $|S_\chi(M,N)|<\sqrt q\log q$ by the same expansion, using $\sin\pi\alpha\ge2\alpha$ and a telescoping logarithm [MV (9.15)–(9.16), pp. 306–307](../sources/SOURCES.md#ch04-polya-vinogradov-sources). Lemma 5 keeps the better constant $2/\pi$ at the cost of the monotonicity argument.

## Imprimitive characters

**Theorem 2 (all nonprincipal characters) [Expository].** Let $\chi$ be nonprincipal modulo $q$, induced by the primitive $\chi^\ast$ modulo $q^\ast$. Let $r$ be the product of the primes that divide $q$ but not $q^\ast$, and let $\omega(r)$ be the number of these primes. For every integer $M$ and $N\ge0$,
$$
|S_\chi(M,N)|\le2^{\omega(r)}B(q^\ast)\le2^{\omega(r)}\sqrt{q^\ast}\log q^\ast .
$$
Consequently
$$
|S_\chi(M,N)|\le2^{\omega(q)-1}\sqrt q\log q\le\frac{d(q)}2\sqrt q\log q
\qquad\text{and}\qquad
|S_\chi(M,N)|\le\frac{2\sqrt6}{3}\sqrt q\log q\approx1.633\sqrt q\log q ,
$$
where $d(q)$ is the number of divisors of $q$.

*Proof.* First, $\chi(n)=\chi^\ast(n)\,\mathbf 1[\gcd(n,r)=1]$ for every integer $n$. If $\gcd(n,q)=1$, both sides equal $\chi^\ast(n)$. If $\gcd(n,q)>1$, then $\chi(n)=0$ and some prime $p\mid q$ divides $n$. Either $p\mid q^\ast$, so $\chi^\ast(n)=0$, or $p\mid r$, so the indicator vanishes.

Since $r$ is squarefree, $\mathbf 1[\gcd(n,r)=1]=\sum_{k\mid\gcd(n,r)}\mu(k)$. Insert this, exchange sums and write $n=km$:
$$
S_\chi(M,N)=\sum_{k\mid r}\mu(k)\chi^\ast(k)\sum_{M/k<m\le(M+N)/k}\chi^\ast(m).
$$
For integers $m$, the condition $M/k<m\le(M+N)/k$ is $\lfloor M/k\rfloor<m\le\lfloor(M+N)/k\rfloor$. Each inner sum is therefore an interval sum of $\chi^\ast$. Theorem 1 bounds it by $B(q^\ast)\le\sqrt{q^\ast}\log q^\ast$, since $q^\ast\ge3$. The $2^{\omega(r)}$ divisors $k$ of $r$ have $|\mu(k)\chi^\ast(k)|\le1$. This proves the first display.

For the consequences, $q^\ast\ge3$ has a prime factor, and that prime does not divide $r$. Hence $\omega(r)\le\omega(q)-1$. Also $q^\ast\le q$ and $2^{\omega(q)}\le d(q)$. For the uniform constant, $q^\ast$ and $r$ are coprime divisors of $q$, so $q^\ast r\le q$ and $\sqrt{q^\ast}\le\sqrt{q/r}$. Then
$$
\frac{2^{\omega(r)}}{\sqrt r}=\prod_{p\mid r}\frac2{\sqrt p}\le\frac2{\sqrt2}\cdot\frac2{\sqrt3}=\frac{2\sqrt6}3 ,
$$
because $2/\sqrt p\le1$ for $p\ge5$. With $\log q^\ast\le\log q$ this gives the last bound. $\square$

The maximum $2\sqrt6/3$ is attained at $r=6$. Montgomery and Vaughan state Theorem 9.18 with an implied constant and remark that more care gives the constant $1$ for every nonprincipal character. That sharpening is not proved here [MV Theorem 9.18, p. 307](../sources/SOURCES.md#ch04-polya-vinogradov-sources).

## Hand calculation: an imprimitive character modulo $12$

The units modulo $12$ are $1,5,7,11$. Let $\chi$ be induced by the character $\chi_{-3}$ modulo $3$, which has $\chi_{-3}(1)=1$ and $\chi_{-3}(2)=-1$. Then $q^\ast=3$ and $r=2$. On $n=1,\ldots,12$ the values are
$$
1,0,0,0,-1,0,1,0,0,0,-1,0 .
$$
The partial sums take only the values $0$ and $1$, so every interval sum has modulus at most $1$.

**The Möbius split.** For $k\mid2$ the identity in the proof of Theorem 2 reads
$$
S_\chi(M,N)=\sum_{M<m\le M+N}\chi_{-3}(m)-\chi_{-3}(2)\sum_{M/2<m\le(M+N)/2}\chi_{-3}(m).
$$
Take $M=4$ and $N=7$. The left side is $\chi(5)+\chi(7)+\chi(11)=-1+1-1=-1$. The first sum on the right runs over $m=5,\ldots,11$ and equals $-1+0+1-1+0+1-1=-1$. The second runs over $2<m\le5.5$, that is $m=3,4,5$, and equals $0+1-1=0$. The right side is $-1-(-1)\cdot0=-1$.

**The bounds.** $B(3)=3^{-1/2}\bigl(1/\sin(\pi/3)+1/\sin(2\pi/3)\bigr)=3^{-1/2}\cdot4/\sqrt3=4/3$. Theorem 2 therefore gives $2\cdot4/3=8/3$. The uniform bound $(2\sqrt6/3)\sqrt{12}\log12\approx14.06$ is larger than the trivial bound $12$. For the uniform constant to beat the trivial bound $q$, one needs $q\ge33$. The primitive bound $\sqrt q\log q$ is below $q$ for every $q\ge1$.

**Lemma 3 needs primitivity.** For this $\chi$ we have $e(7/12)=-e(1/12)$ and $e(11/12)=-e(5/12)$, so
$$
\tau(\chi)=e(\tfrac1{12})-e(\tfrac5{12})+e(\tfrac7{12})-e(\tfrac{11}{12})=0 .
$$
At $n=2$, however, $e(14/12)=e(2/12)$ and $e(22/12)=e(10/12)$, so
$$
\sum_a\chi(a)e(2a/12)=2\bigl(e(\tfrac16)-e(\tfrac56)\bigr)=4i\sin(\pi/3)=2\sqrt3\,i\ne0=\chi(2)\tau(\chi).
$$
The divisor $d=6$ has no unit $c\equiv1\pmod6$ with $\chi(c)\ne1$, because $7$ is the only unit other than $1$ in that class and $\chi(7)=1$.

**The other characters modulo $12$.** The character induced from $\chi_{-4}$ (conductor $4$, values $1,1,-1,-1$ on $1,5,7,11$) has largest interval sum $2$. So does the primitive character of conductor $12$ (values $1,-1,-1,1$). Here $\sqrt{12}\log12\approx8.61$.

## Why the archive does not need the inequality

The table lists every A2 call of the two trivial bounds found by a search of `src/Formalism`, and the use of `exLF_growth`. Each row records what the consumer does with $B=M+1$ (or $M$), based on the read bodies.

| Consumer (A2) | Use of the trivial bound | Effect of replacing $M+1$ by $\frac{2\sqrt6}3\sqrt M\log M$ |
| --- | --- | --- |
| `lfunction_polynomial_growth`, `LGrowth.lean:53–71` | $B=M+1$ in Abel summation gives $|L(s,\chi)|\le1+2(M+1)(1+|s|/\Re s)\le9M(1+|s|)$ for $\Re s\ge1/2$. | The factor $M$ would become $\sqrt M\log M$. The bound is consumed through $\log$ in §4.8.8 and by `exLF_growth`. |
| `exLF_growth`, `PNTExplLF.lean:129–184`, used in `ex_local`, `PNTExplLocL.lean:93–98` | `ex_local` sets $B=C_0M(|t|+3)^2\cdot10100$ and takes $\log$, obtaining $C\log(M(|t|+2))$. | $\log B$ would change by at most $\frac12\log M+\log\log M+O(1)$. The form $C\log(M(|t|+2))$ is unchanged and only $C$ moves. |
| `pair_cross_bound`, `PNTDensPair.lean:106–112` | `norm_character_sum_range_le` gives $m=M$ in `norm_sum_twist_le`. The off-diagonal cost per pair is at most $4(M+1)(2+2T)$, and the row bound in [§4.10.28](04-auxiliary-prime-pairs-and-host-fields.md#p13-spaced-zero-density) is $U(9+8\log(2T+1))+|S|\cdot8(M+1)(2+2T)$ with $|S|\le M(2T+1)$. | The off-diagonal row term would drop from order $M^2T^2$ to order $M^{3/2}T^2\log M$. This changes only the block length at which the diagonal $U$ dominates, so only exponents in the zero-density count move. [Section 4.7.1](04-auxiliary-prime-pairs-and-host-fields.md#471-motivation-why-a-crude-zero-density-bound-is-enough) explains why a crude count suffices. |
| `zero_detection_second`, `ZeroDetectionSecond.lean:34–35` | $B=M+1$ enters `l_function_partial_sum` at the truncation $N=$ `pNd M T`, whose error is $2B(1+|\rho|/\Re\rho)N^{-\Re\rho}$. Lines 18–24 give $N\ge X^8$ with $X=\lceil MT\rceil$. | The truncation is already a large power, so the factor $M+1$ is absorbed. A smaller $B$ would allow a smaller power. |
| `lfunction_norm_le_near_one`, `LDerivNearOne.lean:89–104` | $B=q+1$ with $(q+1)^{1-\Re w}\le e^{3/2}$ bounds the Abel tail by a constant, while the sum up to $q$ costs $e^{3/2}(1+\log 3q)$. The result is $38e^{3/2}\log(3q)$. | The harmonic head sum already gives order $\log q$, so the square-root bound cannot improve the order. |

The remaining calls, `CountZDetect.lean:72`, `EffAbel.lean:88`, `LfunctionOneLowerBound.lean:53`, `PNTDHHyperB.lean:13,18` and `AnalyticInputs.lean:18`, feed the same `l_function_partial_sum` interface. Their bodies were located but not read for this companion. The parent chapter reads them where they occur. In the first two rows the inequality would improve a polynomial factor that is immediately logarithmized. The comparison in §4.10.9.6 records the same mechanism for the coarse exponent $(1+|s|)^2$.

## Remarks

**Square-root cancellation is sharp up to the logarithm.** For every nonprincipal $\chi$ modulo $q$, $\max_{M,N}|S_\chi(M,N)|\ge|\tau(\chi)|/\pi$, which is $\sqrt q/\pi$ for primitive $\chi$ [MV Theorem 9.23, pp. 311–312](../sources/SOURCES.md#ch04-polya-vinogradov-sources). This is cited, not proved.

**Paley's lower bound.** There is $c>0$ such that $\max_{M,N}\bigl|\sum_{n=M+1}^{M+N}\bigl(\tfrac dn\bigr)\bigr|>c\sqrt d\log\log d$ for infinitely many positive quadratic discriminants $d$ [Paley 1932; MV Theorem 9.24, p. 312](../sources/SOURCES.md#ch04-polya-vinogradov-sources). This is cited, not proved.

**The conditional upper bound.** Assuming the Generalized Riemann Hypothesis for all Dirichlet characters, Montgomery and Vaughan (1977) prove $S_\chi(M,N)\ll q^{1/2}\log\log q$ [MV §9.5 Notes, p. 322](../sources/SOURCES.md#ch04-polya-vinogradov-sources). By Paley's theorem this is best possible up to the constant. It is cited, not proved, and nothing in Chapter 4 depends on it.

**The cost of the coarse bound.** Against Theorem 2, the archive's $M+1$ loses a factor of order $\sqrt M/\log M$. At $M=7$ the archive's bound is $8$, Theorem 1 gives $3.48$ and the truth is $2$. Each consumer above turns a polynomial in $M$ into a logarithm or a polynomial threshold, so the loss changes only constants and exponents.

## Source map

| Statement | Source | Status |
| --- | --- | --- |
| Trivial bounds $\le q$ and $\le q+1$ | A2 `LGrowth.lean:10–51` (`character_sum_range_modulus_eq_zero`, `character_sum_range_add_modulus`, `norm_character_sum_range_le`, `norm_character_sum_Icc_le`) | [Lean, read] |
| Consumers in the table | A2 `LGrowth.lean:53–71`; `PNTExplLF.lean:129–184`; `PNTExplLocL.lean:86–110`; `PNTDensPair.lean:85–112`; `ZeroDetectionSecond.lean:25–45`; `LDerivNearOne.lean:88–104` | [Lean, read] for the displayed ranges |
| Lemmas 1–5, Theorems 1–2, constants $2/\pi$, $1-\frac2\pi\log2$, $2\sqrt6/3$ | Classical. Compare MV Theorems 9.7, 9.18 and (9.15)–(9.16) | [Expository] |
| Moduli $7$ and $12$, crossover $q\ge33$ | Book calculations, checked by `verify_polya_vinogradov.py` | [Expository] |
| Lower bound $|\tau(\chi)|/\pi$, Paley, GRH bound $q^{1/2}\log\log q$ | MV Theorems 9.23–9.24 and §9.5 | [Paper], cited only |

Full file hashes, page references and credits are in the [source ledger](../sources/SOURCES.md#ch04-polya-vinogradov-sources) and the [contributions ledger](../CONTRIBUTIONS.md#ch04-polya-vinogradov-credits).
