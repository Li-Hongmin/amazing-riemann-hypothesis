<a id="mean-value-dirichlet-polynomials"></a>

# Mean values of Dirichlet polynomials and mean squares over character families

This companion to [Chapter 4](04-auxiliary-prime-pairs-and-host-fields.md) proves the classical mean value theorems that sit next to the main chapter's `MeanSq` interface. A mean value theorem compares an average over a family with its diagonal term. The family can be a $t$-interval, a full set of characters modulo $q$, or both at once. In each case the answer has the same shape: the size of the family times $\sum\lvert a_n\rvert^2$, plus an error governed by the length of the polynomial. We prove Hilbert's inequality and the Montgomery–Vaughan generalised Hilbert inequality in full. From them we derive the mean value theorem in the form $\sum\lvert a_n\rvert^2(T+O(N))$. We show that the refinement $T+O(n)$ cannot be improved to $T+o(n)$. The weighted inequality behind $T+O(n)$ is cited, not proved. Then we bound character families, the hybrid family of characters and heights, and the family mean square of $L(\frac12+it,\chi)$. The last section explains, from a reading of the Lean statements, how the main chapter's `MeanSq`, Proposition 4.5 and §4.7 relate to these bounds. They do not consume them.

The proofs on this page are classical and are written out for this book [Expository]. They consume three published companions without reproving anything there. These are [The analytic large sieve and its multiplicative form](04-analytic-large-sieve.md), [The Pólya–Vinogradov inequality](04-polya-vinogradov.md), and [Phragmén–Lindelöf and the convexity bound](04-phragmen-lindelof-convexity.md).

## Why the error is measured by the length

Write
$$
D(t)=\sum_{n\le N}a_nn^{-it}.
$$
Expanding $\lvert D(t)\rvert^2$ and integrating term by term over $[0,T]$ gives
$$
\int_0^T\lvert D(t)\rvert^2dt=T\sum_n\lvert a_n\rvert^2+\sum_{m\ne n}a_m\overline{a_n}\,\frac{(n/m)^{iT}-1}{i\log(n/m)} .
$$
The first term is the diagonal. Every off-diagonal term is bounded by $2/\lvert\log(n/m)\rvert$, and neighbouring integers have $\lvert\log(n/m)\rvert\approx1/n$. Taking absolute values term by term therefore costs about $\sum_{m\ne n}\lvert a_ma_n\rvert/\lvert\log(n/m)\rvert$. This is a harmonic sum, and Schur's test loses a factor $\log N$ on it. Hilbert-type inequalities recover the loss. They bound the off-diagonal form as a whole, with cancellation, by $\sum\lvert a_n\rvert^2$ times the reciprocal spacing of the frequencies $\log n$. That reciprocal spacing is about $N$ uniformly, or about $n$ at the frequency $\log n$. So the error is governed by the length, and the diagonal dominates once $T$ is larger than the length.

Character families behave in the same way. For all characters modulo $q$ the "length" is the number of terms in a residue class, roughly $N/q$, and the family size is $\varphi(q)$. The main chapter's `MeanSq` has the same shape: a family of quadratic characters indexed by primes, and a right side $C\,y\log y\,\lvert P\rvert$ that is a constant times the diagonal.

## Examples

All numbers below are reproduced by `verify.py` in run `rhbook-ch04-mean-value-dirichlet-poly-12060145` (pure Python, no arguments, 3.4 s CPU). Integrals of Dirichlet polynomials are computed from the exact closed form of the off-diagonal terms. A composite Simpson rule with $2\cdot10^5$ panels is run independently, and the two agree to $10^{-6}$ relative error.

<a id="mvt-example-ones"></a>

**Example 1 ($N=100$, $T=10^3$).** Take $a_n=1$ for $n\le100$. Then $\sum\lvert a_n\rvert^2T=10^5$ and
$$
\int_0^{1000}\Bigl\lvert\sum_{n\le100}n^{-it}\Bigr\rvert^2dt=98174.4100,
$$
a ratio $0.981744$ to the diagonal, with error $E=-1825.59$. The uniform bound of Theorem 3 below is $2\pi\delta^{-1}\sum\lvert a_n\rvert^2=62517.2$ with $\delta^{-1}=1/\log(100/99)=99.4992$. The weighted bound of Theorem 4 is $3\pi\sum(n+1)\lvert a_n\rvert^2=48537.6$. Both hold, and both are far from sharp for this flat sequence.

For $a_n=n^{-1/2}$ the diagonal is $T\,H_{100}=5187.3775$, where $H_{100}=\sum_{n\le100}1/n$. The integral is $5156.2566$, with error $-31.1210$. Here the weighted bound $3\pi\sum(n+1)/n=991.4$ is much better than the uniform bound $2\pi\delta^{-1}H_{100}=3243.0$, because the coefficients are largest where the frequencies are best separated.

<a id="mvt-example-family"></a>

**Example 2 (the characters modulo $q=101$).** The number $2$ is a primitive root modulo $101$. The characters are $\chi_j(2^k)=e^{2\pi ijk/100}$ for $0\le j<100$, so $\varphi(q)=100$. For $\sum_{\chi}\lvert\sum_na_n\chi(n)\rvert^2$ we obtain:

| Coefficients | $\sum\lvert a_n\rvert^2$ | family sum | Theorem 6: $\varphi(q)\lceil N/q\rceil\sum\lvert a_n\rvert^2$ | $(N+q)\sum\lvert a_n\rvert^2$ | primitive part | Proposition 7: $\frac{\varphi(q)}q(\pi(N-1)+q)\sum\lvert a_n\rvert^2$ |
|---|---|---|---|---|---|---|
| $a_n=1$, $n\le50$ | $50$ | $5000$ | $5000$ | $7550$ | $2500$ | $12620.70$ |
| $a_n=1$, $n\le200$ | $200$ | $39700$ | $39800$ | $60200$ | $99$ | $143797.41$ |
| random, $n\le200$ | $139.5697$ | $13311.8413$ | $27897.4065$ | $42010.4920$ | $13229.0644$ | $100348.84$ |
| $a_n=1$, $n\le1000$ | $1000$ | $982900$ | $991000$ | $1101000$ | $819$ | $3207377.29$ |

The random coefficients have real and imaginary parts uniform in $[-1,1]$, from a fixed linear congruential seed. For $N=50<q$ each residue class contains at most one $n$, so the family sum equals $\varphi(q)\sum\lvert a_n\rvert^2$ exactly. For $q$ prime, the primitive part is the family sum without the principal character. The family sum equals $\varphi(q)\sum_b\lvert\sum_{n\equiv b}a_n\rvert^2$ in every row, as Remark 6.1 predicts.

<a id="mvt-example-L"></a>

**Example 3 ($L(\frac12,\chi)$ modulo $101$).** We evaluate $L(s,\chi)=q^{-s}\sum_{a=1}^{q-1}\chi(a)\zeta(s,a/q)$ with the Hurwitz zeta function computed by Euler–Maclaurin. At $s=2$ this matches the partial sum of the series to $10^{-3}$. Then
$$
\sum_{\chi\ne\chi_0}\Bigl\lvert L(\tfrac12,\chi)\Bigr\rvert^2=235.470122 ,
$$
a mean of $2.378486$ over the $99$ nonprincipal characters. A second evaluation from the Hurwitz values by Parseval gives the same number. Theorem 10 below guarantees at most $166153.8$, a mean of at most $1678.32$. The bound is far from the truth, but it is uniform in $q$ up to powers of $\log q$. The convexity bound gives only $q^{1/2+\varepsilon}$ for each term. The truncation of Lemma 9 at $X=16\lvert s\rvert^2q\log^2q=8604.9$ has error at most $0.5$. Its actual error on $\chi_1,\chi_2,\chi_{50},\chi_{99}$ is at most $0.0369$.

**Example 4 (hybrid).** For $q=101$, $a_n=1$ ($n\le1000$) and $T=50$, the exact value of $\sum_\chi\int_0^{T}\lvert\sum_na_n\chi(n)n^{-it}\rvert^2dt$ is $5015550.00$. It is computed by splitting into residue classes, which Remark 6.1 makes exact for prime $q$. The diagonal $\varphi(q)T\sum_{q\nmid n}\lvert a_n\rvert^2=4955000$ gives a ratio of $1.01222$. Theorem 8 allows at most $\frac{\varphi(q)}q(qT+2\pi N)\sum\lvert a_n\rvert^2=11119986.77$. Finally, $\sum_{\chi\ne\chi_0}\int_1^2\lvert L(\frac12+it,\chi)\rvert^2dt=431.029769$ by Simpson's rule with 40 and 80 panels, which agree to $10^{-6}$. Theorem 11 gives $2.27\cdot10^7$ here, so the $t$-aspect bound of this page is weak.

<a id="mvt-counter-control"></a>

**Counter-control (the error term cannot be dropped).** Take two adjacent frequencies, $a_n=1$ and $a_{n+1}=-1$, and put $L=\log(1+1/n)$. The closed form gives
$$
\int_0^T\bigl\lvert n^{-it}-(n+1)^{-it}\bigr\rvert^2dt=2T-\frac{2\sin(TL)}{L}.
$$
At $T=\pi/(2L)$ the error is exactly $-2/L$, and $1/L\ge n$. Numerically:

| $n$ | $T=\pi/(2L)$ | integral | $E=$ integral $-2T$ | $2n$ |
|---|---|---|---|---|
| $10$ | $16.4809$ | $11.977657$ | $-20.9841$ | $20$ |
| $100$ | $157.8637$ | $114.729115$ | $-200.9983$ | $200$ |
| $10^4$ | $15708.7487$ | $11416.497323$ | $-20001.0000$ | $20000$ |

For $n=10^4$ and $T=10$ the integral is $3.333\cdot10^{-6}$, against the diagonal $\sum\lvert a_n\rvert^2T=20$. The ratio is $1.67\cdot10^{-7}$. So without an error term of size $n$, the mean value formula is false by a factor of ten million (Proposition 5).

For character families, the term $q$ in $N+q$ is forced by $N=1$, where the family sum is $\varphi(q)\lvert a_1\rvert^2$. The term $N$ is forced by coefficients on one residue class: with $a_n=1$ on $n=1,102,\dots,910$ ($K=10$ terms) the family sum is $\varphi(q)K^2=10000$. This equals the bound $\varphi(q)\lceil N/q\rceil\sum\lvert a_n\rvert^2$ of Theorem 6 exactly.

## Definitions

Write $e(x)=e^{2\pi ix}$. A *Dirichlet polynomial* is a finite sum $D(t)=\sum_na_nn^{-it}$ with complex $a_n$. More generally, for distinct real frequencies $\lambda_1<\dots<\lambda_R$ we consider $F(t)=\sum_ra_re^{i\lambda_rt}$. Then $D$ is the case $\lambda=-\log n$.

*Separation.* Put $\delta=\min_{r\ne s}\lvert\lambda_r-\lambda_s\rvert$ and $\delta_r=\min_{s\ne r}\lvert\lambda_r-\lambda_s\rvert$, the uniform and the local spacing.

*Characters.* Dirichlet characters, primitive characters, $G_q=(\mathbb Z/q\mathbb Z)^\times$ and $\varphi(q)=\lvert G_q\rvert$ are as in [the large sieve companion](04-analytic-large-sieve.md). The symbol $\sum_{\chi\bmod q}$ runs over all characters modulo $q$, and $\sum^{\ast}_{\chi\bmod q}$ over the primitive ones. $\chi_0$ is the principal character.

*Throughout,* $\theta$ denotes a real or complex number with $\lvert\theta\rvert\le1$, which may change from line to line.

## Hilbert's inequality

<a id="mvt-hilbert"></a>

**Theorem 1 (Hilbert's inequality with Schur's constant).** *For distinct integers $\lambda_1,\dots,\lambda_R$ and complex $w_1,\dots,w_R$,*
$$
\Bigl\lvert\sum_{r\ne s}\frac{w_r\overline{w_s}}{\lambda_r-\lambda_s}\Bigr\rvert\le\pi\sum_r\lvert w_r\rvert^2 .
$$

*Proof (Toeplitz).* Let $h(\alpha)=\pi i(2\alpha-1)$ on $[0,1)$. For an integer $k\ne0$ we have $\int_0^1e(k\alpha)\,d\alpha=0$ and, integrating by parts, $\int_0^1\alpha\,e(k\alpha)\,d\alpha=\frac1{2\pi ik}$. Hence
$$
\int_0^1h(\alpha)e(k\alpha)\,d\alpha=\pi i\cdot\frac{2}{2\pi ik}=\frac1k\quad(k\ne0),\qquad\int_0^1h(\alpha)\,d\alpha=0 .
$$
Put $W(\alpha)=\sum_rw_re(\lambda_r\alpha)$. Then $\lvert W(\alpha)\rvert^2=\sum_{r,s}w_r\overline{w_s}\,e((\lambda_r-\lambda_s)\alpha)$. Integrating against $h$ term by term,
$$
\int_0^1\lvert W(\alpha)\rvert^2h(\alpha)\,d\alpha=\sum_{r\ne s}\frac{w_r\overline{w_s}}{\lambda_r-\lambda_s}.
$$
Since $\lvert h\rvert\le\pi$, the absolute value is at most $\pi\int_0^1\lvert W\rvert^2=\pi\sum_r\lvert w_r\rvert^2$ by Parseval ([large sieve companion](04-analytic-large-sieve.md), "Parseval for trigonometric polynomials"). $\square$

Hilbert proved the inequality with $2\pi$. Schur obtained the best constant $\pi$ [MontgomeryVaughan1974, p. 73; Montgomery1978, §6, p. 554], and the proof above is Toeplitz's as given there. Schur's paper [Schur1911] computes the norm $\pi$ for the positive kernel $1/(s+t)$ (§7, pp. 23 and 26).

## The Montgomery–Vaughan generalised Hilbert inequality

<a id="mvt-generalised-hilbert"></a>

**Theorem 2 (Montgomery–Vaughan).** *Let $\lambda_1<\dots<\lambda_R$ be real with $\lambda_{r+1}-\lambda_r\ge\delta>0$. For all complex $w_r$,*
$$
\Bigl\lvert\sum_{r\ne s}\frac{w_r\overline{w_s}}{\lambda_r-\lambda_s}\Bigr\rvert\le\frac\pi\delta\sum_r\lvert w_r\rvert^2 .
$$

*Proof.* Let $A$ be the real $R\times R$ matrix with $A_{rs}=1/(\lambda_r-\lambda_s)$ for $r\ne s$ and $A_{rr}=0$. It is skew-symmetric. With $\langle u,v\rangle=\sum_su_s\overline{v_s}$ the form equals $\sum_s\overline{w_s}\sum_rA_{rs}w_r=\langle A^{\mathsf T}w,w\rangle$. Its modulus is at most $\lVert A\rVert\,\lVert w\rVert^2$, where $\lVert A\rVert=\lVert A^{\mathsf T}\rVert$ is the operator norm. The matrix $iA$ is Hermitian, so it has an orthonormal eigenbasis. Hence $\lVert A\rVert=\max\lvert\mu\rvert$ over the eigenvalues $i\mu$ of $A$, with $\mu$ real, and the maximum is attained. Fix an eigenvector $v\ne0$ with $Av=i\mu v$ and $\lvert\mu\rvert=\lVert A\rVert$. It suffices to show
$$
\mu^2\lVert v\rVert^2=\lVert Av\rVert^2\le\frac{\pi^2}{\delta^2}\lVert v\rVert^2 .
\tag{1}
$$

Write $(Av)_s=\sum_{r\ne s}v_r/(\lambda_s-\lambda_r)$ and expand:
$$
\lVert Av\rVert^2=\sum_s\sum_{r,t\ne s}\frac{v_r\overline{v_t}}{(\lambda_s-\lambda_r)(\lambda_s-\lambda_t)} .
$$
The terms with $r=t$ give $\Sigma_1=\sum_r\lvert v_r\rvert^2\sum_{s\ne r}(\lambda_s-\lambda_r)^{-2}$. For $r\ne t$ use partial fractions:
$$
\frac1{(\lambda_s-\lambda_r)(\lambda_s-\lambda_t)}=\frac1{\lambda_r-\lambda_t}\Bigl(\frac1{\lambda_s-\lambda_r}-\frac1{\lambda_s-\lambda_t}\Bigr).
$$
Let $c_r=\sum_{s\ne r}1/(\lambda_s-\lambda_r)$. The sum over $s\ne r,t$ of the bracket equals
$$
\Bigl(c_r-\frac1{\lambda_t-\lambda_r}\Bigr)-\Bigl(c_t-\frac1{\lambda_r-\lambda_t}\Bigr)=c_r-c_t+\frac2{\lambda_r-\lambda_t}.
$$
Therefore
$$
\lVert Av\rVert^2=\Sigma_1+\sum_{r\ne t}\frac{v_r\overline{v_t}\,(c_r-c_t)}{\lambda_r-\lambda_t}+2\sum_{r\ne t}\frac{v_r\overline{v_t}}{(\lambda_r-\lambda_t)^2}.
$$
The middle sum vanishes for the eigenvector $v$. Since $A$ is real, $\sum_{t\ne r}\overline{v_t}/(\lambda_r-\lambda_t)=\overline{(Av)_r}=-i\mu\overline{v_r}$. So the part with $c_r$ is $\sum_rc_rv_r(-i\mu\overline{v_r})=-i\mu\sum_rc_r\lvert v_r\rvert^2$. Using $\sum_{r\ne t}v_r/(\lambda_r-\lambda_t)=-(Av)_t=-i\mu v_t$, the part with $-c_t$ is $-\sum_tc_t\overline{v_t}(-i\mu v_t)=i\mu\sum_tc_t\lvert v_t\rvert^2$. The two cancel. In the last sum, $\lvert v_r\overline{v_t}\rvert\le\frac12(\lvert v_r\rvert^2+\lvert v_t\rvert^2)$ and the symmetry of the kernel give a bound of $\Sigma_1$ in absolute value. Hence $\lVert Av\rVert^2\le3\Sigma_1$. Finally $\lvert\lambda_s-\lambda_r\rvert\ge\lvert s-r\rvert\delta$, so
$$
\sum_{s\ne r}(\lambda_s-\lambda_r)^{-2}\le\frac2{\delta^2}\sum_{k\ge1}\frac1{k^2}=\frac{\pi^2}{3\delta^2},
$$
and $3\Sigma_1\le\pi^2\delta^{-2}\lVert v\rVert^2$, which is (1). $\square$

This is [MontgomeryVaughan1974, Theorem 2, (1.6), p. 74]. The extremal-eigenvector argument is the one reproduced in [Montgomery1978, Theorem 2, pp. 554–556]. For integers, $\delta=1$ and Theorem 2 contains Theorem 1.

**The weighted form (cited).** With the local spacings $\delta_r$, Montgomery and Vaughan prove
$$
\Bigl\lvert\sum_{r\ne s}\frac{w_r\overline{w_s}}{\lambda_r-\lambda_s}\Bigr\rvert\le\frac{3\pi}2\sum_r\frac{\lvert w_r\rvert^2}{\delta_r}
\tag{2}
$$
[MontgomeryVaughan1974, Theorem 2, (1.7), p. 74; Montgomery1978, p. 557]. We do not prove (2) [Paper]. The authors state that the constant in the corresponding circle inequality (1.3) is not best possible and that (1.3) may hold with $\frac32$ replaced by $1$ (p. 74), and [Montgomery1978, p. 557] reports Selberg's improvement of $3\pi/2$ to $3.2$. The proof of Theorem 2 does not extend directly. If the weights $(\delta_r\delta_s)^{1/2}$ are inserted into the matrix, the $c_r$ terms still cancel. Bounding the remaining term by the same arithmetic–geometric mean step, however, leads to row sums $\sum_t\delta_t^2/(\lambda_r-\lambda_t)^2$. For $\lambda_t=2^t$ each of these terms is about $1/4$, so the row sums grow linearly with $R$.

## The mean value theorem

<a id="mvt-theorem"></a>

**Theorem 3 (mean value theorem, uniform form).** *Let $\lambda_1<\dots<\lambda_R$ be $\delta$-separated and $T_0\in\mathbb R$, $T>0$. For all complex $a_r$,*
$$
\int_{T_0}^{T_0+T}\Bigl\lvert\sum_ra_re^{i\lambda_rt}\Bigr\rvert^2dt=\Bigl(T+\frac{2\pi\theta}\delta\Bigr)\sum_r\lvert a_r\rvert^2 .
$$
*In particular, for every $M\ge0$, $N\ge1$ and $a_n$ supported on $M<n\le M+N$,*
$$
\int_{T_0}^{T_0+T}\Bigl\lvert\sum_na_nn^{-it}\Bigr\rvert^2dt=\bigl(T+2\pi\theta(M+N)\bigr)\sum_n\lvert a_n\rvert^2 .
\tag{3}
$$

*Proof.* Replacing $a_r$ by $a_re^{i\lambda_rT_0}$ we may take $T_0=0$. Expanding the square,
$$
\int_0^T\Bigl\lvert\sum_ra_re^{i\lambda_rt}\Bigr\rvert^2dt=T\sum_r\lvert a_r\rvert^2+\frac1i\sum_{r\ne s}\frac{u_r\overline{u_s}}{\lambda_r-\lambda_s}-\frac1i\sum_{r\ne s}\frac{a_r\overline{a_s}}{\lambda_r-\lambda_s},
$$
where $u_r=a_re^{i\lambda_rT}$. By Theorem 2 each of the two forms is at most $\pi\delta^{-1}\sum\lvert a_r\rvert^2$ in modulus. For (3) take $\lambda_n=-\log n$. Consecutive frequencies in $(M,M+N]$ differ by $\log(1+1/m)$ with $m+1\le M+N$. Since $\log(1+x)\ge x/(1+x)$, this is at least $1/(m+1)\ge1/(M+N)$. $\square$

This is [MontgomeryVaughan1974, Corollary 2, (1.8), p. 74]. The form $T+O(N)$ for Dirichlet polynomials is the classical one recorded in [Montgomery1971, Chapter 6, p. 50], as cited in [MontgomeryVaughan1974, (1.12), p. 75].

<a id="mvt-theorem-weighted"></a>

**Theorem 4 ($T+O(n)$, from the weighted inequality).** *Assume (2). For complex $a_n$, $n\le N$, and $T>0$,*
$$
\Bigl\lvert\int_0^T\Bigl\lvert\sum_na_nn^{-it}\Bigr\rvert^2dt-T\sum_n\lvert a_n\rvert^2\Bigr\rvert\le3\pi\sum_n(n+1)\lvert a_n\rvert^2 .
$$

*Proof.* Repeat the proof of Theorem 3 with (2) in place of Theorem 2. The error is at most $2\cdot\frac{3\pi}2\sum_n\lvert a_n\rvert^2\delta_n^{-1}$. The frequency $-\log n$ is at distance at least $\log\frac{n+1}n\ge\frac1{n+1}$ from every other frequency $-\log m$, so $\delta_n^{-1}\le n+1$. $\square$

This is [MontgomeryVaughan1974, (1.9), p. 74, and Corollary 3, (1.11), p. 75]: $\int_0^T\lvert\sum a_nn^{-it}\rvert^2dt=\sum\lvert a_n\rvert^2(T+O(n))$. The theorem holds for infinite sums with $\sum n\lvert a_n\rvert^2<\infty$, as the authors note on p. 75. The status of Theorem 4 is that of (2): the deduction is proved here, and the input is cited.

<a id="mvt-necessity"></a>

**Proposition 5 (the error $O(n)$ is sharp in order).** *Let $e:\mathbb N\to[0,\infty)$ be nondecreasing, and suppose that*
$$
\Bigl\lvert\int_0^T\Bigl\lvert\sum_na_nn^{-it}\Bigr\rvert^2dt-T\sum_n\lvert a_n\rvert^2\Bigr\rvert\le\sum_ne(n)\lvert a_n\rvert^2
$$
*for all finitely supported $a$ and all $T>0$. Then $e(n+1)\ge n$ for every $n\ge1$. In particular no bound $T+o(n)$ holds. Also, no lower bound $\int_0^T\lvert\sum_na_nn^{-it}\rvert^2dt\ge c\,T\sum_n\lvert a_n\rvert^2$ with a fixed $c>0$ holds for all $T>0$.*

*Proof.* Take $a_n=1$, $a_{n+1}=-1$ and $L=\log(1+1/n)$. The expansion in the proof of Theorem 3 gives exactly $\int_0^T\lvert n^{-it}-(n+1)^{-it}\rvert^2dt=2T-2\sin(TL)/L$. At $T=\pi/(2L)$ the error is $-2/L$. So $2/L\le e(n)+e(n+1)\le2e(n+1)$. Since $\log(1+x)\le x$, we get $1/L\ge n$. For the last claim let $T\to0$. The integral is at most $T^3L^2/3$, because $\lvert1-e^{-itL}\rvert\le tL$. $\square$

Combined with Theorem 4, the best admissible $e(n)$ lies between $n-1$ and $3\pi(n+1)$. The counter-control above shows both effects numerically.

## Character families

<a id="mvt-character-family"></a>

**Theorem 6 (full character family).** *Let $q\ge1$, $M\ge0$, $N\ge1$, and let $a_n$ be complex for $M<n\le M+N$. Then*
$$
\sum_{\chi\bmod q}\Bigl\lvert\sum_na_n\chi(n)\Bigr\rvert^2\le\varphi(q)\Bigl\lceil\frac Nq\Bigr\rceil\sum_{(n,q)=1}\lvert a_n\rvert^2\le\frac{\varphi(q)}q(N+q-1)\sum_n\lvert a_n\rvert^2\le(N+q)\sum_n\lvert a_n\rvert^2 .
$$

*Proof.* For $b\in G_q$ put $g(b)=\sum_{n\equiv b\,(q)}a_n$. Then $\sum_na_n\chi(n)=\sum_{b\in G_q}g(b)\chi(b)$, because $\chi$ vanishes off $G_q$. The set of all characters modulo $q$ is closed under complex conjugation. So Lemma 7 of the [large sieve companion](04-analytic-large-sieve.md#large-sieve-primitive), applied to the set $X$ of conjugates of all characters, gives
$$
\sum_\chi\Bigl\lvert\sum_bg(b)\chi(b)\Bigr\rvert^2\le\varphi(q)\sum_{b\in G_q}\lvert g(b)\rvert^2 .
$$
An interval of $N$ consecutive integers meets each residue class in at most $\lceil N/q\rceil$ points. Cauchy–Schwarz gives $\lvert g(b)\rvert^2\le\lceil N/q\rceil\sum_{n\equiv b}\lvert a_n\rvert^2$. Sum over $b$ and use $\lceil N/q\rceil\le(N+q-1)/q$ and $\varphi(q)\le q$. $\square$

The middle form, with $\le(q+z)\sum\lvert a_n\rvert^2$ for an interval of length $z$, is [Gallagher1970, Lemma 2, (12), p. 331], proved there by the same orthogonality and Cauchy–Schwarz. The first bound is attained in the counter-control above, so it is optimal for every $N$ and $q$.

**Remark 6.1 (equality for prime $q$).** If $q$ is prime with primitive root $g$, the characters are $\chi_j(g^k)=e(jk/(q-1))$, $0\le j<q-1$. Then $\sum_j\lvert\sum_kc_ke(jk/(q-1))\rvert^2=(q-1)\sum_k\lvert c_k\rvert^2$ is Parseval for the discrete Fourier transform on $\mathbb Z/(q-1)\mathbb Z$. So for prime $q$ the first inequality of Theorem 6 is an identity before Cauchy–Schwarz:
$$
\sum_{\chi}\Bigl\lvert\sum_na_n\chi(n)\Bigr\rvert^2=\varphi(q)\sum_{b\in G_q}\Bigl\lvert\sum_{n\equiv b}a_n\Bigr\rvert^2 .
$$
This is the identity checked in Example 2. It holds for every $q$, because there are exactly $\varphi(q)$ characters. That count is not proved in the companions consumed here, so we do not use it for composite $q$.

<a id="mvt-from-large-sieve"></a>

**Proposition 7 (primitive characters, from the multiplicative large sieve).** *For $q\ge1$ and complex $a_n$, $M<n\le M+N$,*
$$
\sum^{\ast}_{\chi\bmod q}\Bigl\lvert\sum_na_n\chi(n)\Bigr\rvert^2\le\frac{\varphi(q)}q\bigl(\pi(N-1)+q\bigr)\sum_n\lvert a_n\rvert^2 .
$$
*With Selberg's constant, cited in the large sieve companion, $\pi(N-1)$ improves to $N-1$.*

*Proof.* Proposition 11 of the [large sieve companion](04-analytic-large-sieve.md#large-sieve-gallagher-reduction) gives $\frac q{\varphi(q)}\sum^{\ast}_\chi\lvert\sum_na_n\chi(n)\rvert^2\le\sum_{a\in G_q}\lvert S(a/q)\rvert^2$, where $S(x)=\sum_na_ne(nx)$. The $q$ points $a/q$, $0\le a<q$, are $1/q$-separated on $\mathbb R/\mathbb Z$. So Theorem 3 there, the analytic large sieve, bounds $\sum_{a=0}^{q-1}\lvert S(a/q)\rvert^2$ by $(\pi(N-1)+q)\sum\lvert a_n\rvert^2$. Multiply by $\varphi(q)/q$. $\square$

**How the two routes compare.** At a single modulus the elementary Theorem 6 is better: it covers all characters, and its constant $\frac{\varphi(q)}q(N+q-1)$ has no $\pi$. The large sieve route pays for the Gauss-sum reduction and the analytic inequality. In return, summed over $q\le Q$, it gives Theorem 12 of the large sieve companion, with factor $\pi(N-1)+Q^2$. Summing Theorem 6 over $q\le Q$ gives only about $\sum_{q\le Q}(N+q)\approx QN+Q^2/2$. The gain of the large sieve is the factor $Q$ in front of $N$, which is invisible at a single modulus.

## Hybrid mean values

<a id="mvt-hybrid"></a>

**Theorem 8 (characters and heights together).** *Let $q\ge1$, $N\ge1$, $T_0\in\mathbb R$, $T>0$, and let $a_n$ be complex for $1\le n\le N$. Then*
$$
\sum_{\chi\bmod q}\int_{T_0}^{T_0+T}\Bigl\lvert\sum_na_n\chi(n)n^{-it}\Bigr\rvert^2dt\le\varphi(q)\Bigl(T+\frac{2\pi N}q\Bigr)\sum_{(n,q)=1}\lvert a_n\rvert^2=\frac{\varphi(q)}q\,(qT+2\pi N)\sum_{(n,q)=1}\lvert a_n\rvert^2 .
$$

*Proof.* Fix $t$ and apply the first step of the proof of Theorem 6 to the coefficients $a_nn^{-it}$. The family sum at height $t$ is at most $\varphi(q)\sum_{b\in G_q}\lvert D_b(t)\rvert^2$, where $D_b(t)=\sum_{n\equiv b}a_nn^{-it}$. Integrate over $t$. The frequencies $-\log n$ with $n\equiv b\pmod q$, $n\le N$, are $q/N$-separated. If $n<n'$ are consecutive in the class, then $n'=n+q\le N$, and $\log(1+q/n)\ge\log(1+q/(N-q))\ge q/N$. So Theorem 3 gives $\int\lvert D_b\rvert^2\le(T+2\pi N/q)\sum_{n\equiv b}\lvert a_n\rvert^2$. A class with one element contributes exactly $T\lvert a_n\rvert^2$. Sum over $b$. $\square$

For $T\ge1$ this is [Gallagher1970, Theorem 2, (13), p. 331], $\sum_\chi\int_{-T}^T\lvert\sum a_n\chi(n)n^{it}\rvert^2dt\ll\sum(qT+n)\lvert a_n\rvert^2$, here with an explicit constant and $N$ in place of $n$. Gallagher derives it from his Theorem 1, a Sobolev-type mean value bound, together with Lemma 2. With (2) in place of Theorem 2, the proof above gives $3\pi(n+q)$ in place of $2\pi N$ term by term, because the neighbours of $n$ in its class are $n\pm q$ and $\log(1+q/n)\ge q/(n+q)$. Summed over moduli $q\le Q$ and primitive characters, the corresponding hybrid large sieve $\ll\sum(Q^2T+n)\lvert a_n\rvert^2$ is [Gallagher1970, Theorem 3, (15), p. 332]. We cite it and do not prove it [Paper]. For prime $q$, Remark 6.1 makes the first step an identity, so the left side is $\varphi(q)\sum_b\int\lvert D_b\rvert^2=\varphi(q)(T+2\pi\theta N/q)\sum_{q\nmid n}\lvert a_n\rvert^2$. This is how Example 4 was computed.

## Mean squares of $L(\frac12+it,\chi)$

In this section $q\ge3$ is prime. Then every nonprincipal character modulo $q$ is primitive, so the published inputs apply directly. The [convexity companion](04-phragmen-lindelof-convexity.md), Lemma 3(2) and its proof, shows that $L(s,\chi)=s\int_1^\infty S(x)x^{-s-1}dx$ on $\Re s>0$, where $S(x)=\sum_{n\le x}\chi(n)$. Its summation by parts $\sum_{n\le N}\chi(n)n^{-s}=S(N)N^{-s}+s\int_1^NS(x)x^{-s-1}dx$ is a finite identity. Hence the partial sums of $\sum\chi(n)n^{-s}$ converge to $L(s,\chi)$ for $\Re s>0$.

<a id="mvt-truncation"></a>

**Lemma 9 (truncation).** *Let $q\ge3$ be prime, $\chi\ne\chi_0$ modulo $q$, $s=\sigma+it$ with $\sigma>0$, and $X\ge1$. Then*
$$
\Bigl\lvert L(s,\chi)-\sum_{n\le X}\chi(n)n^{-s}\Bigr\rvert\le\frac{\lvert s\rvert\sqrt q\log q}{\sigma}\,X^{-\sigma}.
$$

*Proof.* For $u>X$ put $A(u)=\sum_{X<n\le u}\chi(n)$. This is a sum over consecutive integers, so $\lvert A(u)\rvert\le\sqrt q\log q$ by Theorem 1 of the [Pólya–Vinogradov companion](04-polya-vinogradov.md). For $Y>X$, summation by parts gives $\sum_{X<n\le Y}\chi(n)n^{-s}=A(Y)Y^{-s}+s\int_X^YA(u)u^{-s-1}du$. Let $Y\to\infty$. The first term tends to $0$, and the left side tends to the difference in the lemma. The integral is at most $\lvert s\rvert\sqrt q\log q\int_X^\infty u^{-\sigma-1}du$ in modulus. $\square$

<a id="mvt-L-family"></a>

**Theorem 10 (family mean square at a fixed height).** *Let $q\ge3$ be prime, $t\in\mathbb R$, $s=\frac12+it$, and $X=16\lvert s\rvert^2q\log^2q$. Then*
$$
\sum_{\chi\ne\chi_0}\bigl\lvert L(s,\chi)\bigr\rvert^2\le2\,\frac{\varphi(q)}q\,\bigl(\lfloor X\rfloor+q-1\bigr)\sum_{n\le X}\frac1n+\frac{q-2}2\le2(X+q)(1+\log X)+\frac q2 .
$$
*Consequently $\frac1{q-2}\sum_{\chi\ne\chi_0}\lvert L(\frac12+it,\chi)\rvert^2\ll(1+\lvert t\rvert)^2\log^2q\,\log\bigl(q(2+\lvert t\rvert)\bigr)$.*

*Proof.* By Lemma 9 with $\sigma=\frac12$, $\lvert L(s,\chi)-D_X(\chi)\rvert\le2\lvert s\rvert\sqrt q\log q\,X^{-1/2}=\frac12$, where $D_X(\chi)=\sum_{n\le X}\chi(n)n^{-s}$. Hence $\lvert L\rvert^2\le2\lvert D_X\rvert^2+\frac12$. Sum over $\chi\ne\chi_0$, add the nonnegative principal term to the $D_X$ sum, and apply Theorem 6 with $a_n=n^{-s}$, $\lvert a_n\rvert^2=1/n$, $N=\lfloor X\rfloor$. $\square$

At a fixed height this is Lindelöf on average in the $q$-aspect, up to powers of $\log q$. Each term is $O_\varepsilon(q^\varepsilon)$ on average, while the convexity bound of the [convexity companion](04-phragmen-lindelof-convexity.md), Theorem 7, gives $(q(1+\lvert t\rvert))^{1/4+\varepsilon}$ for each $\lvert L\rvert$. Example 3 shows how much is lost. The true mean modulo $101$ is $2.38$, and the bound is $1678$.

<a id="mvt-L-hybrid"></a>

**Theorem 11 (hybrid mean square).** *Let $q\ge3$ be prime, $T\ge1$, and $X=16\lvert\frac12+2iT\rvert^2q\log^2q$. Then*
$$
\sum_{\chi\ne\chi_0}\int_T^{2T}\bigl\lvert L(\tfrac12+it,\chi)\bigr\rvert^2dt\le2\,\frac{\varphi(q)}q\,\bigl(qT+2\pi\lfloor X\rfloor\bigr)\sum_{n\le X}\frac1n+\frac{(q-2)T}2\ll qT^2\log^2q\,\log(qT).
$$

*Proof.* For $t\in[T,2T]$ we have $\lvert s\rvert\le\lvert\frac12+2iT\rvert$. So Lemma 9 with this $X$ gives $\lvert L\rvert^2\le2\lvert D_X\rvert^2+\frac12$ throughout, with one polynomial $D_X$ of length $\lfloor X\rfloor$. Apply Theorem 8 with $T_0=T$. $\square$

This bound is weak in the $t$-aspect. It exceeds the true order by a factor of about $T\log^2q$, because the crude truncation needs length $X\asymp qT^2\log^2q$. The sharp bound $\sum_\chi\int_0^T\lvert L(\frac12+it,\chi)\rvert^2dt\ll\varphi(q)T\log(qT)$ needs an approximate functional equation in place of Lemma 9. For $\zeta$ that is [MontgomeryVaughan1974, (1.13)–(1.14), p. 75], via Titchmarsh's Theorem 4.11. For the family it is treated in [Montgomery1971, Chapter 10, "Mean moduli of $L$-functions", pp. 74–84]. We cite this only at the level of the chapter title and page range, and do not reproduce it.

## How the main chapter uses these bounds

<a id="mvt-meansq"></a>

**What `MeanSq` says [Lean, read].** In the pinned A2 archive, `src/Development/AutomorphicArithmetic/MeanSquareBounds/PrimeSetTwoBounds.lean` defines
$$
S(Z,y,q,\kappa)=\sum_{1\le n\le\lfloor Z\rfloor}c_n(y)\,\kappa(n)\Bigl(\frac nq\Bigr),\qquad c_n(y)=\Lambda(n)\min\Bigl(1,\frac yn\Bigr)
$$
(`QH.S`, lines 13–14) and
$$
\texttt{MeanSq}\ C\ Z\ P\ A\iff\forall y\in A,\ \forall\kappa,\ \lvert\kappa\rvert\le1:\ \sum_{q\in P}\lVert S(Z,y,q,\kappa)\rVert^2\le C\,y\log y\,\lvert P\rvert
$$
(lines 26–27). This is [Definition 4.3(2)](04-auxiliary-prime-pairs-and-host-fields.md#432-classical-sieve-inputs-zerodensitybox-meansq-and-arithmetic-progressions) of the main chapter. The same file defines `GoodC` (lines 32–33: $\psi\ne1$, conductor at most $Q$, and `ZeroFreeBox Q ψ`) and `Box` (lines 35–36: `GoodC`, $\lVert\frac{L'}{L}(1,\psi)\rVert\le C\log Y$, and $\lVert G_\psi(y)\rVert\le y^{1/2+\tau}$ on $[Y,X]$). In `src/Formalism/GL3MeanSquares/PrimePairOfBoxAndWeakMeanSquareHypotheses.lean`, `MeanSquareHypW` (lines 11–20) is the same inequality at the single scale $y=x$ with $Z=x^{400}$ and $P=\mathrm{PPset}(m_0,a_0,X)$. It is stated for completely multiplicative $\kappa$, together with $\lvert\mathrm{PPset}\rvert\ge X^{9/10}$. `PrimePairOfBoxAndWeakMeanSquareHypotheses` (lines 25–28) is the proposition that `BoxCountHyp`, `BoxTailHyp` and `MeanSquareHypW` together yield `ExistsSplitGoodPrimePair` for all large $x$. These are statement-level reads. We read the three definitions and the proposition, not their proofs or consumers.

**The mean value reading [Expository].** Expanding the square in `MeanSq` gives $\sum_{n_1,n_2}c_{n_1}c_{n_2}\kappa(n_1)\overline{\kappa(n_2)}\sum_{q\in P}(\frac{n_1n_2}q)$. The diagonal $n_1=n_2$ contributes $\lvert P\rvert\sum_n c_n(y)^2\lvert\kappa(n)\rvert^2\le\lvert P\rvert\sum_nc_n(y)^2$, and $\sum_nc_n(y)^2\sim2y\log y$ ([§4.4.4](04-auxiliary-prime-pairs-and-host-fields.md#444-mean-square-bounds-over-primes-and-the-sobolevmarkov-uniformization-meansqk-twistk-bad_share)). So `MeanSq` asserts exactly what Theorems 3 and 6 assert in their settings: the family average is a constant times the diagonal. The family size $\lvert P\rvert$ plays the part of $T$ or $\varphi(q)$. The off-diagonal terms must be smaller than the diagonal.

**Why Proposition 4.5 does not use the large sieve [Expository].** The family $\{(\frac\cdot q):q\in P\}$ has one quadratic character for each prime modulus $q\le U$. Theorem 12 of the large sieve companion applies to it, as a subfamily of the primitive characters with moduli at most $U$. It gives $\sum_{q\in P}\lvert S\rvert^2\le(\pi(\lfloor Z\rfloor-1)+U^2)\sum_nc_n(y)^2$. The family has $\lvert P\rvert\le U$ members, a sliver of the $\asymp U^2$ characters counted by the large sieve. So this bound exceeds the target $C\,y\log y\,\lvert P\rvert$ by a factor of at least about $U$, and the large sieve is useless here. Theorem 6 does not apply at all, because the moduli vary. [Proposition 4.5](04-auxiliary-prime-pairs-and-host-fields.md#444-mean-square-bounds-over-primes-and-the-sobolevmarkov-uniformization-meansqk-twistk-bad_share) therefore goes the other way. By reciprocity, the inner sum $\sum_{q\in P}(\frac{n_1n_2}q)$ is a character sum over primes $q$ in a progression, against a fixed real character of conductor $s$ or $4s$, with $s\le Z^2$. The prime number theorem in progressions, with at most one Landau–Page exception, bounds it by $Y^{-(K+1)}\lvert P\rvert$. This relative error plays the role of $O(n)/T$ in Theorem 4. It is tiny because the family is astronomically longer than the polynomial: $\lvert P\rvert\ge U^{9/10}$ with $\log U\ge Y^{\varepsilon/6}$, against $Z^2=Y^{800K}$. As read in §4.4.4, the proof of Proposition 4.5 (`meanSqK`, `twistK`, `meanSq_abs`) uses no Hilbert-type inequality, no family bound of the kind of Theorem 6 and no large sieve. The status of Proposition 4.5 is unchanged.

**The Sobolev step.** [Lemma 4.6](04-auxiliary-prime-pairs-and-host-fields.md#444-mean-square-bounds-over-primes-and-the-sobolevmarkov-uniformization-meansqk-twistk-bad_share) (`bad_share`) passes from `MeanSq` at each $y$ to a bound uniform in $y\in[Y,X]$, using the derivative identity $yD_q(y)=S(Z,y,q,\kappa_{>y})$. This is the same mechanism as Gallagher's Sobolev-type lemma in the [large sieve companion](04-analytic-large-sieve.md#large-sieve-gallagher-lemma) and as Gallagher's Theorem 1 behind Theorem 8 here. A mean square of a function and of its derivative controls its supremum.

**§4.7 and the zero-density box [Expository].** `ZeroDensityBox` (`src/Formalism/GL3MeanSquares/ZeroDensityBox.lean`, lines 8–12, with the same body as `CountSt.lean:7` cited in Definition 4.3(1)) counts primitive characters of conductor at most $Q$ with a zero in $\Re s>1-\frac1{400}$, $\lvert\Im s\rvert\le Q$. The height of the box is $Q$, so the natural classical tool is a hybrid mean value: Theorem 8 at one modulus, or Gallagher's Theorem 3 over all moduli with $T\asymp Q$, giving the additive factor $N+Q^3$. The proof of `zero_density_box` read in [§4.7](04-auxiliary-prime-pairs-and-host-fields.md#47-zero-density-mean-squares-and-siegels-lower-bound-from-the-large-sieve-to-pairgood) instead bounds each off-diagonal Gram entry trivially, by $8Q^3$ including the height factor ([§4.7.6](04-auxiliary-prime-pairs-and-host-fields.md#476-remarks)). It pays this once per pair of characters. The [large sieve companion's remarks](04-analytic-large-sieve.md#large-sieve-comparison) already compare the two routes in the $q$-aspect and explain why the exponent $1/4$ suffices for `PairGood`. The present page adds the $t$-aspect: hybrid bounds replace a per-pair cost by an additive one. This changes no downstream statement.

## Source map and boundary

| Statement on this page | Status | Source |
|---|---|---|
| Theorem 1 (Hilbert, constant $\pi$), Toeplitz's proof | [Expository], full proof | [Montgomery1978, §6, p. 554]; [MontgomeryVaughan1974, p. 73]; [Schur1911, §7, pp. 23, 26] |
| Theorem 2 (generalised Hilbert, $\pi\delta^{-1}$) | [Expository], full proof | [MontgomeryVaughan1974, Theorem 2, (1.6), p. 74]; [Montgomery1978, Theorem 2, pp. 554–556] |
| Weighted inequality (2), constant $\frac32\pi$ | cited, not proved [Paper] | [MontgomeryVaughan1974, (1.7), p. 74]; [Montgomery1978, p. 557] |
| Theorem 3 ($T+2\pi\theta\delta^{-1}$, $T+O(N)$) | [Expository], full proof | [MontgomeryVaughan1974, Corollary 2, (1.8), p. 74, and (1.12), p. 75]; [Montgomery1971, Ch. 6, p. 50] |
| Theorem 4 ($T+O(n)$) | deduction proved, input (2) cited | [MontgomeryVaughan1974, (1.9), p. 74; Corollary 3, (1.11), p. 75] |
| Proposition 5 (necessity of $O(n)$), counter-control | [Expository], full proof and exact numerics | this page |
| Theorem 6, Remark 6.1 | [Expository], full proof; consumes large sieve Lemma 7 | [Gallagher1970, Lemma 2, (12), p. 331] |
| Proposition 7 | [Expository]; consumes large sieve Proposition 11 and Theorem 3 | [Montgomery1978, p. 561] |
| Theorem 8 (hybrid, one modulus) | [Expository], full proof | [Gallagher1970, Theorem 2, (13), p. 331] |
| Hybrid large sieve over $q\le Q$ | cited, not proved [Paper] | [Gallagher1970, Theorem 3, (15), p. 332] |
| Lemma 9, Theorems 10–11 | [Expository], full proofs; consume Pólya–Vinogradov Theorem 1 and convexity Lemma 3(2) | this page |
| Sharp $L$ mean square $\ll\varphi(q)T\log(qT)$ | cited at chapter level only | [Montgomery1971, Ch. 10, pp. 74–84]; for $\zeta$, [MontgomeryVaughan1974, (1.14), p. 75] |
| `QH.S`, `MeanSq`, `GoodC`, `Box` | [Lean, read], statements | A2 `PrimeSetTwoBounds.lean:13–14, 26–27, 32–33, 35–36` |
| `MeanSquareHypW`, `PrimePairOfBoxAndWeakMeanSquareHypotheses`, `ZeroDensityBox` | [Lean, read], statements | A2 `PrimePairOfBoxAndWeakMeanSquareHypotheses.lean:11–20, 25–28`; `ZeroDensityBox.lean:8–12` |
| Comparison with Proposition 4.5, Lemma 4.6, §4.7 | [Expository]; main chapter unchanged | main chapter §§4.3.2, 4.4.4, 4.7 |

The A2 files were read in place and not copied. Their SHA-256 hashes are in the [source register](../sources/SOURCES.md#ch04-mean-value-sources). No statement of the main chapter changes status.
