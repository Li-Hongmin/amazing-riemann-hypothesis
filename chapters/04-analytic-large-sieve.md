<a id="analytic-large-sieve"></a>

# The analytic large sieve and its multiplicative form

This companion to [Chapter 4, §4.7](04-auxiliary-prime-pairs-and-host-fields.md#47-zero-density-mean-squares-and-siegels-lower-bound-from-the-large-sieve-to-pairgood) proves the classical large sieve inequality that §4.7 deliberately does not use. The proof of `zero_density_box` bounds every off-diagonal character sum trivially by a complete period. Here we prove what one gets by keeping the cancellation between different frequencies, and we compare the two bounds term by term. Nothing in this page changes the reading scope or the status of `zero_density_box`, `count_bad` or `stage`. All proofs below are classical and are written out for this book [Expository]. The pinned archive contains no large sieve, so no statement here is tagged [Lean, read] except the comparison remarks about the archive's own proof bodies.

## Why complete sums lose a power

Let $T$ be a set of primitive Dirichlet characters of moduli at most $Q$, and let $b_n$ be complex numbers supported on $U<n\le 2U$. Proposition 4.14 of §4.7 bounds $\sum_{\chi\in T}\lvert\sum_n b_n\chi(n)\cdots\rvert^2$ through the Gram matrix of the vectors $n\mapsto\chi(n)$. The diagonal entries are at most $U$. Each off-diagonal entry is a sum of the non-principal character $\chi\overline{\chi'}$ and is bounded by its modulus $qq'\le Q^2$, up to the twist factor. A row of the Gram matrix therefore costs $U+\lvert T\rvert\,O(Q^2)$, and $\lvert T\rvert$ can be as large as about $Q^2$.

The large sieve replaces $U+\lvert T\rvert\,O(Q^2)$ by $U+Q^2$. It does so by never taking absolute values of individual off-diagonal entries. The additive version controls the values of one trigonometric polynomial at well-separated points. Gauss sums turn character sums into such values at the Farey fractions $a/q$.

## Examples

<a id="large-sieve-farey-example"></a>

**Example 1 (the Farey points of order $2$).** Take $Q=2$, $M=0$, $N=2$ and coefficients $a_1,a_2$. Write $e(x)=e^{2\pi i x}$ and $S(x)=a_1e(x)+a_2e(2x)$. The reduced fractions $a/q$ with $1\le q\le 2$ and $0\le a<q$ are $0/1$ and $1/2$. Their distance on $\mathbb R/\mathbb Z$ is $1/2\ge Q^{-2}=1/4$. The values are
$$
S(0)=a_1+a_2,\qquad S(1/2)=-a_1+a_2 ,
$$
so the parallelogram law gives
$$
\lvert S(0)\rvert^2+\lvert S(1/2)\rvert^2=2\bigl(\lvert a_1\rvert^2+\lvert a_2\rvert^2\bigr).
$$
For $(a_1,a_2)=(1,1)$, $(1,-1)$ and $(1,i)$ the two values are $(2,0)$, $(0,-2)$ and $(1+i,-1+i)$, and each left side equals $4=2\cdot 2$.

The multiplicative side uses primitive characters. Modulo $1$ there is one character, $\chi\equiv1$, and it is primitive because $1$ has no proper divisor. Modulo $2$ the only character is the principal one, with $\chi_0(1)=1$ and $\chi_0(2)=0$. It agrees on integers prime to $2$ with the character modulo $1$, so it is not primitive. Since $1/\varphi(1)=1$, the multiplicative sum of Theorem 12 below is
$$
\frac{1}{\varphi(1)}\lvert a_1+a_2\rvert^2=\lvert a_1+a_2\rvert^2 .
$$
Proposition 11 below compares it with the additive sum modulus by modulus. At $q=1$ both sides equal $\lvert S(0)\rvert^2$. At $q=2$ the left side is $0$ and the right side is $\lvert S(1/2)\rvert^2$.

The four constants available for this configuration compare as follows, with $\Sigma=\lvert a_1\rvert^2+\lvert a_2\rvert^2$.

| Bound | $\delta=1/4$ (Farey spacing $Q^{-2}$) | $\delta=1/2$ (actual spacing) |
|---|---|---|
| Actual value of $\sum_r\lvert S(x_r)\rvert^2/\Sigma$ | $2$ | $2$ |
| $N-1+\delta^{-1}$ (Selberg, cited) | $5$ | $3$ |
| $N+\delta^{-1}$ | $6$ | $4$ |
| $\pi(N-1)+\delta^{-1}$ (Theorem 3, proved here) | $\pi+4\approx 7.14$ | $\pi+2\approx 5.14$ |
| $\pi N+\delta^{-1}$ (Gallagher's original) | $2\pi+4\approx 10.28$ | $2\pi+2\approx 8.28$ |

<a id="large-sieve-delta-necessary"></a>

**Example 2 (the term $\delta^{-1}$ cannot be dropped).** Let $N=1$, so $S(x)=a\,e((M+1)x)$. Take the $R$ equally spaced points $x_r=r/R$, $0\le r<R$. They are $\delta$-separated with $\delta=1/R$. Every value has modulus $\lvert a\rvert$, so
$$
\sum_{r=0}^{R-1}\lvert S(r/R)\rvert^2=R\lvert a\rvert^2=\delta^{-1}\lvert a\rvert^2 .
$$
For $R=4$ and $a=1$ the points are $0,1/4,1/2,3/4$ and the sum is $4$. Any admissible constant $A(N,\delta)$ in $\sum_r\lvert S(x_r)\rvert^2\le A\sum_n\lvert a_n\rvert^2$ must therefore satisfy $A(1,1/R)\ge R$. A bound by a multiple of $N$ alone is impossible. Theorem 3 gives $\pi\cdot0+R=R$ here, so it is exact for $N=1$.

**Example 3 (the term $N$ cannot be dropped, and Selberg's equality case).** With a single point $x_1$ and $a_n=e(-nx_1)$, we get $\lvert S(x_1)\rvert^2=N^2=N\sum_n\lvert a_n\rvert^2$, so $A(N,\delta)\ge N$. For the equality case of the sharp constant take $n\in\{0,1,2\}$ (so $M=-1$, $N=3$), $a_0=a_2=1$, $a_1=0$ and the points $0,1/2$ with $\delta=1/2$. Then $S(0)=2$ and $S(1/2)=1+e(1)=2$. The left side is $8$ and $\sum\lvert a_n\rvert^2=2$. The ratio $4$ equals $N-1+\delta^{-1}=2+2$. This is the smallest case of Selberg's extremal configuration in [Montgomery1978, p. 559]. Theorem 3 gives the weaker constant $2\pi+2\approx 8.28$.

## Definitions

Write $e(x)=e^{2\pi i x}$ and let $\lVert x\rVert$ denote the distance from a real $x$ to the nearest integer. It depends only on $x$ modulo $1$.

**Trigonometric polynomials.** Fix integers $M$ and $N\ge1$ and complex numbers $a_n$ for $M<n\le M+N$. Put
$$
S(x)=\sum_{M<n\le M+N}a_n e(nx),\qquad \lVert a\rVert_2^2=\sum_{M<n\le M+N}\lvert a_n\rvert^2 .
$$
The function $S$ has period $1$.

**Separated points.** Let $0<\delta\le1$. Points $x_1,\dots,x_R\in\mathbb R/\mathbb Z$ are *$\delta$-separated* if $\lVert x_r-x_s\rVert\ge\delta$ whenever $r\ne s$. If $R\ge2$ this forces $\delta\le1/2$.

**Dirichlet characters.** Let $q\ge1$. A Dirichlet character modulo $q$ is a function $\chi:\mathbb Z\to\mathbb C$ of period $q$ with $\chi(mn)=\chi(m)\chi(n)$, $\chi(1)=1$, and $\chi(n)=0$ exactly when $\gcd(n,q)>1$. On units it takes values of modulus $1$, so $\chi(n)^{-1}=\overline{\chi(n)}$. The complex conjugate $\overline\chi$ is again a character modulo $q$. We write $G_q=(\mathbb Z/q\mathbb Z)^\times$, of order $\varphi(q)$. For $q=1$, $G_1$ is the single class of $0$.

**Induced and primitive characters.** Let $q_1\mid q$. A character $\chi$ modulo $q$ is *induced* by a character $\chi_1$ modulo $q_1$ if $\chi(n)=\chi_1(n)$ for every $n$ prime to $q$. The character $\chi$ is *primitive* if it is not induced by a character of any modulus $q_1\mid q$ with $q_1<q$. The sum $\sum^{\ast}_{\chi\bmod q}$ runs over primitive characters modulo $q$. Every character modulo $1$ is primitive.

**Gauss sums.** For a character $\chi$ modulo $q$,
$$
\tau(\chi)=\sum_{a\bmod q}\chi(a)\,e(a/q).
$$

**Farey points.** For real $Q\ge1$ let $\mathcal F_Q$ be the set of classes $a/q\in\mathbb R/\mathbb Z$ with $1\le q\le Q$, $0\le a<q$ and $\gcd(a,q)=1$.

## The duality principle

<a id="large-sieve-duality"></a>

**Lemma 1 (duality).** *Let $(c_{rn})$ be a complex $R\times K$ matrix and $D\ge0$. The following are equivalent.*

1. *For every $a\in\mathbb C^K$, $\sum_r\bigl\lvert\sum_n c_{rn}a_n\bigr\rvert^2\le D\sum_n\lvert a_n\rvert^2$.*
2. *For every $b\in\mathbb C^R$, $\sum_n\bigl\lvert\sum_r c_{rn}b_r\bigr\rvert^2\le D\sum_r\lvert b_r\rvert^2$.*

*Proof.* Assume 1 and fix $b$. Put $y_n=\sum_r c_{rn}b_r$ and $Y=\sum_n\lvert y_n\rvert^2$. Exchanging the finite sums and using Cauchy–Schwarz in $r$,
$$
Y=\sum_n\overline{y_n}\sum_r c_{rn}b_r=\sum_r b_r\sum_n c_{rn}\overline{y_n}
\le\Bigl(\sum_r\lvert b_r\rvert^2\Bigr)^{1/2}\Bigl(\sum_r\Bigl\lvert\sum_n c_{rn}\overline{y_n}\Bigr\rvert^2\Bigr)^{1/2}.
$$
Statement 1 applied to $a_n=\overline{y_n}$ bounds the last factor by $(DY)^{1/2}$. If $Y=0$ there is nothing to prove. Otherwise divide by $Y^{1/2}$ and square. The converse is the same argument for the transposed matrix $(c_{nr})$. $\square$

Montgomery proves the same principle for $\ell^p$ norms [Montgomery1978, Lemma 2, p. 550]. We need only $p=2$.

**Schur's test.** If $v_1,\dots,v_R\in\mathbb C^K$ and every row sum $\sum_s\lvert\langle v_r,v_s\rangle\rvert$ of the Gram matrix is at most $\Delta$, then $\lVert\sum_r\beta_rv_r\rVert^2\le\Delta\sum_r\lvert\beta_r\rvert^2$. Indeed the left side is $\sum_{r,s}\beta_r\overline{\beta_s}\langle v_r,v_s\rangle$, and $\lvert\beta_r\beta_s\rvert\le\frac12(\lvert\beta_r\rvert^2+\lvert\beta_s\rvert^2)$ together with $\lvert\langle v_r,v_s\rangle\rvert=\lvert\langle v_s,v_r\rangle\rvert$ bounds it by $\sum_r\lvert\beta_r\rvert^2\sum_s\lvert\langle v_r,v_s\rangle\rvert$. Lemma 1 turns this into Bombieri's inequality $\sum_r\lvert\langle b,v_r\rangle\rvert^2\le\Delta\lVert b\rVert^2$.

**Comparison with the archive [Lean, read].** Lemma 4.10 of §4.7 (`duality_inequality`, `src/Formalism/GL3MeanSquares/GenusMeanAsymptotics/JacobiCharacterSums/CountZDual.lean:9–124`) is exactly this composite. Lines 29–47 are the exchange of sums and Cauchy–Schwarz of Lemma 1. Lines 49–113 are Schur's test with the row-sum hypothesis of `DualIneq` (`CountZDefs.lean:24–27`). The large sieve differs only in the input: it does not bound the Gram entries one at a time.

**The cost of Schur's test for exponentials.** For $v_r(n)=e(nx_r)$ on $M<n\le M+N$ and $\theta=x_r-x_s\notin\mathbb Z$, the geometric sum gives
$$
\Bigl\lvert\sum_{M<n\le M+N}e(n\theta)\Bigr\rvert=\frac{\lvert e(N\theta)-1\rvert}{\lvert e(\theta)-1\rvert}\le\frac{1}{\lvert\sin\pi\theta\rvert}\le\frac{1}{2\lVert\theta\rVert},
$$
since $\lvert e(\theta)-1\rvert=2\lvert\sin\pi\theta\rvert$ and $\sin\pi t\ge2t$ on $[0,1/2]$ by concavity. For $\delta$-separated points, at most two other points lie at distance in $[k\delta,(k+1)\delta)$ from a given point, one on each side. The diagonal entry is $N$, so every row sum is at most $N+\delta^{-1}\sum_{k=1}^{R}k^{-1}\le N+\delta^{-1}(1+\log R)$. Schur's test therefore gives the large sieve only with an extra factor $\log R$ on the $\delta^{-1}$ term. The loss comes from bounding every Gram entry by its modulus, exactly as §4.7 does for characters.

## Gallagher's Sobolev-type lemma

<a id="large-sieve-gallagher-lemma"></a>

**Lemma 2 (Gallagher).** *Let $\delta>0$, $x\in\mathbb R$ and $I=[x-\delta/2,x+\delta/2]$. If $f:I\to\mathbb C$ is continuously differentiable, then*
$$
\lvert f(x)\rvert\le\frac1\delta\int_I\lvert f(u)\rvert\,du+\frac12\int_I\lvert f'(t)\rvert\,dt .
$$

*Proof.* For every $u\in I$ the fundamental theorem of calculus gives $f(x)=f(u)+\int_u^xf'(t)\,dt$. Average over $u\in I$:
$$
f(x)=\frac1\delta\int_If(u)\,du+\frac1\delta\int_I\int_u^xf'(t)\,dt\,du .
$$
Split the double integral at $u=x$ and exchange the order of integration. For $u>x$ we have $\int_u^xf'=-\int_x^uf'$, and $t\in[x,u]$ occurs for $u\in[t,x+\delta/2]$. For $u<x$, $t\in[u,x]$ occurs for $u\in[x-\delta/2,t]$. Hence
$$
\frac1\delta\int_I\int_u^xf'(t)\,dt\,du=\frac1\delta\int_{x-\delta/2}^{x}\Bigl(t-x+\frac\delta2\Bigr)f'(t)\,dt-\frac1\delta\int_x^{x+\delta/2}\Bigl(x+\frac\delta2-t\Bigr)f'(t)\,dt .
$$
Both weights lie in $[0,\delta/2]$, so this term has modulus at most $\frac12\int_I\lvert f'\rvert$. $\square$

Montgomery states the same inequality on $[0,1]$ at the midpoint: $\lvert f(1/2)\rvert\le\int_0^1(\lvert f\rvert+\frac12\lvert f'\rvert)$ [Montgomery1978, Lemma 1, p. 548]. Lemma 2 is its rescaling to an interval of length $\delta$.

**Parseval for trigonometric polynomials.** If $P(x)=\sum_{n\in F}c_ne(nx)$ with $F$ a finite set of integers, then $\int_0^1\lvert P(x)\rvert^2dx=\sum_{n\in F}\lvert c_n\rvert^2$, because $\int_0^1e((n-m)x)\,dx$ is $1$ for $n=m$ and $0$ otherwise.

## The large sieve inequality

<a id="large-sieve-theorem"></a>

**Theorem 3 (analytic large sieve, Gallagher's method with a centred derivative).** *Let $x_1,\dots,x_R\in\mathbb R/\mathbb Z$ be $\delta$-separated with $0<\delta\le1$. For all complex $a_n$, $M<n\le M+N$,*
$$
\sum_{r=1}^R\lvert S(x_r)\rvert^2\le\bigl(\pi(N-1)+\delta^{-1}\bigr)\sum_{M<n\le M+N}\lvert a_n\rvert^2 .
$$

*Proof.* Put $c=M+\frac{N+1}2$, the midpoint of the frequencies. Then $\lvert n-c\rvert\le\frac{N-1}2$ for $M<n\le M+N$. Define on $\mathbb R$
$$
T(x)=e(-cx)S(x)=\sum_na_ne((n-c)x),\qquad D(x)=2\pi i\sum_n(n-c)a_ne(nx).
$$
The function $T$ need not have period $1$, but $\lvert T\rvert=\lvert S\rvert$ does. Differentiating gives $T'(x)=e(-cx)D(x)$, and $D$ is a trigonometric polynomial with integer frequencies, so $\lvert T'\rvert=\lvert D\rvert$ also has period $1$.

Choose real representatives $\xi_r$ of $x_r$ and put $I_r=[\xi_r-\delta/2,\xi_r+\delta/2]$. Apply Lemma 2 to $f=T^2$, whose derivative is $2TT'$:
$$
\lvert S(x_r)\rvert^2=\lvert T(\xi_r)\rvert^2\le\frac1\delta\int_{I_r}\lvert S\rvert^2+\int_{I_r}\lvert S\rvert\,\lvert D\rvert .
$$
The open intervals $(\xi_r-\delta/2,\xi_r+\delta/2)$ have disjoint images in $\mathbb R/\mathbb Z$. If a class $y$ lay in two of them, then $y\equiv\xi_r+t\equiv\xi_s+t'$ with $\lvert t\rvert,\lvert t'\rvert<\delta/2$, and $\lVert x_r-x_s\rVert\le\lvert t-t'\rvert<\delta$. Each interval has length $\delta\le1$, so it maps injectively. The integrands $\lvert S\rvert^2$ and $\lvert S\rvert\lvert D\rvert$ are nonnegative, continuous and $1$-periodic, and the endpoints have measure zero. Summing over $r$,
$$
\sum_r\lvert S(x_r)\rvert^2\le\frac1\delta\int_0^1\lvert S\rvert^2+\int_0^1\lvert S\rvert\,\lvert D\rvert
\le\frac1\delta\int_0^1\lvert S\rvert^2+\Bigl(\int_0^1\lvert S\rvert^2\Bigr)^{1/2}\Bigl(\int_0^1\lvert D\rvert^2\Bigr)^{1/2}.
$$
By Parseval, $\int_0^1\lvert S\rvert^2=\sum_n\lvert a_n\rvert^2$ and
$$
\int_0^1\lvert D\rvert^2=4\pi^2\sum_n(n-c)^2\lvert a_n\rvert^2\le\pi^2(N-1)^2\sum_n\lvert a_n\rvert^2 .
$$
Together these give the constant $\delta^{-1}+\pi(N-1)$. $\square$

**Corollary 4 (dual form).** *Under the same hypotheses, for all complex $b_1,\dots,b_R$,*
$$
\sum_{M<n\le M+N}\Bigl\lvert\sum_{r=1}^Rb_re(nx_r)\Bigr\rvert^2\le\bigl(\pi(N-1)+\delta^{-1}\bigr)\sum_r\lvert b_r\rvert^2 .
$$
*Proof.* Lemma 1 with $c_{rn}=e(nx_r)$. $\square$

<a id="large-sieve-constants"></a>

**The constants.** Montgomery's account of Gallagher's proof shifts the frequencies by an integer, so that $\max\lvert n\rvert\le N/2$, and obtains $\delta^{-1}+\pi N$ [Gallagher1967; Montgomery1978, Theorem 1 and its proof, p. 549]. A half-integer shift keeps $\lvert S\rvert$ and $\lvert S'\rvert$ periodic, as in the proof above, and gives $\max\lvert n-c\rvert=(N-1)/2$, hence $\pi(N-1)+\delta^{-1}$. The optimal constant is $N-1+\delta^{-1}$. Montgomery and Vaughan derived $N+\delta^{-1}$ from their generalised Hilbert inequality [MontgomeryVaughan1973; Montgomery1978, Theorem 2, p. 554, and Corollary 2, p. 556]. Selberg obtained $N-1+\delta^{-1}$ from an extremal majorant of the indicator of an interval whose Fourier transform is supported in $[-\delta,\delta]$, and Cohen derived the same constant from Corollary 6 by an amplification trick [Montgomery1978, Theorem 3 and the note added in proof, p. 559]. We cite these results and do not reprove them. The gap between Theorem 3 and the optimal constant is $(\pi-1)(N-1)$. It vanishes for $N=1$, where both equal $\delta^{-1}$ and Example 2 gives equality. Example 3 attains $N-1+\delta^{-1}$, so no smaller constant works in general [Montgomery1978, p. 559].

## Farey fractions

**Lemma 5 (spacing of Farey points).** *Distinct elements of $\mathcal F_Q$ are $Q^{-2}$-separated.*

*Proof.* Let $a/q\ne a'/q'$ in $\mathcal F_Q$ and $k\in\mathbb Z$. Then $\frac aq-\frac{a'}{q'}-k=\frac{aq'-a'q-kqq'}{qq'}$. The numerator is an integer. It is not zero, since otherwise $a/q$ and $a'/q'$ would be the same class of reduced fractions in $[0,1)$, and reduced representations are unique. Hence the distance is at least $1/(qq')\ge Q^{-2}$. $\square$

**Corollary 6.** *For real $Q\ge1$,*
$$
\sum_{q\le Q}\ \sum_{\substack{a\bmod q\\ \gcd(a,q)=1}}\lvert S(a/q)\rvert^2\le\bigl(\pi(N-1)+Q^2\bigr)\sum_n\lvert a_n\rvert^2 .
$$
*Proof.* Theorem 3 with $\delta=Q^{-2}\le1$ and Lemma 5. $\square$

With the cited optimal constant the factor becomes $N-1+Q^2\le N+Q^2$ [Montgomery1978, (20), p. 559].

## Characters, Gauss sums and primitivity

<a id="large-sieve-primitive"></a>

**Lemma 7 (orthogonality and Bessel).** *Distinct characters $\chi\ne\psi$ modulo $q$ satisfy $\sum_{a\in G_q}\chi(a)\overline{\psi(a)}=0$. Consequently, for every function $g:G_q\to\mathbb C$ and every set $X$ of distinct characters modulo $q$,*
$$
\sum_{\chi\in X}\Bigl\lvert\sum_{a\in G_q}g(a)\overline{\chi(a)}\Bigr\rvert^2\le\varphi(q)\sum_{a\in G_q}\lvert g(a)\rvert^2 .
$$

*Proof.* The function $\eta=\chi\overline\psi$ is multiplicative on $G_q$ and not identically $1$, because $\chi$ and $\psi$ differ at some unit. Choose $b\in G_q$ with $\eta(b)\ne1$. Multiplication by $b$ permutes $G_q$, so $\eta(b)\sum_a\eta(a)=\sum_a\eta(ab)=\sum_a\eta(a)$, and the sum vanishes. This is the finite orthogonality lemma of [Chapter 7](07-finite-character-projector.md#the-finite-identity) in multiplicative notation. With $\langle g,h\rangle=\sum_{a\in G_q}g(a)\overline{h(a)}$ the characters in $X$ are pairwise orthogonal with $\langle\chi,\chi\rangle=\varphi(q)$. Put $c_\chi=\langle g,\chi\rangle/\varphi(q)$. Expanding $0\le\langle g-\sum_\chi c_\chi\chi,\ g-\sum_\chi c_\chi\chi\rangle$ gives $\langle g,g\rangle-\varphi(q)\sum_\chi\lvert c_\chi\rvert^2\ge0$, which is the claim. $\square$

**Lemma 8 (lifting units).** *Let $q_1\mid q$ and let $m$ be prime to $q_1$. Then some $m'\equiv m\pmod{q_1}$ is prime to $q$.*

*Proof.* Let $P$ be the product of the primes dividing $q$ but not $m$, and put $m'=m+q_1P$. Let $p\mid q$ be prime. If $p\mid m$, then $p\nmid q_1$ because $\gcd(m,q_1)=1$, and $p\nmid P$ by construction, so $p\nmid m'$. If $p\nmid m$, then $p\mid P$ and $m'\equiv m\not\equiv0\pmod p$. $\square$

**Lemma 9 (the primitivity criterion).** *Let $\chi$ be primitive modulo $q$ and let $q_1\mid q$ with $q_1<q$. Then there is $c$ prime to $q$ with $c\equiv1\pmod{q_1}$ and $\chi(c)\ne1$. If $\chi$ is primitive, so is $\overline\chi$.*

*Proof.* Suppose instead that $\chi(c)=1$ for every unit $c\equiv1\pmod{q_1}$. For $m$ prime to $q_1$ choose a lift $m'$ as in Lemma 8 and set $\chi_1(m)=\chi(m')$. Two lifts $m',m''$ satisfy $m''\equiv m'c\pmod q$ with $c=m''(m')^{-1}$ a unit congruent to $1$ modulo $q_1$, so $\chi(m'')=\chi(m')$ and $\chi_1$ is well defined. It has period $q_1$, it is multiplicative because $m'n'$ lifts $mn$, and $\chi_1(1)=\chi(1)=1$. Set $\chi_1(m)=0$ when $\gcd(m,q_1)>1$. Then $\chi_1$ is a character modulo $q_1$, and for $n$ prime to $q$ we may take $n'=n$, so $\chi(n)=\chi_1(n)$. Thus $\chi$ is induced from $q_1<q$, a contradiction. If $\overline\chi$ were induced by $\psi_1$, then $\chi$ would be induced by $\overline{\psi_1}$. $\square$

<a id="large-sieve-gauss-sums"></a>

**Lemma 10 (Gauss sums of primitive characters).** *Let $\chi$ be primitive modulo $q$. For every integer $n$,*
$$
\sum_{a\bmod q}\chi(a)\,e(an/q)=\overline{\chi(n)}\,\tau(\chi),
\tag{1}
$$
*and $\lvert\tau(\chi)\rvert^2=q$.*

*Proof.* If $\gcd(n,q)=1$, the substitution $b=an$ permutes the residues modulo $q$, and $\chi(a)=\chi(b)\chi(n)^{-1}=\chi(b)\overline{\chi(n)}$ for units. The left side becomes $\overline{\chi(n)}\sum_b\chi(b)e(b/q)$.

If $d=\gcd(n,q)>1$, the right side is $0$. Write $q=dq_1$ and $n=dn_1$, so $q_1<q$ and $e(an/q)=e(an_1/q_1)$ depends only on $a$ modulo $q_1$. Lemma 9 gives a unit $c\equiv1\pmod{q_1}$ with $\chi(c)\ne1$. Since $a\mapsto ac$ permutes the residues modulo $q$ and $ac\equiv a\pmod{q_1}$,
$$
\sum_a\chi(a)e(an_1/q_1)=\sum_a\chi(ac)e(acn_1/q_1)=\chi(c)\sum_a\chi(a)e(an_1/q_1).
$$
So the left side of (1) vanishes as well.

For the norm, take absolute squares in (1) and sum over $n$ modulo $q$. On the right we get $\lvert\tau(\chi)\rvert^2\sum_n\lvert\chi(n)\rvert^2=\lvert\tau(\chi)\rvert^2\varphi(q)$. On the left, Parseval on $\mathbb Z/q\mathbb Z$, that is $\sum_{n\bmod q}e((a-a')n/q)=q[a\equiv a']$, gives $q\sum_a\lvert\chi(a)\rvert^2=q\varphi(q)$. Divide by $\varphi(q)\ge1$. $\square$

The [Pólya–Vinogradov companion](04-polya-vinogradov.md) proves the same identity with the same normalization as its Lemma 3 and applies it to a single character sum. Here it feeds a mean square over all primitive characters.

**Where primitivity is needed.** Identity (1) can fail for imprimitive characters at $n$ not prime to $q$. For the principal character $\chi_0$ modulo $4$ and $n=2$, the left side of (1) is $e(1/2)+e(3/2)=-2$, while $\chi_0(2)=0$. Its Gauss sum is $e(1/4)+e(3/4)=i-i=0$, so $\lvert\tau(\chi_0)\rvert^2=0\ne4$. For the primitive character $\chi_4$ modulo $4$ ($\chi_4(1)=1$, $\chi_4(3)=-1$) one gets $\tau(\chi_4)=i-(-i)=2i$ and $\lvert\tau(\chi_4)\rvert^2=4$, and at $n=2$ both sides of (1) vanish: $e(1/2)-e(3/2)=0$. Modulo $3$, the Legendre symbol has $\tau=e(1/3)-e(2/3)=i\sqrt3$, of squared modulus $3$.

## The multiplicative large sieve

<a id="large-sieve-gallagher-reduction"></a>

**Proposition 11 (Gallagher's reduction to Farey points).** *For every $q\ge1$ and all complex $a_n$,*
$$
\frac{q}{\varphi(q)}\sum^{\ast}_{\chi\bmod q}\Bigl\lvert\sum_na_n\chi(n)\Bigr\rvert^2\le\sum_{a\in G_q}\lvert S(a/q)\rvert^2 .
$$

*Proof.* Let $\chi$ be primitive. By Lemma 9 so is $\overline\chi$. Lemma 10 for $\overline\chi$ gives $\sum_a\overline{\chi(a)}e(an/q)=\chi(n)\tau(\overline\chi)$ for every $n$, including $n$ not prime to $q$. Multiply by $a_n$ and sum over $n$:
$$
\tau(\overline\chi)\sum_na_n\chi(n)=\sum_{a\in G_q}\overline{\chi(a)}\,S(a/q).
$$
The nonunits drop out because $\chi(a)=0$ there. Since $\lvert\tau(\overline\chi)\rvert^2=q$,
$$
q\sum^{\ast}_{\chi}\Bigl\lvert\sum_na_n\chi(n)\Bigr\rvert^2=\sum^{\ast}_{\chi}\Bigl\lvert\sum_{a\in G_q}S(a/q)\overline{\chi(a)}\Bigr\rvert^2\le\varphi(q)\sum_{a\in G_q}\lvert S(a/q)\rvert^2
$$
by Lemma 7 with $g(a)=S(a/q)$. Divide by $\varphi(q)$. $\square$

Montgomery attributes this inequality to Gallagher [Montgomery1978, p. 561]. It is the step where the restriction to primitive characters enters: for an imprimitive character the Gauss sum may vanish, as for $\chi_0$ modulo $4$ above, and then the left side carries no information.

**Theorem 12 (multiplicative large sieve).** *For real $Q\ge1$ and all complex $a_n$, $M<n\le M+N$,*
$$
\sum_{q\le Q}\frac{q}{\varphi(q)}\sum^{\ast}_{\chi\bmod q}\Bigl\lvert\sum_na_n\chi(n)\Bigr\rvert^2\le\bigl(\pi(N-1)+Q^2\bigr)\sum_n\lvert a_n\rvert^2 .
$$
*With Selberg's cited constant the right side improves to $(N-1+Q^2)\sum_n\lvert a_n\rvert^2\le(N+Q^2)\sum_n\lvert a_n\rvert^2$.*

*Proof.* Sum Proposition 11 over $q\le Q$. The right sides add up to the left side of Corollary 6, because $\mathcal F_Q$ lists each pair $(q,a)$ with $a\in G_q$ exactly once. For the second statement replace Theorem 3 by Selberg's theorem [Montgomery1978, Theorem 3, p. 559] with $\delta=Q^{-2}$. $\square$

Only the first constant is proved in this book. Montgomery records the second form at [Montgomery1978, p. 561], and Tao proves it up to an absolute constant and states the sharp form in [TaoLargeSieve2015, Proposition 10 and Remark 12].

## Remarks: the large sieve against §4.7

<a id="large-sieve-comparison"></a>

**The family is the same.** `ZeroDensityBox` (Definition 4.5) counts primitive characters of moduli at most $Q$. These are exactly the characters in $\sum_{q\le Q}\sum^{\ast}_{\chi\bmod q}$. The weight $q/\varphi(q)$ is at least $1$, so Theorem 12 also holds without it.

**Untwisted blocks, side by side [Expository].** Let $T$ be a set of primitive characters of moduli at most $Q$ and let $b_n$ live on $U<n\le2U$. The trivial route of Proposition 4.14, without the twists $n^{-(\rho_\chi-s_0)}$, bounds each off-diagonal Gram entry $\sum_n\chi(n)\overline{\chi'(n)}$ by $2qq'\le2Q^2$ (a difference of two partial sums from Lemma 4.11(1)). Schur's test then gives
$$
\sum_{\chi\in T}\Bigl\lvert\sum_nb_n\chi(n)\Bigr\rvert^2\le\bigl(U+2Q^2\lvert T\rvert\bigr)\sum_n\lvert b_n\rvert^2 ,
$$
while Theorem 12 gives the factor $\pi(U-1)+Q^2$, independent of $\lvert T\rvert$. If a large proportion of the characters is counted, $\lvert T\rvert\asymp Q^2$, the two factors are $Q^4$ and $Q^2$ when $U\le Q^2$. This is the exact place where §4.7 loses: its mollified blocks must start at $U\ge Q^4$, so that $U$ dominates $8Q^3\lvert T\rvert U^{-197/200}$, and the price $U^{3/200}$ with $U$ up to $Q^{12}$ produces the exponent $1/4$.

**Why the twisted blocks are not covered here.** The blocks of §4.7 carry the twist $n^{-(\rho_\chi-s_0)}$, which depends on $\chi$ through the zero $\rho_\chi$. Theorem 12 applies to one coefficient vector shared by all characters, so it does not bound those blocks directly. Classical zero-density arguments add an integration or a spacing argument in the $t$-aspect [Montgomery1969; Montgomery1971]. We do not reproduce or use them.

**Why the trivial bound is enough for `PairGood` [Lean, read].** The only consumer of `zero_density_box` on the `PairGood` route is `count_bad_core` (`src/Development/AutomorphicArithmetic/MeanSquareBounds/CountBadCore.lean:18–59`), wrapped by `count_bad` (`CountBad.lean:9–16`). It sends each bad prime $q>F$ to a primitive character of modulus $fq\le Q$ with $f\le F$, and this map is injective because $q\mid f'q'$ with $f'\le F<q$ forces $q=q'$ (`CountBadCore.lean:36–52`). Its single caller is `stage` (`StagePow.lean:41–170`), which applies it at $Q=FU$ with $F\le U^{1/2}$ (`StagePow.lean:141–154`). There $(FU)^{1/4}\le U^{3/8}$, and `stage_pow` (`StagePow.lean:29–39`) gives $\lvert C\rvert U^{3/8}\le\frac\eta2U^{9/10}$ eventually, which is at most $\frac\eta2\lvert\mathcal P\rvert$ by the prime count. The same proof works verbatim for any zero-density exponent $\theta$ with $\frac32\theta<\frac9{10}$, that is $\theta<3/5$. The exponent $1/4$ of the trivial route is well inside this range. A large-sieve exponent proportional to $1-\sigma$ would change none of the downstream statements [Expository].

**Other consumers.** `zero_density_box` is also used by `boxCountHyp_outright` (`src/Formalism/GL3MeanSquares/GenusMeanAsymptotics/JacobiCharacterSums/CountOut.lean:6–7`) and restated by `zeroDensityBox` (`src/Formalism/LocalToGlobal/GlobalTheory/AnalyticConclusionCompatibleMeanSquare.lean:54`). Neither needs more than the stated exponent. These are statement-level reads.

## Source map and boundary

| Statement on this page | Status | Source |
|---|---|---|
| Lemma 1, Schur's test, Lemma 2, Parseval, Theorem 3, Corollaries 4 and 6, Lemmas 5 and 7–10, Proposition 11, Theorem 12 with $\pi(N-1)+Q^2$ | [Expository], full proofs here | [Gallagher1967]; [Montgomery1978, Lemma 1 p. 548, Theorem 1 p. 549, Lemma 2 p. 550, (20) p. 559, p. 561]; [TaoLargeSieve2015, Proposition 6, Exercise 11] |
| Constant $N-1+\delta^{-1}$ and its optimality; $N+\delta^{-1}$ | cited, not proved | [Montgomery1978, Theorem 3 and equality case, p. 559]; [MontgomeryVaughan1973] |
| Theorem 12 with $N-1+Q^2$ or $N+Q^2$ | reduction proved, analytic constant cited | [Montgomery1978, p. 561]; [TaoLargeSieve2015, Remark 12] |
| Comparison with `duality_inequality`, `blockCountOf_statement`, `count_bad_core`, `count_bad`, `stage` | [Lean, read] at the A2 pin | `CountZDual.lean:9–124`, `CountZBlock.lean:23–166`, `CountBadCore.lean:8–59`, `CountBad.lean:9–16`, `StagePow.lean:16–170` |
| `CountZAll.lean:13–15`, `CountOut.lean:6–7`, `AnalyticConclusionCompatibleMeanSquare.lean:54` | term-level assembly read | A2 pin |

The pinned A2 archive does prove large sieve inequalities, off the route compared here. In `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/`, `SumIntervalIntegralLeOfSpaced.lean` proves the Sobolev-type `gallagher_interval` and `additive_large_sieve` for δ-separated points with constant δ⁻¹ + 2πN, `MultiplicativeLargeSieve.lean` proves `farey_spaced` and `multiplicative_large_sieve` with constant Q² + 2πN, and `HybridLargeSieve.lean` proves `hybrid_large_sieve`. The three files contain no `sorry`. Their constants are weaker than the π(N − 1) + δ⁻¹ of Theorem 3. They are imported directly only by other files of the same directory, and none of them lies in the import cone of `CountZAll`, `CountOut`, `CountBad` or `CountBadCore`, so the `PairGood` route does not use them. Only their statements and imports were read, so they carry no [Lean] tag here. (Corrected on 6 December 2026: an earlier version of this paragraph said that the archive contains no large sieve, because its search missed these files.) The archive has primitive Gauss-sum files under `src/Development/AbelianVarietyTheory/Proofs/FoundationProofs/`, for example `GaussSumMulGaussSumInvOfIsPrimitive.lean`. They are not on the `PairGood` route and were not read for this page, so Lemma 10 carries no [Lean] tag. The status of `zero_density_box` and of its suppliers in §4.7.6 is unchanged. Sources and credits are recorded in the [source register](../sources/SOURCES.md#ch04-large-sieve-sources).
