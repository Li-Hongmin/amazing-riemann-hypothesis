# 17.4.31 The principal logarithmic derivative at the original modulus

**Motivation.** The four-factor positivity argument for exceptional zeros includes the principal character at the same modulus as the other three characters. Its Dirichlet series omits every integer divisible by a prime of that modulus. The pole at $1$ comes from $\zeta$, while a finite product accounts for the omitted primes. Controlling the logarithmic derivative of that product gives a pole bound at the original modulus and height with a single constant. [Real-zero argument in §17.4.29](17-behrends-sphere-lemma-and-host-geometry.md#p13-real-exceptional-zero-uniqueness)

## Two worked examples [Expository]

**Modulus $1$.** Every integer is a unit modulo $1$. At each prime $p$ the local factor in the principal series is $(1-p^{-s})^{-1}$, including at $2$ and $3$. The set of omitted primes is empty, so the correction product is $1$, its derivative is $0$, and its logarithmic derivative is $0$. Thus $L(s,\chi_0)=\zeta(s)$ and the difference of logarithmic derivatives is $0=\log 1$. At $\sigma=3/2$ and any height $t$ the pole contributes
$$
\Re\frac{1}{1/2+it}=\frac{2}{1+4t^2}.
$$
The local $\zeta$ estimate gives the upper bound $2/(1+4t^2)+C_\zeta\log(|t|+2)$ for the negative real part of the principal logarithmic derivative. At $t=0$ this is $2+C_\zeta\log 2$. The Euler-factor cost is zero throughout.

**Modulus $12$.** The unit residues are $1,5,7,11$. For each of $p=2,3$, all positive powers of $p$ have character value zero and the Euler factor of $L(s,\chi_0)$ is $1$. Every other prime retains the factor $(1-p^{-s})^{-1}$. The correction product contains one factor for each distinct prime of $12=2^2\cdot3$, giving
$$
F_{12}(s)=(1-2^{-s})(1-3^{-s}),\qquad
\frac{F_{12}'(s)}{F_{12}(s)}
 =\frac{\log 2}{2^s-1}+\frac{\log 3}{3^s-1}.
$$
At $s=3/2$, the two factors are $1-1/(2\sqrt 2)$ and $1-1/(3\sqrt 3)$. Ordinary differentiation of their product gives
$$
F_{12}'(3/2)
 =\frac{\log 2}{2\sqrt 2}\left(1-\frac{1}{3\sqrt 3}\right)
  +\left(1-\frac{1}{2\sqrt 2}\right)\frac{\log 3}{3\sqrt 3}.
$$
Division by the two factors gives the positive real correction
$$
D_{12}(3/2)=\frac{\log 2}{2\sqrt 2-1}+\frac{\log 3}{3\sqrt 3-1}.
$$
Both denominators exceed $1$, so $0<D_{12}(3/2)<\log 6<\log 12$. The correction decreases the negative real part of the principal logarithmic derivative by exactly $D_{12}(3/2)$ at this point. At arbitrary height and the same real part, put $R_p=p^{3/2}$ and $\theta_p=t\log p$. For each of the two primes, multiplication by the complex conjugate gives
$$
\Re\frac{\log p}{p^{3/2+it}-1}
 =(\log p)\frac{R_p\cos\theta_p-1}{R_p^2-2R_p\cos\theta_p+1}.
$$
Each real part has absolute value at most $(\log p)/(R_p-1)$ by the reverse triangle inequality. Thus the negative real contribution from both primes is at most $D_{12}(3/2)<\log 6$, regardless of height. The resulting upper bound is $2/(1+4t^2)+C_\zeta\log(|t|+2)+D_{12}(3/2)$. At height zero the exact sign gives $2+C_\zeta\log 2-D_{12}(3/2)$. Both estimates imply the uniform bound below with the original scale $\log(12(|t|+2))$, which is $\log 24$ at height zero.

## Definitions and inputs

Let $q$ be a positive integer. Write $P(q)$ for its finite set of distinct prime divisors and $\chi_{0,q}$ for the character equal to $1$ on units and $0$ on nonunits modulo $q$. Put $L_q(s)=L(s,\chi_{0,q})$ and
$$
f_p(s)=1-p^{-s},\qquad F_q(s)=\prod_{p\in P(q)} f_p(s),\qquad p^{-s}=\exp(-s\log p).
$$
Here $\log p$ is the real logarithm and the empty product equals $1$. If $g$ is complex differentiable and nonzero at $s$, its logarithmic derivative there is $\operatorname{logDeriv}g(s)=g'(s)/g(s)$. This quotient requires only the derivative and the value of $g$. It is independent of the choice of any local logarithm.

The continued identity $L_q(u)=F_q(u)\zeta(u)$ for $u\ne 1$ is the pinned `DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta`. It specializes the level-change formula from level $1$ to $q$. The character modulo $1$ takes value $1$ at every prime and its continued function is $\zeta$. In the absolutely convergent half-plane the identity removes the local geometric series at precisely the primes dividing $q$. The existing Euler product and level-change treatments give the general derivation. We also use $\prod_{p\in P(q)}p\mid q$, so $\prod_{p\in P(q)}p\le q$ by positivity of $q$. [Euler product in §2.6.4](02-functional-equations-and-primitive-characters.md#natural-number-euler-product) · [Level change in §2.4.1](02-functional-equations-and-primitive-characters.md#241-bad-euler-factors-and-passage-from-primitive-to-all-characters) · [Radical bound in §4.10.9](04-auxiliary-prime-pairs-and-host-fields.md#4109-uniform-polynomial-growth-in-the-half-plane-lfunction_polynomial_growth-and-exlf_growth)

The inherited $\zeta$ input is `GlobalTheory.T.logDeriv_riemannZeta_local_zero_sum` [Lean]. It chooses $C_\zeta>0$ before $t$ and $s$. Set $b=3/2+it$ and
$$
Z_t=\{w\in\mathbb C: |w-b|\le5/6,\ w\ne1,\ \zeta(w)=0\}.
$$
For $|s-b|\le2/3$, $s\ne1$ and $\zeta(s)\ne0$, it gives the finiteness of $Z_t$ and
$$
\left|\frac{\zeta'(s)}{\zeta(s)}+\frac{1}{s-1}
        -\sum_{w\in Z_t}\frac{m(w)}{s-w}\right|
   \le C_\zeta\log(|t|+2),
$$
where $m(w)$ is the analytic order of the original $\zeta$ at $w$ and each point occurs once. The center $b$ is the image of $0$ under translation for the unit-disk theorem. The input applies that theorem to the pole-removed function $G(u)=\zeta_1(u)$, given by $(u-1)\zeta(u)$ off $1$ and continued with $G(1)=1$. The multiplier $u-1$ is nonzero at each $w\ne1$, so it preserves the first nonzero Taylor degree there. Translation by $b$ preserves the same Taylor expansion in the displacement variable. The pole is therefore excluded from the original zero set, and at admissible evaluation points the quotient $G'/G$ is $\zeta'/\zeta+1/(s-1)$. The closed zero disk is compact inside the analytic unit disk, and $G(b)\ne0$ because $\Re b=3/2$. An infinite zero set there would have an accumulation point and contradict the identity theorem. These facts identify the pole term, original orders and finite set in the supplied formula. [Disk theorem in §17.4.12](17-behrends-sphere-lemma-and-host-geometry.md#17412-producing-the-finite-local-zero-formula) · [Pole subtraction in §4.10.10](04-auxiliary-prime-pairs-and-host-fields.md#41010-the-pole-subtracted-zeta-logarithmic-derivative) · [Fixed formula and source correspondence](../sources/SOURCES.md#p13-principal-log-derivative-sources)

## Lemma. The finite Euler correction [Lean, read]

For every $q\ge1$ and every $s$ with $\Re s>1$, both $L_q(s)$ and $\zeta(s)$ are nonzero and
$$
D_q(s):=\frac{L_q'(s)}{L_q(s)}-\frac{\zeta'(s)}{\zeta(s)}
       =\sum_{p\in P(q)}\frac{p^{-s}\log p}{1-p^{-s}},
\qquad
|D_q(s)|\le\log q.
$$

**Proof.** For a prime $p$ and $\Re s\ge1$, we have $|p^{-s}|=p^{-\Re s}\le1/p\le1/2$. The reverse triangle inequality gives $|1-p^{-s}|\ge1-|p^{-s}|\ge1/2$. The exponential chain rule gives $(p^{-s})'=-(\log p)p^{-s}$, hence $f_p'(s)=(\log p)p^{-s}$. Since $\log p\ge0$,
$$
\left|\frac{f_p'(s)}{f_p(s)}\right|
 \le (\log p)\frac{1/2}{1/2}=\log p.
$$

At the chosen $s$ the finite product is differentiable and each factor is nonzero. The pinned strict-half-plane theorem gives $\zeta(s)\ne0$, and $\zeta$ is differentiable off $1$. A neighborhood of $s$ misses $1$, so the continued identity gives equality of values and derivatives there. In particular $L_q(s)=F_q(s)\zeta(s)\ne0$. For differentiable $g,h$ with nonzero values, the ordinary product rule gives $(gh)'/(gh)=g'/g+h'/h$ by dividing each term by $g(s)h(s)$. Starting with the empty product $1$, induction over the finite product gives $F_q'/F_q=\sum_{p\in P(q)} f_p'/f_p$. Applying the two-factor rule also to $F_q\zeta$ proves the identity for $D_q$. The triangle inequality and the radical bound give
$$
|D_q(s)|\le\sum_{p\in P(q)}\log p
 =\log\left(\prod_{p\in P(q)}p\right)\le\log q.
$$
The logarithm of the empty product is $\log 1=0$, so the same argument includes $q=1$. $\square$

## Theorem. A uniform upper bound at the original height [Lean, read]

There is a constant $C_1>0$ such that for every positive integer $q$ and every pair $\sigma,t\in\mathbb R$ with $1<\sigma\le2$, the point $s=\sigma+it$ satisfies
$$
-\Re\frac{L_q'(s)}{L_q(s)}
 \le \Re\frac{1}{s-1}+C_1\log\bigl(q(|t|+2)\bigr).
$$

**Proof.** Fix the inherited $C_\zeta>0$ and choose $C_1=C_\zeta+1$ before taking $q,\sigma,t$. The distance from $s$ to $b=3/2+it$ is $|\sigma-3/2|\le1/2\le2/3$. The strict inequality $\sigma>1$ gives $s\ne1$ and $\zeta(s)\ne0$. Apply the supplied formula at this same $s$ and $t$. Let $S=\sum_{w\in Z_t}m(w)/(s-w)$ and $E=\zeta'(s)/\zeta(s)+1/(s-1)-S$. The formula gives the finite sum $S$ and $|E|\le C_\zeta\log(|t|+2)$.

A zero $w\in Z_t$ has $\Re w\le1$ by the same strict-half-plane nonvanishing theorem. Thus $\Re(s-w)>0$, and in particular $s-w\ne0$. With the original nonnegative natural order $m(w)$, conjugating the denominator gives
$$
\Re\frac{m(w)}{s-w}=m(w)\frac{\sigma-\Re w}{|s-w|^2}\ge0.
$$
This also covers the boundary $\Re w=1$. Taking real parts commutes with the finite sum, so $\Re S\ge0$. Now the Euler correction lemma gives
$$
\frac{L_q'(s)}{L_q(s)}=D_q(s)+E-\frac{1}{s-1}+S.
$$
Hence $-\Re(L_q'/L_q)(s)\le\Re(1/(s-1))+|E|+|D_q(s)|$. In the resulting remainder $\log q+C_\zeta\log(|t|+2)$, both logarithms are nonnegative because $q\ge1$ and $|t|+2\ge2$. Each coefficient is at most $C_\zeta+1$. Since both arguments are positive,
$$
\log q+C_\zeta\log(|t|+2)
 \le (C_\zeta+1)\bigl(\log q+\log(|t|+2)\bigr)
 =C_1\log\bigl(q(|t|+2)\bigr).
$$
This is the witness in the A2 production and its forwarding statement. $\square$

## Remarks and the original consumer

**The point $s=1$.** The continued principal function has a simple pole with residue $F_q(1)=\prod_{p\in P(q)}(1-1/p)>0$. The residue is $1$ for $q=1$ and $(1-1/2)(1-1/3)=1/3$ for $q=12$. The pole term and the logarithmic derivative in the theorem have no classical value at $1$. The regularized quotient has a value there, since $F_qG$ is holomorphic and nonzero at $1$. The finite correction $F_q'/F_q$ itself extends to $1$, taking value $0$ for $q=1$ and $\log 2+\tfrac12\log 3$ for $q=12$. These are values of the correction after pole subtraction.

**The modulus hypothesis.** At $q=0$ the ordinary real logarithm of $q(|t|+2)$ is undefined, and the Lean principal-function theorem requires `NeZero q`. In Mathlib `Nat.primeFactors 0` is empty. Its product is $1$, and the divisibility $1\mid0$ survives while the comparison $1\le0$ fails. The positivity of $q$ is the bridge from divisibility to the logarithmic budget.

**Ordinary differentiation.** The ordinary derivative difference is $L_q'-\zeta'=F_q'\zeta+(F_q-1)\zeta'$. For $q=12$, write $H=(F_{12}-1)G$, so $L_{12}-\zeta=H/(s-1)$ off $1$ and $H(1)=-2/3$. Along real $\sigma\downarrow1$,
$$
(\sigma-1)^2\bigl(L_{12}'(\sigma)-\zeta'(\sigma)\bigr)
 =(\sigma-1)H'(\sigma)-H(\sigma)\longrightarrow 2/3.
$$
Thus a bound by $\log 12$ for the ordinary derivative difference fails even on the permitted real interval. The quotient product rule cancels the common pole contribution in $D_q$.

**Height zero in the exceptional-real-zero proof.** The archive forwards `GlobalTheory.PrincipalLogDeriv.neg_re_logDeriv_le` as `GlobalTheory.T.neg_re_logDeriv_principalLFunction_le`. In `OrderNeTop.lean:90–100` the consumer takes its witness $C_1$ before fixing $q$ and combines it with the nonprincipal witness $C_2$ in $K=C_1+3C_2$ and $\epsilon=\min(1/2,1/(4K))$. At lines 116–133 the point is $\sigma=1+\epsilon/\ell$, where $\ell=\log(2q)$. The forwarder is invoked with the original $q$, this same $\sigma$ and $t=0$, giving $-\Re(L_q'/L_q)(\sigma)\le\ell/\epsilon+C_1\ell$. This is the principal term in all three branches. The diagonal four-factor argument has two copies of it and divides the inequality by two. The two-character branch uses one copy and the three nonprincipal estimates. The resulting window witness supplies uniqueness and simplicity in §17.4.28. The same real-zero theorem also supplies the diagonal derivative and two-input uniqueness calls in `LandauPageRegion.main`. The nonprincipal zero sum and line-$1$ nonvanishing enter the real-zero proof through their own declarations. [Three branches in §17.4.29](17-behrends-sphere-lemma-and-host-geometry.md#p13-real-exceptional-zero-uniqueness) · [Exceptional-pair assembly in §17.4.28](17-behrends-sphere-lemma-and-host-geometry.md#p13-exceptional-pair-uniform-region)

**Sources and reading scope.** Montgomery and Vaughan give the principal factorization and correction in the proof of Lemma 11.1, p. 359, and the real-axis application on p. 360 of *Multiplicative Number Theory I. Classical Theory*, Cambridge 2007 print edition. Their zeta specialization is Lemma 6.4, p. 171. The same-height closed disks, original analytic orders, $\log q$ norm bound and witness $C_\zeta+1$ above follow the direct A2 principal production of Levent Alpöge with Claude. Local author-level R3 records reading of the cited proof bodies. The source map records the scope of each inherited input and of the existing reviews. [Chapter 11](https://doi.org/10.1017/CBO9780511618314.013) · [Declaration map](../sources/SOURCES.md#p13-principal-log-derivative-sources)
