# Gauss sums, Jacobi sums and points on diagonal curves

## Motivation

Chapter 5 reads the main estimate of the Lean archive as bookkeeping. A signal of size $x/m$ is played against a cost of size $m$, and the choice $m\asymp\sqrt x$ balances the two at $x^{1/2}$. [The toy optimization in §5.2.2](05-the-square-root-barrier-core-gm.md#522-toy-optimization-xmm-at-12-versus-xmm2-at-23) shows why the exponent is $1/2$ and not $2/3$. This page gives the oldest finite model in which the same exponent appears, and in which it can be computed exactly.

Count the solutions of $x^3+y^3=1$ in $\mathbb F_p$. A heuristic says there should be about $p$ of them, since there are $p^2$ pairs and each satisfies the equation with probability $1/p$. In article 358 of the *Disquisitiones*, Gauss determined the cubic Gauss sums for primes $p\equiv1\pmod3$ and with them the number of solutions of every congruence $ax^3-by^3\equiv1\pmod p$. Weil's 1949 paper begins with this history and then gives the general method: write the count as a sum of products of Gauss sums. Every Gauss sum of a nontrivial character has modulus exactly $\sqrt q$, so the error in the count is a sum of a fixed number of terms of modulus $\sqrt q$. [Weil 1949, introduction and (2)–(4)](../sources/SOURCES.md#ch05-gauss-jacobi-fermat-sources)

The page proves three things. First, $\lvert g(\chi)\rvert=\sqrt q$ for every nontrivial multiplicative character. Second, the Jacobi sum $J(\chi,\lambda)$ equals $g(\chi)g(\lambda)/g(\chi\lambda)$ when $\chi\lambda$ is nontrivial, and has modulus $\sqrt q$ when $\chi$, $\lambda$ and $\chi\lambda$ are all nontrivial. Third, the curve $aX^n+bY^n=cZ^n$ has exactly $q+1-\sum\alpha$ points over $\mathbb F_q$, with $(d-1)(d-2)$ numbers $\alpha$ of modulus $\sqrt q$, where $d=\gcd(n,q-1)$. The [Hasse–Davenport relation](05-hasse-davenport-lifting.md) then gives the counts over every extension, and these show that the exponent $1/2$ cannot be lowered. The remarks compare this route to the square root with Stepanov's route in [Chapter 6](06-stepanovs-method-and-multiplicity.md#611-why-multiplicity-beats-the-trivial-bound-without-algebraic-geometry) and with the bookkeeping of `core_gm`.

**Status.** The theorems and proofs on this page are classical and are written here as [Expository]. The pinned Mathlib proves the algebraic identities for Jacobi sums but contains no statement about absolute values of Gauss or Jacobi sums. The Lean archive A2 does not state the modulus theorems or the point counts. The comparisons with Mathlib and A2 in the last section are [Lean, read]. The numerical tables are reproduced by the run's `verify.py`. [Declaration map](../sources/SOURCES.md#ch05-gauss-jacobi-fermat-sources)

## Three worked examples [Expository]

**Gauss sums for $p=7,13,101$.** Fix $\psi(x)=e^{2\pi ix/p}$ on $\mathbb F_p$ and a primitive root $w$ ($w=3,2,2$ respectively). For $k\in\mathbb Z$ let $\chi_k(w^j)=e^{2\pi ikj/(p-1)}$. The script evaluates all $p-2$ sums $g(\chi_k)$ with $k\not\equiv0$. The largest value of $\bigl\lvert\lvert g\rvert^2-p\bigr\rvert$ is $2\cdot10^{-14}$, $4\cdot10^{-14}$ and $8\cdot10^{-12}$, so every one has modulus $\sqrt7\approx2.6458$, $\sqrt{13}\approx3.6056$ and $\sqrt{101}\approx10.0499$, respectively. Their arguments vary. For the cubic character modulo $7$ the sum is $2.3705-1.1751i$, and for $p=13$ it is $0.9108+3.4886i$. The quadratic sums are $i\sqrt7$, $\sqrt{13}$ and $\sqrt{101}$, in agreement with Gauss's sign rule, which this page does not prove. The trivial character gives $g(\mathbf 1)=-1$ in all three cases, of modulus $1$ and not $\sqrt p$.

**A cubic Jacobi sum by hand.** Take $p=7$, $w=3$ and the cubic character $\chi$ with $\chi(3)=\omega=e^{2\pi i/3}$. The powers $3^0,\dots,3^5$ are $1,3,2,6,4,5$, so $\chi$ takes the values $1,\omega,\omega^2,1,\omega,\omega^2$ at $1,3,2,6,4,5$. The Jacobi sum $J(\chi,\chi)=\sum_x\chi(x)\chi(1-x)$ has nonzero terms only for $x=2,\dots,6$:

$$
\chi(2)\chi(6)+\chi(3)\chi(5)+\chi(4)\chi(4)+\chi(5)\chi(3)+\chi(6)\chi(2)=\omega^2+1+\omega^2+1+\omega^2 .
$$

With $\omega^2=-1-\omega$ this is $-1-3\omega$. Its squared modulus is $a^2-ab+b^2$ with $a=-1$, $b=-3$, that is $1-3+9=7$. For $p=13$ the script finds $J(\chi,\chi)=-4-3\omega$, and $16-12+9=13$.

**The cubic Fermat curve over $\mathbb F_7$, $\mathbb F_{13}$ and $\mathbb F_{101}$.** The nonzero cubes in $\mathbb F_7$ are $1$ and $6=-1$, each with three cube roots. In $x^3+y^3=1$ the pair $(x^3,y^3)$ must be $(0,1)$ or $(1,0)$, since $-1+2$ needs the noncube $2$. Thus the affine count is $N=3+3=6$. At infinity $X^3+Y^3=0$ means $(X/Y)^3=-1$, which has three solutions. The projective curve $X^3+Y^3=Z^3$ therefore has $\bar N=9$ points, and $\bar N-(7+1)=1$. Over $\mathbb F_{13}$ the nonzero cubes are $1,5,8,12$, and again only $(0,1)$ and $(1,0)$ occur, so $N=6$ and $\bar N=9$, with $\bar N-14=-5$. Both errors are below $2\sqrt p$, which is $5.29$ and $7.21$. Over $\mathbb F_{101}$, where $101\equiv2\pmod3$, cubing is a bijection. Then $N=101$ and $\bar N=102$ exactly. Theorem 3 below predicts all of these numbers from the Jacobi sums of the previous example.

## Definitions and conventions

Let $\mathbb F=\mathbb F_q$ with $q=p^f$. A *multiplicative character* is a homomorphism $\chi:\mathbb F^\times\to\mathbb C^\times$. We extend every multiplicative character, including the trivial one $\mathbf 1$, by $\chi(0)=0$. This is Mathlib's convention and the one used on the [Hasse–Davenport page](05-hasse-davenport-lifting.md#setting-and-conventions). Write $\bar\chi=\chi^{-1}$. Its values are the complex conjugates of those of $\chi$, since they are roots of unity. Let $\psi:(\mathbb F,+)\to\mathbb C^\times$ be a nontrivial additive character, fixed once and for all. The [trace-duality lemma of §5.3.1.7](05-the-square-root-barrier-core-gm.md#5317-trace-pairings-and-the-additive-input-to-gauss-sums) describes all of them.

The *Gauss sum* and the *Jacobi sum* are

$$
g(\chi)=\sum_{x\in\mathbb F}\chi(x)\psi(x),\qquad J(\chi,\lambda)=\sum_{x\in\mathbb F}\chi(x)\lambda(1-x).
$$

Only $x\ne0$ contributes to $g$, and only $x\ne0,1$ contributes to $J$. The Jacobi sum does not depend on $\psi$. The substitution $x\mapsto1-x$ shows $J(\chi,\lambda)=J(\lambda,\chi)$.

For a divisor $d$ of $q-1$ let $X_d$ be the set of characters with $\chi^d=\mathbf 1$. For the curve $aX^n+bY^n=cZ^n$ with $a,b,c\in\mathbb F^\times$ put $d=\gcd(n,q-1)$, $A=a/c$ and $B=b/c$. Let $N$ be the number of $(x,y)\in\mathbb F^2$ with $ax^n+by^n=c$, and $\bar N$ the number of points $[X:Y:Z]\in\mathbb P^2(\mathbb F)$ with $aX^n+bY^n=cZ^n$. Finally let

$$
P=\{(\chi,\lambda)\in X_d\times X_d:\ \chi\ne\mathbf 1,\ \lambda\ne\mathbf 1,\ \chi\lambda\ne\mathbf 1\},\qquad \alpha_{\chi,\lambda}=-\bar\chi(A)\,\bar\lambda(B)\,J(\chi,\lambda).
$$

## Lemma 1. Orthogonality and $n$th powers [Expository]

1. $\sum_{x\in\mathbb F}\psi(x)=0$. If $\chi\ne\mathbf 1$ then $\sum_{x\in\mathbb F}\chi(x)=0$, while $\sum_x\mathbf 1(x)=q-1$.
2. Let $d\mid q-1$ and $u\in\mathbb F^\times$. Then $\sum_{\chi\in X_d}\chi(u)$ is $d$ if $u$ is a $d$th power and $0$ otherwise. The set $X_d$ has $d$ elements.
3. For $n\ge1$ and $d=\gcd(n,q-1)$, the number of $x\in\mathbb F$ with $x^n=u$ is $1$ if $u=0$ and $\sum_{\chi\in X_d}\chi(u)$ if $u\ne0$.

**Proof.** (1) Choose $t$ with $\psi(t)\ne1$. Translation by $t$ permutes $\mathbb F$, so the sum $S$ satisfies $\psi(t)S=S$, hence $S=0$. The multiplicative sum is the same argument on $\mathbb F^\times$.

(2) The group $\mathbb F^\times$ is cyclic of order $q-1$ by [§5.3.1.6](05-the-square-root-barrier-core-gm.md#5316-cyclic-multiplicative-groups-of-finite-fields). Fix a generator $w$. A character is determined by $\chi(w)$, and $\chi\in X_d$ exactly when $\chi(w)$ is a $d$th root of unity, so $\lvert X_d\rvert=d$. For $u=w^j$ the sum is $\sum_{\zeta^d=1}\zeta^j$, which is $d$ if $d\mid j$ and $0$ otherwise. Since $d\mid q-1$, the element $w^j$ is a $d$th power exactly when $d\mid j$.

(3) The case $u=0$ is clear. On the cyclic group $\mathbb F^\times$ the map $x\mapsto x^n$ has kernel of order $\gcd(n,q-1)=d$. Its image is generated by $w^n$, which generates the same subgroup as $w^{\gcd(n,q-1)}=w^d$. Hence each $d$th power has exactly $d$ preimages and every other $u$ has none. Part (2) finishes the proof. $\square$

## Theorem 1. Gauss sums have modulus $\sqrt q$ [Expository]

1. $\overline{g(\chi)}=\chi(-1)\,g(\bar\chi)$ for every $\chi$.
2. If $\chi\ne\mathbf 1$ then $g(\chi)g(\bar\chi)=\chi(-1)q$ and $\lvert g(\chi)\rvert=\sqrt q$.
3. $g(\mathbf 1)=-1$.

**Proof.** (1) Since $\psi(x)^p=\psi(px)=1$, the values of $\psi$ are roots of unity, so $\overline{\psi(x)}=\psi(-x)$. Thus $\overline{g(\chi)}=\sum_x\bar\chi(x)\psi(-x)$. Replace $x$ by $-x$ to get $\bar\chi(-1)g(\bar\chi)$. Finally $\chi(-1)^2=\chi(1)=1$, so $\bar\chi(-1)=\chi(-1)$.

(2) The product identity $\sum_x\chi(x)\psi(x)\cdot\sum_y\bar\chi(y)\psi(-y)=q$ for nontrivial $\chi$ is proved in [§5.3.1.7](05-the-square-root-barrier-core-gm.md#5317-trace-pairings-and-the-additive-input-to-gauss-sums). We recall the argument. Put $x=ty$ with $x,y\ne0$. The double sum becomes $\sum_{t\ne0}\chi(t)\sum_{y\ne0}\psi((t-1)y)$. The inner sum is $q-1$ for $t=1$ and $-1$ otherwise, by part (1) of Lemma 1. Since $\sum_{t\ne0}\chi(t)=0$, the total is $q$. The second factor is $\overline{g(\chi)}$, so $\lvert g(\chi)\rvert^2=q$. Combining with part (1) gives $g(\chi)\cdot\chi(-1)g(\bar\chi)=q$, that is, $g(\chi)g(\bar\chi)=\chi(-1)q$.

(3) $g(\mathbf 1)=\sum_{x\ne0}\psi(x)=0-\psi(0)=-1$. $\square$

**Boundary cases.** For $\chi=\mathbf 1$ the identity in (2) fails: $g(\mathbf 1)g(\mathbf 1)=1\ne q$. If $\psi$ were trivial, $g(\chi)$ would be $\sum_x\chi(x)$, which is $0$ for $\chi\ne\mathbf 1$. Weil records the same identity as his (4), $g(\chi)\overline{g(\chi)}=q$, and uses it to expand $\chi$ in additive characters. [Weil 1949, (4)](../sources/SOURCES.md#ch05-gauss-jacobi-fermat-sources)

## Theorem 2. Jacobi sums [Expository]

1. If $\chi\lambda\ne\mathbf 1$ then $g(\chi)g(\lambda)=J(\chi,\lambda)\,g(\chi\lambda)$.
2. If $\chi$, $\lambda$ and $\chi\lambda$ are all nontrivial, then $J(\chi,\lambda)=g(\chi)g(\lambda)/g(\chi\lambda)$ and $\lvert J(\chi,\lambda)\rvert=\sqrt q$.
3. $J(\mathbf 1,\mathbf 1)=q-2$. If $\lambda\ne\mathbf 1$ then $J(\mathbf 1,\lambda)=-1$. If $\chi\ne\mathbf 1$ then $J(\chi,\bar\chi)=-\chi(-1)$.

**Proof.** (1) Expand the product and group the terms by $t=x+y$:

$$
g(\chi)g(\lambda)=\sum_{t\in\mathbb F}\psi(t)\sum_{x+y=t}\chi(x)\lambda(y).
$$

For $t\ne0$ substitute $x=tu$, $y=t(1-u)$. The inner sum becomes $\chi(t)\lambda(t)\sum_u\chi(u)\lambda(1-u)=(\chi\lambda)(t)J(\chi,\lambda)$. For $t=0$ the inner sum is $\sum_x\chi(x)\lambda(-x)=\lambda(-1)\sum_x(\chi\lambda)(x)$, which vanishes by Lemma 1 because $\chi\lambda\ne\mathbf 1$. Hence $g(\chi)g(\lambda)=J(\chi,\lambda)\sum_{t\ne0}(\chi\lambda)(t)\psi(t)=J(\chi,\lambda)g(\chi\lambda)$. The proof uses neither $\chi\ne\mathbf 1$ nor $\lambda\ne\mathbf 1$.

(2) By Theorem 1, $g(\chi\lambda)\ne0$, so we may divide. Taking absolute values and using Theorem 1 three times gives $\lvert J\rvert=\sqrt q\cdot\sqrt q/\sqrt q$.

(3) In $J(\mathbf 1,\mathbf 1)$ each $x\ne0,1$ contributes $1$. In $J(\mathbf 1,\lambda)$ the sum is $\sum_{x\ne0}\lambda(1-x)=\sum_{y\ne1}\lambda(y)=0-\lambda(1)=-1$. For $J(\chi,\bar\chi)$ the terms are $\chi(x/(1-x))$ for $x\ne0,1$. The map $x\mapsto x/(1-x)$ is a bijection from $\mathbb F\setminus\{0,1\}$ onto $\mathbb F\setminus\{0,-1\}$, with inverse $y\mapsto y/(1+y)$. Hence $J(\chi,\bar\chi)=\sum_{y\ne0,-1}\chi(y)=0-\chi(-1)$. $\square$

**Counter-controls.** The hypotheses of (2) cannot be dropped.

- If $\lambda=\bar\chi$ with $\chi\ne\mathbf 1$, then $\lvert J(\chi,\bar\chi)\rvert=1$. The quotient $g(\chi)g(\bar\chi)/g(\mathbf 1)$ equals $\chi(-1)q/(-1)=-\chi(-1)q$, which is not $J(\chi,\bar\chi)=-\chi(-1)$. For $p=7$ and $\chi=\chi_1$, which has $\chi(-1)=-1$, the quotient is $7$ while $J=1$.
- If $\chi=\mathbf 1$, then $\lvert J\rvert$ is $q-2$ or $1$.
- The script confirms (1) for all pairs with $\chi\lambda\ne\mathbf 1$ and $\lvert J\rvert^2=p$ for the $20$, $110$ and $9702$ admissible pairs when $p=7,13,101$. The largest error is $2\cdot10^{-11}$.

Conrad writes that $\lvert J(\chi_1,\chi_2)\rvert=\sqrt q$ "if $\chi_1$ and $\chi_2$ are both nontrivial". The first counter-control shows that $\chi_1\chi_2\ne\mathbf 1$ is also needed. [Conrad, §4, p. 5](../sources/SOURCES.md#ch05-gauss-jacobi-fermat-sources)

**Corollary (cubic case).** Let $p\equiv1\pmod3$ and let $\chi$ be a cubic character of $\mathbb F_p$. Then $\chi\ne\mathbf 1$ and $\chi^2=\bar\chi\ne\mathbf 1$, so $\lvert J(\chi,\chi)\rvert^2=p$. The values of $\chi$ lie in $\{0,1,\omega,\omega^2\}$, so $J(\chi,\chi)=a+b\omega$ with $a,b\in\mathbb Z$. Since $\lvert a+b\omega\rvert^2=a^2-ab+b^2$, every prime $p\equiv1\pmod3$ has the form $a^2-ab+b^2$. For $p=7,13,31,37,43$ the script finds $J=-1-3\omega$, $-4-3\omega$, $5+6\omega$, $-4+3\omega$ and $-1+6\omega$. In each case $a\equiv-1$ and $b\equiv0\pmod3$. This congruence is classical, but it is only checked numerically here.

## Theorem 3. Points on diagonal curves [Expository]

With the notation of the definitions,

$$
N=q-\sum_{\chi\in X_d\setminus\{\mathbf 1\}}\chi(-B/A)-\sum_{(\chi,\lambda)\in P}\alpha_{\chi,\lambda},\qquad
\bar N=q+1-\sum_{(\chi,\lambda)\in P}\alpha_{\chi,\lambda}.
$$

Each $\alpha_{\chi,\lambda}$ has modulus $\sqrt q$, and $\lvert P\rvert=(d-1)(d-2)$. Consequently

$$
\lvert\bar N-(q+1)\rvert\le(d-1)(d-2)\sqrt q,\qquad \lvert N-q\rvert\le(d-1)(d-2)\sqrt q+(d-1).
$$

**Proof.** Since $ax^n+by^n=c$ is equivalent to $Ax^n+By^n=1$, write $n(u)$ for the number of $x$ with $x^n=u$. Then $N=\sum_{u+v=1}n(u/A)\,n(v/B)$. By Lemma 1(3), for $u\ne0$ we have $n(u/A)=\sum_{\chi\in X_d}\chi(u)\bar\chi(A)$. The term $(u,v)=(0,1)$ contributes $n(1/B)=\sum_\lambda\bar\lambda(B)$. The term $(1,0)$ contributes $\sum_\chi\bar\chi(A)$. The terms with $u,v\ne0$ contribute

$$
\sum_{\chi,\lambda\in X_d}\bar\chi(A)\bar\lambda(B)\sum_{u\ne0,1}\chi(u)\lambda(1-u)=\sum_{\chi,\lambda\in X_d}\bar\chi(A)\bar\lambda(B)J(\chi,\lambda).
$$

Sort the pairs with Theorem 2(3). The pair $(\mathbf 1,\mathbf 1)$ contributes $q-2$. Together with the trivial terms $1+1$ of the two boundary sums this gives $q$. For $\lambda\ne\mathbf 1$ the pair $(\mathbf 1,\lambda)$ contributes $-\bar\lambda(B)$. This cancels the $\lambda$-term of the boundary sum $\sum_\lambda\bar\lambda(B)$. The pairs $(\chi,\mathbf 1)$ cancel the other boundary sum in the same way. For $\chi\ne\mathbf 1$ the pair $(\chi,\bar\chi)$ contributes $-\chi(-1)\bar\chi(A)\chi(B)=-\chi(-B/A)$. The remaining pairs form $P$ and contribute $-\sum_P\alpha_{\chi,\lambda}$. This proves the formula for $N$.

Projective points with $Z\ne0$ correspond to the affine solutions $(X/Z,Y/Z)$. If $Z=0$ then $Y\ne0$, since $Y=0$ would force $X=0$. Scaling to $Y=1$ leaves $X^n=-B/A$, which has $n(-B/A)=1+\sum_{\chi\ne\mathbf 1}\chi(-B/A)$ solutions by Lemma 1. Adding this to $N$ cancels the middle sum and gives the formula for $\bar N$.

By Theorem 2(2), $\lvert\alpha_{\chi,\lambda}\rvert=\sqrt q$. There are $(d-1)^2$ pairs of nontrivial characters in $X_d$. Among them, the $d-1$ pairs with $\lambda=\bar\chi$ are excluded from $P$. The bounds follow from the triangle inequality. $\square$

**The worked examples again.** For $x^3+y^3=1$ we have $A=B=1$ and $-B/A=-1$, which is a cube. Over $\mathbb F_7$, $P$ consists of $(\chi,\chi)$ and $(\bar\chi,\bar\chi)$, so the $\alpha$ are $-J(\chi,\chi)=1+3\omega$ and its conjugate. Their sum is $2+3(\omega+\bar\omega)=-1$, which gives $\bar N=8+1=9$. The middle sum is $\chi(-1)+\bar\chi(-1)=2$, which gives $N=7-2+1=6$. Over $\mathbb F_{13}$ the $\alpha$ are $4+3\omega$ and its conjugate, with sum $5$, so $\bar N=9$ and $N=13-2-5=6$. Over $\mathbb F_{101}$, $d=1$ and $P$ is empty. The script also confirms both formulas and both bounds for $252$ random choices of $p\le73$, $n\in\{2,3,4,5,6,8,12\}$ and $a,b,c$.

**Counter-controls.**

- *The affine bound needs the extra $d-1$.* For $x^3+y^3=1$ over $\mathbb F_{37}$ the script finds $N=24$. Then $\lvert N-37\rvert=13>2\sqrt{37}\approx12.17$. The cleaner bound $\lvert N-p\rvert\le(n-1)(n-2)\sqrt p$ therefore holds for the projective count $\bar N$ against $p+1$, and not for the affine count. Below $400$ the same failure occurs at $p=37,79,139,283,313$. Weil's affine bound $(d_0-1)(d_1-1)q^{1/2}$ has $(d-1)^2$ in place of $(d-1)(d-2)$, and the difference $d-1$ more than covers this. [Weil 1949, the bound for $N_1$](../sources/SOURCES.md#ch05-gauss-jacobi-fermat-sources)
- *$d$, not $n$, controls the error.* If $\gcd(n,q-1)=1$, as for $n=3$ and $p=5,11,101$, then $N=q$ and $\bar N=q+1$ exactly.

**Genus.** When $q\equiv1\pmod n$ and $p\nmid n$, we have $d=n$, and the smooth plane curve of degree $n$ has genus $(n-1)(n-2)/2$. In that case the bound reads $\lvert\bar N-(q+1)\rvert\le2g\sqrt q$, the Hasse–Weil bound of [Chapter 6](06-stepanovs-method-and-multiplicity.md#611-why-multiplicity-beats-the-trivial-bound-without-algebraic-geometry). The genus formula is not proved on this page.

## Theorem 4. All extensions at once, and sharpness [Expository]

Assume $n\mid q-1$, so $d=n$. Let $\bar N_m$ be the number of points of $aX^n+bY^n=cZ^n$ over $\mathbb F_{q^m}$, with the same coefficients in $\mathbb F_q$.

1. $\bar N_m=q^m+1-\sum_{(\chi,\lambda)\in P}\alpha_{\chi,\lambda}^m$ for every $m\ge1$.
2. If $n\ge3$, then $\limsup_{m\to\infty}\lvert\bar N_m-(q^m+1)\rvert/q^{m/2}\ge\sqrt{(n-1)(n-2)}$. In particular no bound $O(q^{\theta m})$ with $\theta<1/2$ holds.

**Proof.** (1) Write $K=\mathbb F_{q^m}$, $\mathrm N$ and $\mathrm{Tr}$ for the norm and trace to $\mathbb F$, and $\chi_K=\chi\circ\mathrm N$, $\psi_K=\psi\circ\mathrm{Tr}$. The norm is onto, by [Lemma 1 of the Hasse–Davenport page](05-hasse-davenport-lifting.md#lemma-1-norm-and-trace-are-onto-and-the-lifts-are-nontrivial-expository). Hence $\chi\mapsto\chi_K$ is injective, and it maps $X_n(\mathbb F)$ into $X_n(K)$. Both sets have $n$ elements because $n\mid q-1\mid q^m-1$, so the map is a bijection that respects products. Thus $P$ for $K$ is the image of $P$ for $\mathbb F$. For $A\in\mathbb F$ we have $\mathrm N(A)=A^m$, so $\bar\chi_K(A)=\bar\chi(A)^m$. The [Hasse–Davenport relation](05-hasse-davenport-lifting.md#theorem-the-hassedavenport-lifting-relation-expository) gives $g_K(\chi_K)=(-1)^{m-1}g(\chi)^m$ for each nontrivial $\chi$. By Theorem 2(2), applied in $K$ and in $\mathbb F$,

$$
J_K(\chi_K,\lambda_K)=\frac{(-1)^{m-1}g(\chi)^m\,(-1)^{m-1}g(\lambda)^m}{(-1)^{m-1}g(\chi\lambda)^m}=(-1)^{m-1}J(\chi,\lambda)^m .
$$

Therefore the $\alpha$ for $K$ is $-\bar\chi(A)^m\bar\lambda(B)^m(-1)^{m-1}J(\chi,\lambda)^m=\alpha_{\chi,\lambda}^m$. Theorem 3 over $K$ gives (1).

(2) Let $z_1,\dots,z_k$ be the numbers $\alpha/\sqrt q$, with $k=(n-1)(n-2)\ge1$. They have modulus $1$. Put $S_m=\sum_iz_i^m$. Then

$$
\frac1M\sum_{m=1}^M\lvert S_m\rvert^2=\sum_{i,j}\frac1M\sum_{m=1}^M(z_i\bar z_j)^m .
$$

If $z_i=z_j$ the inner average is $1$. Otherwise $w=z_i\bar z_j\ne1$ has modulus $1$, and $\bigl\lvert\sum_{m=1}^Mw^m\bigr\rvert\le2/\lvert1-w\rvert$, so the average tends to $0$. The limit is the number of pairs with $z_i=z_j$, which is at least $k$. Hence $\lvert S_m\rvert^2\ge k-\varepsilon$ for infinitely many $m$, for each $\varepsilon>0$. Since $\bar N_m-(q^m+1)=-q^{m/2}S_m$, the claim follows. $\square$

**Example.** For $X^3+Y^3=Z^3$ over $\mathbb F_7$, $\alpha=1+3\omega$ gives $\alpha^2=1+6\omega+9\omega^2=-8-3\omega$. The sum with the conjugate is $-13$, so (1) predicts $\bar N_2=49+1+13=63$. A direct count in $\mathbb F_{49}=\mathbb F_7[i]$ finds $60$ affine points and $3$ at infinity. Over $m\le60$, the largest value of $\lvert\bar N_m-(7^m+1)\rvert/7^{m/2}$ is $1.9983$, against the bound $2$. The mean of its square is $1.97$, against the limit $2$ from the proof.

Weil's formula (8) is the general form of (1), written as the logarithmic derivative of the generating series of the $\bar N_m$. Conrad's §4 proves the Hasse–Davenport relation $-J(\chi_{1,n},\chi_{2,n})=(-J(\chi_1,\chi_2))^n$ for Jacobi sums directly, by an $L$-function of modulus $T(T-1)$. [Weil 1949, (5) and (8); Conrad, §4, p. 5](../sources/SOURCES.md#ch05-gauss-jacobi-fermat-sources)

## Remarks: two routes to the square root [Expository]

**The route through exact moduli.** Here the square root is an identity, not an optimization. Theorem 1 says that $x\mapsto\chi(x)$ and $x\mapsto\psi(x)$ are as far from correlated as the sizes allow: the Fourier transform on $\mathbb F$, normalized by $q^{-1/2}$, is unitary, and a nontrivial multiplicative character is spread evenly over the additive frequencies. Theorem 2 converts this into the modulus of Jacobi sums, and Theorem 3 converts it into point counts. Davenport and Hasse found their relation in this setting, and Weil used it to compute the zeta functions of all diagonal varieties. The result is the Riemann hypothesis for these curves, $\lvert\alpha\rvert=\sqrt q$. Theorem 4(2) shows that it is sharp along the tower $\mathbb F_{q^m}$.

**The route through multiplicity.** [Chapter 6](06-stepanovs-method-and-multiplicity.md#611-why-multiplicity-beats-the-trivial-bound-without-algebraic-geometry) builds an auxiliary polynomial that vanishes to order $m$ at the rational points. Its degree budget gives a count of the form $q/m+m$, up to constants depending on the curve, and the choice $m\asymp\sqrt q$ yields $q+O(\sqrt q)$. This works for every curve but gives only an inequality. The exact moduli above give equality of sizes, but only for curves whose points can be counted by characters. The bookkeeping $q/m+m$ is the same as the bookkeeping $x/m+m$ of [§5.2.2](05-the-square-root-barrier-core-gm.md#522-toy-optimization-xmm-at-12-versus-xmm2-at-23), with $q$ in place of $x$.

**What `core_gm` uses.** The proof body of `core_gm` combines `ch_core`, `ch_top`, `charsA`, `gmA_eq`, `sigA_le` and `hostFactsS`. Its finite Fourier analysis is the character projection on $E_0\times H$ of [§5.3.2](05-the-square-root-barrier-core-gm.md#532-subgroup-projection-psia-gma-siga-and-the-two-hypothesis-packages-eath-coreath). The only Gauss sum on that path is the prime-field quadratic sum of [§5.3.1.3](05-the-square-root-barrier-core-gm.md#5313-the-second-host-sign-from-a-quadratic-gauss-sum), and only its algebraic square $G^2=\chi(-1)p$ is used, to fix a sign. Neither $\lvert g\rvert=\sqrt q$ nor any Jacobi sum enters `core_gm`, and its exponent $1/2$ comes from the balance $x/m+m$, not from a character-sum estimate. This page therefore adds no edge to the route and leaves the hypothesis packages `EAtH` and `CoreAtH` unchanged. Its role is to show a setting in which the same exponent is computed exactly and is attained.

## Reading the formal sources [Lean, read]

**Mathlib.** At the pinned commit, `Mathlib/NumberTheory/JacobiSum/Basic.lean` defines `jacobiSum χ ψ` as $\sum_x\chi(x)\psi(1-x)$ (line 47). Mathlib's multiplicative characters vanish at nonunits, which is the convention above. The file proves `jacobiSum_one_one` ($q-2$, line 120), `jacobiSum_one_nontrivial` ($-1$, line 126), `jacobiSum_nontrivial_inv` ($-\chi(-1)$, line 139) and `jacobiSum_mul_nontrivial`, the identity $g(\chi\phi)J(\chi,\phi)=g(\chi)g(\phi)$ under $\chi\phi\ne1$ (line 165). It also proves the quotient form `jacobiSum_eq_gaussSum_mul_gaussSum_div_gaussSum` (line 193) and `jacobiSum_mul_jacobiSum_inv`, $J(\chi,\phi)J(\chi^{-1},\phi^{-1})=q$ (line 203). The proofs of the first four were read. They follow the same substitutions as Theorem 2, with `Equiv.mulLeft₀` for $x=tu$ and the bijection $x\mapsto x/(1-x)$. The product identity of Theorem 1 is `gaussSum_mul_gaussSum_eq_card` in `Mathlib/NumberTheory/GaussSum.lean` (line 188). All of these are identities in an arbitrary target ring. No pinned declaration states $\lvert g\rvert=\sqrt q$ or $\lvert J\rvert=\sqrt q$, and none counts points on diagonal curves.

**The archive A2.** The pinned archive uses `jacobiSum` only in its Stickelberger library: `UpperTheory.V.Stick.jacobi` in `GaloisLibrary/StickelbergerTheorem/Jacobi.lean`, its helper `JacDvd.lean`, and the files `PrimitiveFrobeniusFixed/XCongJac.lean` and `XJacPowNe.lean` and `DiscreteGroups/GlobalIrreducibility/DzStickValSub.lean`. There Jacobi sums are cyclotomic integers whose prime-ideal factorizations and congruences are controlled. The statement of `Stick.jacobi` was read; it produces a divisor of $p$ in $\mathcal O_K$ cut out by a carry condition. No absolute value occurs. Whether these files are reachable from the main theorem was not checked. [Declaration map](../sources/SOURCES.md#ch05-gauss-jacobi-fermat-sources)
