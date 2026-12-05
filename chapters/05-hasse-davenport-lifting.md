# The Hasse–Davenport lifting relation

## Motivation

The quadratic Gauss sum in §5.3.1.3 lives on a prime field, and §5.3.1.7 explains how the trace turns any finite field into a source of additive characters. A Gauss sum over $\mathbb F_q$ can be transported to every extension $\mathbb F_{q^m}$. Compose the multiplicative character with the norm and the additive character with the trace. The resulting sum over the larger field is again a Gauss sum, with modulus $q^{m/2}$ by the product identity of §5.3.1.7. The modulus says nothing about its phase. The Hasse–Davenport lifting relation computes the lifted sum exactly. It equals $(-1)^{m-1}$ times the $m$th power of the original sum, so the sign as well as the argument is determined. [Quadratic Gauss sum](05-the-square-root-barrier-core-gm.md#5313-the-second-host-sign-from-a-quadratic-gauss-sum) · [Trace pairings and the Gauss-sum input](05-the-square-root-barrier-core-gm.md#5317-trace-pairings-and-the-additive-input-to-gauss-sums)

The proof below is the classical one. A single multiplicative function $\lambda$ on monic polynomials over $\mathbb F_q$ records the first and last coefficients. Its generating series collapses to the linear polynomial $1+G\,t$. Unique factorization writes the same series as an Euler product over monic irreducibles. Comparing the coefficients of the logarithmic derivatives sorts the elements of $\mathbb F_{q^m}$ by their minimal polynomials and yields the relation for every $m$ at once. Nothing in the argument uses absolute values, so it determines the phase and the sign, not just the size. The relation is (0.8) of Davenport and Hasse. Their Gauss sum carries an extra minus sign, so their form has no sign. The polynomial proof follows Shurman's notes. Conrad describes the Ireland–Rosen proof in Chapter 11, §4, as using the same kind of function $\lambda$. [Davenport and Hasse 1935, (0.3) p. 152 and (0.8) p. 153](https://gdz.sub.uni-goettingen.de/id/PPN243919689_0172) · [Shurman, *The Hasse–Davenport relation*, Definition 4.1, Proposition 4.2 and Theorem 5.1, pp. 4–5](https://people.reed.edu/~jerry/361/lectures/hassedav.pdf#page=4) · [Conrad, *L-functions for Gauss and Jacobi sums*, Theorem 3.1, pp. 3–4](https://kconrad.math.uconn.edu/blurbs/gradnumthy/LfunctionGaussJacobi.pdf#page=3)

**Status.** The relation is not stated or proved in the pinned Lean archive A2 or in the pinned Mathlib. The theorem and its proof on this page are [Expository]. The finite-field inputs consumed here, namely surjectivity of norm and trace, the Frobenius formulas and the Gauss-sum product identity, are read in the earlier sections and in the declaration map. [Declaration map](../sources/SOURCES.md#ch05-hasse-davenport-lifting-sources)

## Setting and conventions

Fix a prime $p$, a power $q=p^f$, an integer $m\ge1$, and fields $k=\mathbb F_q\subseteq K=\mathbb F_{q^m}$. Write $\mathrm{Tr}=\mathrm{Tr}_{K/k}$ and $\mathrm N=\mathrm N_{K/k}$ for the trace and the determinant of multiplication by an element, viewed as $k$-linear maps of $K$. Let $C$ be a field of characteristic zero containing the needed roots of unity, for example $\mathbb C$.

A *multiplicative character* of $k$ is a homomorphism $\chi:k^\times\to C^\times$. **Every multiplicative character is extended by $\chi(0)=0$**, including the trivial character $\chi_0$. With this convention $\chi(xy)=\chi(x)\chi(y)$ holds for all $x,y\in k$. An *additive character* is a homomorphism $\psi:(k,+)\to C^\times$. For a pair $(\chi,\psi)$ put

$$
G_k(\chi,\psi)=\sum_{x\in k}\chi(x)\psi(x).
$$

The *lifts* to $K$ are $\chi_K=\chi\circ\mathrm N$ and $\psi_K=\psi\circ\mathrm{Tr}$. Since $\mathrm N(0)=0$, the lifted character also vanishes at $0$, so $\chi_K$ obeys the same convention.

For a nontrivial $\psi$, translation by a point $a$ with $\psi(a)\ne1$ permutes $k$ and multiplies $\sum_x\psi(x)$ by $\psi(a)$, so $\sum_{x\in k}\psi(x)=0$. Similarly $\sum_{x\in k^\times}\chi(x)=0$ for nontrivial $\chi$. For the trivial character, $G_k(\chi_0,\psi)=\sum_{x\ne0}\psi(x)=-1$ when $\psi$ is nontrivial.

## A first calculation: from $\mathbb F_3$ to $\mathbb F_9$ [Expository]

Let $k=\mathbb F_3$ and let $\omega\in C$ be a primitive cube root of unity. Take $\psi(x)=\omega^x$ and let $\chi$ be the quadratic character, so $\chi(1)=1$ and $\chi(2)=-1$. Then

$$
G_k(\chi,\psi)=\omega-\omega^2,\qquad G_k(\chi,\psi)^2=\omega^2-2\omega^3+\omega^4=\omega^2+\omega-2=-3.
$$

With $\omega=e^{2\pi i/3}$ this is $i\sqrt3$.

Write $K=\mathbb F_9=\mathbb F_3[i]$ with $i^2=-1$, as in §5.3.1.7. Cubing sends $u+vi$ to $u-vi$, so

$$
\mathrm{Tr}(u+vi)=2u,\qquad \mathrm N(u+vi)=(u+vi)(u-vi)=u^2+v^2 .
$$

Group the nine elements by $u$. For $u=0$ the norms are $0,1,1$ at $v=0,1,2$, so the sum of $\chi(\mathrm N(x))$ is $2$. For $u=1$ and $u=2$ the norms are $1,2,2$, with sum $1-1-1=-1$. Hence

$$
G_K(\chi_K,\psi_K)=2\,\psi(0)-\psi(2)-\psi(4)=2-\omega^2-\omega=3.
$$

The relation predicts $(-1)^{2-1}G_k(\chi,\psi)^2=-(-3)=3$, in agreement. The value $3$ is also the value at $b=1$ computed in §5.3.1.7 for the quadratic character of $\mathbb F_9$. This matches Lemma 1 below, since $\chi\circ\mathrm N$ is a nontrivial character of order two of the cyclic group $\mathbb F_9^\times$. [Numerical check in §5.3.1.7](05-the-square-root-barrier-core-gm.md#5317-trace-pairings-and-the-additive-input-to-gauss-sums)

## Definitions

Let $\mathcal M$ be the set of monic polynomials in $k[T]$ and $\mathcal P\subset\mathcal M$ the monic irreducibles. For

$$
f=T^d+a_1T^{d-1}+\cdots+a_{d-1}T+a_d\in\mathcal M
$$

define the *coefficient sum* $s(f)=-a_1$ and the *coefficient norm* $n(f)=(-1)^da_d$. For $f=1$ put $s(1)=0$ and $n(1)=1$. When $d=1$ both are $-a_1$, the root of $f$. Define

$$
\lambda(f)=\psi(s(f))\,\chi(n(f)),\qquad
L(t)=\sum_{f\in\mathcal M}\lambda(f)\,t^{\deg f}\in C[[t]].
$$

The second sum is a formal power series. It has $q^d$ terms in degree $d$.

For a power series $A\in C[[t]]$ with constant term $1$, let $A'$ be its formal derivative and define the *logarithmic derivative* $D(A)=tA'/A$. The inverse $1/A$ exists because the constant term is a unit.

## Lemma 1. Norm and trace are onto, and the lifts are nontrivial [Expository]

(a) $\mathrm N$ maps $K^\times$ onto $k^\times$, and $\mathrm N(x)=x^{(q^m-1)/(q-1)}$.

(b) $\mathrm{Tr}$ maps $K$ onto $k$. This holds also when $p\mid m$, where $\mathrm{Tr}(c)=mc=0$ for every $c\in k$.

(c) If $\chi$ is nontrivial, so is $\chi_K$, and $\chi_K$ has the same order as $\chi$. If $\psi$ is nontrivial, so is $\psi_K$.

**Proof.** By §5.3.1.8, multiplication by $x$ is diagonalizable over an algebraic closure, with the values $\sigma(x)$ of the embeddings on the diagonal, each repeated $[K:k(x)]$ times. Its trace is the Frobenius sum, and the same diagonal gives its determinant as the product. For finite fields the embeddings are the powers of $\Phi(y)=y^q$, so

$$
\mathrm{Tr}(x)=\sum_{i=0}^{m-1}x^{q^i},\qquad
\mathrm N(x)=\prod_{i=0}^{m-1}x^{q^i}=x^{1+q+\cdots+q^{m-1}}=x^{(q^m-1)/(q-1)}.
$$

(a) The group $K^\times$ is cyclic of order $q^m-1$ by §5.3.1.6. Let $g$ generate it and put $e=(q^m-1)/(q-1)$. The element $g^e$ has order $(q^m-1)/e=q-1$. It lies in $k$ because $(g^e)^q=g^e\cdot g^{(q-1)e}=g^e$. So $\mathrm N(K^\times)$ is a subgroup of $k^\times$ of order $q-1$, hence equal to $k^\times$.

(b) $\mathrm{Tr}$ is $k$-linear with values in $k$. The polynomial $\sum_{i<m}T^{q^i}$ is monic of degree $q^{m-1}<q^m$, so it does not vanish on all of $K$. A nonzero linear map to the one-dimensional space $k$ is onto. On scalars, $c^{q^i}=c$ gives $\mathrm{Tr}(c)=mc$. For instance, in the cubic example of §5.3.1.8 with $\mathbb F_{27}=\mathbb F_3[b]$ and $b^3=b+1$, one has $\mathrm{Tr}(1)=\mathrm{Tr}(b)=0$ and $\mathrm{Tr}(b^2)=2$.

(c) Choose $y\in k^\times$ with $\chi(y)\ne1$ and, by (a), $x\in K^\times$ with $\mathrm N(x)=y$. Then $\chi_K(x)\ne1$. As $\mathrm N$ is a surjective homomorphism, $\chi_K^r$ is trivial exactly when $\chi^r$ is trivial. For $\psi$ argue the same way with (b). $\square$

[Trace as a Frobenius sum](05-the-square-root-barrier-core-gm.md#5318-why-the-finite-field-trace-is-a-frobenius-sum) · [Cyclic multiplicative groups](05-the-square-root-barrier-core-gm.md#5316-cyclic-multiplicative-groups-of-finite-fields)

## Lemma 2. Frobenius orbits and minimal polynomials [Expository]

Let $x\in K$, let $E=k(x)$ and $d=[E:k]$, and let $P\in\mathcal P$ be the minimal polynomial of $x$ over $k$. Then:

1. $d\mid m$, and $x,x^q,\ldots,x^{q^{d-1}}$ are distinct, with $x^{q^d}=x$;
2. $P=\prod_{i=0}^{d-1}(T-x^{q^i})$;
3. $s(P)=\mathrm{Tr}_{E/k}(x)$ and $n(P)=\mathrm N_{E/k}(x)$;
4. $\mathrm{Tr}(x)=\frac md\,s(P)$ and $\mathrm N(x)=n(P)^{m/d}$.

**Proof.** The tower $k\subseteq E\subseteq K$ gives $m=[K:E]\,d$. Since $E$ has $q^d$ elements, Lagrange's theorem on $E^\times$ gives $x^{q^d}=x$. Let $j\ge1$ be minimal with $x^{q^j}=x$, so $j\le d$. The fixed points of $\Phi^j$ in $K$ form a subfield containing $k$ and $x$, so they contain $E$. They are roots of $T^{q^j}-T$, so there are at most $q^j$ of them. Hence $q^d\le q^j$ and $j=d$. If $x^{q^a}=x^{q^b}$ with $0\le a<b<d$, apply the injective map $\Phi^{d-b}$ to get $x^{q^{a+d-b}}=x$ with $0<a+d-b<d$, a contradiction. This proves 1.

The coefficients of $P$ are fixed by $\Phi$, which is a ring homomorphism, so $P(x^{q^i})=P(x)^{q^i}=0$. Thus $P$, of degree $d$, has the $d$ distinct roots of item 1, and being monic it equals their product. Expanding the product, $-a_1$ is the sum of the roots and $(-1)^da_d$ is their product. By the formulas in Lemma 1 for the extension $E/k$ of degree $d$, these are $\mathrm{Tr}_{E/k}(x)$ and $\mathrm N_{E/k}(x)$.

For item 4, the sequence $i\mapsto x^{q^i}$ has period $d$ and $d\mid m$. The $m$ terms of the Frobenius sum and product for $K/k$ therefore run $m/d$ times through one period. $\square$

## Lemma 3. Sorting $K$ by minimal polynomials [Expository]

Send $x\in K$ to its minimal polynomial $P_x\in\mathcal P$. The image consists exactly of the monic irreducibles whose degree divides $m$. The fibre over $P$ in the image has exactly $\deg P$ elements.

**Proof.** Lemma 2 shows $\deg P_x\mid m$. If the fibre over $P$ contains $x$, it contains the $d=\deg P$ distinct roots of item 1, and $P$ has no other roots. Conversely, let $P\in\mathcal P$ have degree $d\mid m$. Then $E'=k[T]/(P)$ is a field with $q^d$ elements. Every element satisfies $y^{q^d}=y$, and iterating $m/d$ times gives $y^{q^m}=y$. The class of $T$ has minimal polynomial $P$, so $P$ divides $T^{q^m}-T$ in $k[T]$. In $K[T]$, the polynomial $T^{q^m}-T$ is monic of degree $q^m$ and vanishes at all $q^m$ elements of $K$, so $T^{q^m}-T=\prod_{y\in K}(T-y)$. By unique factorization in $K[T]$, the divisor $P$ is a product of some of these linear factors, and in particular has a root in $K$. $\square$

## Lemma 4. The character on monic polynomials [Expository]

(a) $\lambda(fg)=\lambda(f)\lambda(g)$ for all $f,g\in\mathcal M$, and $\lambda(1)=1$.

(b) If $\psi$ is nontrivial, then $L(t)=1+G_k(\chi,\psi)\,t$.

**Proof.** (a) Let $f=T^d+a_1T^{d-1}+\cdots+a_d$ and $g=T^e+b_1T^{e-1}+\cdots+b_e$. The two highest terms of $fg$ are $T^{d+e}+(a_1+b_1)T^{d+e-1}$ and its constant term is $a_db_e$. Hence $s(fg)=s(f)+s(g)$ and $n(fg)=(-1)^{d+e}a_db_e=n(f)n(g)$. The same holds when $f=1$ or $g=1$. Additivity of $\psi$ and complete multiplicativity of $\chi$, including the value at $0$, give the claim.

(b) In degree $0$ the only polynomial is $1$. In degree $1$, write $f=T-x$ with $x\in k$. Then $s(f)=n(f)=x$, so the coefficient of $t$ is $\sum_{x\in k}\psi(x)\chi(x)=G_k(\chi,\psi)$. For $d\ge2$ the coefficients $(a_1,\ldots,a_d)$ range independently over $k^d$, and $\lambda(f)$ depends only on $a_1$ and $a_d$, which are different coordinates. Thus

$$
\sum_{\deg f=d}\lambda(f)=q^{d-2}\Bigl(\sum_{a\in k}\psi(-a)\Bigr)\Bigl(\sum_{a\in k}\chi\bigl((-1)^da\bigr)\Bigr)=0,
$$

because the first factor vanishes. $\square$

## Lemma 5. Euler product and logarithmic derivative [Expository]

For every $N\ge1$,

$$
L(t)\equiv\prod_{P\in\mathcal P,\ \deg P\le N}\bigl(1-\lambda(P)t^{\deg P}\bigr)^{-1}\pmod{t^{N+1}},
$$

and, for every $m\ge1$, the coefficient of $t^m$ in $D(L)$ is

$$
\sum_{d\mid m}\ \sum_{P\in\mathcal P,\ \deg P=d} d\,\lambda(P)^{m/d}.
$$

**Proof.** There are finitely many $P$ with $\deg P\le N$. Expand each factor as $\sum_{e\ge0}\lambda(P)^et^{e\deg P}$. For $n\le N$ the coefficient of $t^n$ in the finite product is the sum of $\prod_P\lambda(P)^{e_P}=\lambda\bigl(\prod_PP^{e_P}\bigr)$ over exponent families with $\sum_Pe_P\deg P=n$, by Lemma 4(a). By unique factorization in $k[T]$, the products $\prod_PP^{e_P}$ run once through the monic polynomials of degree $n$, all of whose irreducible factors have degree at most $n\le N$. This is the coefficient of $t^n$ in $L$.

The rule $(AB)'=A'B+AB'$ gives $D(AB)=D(A)+D(B)$, and $D(1)=0$ gives $D(A^{-1})=-D(A)$. Modulo $t^{N+1}$, the series $D(A)$ depends only on $A$ modulo $t^{N+1}$. For $a\in C$ and $d\ge1$,

$$
D\bigl((1-at^d)^{-1}\bigr)=-D(1-at^d)=\frac{d\,a\,t^d}{1-a\,t^d}=\sum_{r\ge1}d\,a^r\,t^{rd}.
$$

Take $N=m$ and add over the finitely many $P$ with $\deg P\le m$. The term $t^m$ arises exactly when $rd=m$, so $d\mid m$ and $r=m/d$. $\square$

## Theorem. The Hasse–Davenport lifting relation [Expository]

Let $\psi$ be a nontrivial additive character and $\chi$ any multiplicative character of $k=\mathbb F_q$, extended by $\chi(0)=0$. For every $m\ge1$,

$$
G_K(\chi\circ\mathrm N_{K/k},\ \psi\circ\mathrm{Tr}_{K/k})=(-1)^{m-1}\,G_k(\chi,\psi)^m,\qquad K=\mathbb F_{q^m}.
$$

When $\chi$ is nontrivial, both sums are Gauss sums of nontrivial characters by Lemma 1.

**Proof.** By Lemma 4(b), $L=1+Gt$ with $G=G_k(\chi,\psi)$. Hence

$$
D(L)=\frac{Gt}{1+Gt}=\sum_{m\ge1}(-1)^{m-1}G^m\,t^m .
$$

Now evaluate the sum over $K$ fibre by fibre in Lemma 3. Let $x$ have minimal polynomial $P$ of degree $d\mid m$. By Lemma 2(4), additivity of $\psi$ and multiplicativity of $\chi$,

$$
\chi(\mathrm N(x))\,\psi(\mathrm{Tr}(x))=\chi\bigl(n(P)\bigr)^{m/d}\,\psi\bigl(s(P)\bigr)^{m/d}=\lambda(P)^{m/d}.
$$

When $x=0$ we have $P=T$, $n(P)=0$ and both sides vanish, since $m/d\ge1$. The fibre over $P$ has $d$ elements, so

$$
G_K(\chi_K,\psi_K)=\sum_{d\mid m}\ \sum_{\deg P=d} d\,\lambda(P)^{m/d}.
$$

This is the coefficient of $t^m$ in $D(L)$ by Lemma 5. Comparing with the expansion above gives $(-1)^{m-1}G^m$. $\square$

The proof is an identity in the commutative ring generated by the character values. It never uses complex conjugation or the size $|G|=\sqrt q$.

In Davenport and Hasse's notation $\tau=-G$, and the relation reads $\tau_K=\tau^m$. Conrad and Shurman state it as $-G_K=(-G)^m$. All three agree with the displayed form. Conrad's statement assumes only that $\chi$ or $\psi$ is nontrivial, matching the boundary cases below. [Davenport and Hasse 1935, (0.3) p. 152 and (0.8) p. 153](https://gdz.sub.uni-goettingen.de/id/PPN243919689_0172) · [Conrad, *L-functions for Gauss and Jacobi sums*, Theorem 3.1, pp. 3–4](https://kconrad.math.uconn.edu/blurbs/gradnumthy/LfunctionGaussJacobi.pdf#page=3)

## Boundary cases [Expository]

**$m=1$.** Then $K=k$, $\mathrm N$ and $\mathrm{Tr}$ are the identity and the relation is $G=G$. In the proof this is the coefficient of $t$, where only the degree-one polynomials contribute.

**Trivial $\chi$.** With the convention $\chi_0(0)=0$ and nontrivial $\psi$, Lemma 4(b) needs only $\sum\psi=0$. The theorem gives $-1=(-1)^{m-1}(-1)^m$, which is correct because $\chi_0\circ\mathrm N$ is the trivial character of $K$ with value $0$ at $0$. If instead $\chi_0(0)=1$ and the sum runs over all of $k$, both sides vanish. Davenport and Hasse set $\chi^0(0)=1$ but sum only over $a\ne0$ (footnote 2 on p. 152), so their trivial value $\tau=1$ is our $G=-1$.

**Both characters trivial.** For $\chi_0$ with $\chi_0(0)=0$ and $\psi=1$, the sums are $q-1$ and $q^m-1$. For $m=2$ the relation would claim $q^2-1=-(q-1)^2$, which is false. In the proof, the degree-two coefficient of $L$ is $q-1\ne0$. If $\psi=1$ but $\chi\ne\chi_0$, both sides vanish, because $\sum\chi=0$ makes every coefficient of degree $d\ge2$ vanish and $G=0$.

**$p\mid m$.** The trace vanishes on $k$ but is onto $K\to k$, so $\psi_K$ is nontrivial. Take $k=\mathbb F_3$ and $K=\mathbb F_{27}$, with the characters of the first calculation. The lifted character $\chi_K$ is quadratic by Lemma 1. Its Gauss sum satisfies $G_K^2=\chi_K(-1)\cdot27=-27$, since $\chi_K(-1)=\chi(\mathrm N(-1))=\chi(-1)=-1$. The square identity and the modulus $3\sqrt3$ leave two candidates $\pm3\sqrt3\,i$. The theorem selects

$$
G_K=G_k^3=G_k^2\cdot G_k=-3(\omega-\omega^2),
$$

which is $-3\sqrt3\,i$ for $\omega=e^{2\pi i/3}$. The sign cannot be recovered from the modulus or the square.

## The Euler side for $\mathbb F_3\subset\mathbb F_9$ by hand [Expository]

Keep the first calculation and $m=2$. The degree-one polynomials $T-x$ contribute $\lambda(T-x)^2=\chi(x)^2\psi(2x)$. These are $0,\omega^2,\omega$ for $x=0,1,2$, with sum $-1$. A monic quadratic $T^2+aT+b$ over $\mathbb F_3$ is irreducible exactly when it has no root. Checking $x=0,1,2$ leaves

$$
T^2+1,\qquad T^2+T+2,\qquad T^2+2T+2 .
$$

Their values $\lambda=\psi(-a)\chi(b)$ are $1$, $-\omega^2$ and $-\omega$, with sum $2$. Lemma 5 gives $-1+2\cdot2=3$, the value of $G_K$ found directly. The coefficient of $t^2$ in $D(1+Gt)$ is $-G^2=3$. In $L$ itself the nine quadratics contribute $\sum_a\psi(-a)\sum_b\chi(b)=0\cdot0=0$.

## What this relation is not [Expository]

- **The multiplication formula.** The Hasse–Davenport *product* or *multiplication* formula is (0.9₁) on p. 153 of the same paper. It multiplies the Gauss sums of the characters $\chi^\mu\psi$, $\mu=0,\ldots,m-1$, of the **same** field $k$, where $\chi$ has order $m$. It is the finite analogue of Gauss's multiplication formula for the Gamma function. The lifting relation instead keeps one character and changes the field. The product formula is not proved here. [Davenport and Hasse 1935, (0.3) p. 152 and (0.8) p. 153](https://gdz.sub.uni-goettingen.de/id/PPN243919689_0172)
- **Dirichlet characters.** The Gauss sum $\tau(\chi)$ of a Dirichlet character modulo $N$ is a sum over the ring $\mathbb Z/N\mathbb Z$. For prime $N=p$ it is the case $k=\mathbb F_p$, $m=1$. The ring $\mathbb Z/p^2\mathbb Z$ is not the field $\mathbb F_{p^2}$, so raising the modulus is not a lift in the present sense.
- **Local Gauss sums.** Archive A2 also defines a Gauss sum of a quasi-character of a nonarchimedean local field, summed over units modulo the conductor filtration. It enters the local epsilon factor. That object is not the finite-field sum $G_k$, and this page proves no statement about it.

## Reading the sources and the scope [Lean, read]

**What the formal sources supply.** In pinned Mathlib, `FiniteField.norm_surjective` derives surjectivity of the norm from the formula $x^{(q^m-1)/(q-1)}$ and a kernel count in the cyclic unit group. `FiniteField.algebraMap_norm_eq_prod_pow` and `algebraMap_trace_eq_sum_pow` give the Frobenius product and sum. `Algebra.trace_surjective` gives surjectivity of the trace for finite separable extensions. `FiniteField.primitiveChar` composes a primitive character of the prime field with the trace, as in §5.3.1.7. `gaussSum` and `gaussSum_mul_gaussSum_eq_card` give the definition and the product identity, the latter for a nontrivial multiplicative character and a primitive additive one. These are the inputs of Lemma 1 and of the modulus remarks. No pinned declaration states the lifting relation, the polynomial character $\lambda$ or its Euler product. [Declaration map](../sources/SOURCES.md#ch05-hasse-davenport-lifting-sources)

**What the archive uses.** A2 calls `FiniteField.norm_surjective` directly in seven places. The one read for this page is the quadratic-extension norm-fibre count `s5a4_norm_fiber`, which feeds `s5a4_herm_rec` and `hermitian_sphere_count`. The other six, not read here, are in `UnitNorm.lean:24` (`finiteField_norm_trace_surjective`, which also uses trace surjectivity), `FinsumNormNeg.lean:52` (`exists_norm_eq`), `ExistsUnitLength.lean:55`, `ExistsMulInvolEqOfFixed.lean:66`, `ExistsConjMulEq.lean:39` and `UnramifiedQuadraticNormsTraceUniformizerFacts.lean:152`. (Corrected on 6 December 2026: an earlier version called `s5a4_norm_fiber` the only consumer.) The Gauss sums used along the book's P6 reading are taken over prime fields $\mathbb Z/p\mathbb Z$, as in §5.3.1.3. A2 also contains a proposition `GaussSumUnit` about Gauss sums over arbitrary finite fields. It has no proof and no consumer in the archive. No A2 declaration lifts a Gauss sum along an extension.

**Scope.** The lifting relation gives no new input to the A2 route to the Riemann Hypothesis, changes no hypothesis package of Chapter 5 and gives no estimate for sums over primes beyond the classical square-root size. Davenport and Hasse found the relation while describing the zeros of congruence zeta functions in certain cyclic cases. There the Riemann hypothesis for those function-field zeta functions follows from $|\tau|=\sqrt q$, their (0.4) on p. 152. That is a statement about curves over finite fields, not about the Riemann zeta function. This page records the classical theorem only. [Source register](../sources/SOURCES.md#ch05-hasse-davenport-lifting-sources)
