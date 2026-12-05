# Artin–Schreier cyclic extensions

[Expository]

In the function-field example $y^p-y=f(x)$, there are two equations to understand. At the generic point the right-hand side belongs to $\mathbb F_q(x)$, and adjoining a root may produce a cyclic extension of that field. At a value $x=x_0\in\mathbb F_q$ the right-hand side belongs to $\mathbb F_q$, and field trace decides whether there are roots in $\mathbb F_q$. The same polynomial construction governs both equations. [Chapter 6, Corollary 6.4(2)](06-stepanovs-method-and-multiplicity.md#643-bridge-to-multiplicative-and-additive-character-sums-over-finite-fields)

**First example.** Over $\mathbb F_2$, both $0$ and $1$ satisfy $u^2-u=0$. Hence $X^2-X-1=X^2+X+1$ has no root there and, being quadratic, is irreducible. If $\omega$ is its root in $\mathbb F_4$, the other root is $\omega+1=\omega^2$. Squaring fixes the base and exchanges the two roots. The general argument explains why the same translation action forces irreducibility for every prime degree $p$ once the polynomial has no base-field root.

## The additive polynomial

**Definition.** Let $F$ be a field of characteristic $p>0$. Its prime field is $\mathbb F_p$. Write
$$
\wp_F(u)=u^p-u,\qquad P_a(X)=X^p-X-a,\qquad A_a=F[X]/(P_a)
$$
for $u,a\in F$. We use the same symbol $\wp$ on extensions of $F$ when the field is clear.

<a id="root-dichotomy"></a>

**Lemma 1 (roots and the field-or-product dichotomy).** The map $\wp_F$ is $\mathbb F_p$-linear with kernel $\mathbb F_p$. For every $a\in F$, the polynomial $P_a$ is separable and its roots in an algebraic closure are exactly $\alpha+c$, $c\in\mathbb F_p$, for any one root $\alpha$. If $a\in\wp_F(F)$ then $P_a$ splits over $F$ and $A_a\simeq F^p$. If $a\notin\wp_F(F)$ then $P_a$ is irreducible and $F(\alpha)/F$ is cyclic Galois of degree $p$.

*Proof.* In characteristic $p$, each intermediate binomial coefficient $\binom{p}{j}$ for $0<j<p$ vanishes, so $(u+v)^p=u^p+v^p$. Each $c\in\mathbb F_p$ is fixed by $p$-th power, since that map is additive and fixes $1$. Therefore $(cu)^p=c u^p$. Subtracting the identity map proves linearity. All $p$ elements of $\mathbb F_p$ lie in the kernel, and $X^p-X$ has degree $p$, so these are the only kernel elements in any extension field. The derivative $P_a'=-1$ gives separability. For a root $\alpha$, linearity gives $\wp(\alpha+c)=a$ for every $c\in\mathbb F_p$, and any other root differs from $\alpha$ by a kernel element.

An $F$-root $b$ exists exactly when $a=\wp(b)$. In that case the distinct factors $X-b-c$ are pairwise coprime, and evaluation at $b+c$ for all $c\in\mathbb F_p$ gives $A_a\simeq\prod_{c\in\mathbb F_p}F$ by the Chinese remainder theorem.

In the other case $E=F(\alpha)$ contains all the roots and is the splitting field of a separable polynomial. The map
$$
\operatorname{Gal}(E/F)\longrightarrow(\mathbb F_p,+),\qquad
\tau\longmapsto\tau(\alpha)-\alpha
$$
is a homomorphism because each automorphism fixes the prime field. It is injective because $\alpha$ generates $E$. The group is nontrivial since $\alpha\notin F$ and the extension is finite Galois. A nontrivial subgroup of the additive group of prime order $p$ is the whole group. Thus $[E:F]=p$, the minimal polynomial of $\alpha$ is $P_a$, and translation by $1$ gives a distinguished generator of the Galois group. In particular, the no-root criterion holds by the Galois action even when $p>3$. [Stacks, Fields §25, pp. 35–36](https://stacks.math.columbia.edu/tag/09I7)

## Recovering the equation from a specified automorphism

<a id="trace-one-and-additive-hilbert-90"></a>

**Lemma 2 (cyclic additive Hilbert 90).** Let $E/F$ be finite cyclic Galois with generator $\sigma$ and degree $n$. Then
$$
(\sigma-1)E=\ker(\operatorname{Tr}_{E/F}).
$$

*Proof.* The trace is the orbit sum $\sum_{i=0}^{n-1}\sigma^i$. It is nonzero by linear independence of the distinct field embeddings $E\to E$, with each coefficient in the sum equal to $1$. Thus a trace-one element exists. Explicitly, choose $b$ of nonzero trace and divide $b$ by $\operatorname{Tr}_{E/F}(b)$. The trace kernel has $F$-dimension $n-1$. The orbit sum telescopes on $(\sigma-1)E$. Since $\ker(\sigma-1)=F$ by the Galois fixed-field theorem, the image of $\sigma-1$ has dimension $n-1$ and equals the trace kernel. [Milne, Corollary 5.15, p. 67](https://www.jmilne.org/math/CourseNotes/FT.pdf#page=67) · [Chapter 5, trace and separability](05-the-square-root-barrier-core-gm.md#5317-trace-pairings-and-the-additive-input-to-gauss-sums)

**Proposition 3 (normalizing a generator).** Let $E/F$ be cyclic Galois of degree $p$ in characteristic $p$ and let $\sigma$ be a specified generator. There is an $\alpha\in E$ with $\sigma(\alpha)-\alpha=1$. Then $E=F(\alpha)$, and $a=\alpha^p-\alpha$ lies in $F$ with $[a]\ne0$ in $F/\wp_F(F)$.

*Proof.* Here $\operatorname{Tr}_{E/F}(1)=p=0$. Apply Lemma 2 to $1$ to obtain $\alpha$. For an explicit choice, take $u\in E$ with $\operatorname{Tr}_{E/F}(u)=1$ as in the lemma and put $\alpha=-\sum_{i=0}^{p-1}i\,\sigma^i(u)$, with integer coefficients viewed in $F$. When applying $\sigma$ and subtracting the original sum, the coefficient of $\sigma^j(u)$ is $1$ for $1\le j<p$, and the coefficient of $u$ is $-(p-1)=1$ because $\sigma^p=1$. Thus $\sigma(\alpha)-\alpha=\operatorname{Tr}_{E/F}(u)=1$.

The equation for $\sigma(\alpha)$ implies $\alpha\notin F$, so the prime degree forces $E=F(\alpha)$. It also gives $\sigma(\alpha^p-\alpha)=(\alpha+1)^p-(\alpha+1)=\alpha^p-\alpha$. Hence $a$ is in the fixed field $F$. If $a=\wp(b)$ for $b\in F$, then $\alpha-b\in\mathbb F_p$, contrary to $\sigma(\alpha)-\alpha=1$. If $\alpha'$ satisfies the same translation equation for $\sigma$, then $\sigma$ fixes $\alpha'-\alpha$, so $\alpha'=\alpha+d$ for some $d\in F$. The parameter changes by $\wp(d)$ and its class stays the same. Conversely every $\alpha+d$ with $d\in F$ satisfies the same translation equation. [Stacks, Lemma 9.25.1](https://stacks.math.columbia.edu/tag/09DY)

<a id="marked-and-unmarked-classification"></a>

## Classification with and without a generator

**Definition.** A marked extension is a degree-$p$ cyclic Galois extension $E/F$ with a specified generator $\sigma$ of $\operatorname{Gal}(E/F)$. An isomorphism of marked extensions is an $F$-isomorphism $\phi$ with $\phi\sigma=\tau\phi$ for the two specified generators.

**Theorem 4 (Artin–Schreier classification).** Nonzero elements of $F/\wp_F(F)$ classify marked extensions up to marked isomorphism. Their $\mathbb F_p^\times$-orbits, equivalently the one-dimensional $\mathbb F_p$-subspaces of the quotient, classify degree-$p$ cyclic extensions up to $F$-isomorphism. The zero class gives the split $F$-algebra $F^p$.

*Proof.* Write $\alpha_a$ for the image of $X$ in $A_a$. For a nonzero class this algebra is a field by Lemma 1. Mark it by $\sigma_a(\alpha_a)=\alpha_a+1$. If $b=a+\wp(d)$, the rule $\alpha_b\mapsto\alpha_a+d$ defines an $F$-map $A_b\to A_a$, because $\wp(\alpha_a+d)=b$. Subtracting $d$ gives the inverse on the generator, and the map commutes with translation by $1$. Conversely, a marked isomorphism $\phi:A_b\to A_a$ satisfies $\sigma_a(\phi(\alpha_b))-\phi(\alpha_b)=1$. Hence $\phi(\alpha_b)-\alpha_a$ is fixed by $\sigma_a$ and equals some $d\in F$. Applying $\wp$ gives $b=a+\wp(d)$. Proposition 3 shows that every marked extension arises this way. Its normalized root gives the isomorphism by evaluation of polynomials, and the isomorphism carries the chosen generator because both actions translate that root by $1$.

Now allow any $F$-isomorphism $\phi:A_b\to A_a$ between the fields. The conjugate $\phi^{-1}\sigma_a\phi$ generates $\operatorname{Gal}(A_b/F)$, so it equals $\sigma_b^k$ for some $k\in\mathbb F_p^\times$, with exponents interpreted modulo $p$. Consequently $\sigma_a(\phi(\alpha_b))-\phi(\alpha_b)=k$. It follows that $\phi(\alpha_b)-k\alpha_a=d$ lies in $F$, and $b=k a+\wp(d)$. Conversely, for $b=k a+\wp(d)$, the assignment $\alpha_b\mapsto k\alpha_a+d$ defines an $F$-map with inverse $\alpha_a\mapsto k^{-1}(\alpha_b-d)$. This proves the orbit criterion. Equivalently, within a fixed field, replacing the mark $\sigma$ by $\sigma^k$ replaces a normalized root $\alpha$ by $k^{-1}\alpha$ and its class by $k^{-1}[a]$.

For the zero class the evaluation isomorphism of Lemma 1 gives the product algebra. Under evaluation indexed by $c$, the translation automorphism sends a tuple $(v_c)_c$ to $(v_{c+1})_c$. A translation of the variable relates every parameter in the zero class to $0$. Since $p\ge2$, the product has zero divisors and is distinguished from every nonzero-class field. For an $F$-root $b$ the field generated by that individual root is just $F$. The product statement concerns $A_a$. $\square$

<a id="finite-field-trace-test"></a>

## The trace test over a finite field

**Proposition 5.** For $K=\mathbb F_{p^r}$ with $r\ge1$, set $T=\operatorname{Tr}_{K/\mathbb F_p}$. Then $\wp_K(K)=\ker T$. In particular $P_a$ is irreducible over $K$ exactly when $T(a)\ne0$, and otherwise has $p$ distinct roots in $K$.

*Proof.* Every element of $K$ satisfies $x^{p^r}=x$, by the order of the multiplicative group for $x\ne0$ and directly for $x=0$. Thus $K$ splits the separable polynomial $X^{p^r}-X$ over $\mathbb F_p$ and is generated by its roots. Frobenius $\varphi(x)=x^p$ is an automorphism because it is injective on a finite field. Its $r$th power is the identity. For $1\le j<r$, the polynomial $X^{p^j}-X$ has degree $p^j<p^r$ and cannot vanish on all of $K$, so its order is $r$. Since $[K:\mathbb F_p]=r$, the powers of $\varphi$ exhaust the Galois group. Hence
$$
T(x)=x+x^p+\cdots+x^{p^{r-1}}.
$$
This nonzero polynomial has degree $p^{r-1}<p^r$, so it cannot vanish at every element of $K$. The $\mathbb F_p$-linear map $T$ is therefore onto $\mathbb F_p$ and $\ker T$ has $p^{r-1}$ elements. The sum telescopes to $T(\wp(x))=x^{p^r}-x=0$. By Lemma 1, $\ker\wp_K=\mathbb F_p$, so $\wp_K(K)$ also has $p^{r-1}$ elements. The inclusion and equal cardinalities give equality. Lemma 1 now gives the irreducibility and root assertions. [Conrad, *Finite Fields*, Theorems 4.1 and 4.6, pp. 8–10](https://kconrad.math.uconn.edu/blurbs/galoistheory/finitefields.pdf)

**Remark.** This is the finite-field instance of Lemma 2 with $\sigma=\varphi$. The count works also when $p\mid r$ and $T(1)=0$. The quotient $K/\wp_K(K)$ is identified with $\mathbb F_p$ by $T$, so there are $p-1$ marked classes and one unmarked degree-$p$ extension.

**Hand calculation over $\mathbb F_4$.** Use $\omega^2=\omega+1$ from the first example. Then $(\omega+1)^2=\omega$, and $T(u)=u+u^2=\wp(u)$.

| $u$ | $u^2$ | $\wp(u)$ | $T(u)$ |
| --- | --- | --- | --- |
| $0$ | $0$ | $0$ | $0$ |
| $1$ | $1$ | $0$ | $0$ |
| $\omega$ | $\omega+1$ | $1$ | $1$ |
| $\omega+1$ | $\omega$ | $1$ | $1$ |

| $a$ | $T(a)$ | Roots of $P_a$ in $\mathbb F_4$ |
| --- | --- | --- |
| $0$ | $0$ | $0,1$ |
| $1$ | $0$ | $\omega,\omega+1$ |
| $\omega$ | $1$ | None |
| $\omega+1$ | $1$ | None |

Thus the polynomial that produced $\mathbb F_4$ over $\mathbb F_2$ splits after extending the base to $\mathbb F_4$. Over $\mathbb F_4$, the two parameters of nonzero trace give the same marked class because their difference is $1=\wp(\omega)$.

**Hand calculation over $\mathbb F_3$.** Directly, $0^3=0$, $1^3=1$, and $2^3=8\equiv2\pmod3$. The trace to $\mathbb F_3$ is the identity.

| $a$ | $\wp(a)$ | $T(a)$ | Roots of $P_a$ in $\mathbb F_3$ |
| --- | --- | --- | --- |
| $0$ | $0$ | $0$ | $0,1,2$ |
| $1$ | $0$ | $1$ | None |
| $2$ | $0$ | $2$ | None |

The two irreducible cubics for $a=1,2$ give the two marks of one cyclic cubic field. If $\wp(\alpha)=1$, then $\wp(2\alpha)=2$. The roots of these cubics in that field are $\alpha+c$ and $2\alpha+c$, respectively, with $c=0,1,2$. Under the generator translating $\alpha$ by $1$, the element $2\alpha$ moves by $2$.

<a id="pole-at-infinity"></a>

## The pole test in a rational function field

Let $k$ have characteristic $p$. For $g=A(t)/B(t)\ne0$ in $k(t)$ define $v_\infty(g)=\deg B-\deg A$, and put $v_\infty(0)=+\infty$. If $g$ is regular at infinity, both $g^p$ and $g$ are regular there. If $g$ has pole order $m>0$, then $g^p$ has pole order $pm$ and $g$ has order $m$. The two orders differ, so the higher pole cannot cancel and $v_\infty(g^p-g)=-pm$. Equivalently, when $\deg A>\deg B$, the summands $A^p$ and $AB^{p-1}$ in the numerator have different degrees, with $A^p$ the larger. Cancelling any common factors does not change the degree difference.

Since $t$ has pole order $1$, $t\notin\wp(\mathbb F_p(t))$ and $X^p-X-t$ gives a cyclic degree-$p$ extension of $\mathbb F_p(t)$. More generally, a polynomial $f(t)$ of positive degree prime to $p$ defines a nonzero class in $k(t)/\wp(k(t))$, even after extending the constants. This is the generic field test for the equation in Chapter 6. At $t=x_0\in\mathbb F_q$, apply Proposition 5 to the specialized value in $\mathbb F_q$. The orbit sum there is the trace of the finite extension $\mathbb F_q/\mathbb F_p$. The field $\mathbb F_p(t)$ has infinite dimension over $\mathbb F_p$, and the finite-field trace test requires a finite extension. [Rational function fields](06-rational-function-fields-and-luroth.md) · [The existing curve application](06-stepanovs-method-and-multiplicity.md#643-bridge-to-multiplicative-and-additive-character-sums-over-finite-fields)

## Comparison with Kummer theory

For the Kummer construction with $X^n-b$, one works with $b\in F^\times$, the order $n$ invertible in $F$, and a primitive $n$th root of unity $\zeta\in F$. The scalar action on a radical is multiplication, with $\sigma(\beta)=\zeta\beta$. The base contains the scalars that multiply one root into the others. In characteristic $p$ the identity $X^p-1=(X-1)^p$ collapses the $p$th roots of unity, and the derivative of $X^p-b$ is zero. Artin–Schreier theory uses the prime field already contained in $F$ as the group of additive translations. The linear term gives derivative $-1$, and the normalized action is $\sigma(\alpha)=\alpha+1$. [Stacks, Lemma 9.24.1](https://stacks.math.columbia.edu/tag/09DX) · [Milne, Propositions 5.27–5.28 and Aside 5.29, pp. 74–75](https://www.jmilne.org/math/CourseNotes/FT.pdf#page=74)

The source register records the pinned formal proofs for finite-field Frobenius, cyclicity, separability and trace. The classification and the two domain-specific tests above are classical field theory. [Source map](../sources/SOURCES.md#ch06-artin-schreier-sources) · [Back to Chapter 6](06-stepanovs-method-and-multiplicity.md#631-hasseschmidt-higher-derivations-and-curve-function-fields)
