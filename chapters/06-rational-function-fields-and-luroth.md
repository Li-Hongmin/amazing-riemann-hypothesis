# Rational function fields and Lüroth’s theorem

[Chapter 6, §6.3.1](06-stepanovs-method-and-multiplicity.md#631-hasseschmidt-higher-derivations-and-curve-function-fields) starts with the rational field $k(t)$, where substitution $t\mapsto t+T$ defines the Hasse–Schmidt operators, and then considers function fields of curves. What happens if we replace the coordinate $t$ by one or several rational functions of it? We will measure the field lost in such a substitution and prove that every intermediate field properly containing $k$ has a single rational coordinate. Throughout, $k$ is an arbitrary field and $t$ is an indeterminate.

## Two examples to keep in view

The two functions $t^2$ and $t^3$ have a particularly simple joint effect. Their quotient $t^3/t^2=t$ belongs to the field they generate, and both are in $k(t)$. Thus $k(t^2,t^3)=k(t)$ in every characteristic. With $\alpha=t^2$ and $\beta=t^3$, the inverse rational expressions are $t=\beta/\alpha$, $\alpha=(\beta/\alpha)^2$ and $\beta=(\beta/\alpha)^3$. The polynomial ring $k[t^2,t^3]$ itself has no term of degree one. Passing to its fraction field makes the quotient available.

Now let $u=t^2+t^{-2}=(t^4+1)/t^2$. The denominator has only the irreducible factor $t$, which does not divide the numerator since its constant coefficient is $1$. Clearing the denominator gives $t^4-ut^2+1=0$. The equation bounds the degree of $t$ over $k(u)$ by four. The irreducibility argument below proves that four is the exact degree, including in characteristic two. The parameter $v=t^2/(t^4+1)$ generates the same smaller field, since $uv=1$.

## Fractions, generated fields, and degree

The ring $k[t]$ is Euclidean by polynomial division. Its fraction field consists of expressions $f(t)/g(t)$ with $g\ne0$, with equality given by cross multiplication. For a nonzero fraction, cancel the polynomial gcd, then divide numerator and denominator by the leading coefficient of the denominator. This makes $f,g$ coprime and $g$ monic. If two coprime pairs give the same fraction, cross multiplication and coprimality imply that each denominator divides the other. They are therefore equal up to a nonzero scalar, and the numerator changes by the same scalar. The monic convention makes the pair unique.

For a nonconstant $u=f(t)/g(t)$, set
$$
d(u)=\max(\deg f,\deg g)
$$
using a coprime pair. Write $k(u)$ for the smallest subfield of $k(t)$ containing $k$ and $u$. Its elements are $A(u)/B(u)$ for $A,B\in k[Y]$ with $B(u)\ne0$, since these quotients form a field and belong to any field containing $k$ and $u$. For a finite extension $F/E$, the degree $[F:E]$ is the dimension of $F$ as an $E$-vector space.

We use two elementary polynomial facts in the proofs.

1. If $\xi$ is algebraic over a field $E$, let $m(Y)$ be the monic annihilating polynomial of least degree. Division by $m$ shows that the remainder of every annihilating polynomial also vanishes at $\xi$, hence is zero by minimality. Moreover, $m$ is irreducible because a factorization into positive-degree polynomials would give a smaller annihilator. Evaluation identifies $E[Y]/(m)$ with $E[\xi]$. The quotient is a field by the Euclidean algorithm, so $E[\xi]=E(\xi)$. The remainders give the basis $1,\xi,\ldots,\xi^{\deg m-1}$ and $[E(\xi):E]=\deg m$.
2. Let $R=k[Z]$ with fraction field $K=k(Z)$. A nonzero polynomial over $R$ is *primitive* if the gcd of its coefficients is a unit. Two primitive polynomials multiply to a primitive polynomial since reduction modulo each irreducible of $R$ gives a product of nonzero polynomials over a field. Every nonzero polynomial over $K$ is a scalar times a primitive one, by clearing denominators and dividing out the gcd. If a primitive product is multiplied by $a/b\in K$ with $\gcd(a,b)=1$ and the result lies in $R[Y]$, then $b$ divides every coefficient of the product, so $b$ is a unit. It follows that a primitive divisor in $R[Y]$ of a polynomial in $R[Y]$ descends from divisibility in $K[Y]$ to divisibility in $R[Y]$. It also follows that a factorization over $K$ with both factors of positive degree gives a factorization over $R$ with the same positive degrees, by absorbing the resulting scalar in $R$ into one primitive factor.

### The rational-function degree formula

**Lemma.** For $u=f(t)/g(t)\notin k$ with $f,g\in k[t]$ coprime and $g\ne0$, the element $u$ is transcendental over $k$. The monic minimal polynomial of $t$ over $k(u)$ is the monic normalization of $f(Y)-u g(Y)$, and
$$
[k(t):k(u)]=d(u)=\max(\deg f,\deg g).
$$

**Proof.** The polynomial $f(Y)-u g(Y)$ vanishes at $Y=t$. It is nonzero, since any nonzero coefficient of $g$ would force $u$ to be a ratio of two coefficients in $k$ if the polynomial vanished identically. Thus $t$ is algebraic over $k(u)$. If $u$ were algebraic over $k$, the two simple algebraic extensions would be finite and the tower law would make $t$ algebraic over $k$. Recall that the tower law follows by multiplying basis elements from the two stages to obtain a basis for the composite extension.

With $U$ an indeterminate, consider $f(Y)-Ug(Y)$ in $k[Y][U]$. It has degree one in $U$. In any factorization one factor has degree zero in $U$ and therefore divides both $f(Y)$ and $g(Y)$ in $k[Y]$. Coprimality makes this factor a unit. This proves irreducibility as a bivariate polynomial. Viewing it in $k[U][Y]$ and applying the factorization consequence of Gauss’s lemma above proves irreducibility in $k(U)[Y]$. Substituting $U\mapsto u$ is a field isomorphism $k(U)\to k(u)$ because $u$ is transcendental, so $f(Y)-u g(Y)$ remains irreducible over $k(u)$.

Put $d=\max(\deg f,\deg g)$ and write $f_d,g_d$ for the coefficients in degree $d$, including zero coefficients. The leading candidate $f_d-u g_d$ is nonzero. If $g_d=0$ then $f_d\ne0$, and if $g_d\ne0$ its vanishing would give $u=f_d/g_d\in k$. Thus the degree is $d$. Since $k(u)(t)=k(t)$, the power basis from the minimal polynomial gives the formula. $\square$

This degree counts the entire field extension, with multiplicity in inseparable examples. The signed difference $\deg f-\deg g$ instead describes the pole or zero at infinity. For $t^2+t^{-2}$ it is $2$, whereas the field degree is $4$.

### Lüroth’s theorem

**Theorem.** Let $k\subsetneq L\subseteq k(t)$. There is a nonconstant $u\in L$ with $L=k(u)$. In fact every nonconstant coefficient of the monic minimal polynomial of $t$ over $L$ generates $L$.

**Proof.** Choose $w\in L\setminus k$. The lemma makes $k(t)$ finite over $k(w)$, hence finite over $L$. Write $n=[k(t):L]$. From the tower law, every $a\in L\setminus k$ satisfies
$$
d(a)=[k(t):k(a)]=n[L:k(a)]\ge n.
$$
The problem is to produce an element with degree at most this lower bound.

Let $M(Y)=Y^n+\sum_{i=0}^{n-1}c_iY^i\in L[Y]$ be the minimal polynomial of $t$. Its degree is $n$ since $L(t)=k(t)$. At least one $c_i$ lies outside $k$, since otherwise $M(t)=0$ would contradict the transcendence of $t$ over $k$. Choose any such coefficient and set $u=c_i$. This choice puts $u$ in $L$ before any degrees are compared.

Clear the denominators of $M$ in $k[t]$, then divide out the common gcd of its polynomial coefficients. The result is a primitive polynomial
$$
P(t,Y)=p_n(t)M(Y)\in k[t,Y],
$$
where $p_n\ne0$ is its leading coefficient in $Y$. In particular, $\deg_Y P=n$. If $p_i$ is its coefficient of $Y^i$, then $u=p_i/p_n$. Write $u=f/g$ in coprime form. From $gp_i=fp_n$ we obtain $p_n=gh$ and $p_i=fh$ with $h\in k[t]$ nonzero. Consequently $\deg_t P$, the maximum degree of its coefficients in $t$, is at least $d(u)$. This bound uses both the numerator and the denominator of the chosen coefficient.

Over $L$, the polynomial $f(Y)-u g(Y)$ vanishes at $t$, so $M$ divides it. After multiplying by $g(t)$, it follows that $P$ divides
$$
H(t,Y)=g(t)f(Y)-f(t)g(Y)
$$
in $k(t)[Y]$. Primitivity of $P$ descends the quotient to $k[t,Y]$. Write $H=P Q$ there. Since $f(Y)-u g(Y)\ne0$, the polynomial $H$ is nonzero. Its $t$-degree is at most $d(u)$. Degrees of nonzero products add in $k[Y][t]$, so
$$
d(u)\ge \deg_t H=\deg_t P+\deg_t Q\ge d(u)+\deg_t Q.
$$
Therefore $Q\in k[Y]$ and $\deg_t H=d(u)$. The degree comparison has eliminated every positive $t$-degree from the quotient.

We now eliminate positive $Y$-degree. If $Q$ were nonconstant, choose a root $b$ in an algebraic extension of $k$, for instance by adjoining a root of an irreducible factor of $Q$. Evaluation of $H=P Q$ at $Y=b$ gives the identity $g(t)f(b)=f(t)g(b)$. The Bézout identity for $f,g$ shows that $f(b),g(b)$ cannot both vanish. If $g(b)=0$, the displayed identity and $g(t)\ne0$ force $f(b)=0$. Hence $g(b)\ne0$ and the identity makes $f(t)/g(t)$ constant over the extension. Comparing any coefficient where $g$ is nonzero shows that this constant lies in $k$, contradicting $u\notin k$. Thus $Q\in k^\times$.

Exchanging $t$ and $Y$ multiplies $H$ by $-1$, so $\deg_Y H=\deg_t H=d(u)$, also in characteristic two. Since $Q$ is a nonzero scalar, $\deg_Y H=\deg_Y P=n$. Thus $d(u)=n$, the lower bound for every nonconstant element of $L$. The tower formula now reads $n=n[L:k(u)]$. Since $n>0$, $[L:k(u)]=1$ and $L=k(u)$. $\square$

For a concrete check of the coefficient choice, take $L=k(t^2+t^{-2})$. The proof of the degree lemma makes $Y^4-uY^2+1$ the minimal polynomial. Its coefficient $-u$ gives a generator in all characteristics. The primitive polynomial is $t^2Y^4-(t^4+1)Y^2+t^2$. Its three coefficients have gcd one and its degree in each variable is $4$. Here the proof’s cross-difference is exactly this polynomial when formed from $u$.

## Composition, intermediate fields, and a worked tower

Evaluation gives a $k$-isomorphism $k(Y)\to k(v)$ for any nonconstant $v\in k(t)$. Every inclusion $k(u)\subseteq k(v)\subseteq k(t)$ of such fields therefore comes from a unique $R(Y)\in k(Y)$ with $u=R(v)$. In the other direction this composition implies the inclusion. For the degrees the same substitution transports $k(R(Y))\subseteq k(Y)$ to $k(u)\subseteq k(v)$, so
$$
[k(v):k(u)]=d(R),\qquad d(R(v))=d(R)d(v).
$$
This is a degree formula for the reduced composite, even if an expression obtained by substitution has factors to cancel. By Lüroth, every intermediate field between $k(u)$ and $k(t)$ gives such a decomposition, allowing identity stages. Strict inclusion on either stage corresponds to degree greater than one for its map.

Two nonconstant elements $u,v$ generate the same field exactly when one is a fractional linear function of the other over $k$. Indeed, if $k(u)=k(v)$ and $u=R(v)$, the relative degree is one, so the reduced numerator and denominator of $R$ have degrees at most one. Writing $R(Y)=(aY+b)/(cY+d)$, nonconstancy means $ad-bc\ne0$. Conversely that determinant gives the inverse $Y=(dR-b)/(a-cR)$, proving field equality.

For the example $u=t^2+t^{-2}$, take $s=t^2$ and $R(Y)=(Y^2+1)/Y$. Both maps in $u=R(s)$ have degree two, and the tower is
$$
k(u)\subsetneq k(s)\subsetneq k(t),\qquad
[k(s):k(u)]=2,\quad [k(t):k(s)]=2.
$$
The two monic relations for the stages are $s^2-us+1=0$ and $t^2-s=0$. An alternate generator of the bottom field is $1/(u+1)=t^2/(t^4+t^2+1)$, with inverse expression $u=(1/(u+1))^{-1}-1$. The denominator has constant term $1$, and the reduced maximum degree is again $4$. The generators $u$, $1/u$, and $1/(u+1)$ are distinct, including over the prime field of characteristic two.

## Positive characteristic and the Hasse–Schmidt boundary

Suppose $\operatorname{char} k=p>0$. For $s=t^p$, the degree lemma gives $[k(t):k(s)]=p$ and minimal polynomial $Y^p-s$. Over an algebraic closure of $k(t)$ this polynomial is $(Y-t)^p$. The extension is purely inseparable, meaning here that the $p$th power of every element of $k(t)$ lies in $k(s)$. Indeed raising $f(t)/g(t)$ to the $p$th power raises the coefficients to the $p$th power and replaces $t$ by $t^p$. This works over imperfect $k$ as well. The actual image of the Frobenius map is $k^p(t^p)$, where $k^p=\{a^p:a\in k\}$, while the intermediate field under discussion contains all of $k$. The two are equal when $k$ is perfect.

The degree lemma and Lüroth’s proof use polynomial irreducibility, divisibility, and finite dimension. They apply when the irreducible polynomial has repeated roots in a splitting field. In the worked tower for $t^2+t^{-2}$, the polynomial for $s$ has derivative $2Y-u$, which is relatively prime to $Y^2-uY+1$ by irreducibility and its lower degree. In characteristic two this derivative is the nonzero constant $-u$, while $Y^2-s$ for the upper stage has derivative zero. In odd characteristic both stages are separable. The total degree stays four in either case.

On $k(t)$, the rule $t\mapsto t+T$ gives a map to $k(t)[[T]]$ because $g(t+T)$ has the invertible constant term $g(t)$ for every nonzero $g$. In characteristic $p$ it sends $t^p$ to $t^p+T^p$. The first Hasse–Schmidt coefficient on $t^p$ is zero and the coefficient of $T^p$ is $1$. This also explains why the separability hypothesis in the mother section’s *extension* of the substitution matters. If one starts with the rule $s\mapsto s+T$ on $k(s)$ and tries to extend it to $k(t)$ in $k(t)[[T]]$, the image of $t$ would have $p$th power $t^p+T$. The $p$th power of a formal series in characteristic $p$ has exponents divisible by $p$, so this is impossible.

## Where the calculation enters the book

For an integral curve over $k$ with a chosen function $x$ transcendental over $k$, the rational subfield $k(x)$ provides a base over which its function field is finite. In fact the curve function field has transcendence degree one and is finitely generated over $k$, so its remaining generators are algebraic over $k(x)$ and give a finite tower. Lüroth applies in the opposite inclusion, to a field already embedded in a one-variable rational field over $k$. Thus it gives a rational coordinate for an intermediate field in that setting. The general curve discussion in §6.3.1 still uses its own hypotheses on the curve, local parameter and separable extension. This chapter supplies algebra for the classical P7 warm-up. The arithmetic P7 chain uses the separate numerical and arithmetic data in §6.3.2, and its RH inputs are outside the conclusions here. The corresponding Masullo comparison remains in the mother chapter’s counterpart discussion.

The classical proofs above are our exposition [Expository]. The fixed Mathlib has full proofs of both results. Its degree lemma uses the reduced numerator and monic denominator, and its Lüroth proof chooses a nonconstant coefficient and uses exactly the two degrees of the primitive bivariate polynomial [Lean, read]. In the pinned Alpöge–Claude archive the degree lemma is used to compute degrees on the rational $x$-coordinate subfield of a Weierstrass curve. The curve function field itself is quadratic over that subfield in the cited computations. Here is the calculation in the isogeny application. Write $K$ for the source curve function field, $M$ for the image under pullback of the target curve function field, $x$ for the source first coordinate, and $r(x)$ for the pullback of the target first coordinate. The two towers from $k(r(x))$ to $K$ give
$$
[K:k(r(x))]=[K:k(x)] [k(x):k(r(x))]=2d(r)
          =[K:M][M:k(r(x))]=2[K:M].
$$
The two factors of two come from the two Weierstrass quadratic presentations. This yields the curve degree $[K:M]=d(r)$ and makes preservation under base change a reduced-polynomial calculation. The other direct applications compute the degree of multiplication by an integer and the $p$th-power coordinate step [Lean, read].

A direct archive call to the full Lüroth theorem was not located. [Pin, declarations, consumers, and classical references](../sources/SOURCES.md#ch06-luroth-sources)
