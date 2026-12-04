# Lagrange–Bürmann inversion of formal power series

## Motivation

A power-series equation can make the unknown appear inside a nonlinear expression. If $w=t\phi(w)$, its degree-$n$ coefficient can be computed from the earlier coefficients. Lagrange–Bürmann inversion answers a different computational question. It extracts the degree-$n$ coefficient of $F(w)$ directly from $\phi$ and $F$.

The [Chapter 6 introduction](06-stepanovs-method-and-multiplicity.md) leads to [Weierstrass division on the closed disc](WEIERSTRASS_DIVISION_AND_PREPARATION_ON_THE_CLOSED_DISC_TEXTBOOK_EN.md), where coefficient decay and a Gauss norm control division. Here each target coefficient involves only finitely many ring operations. The same formula also applies to the Taylor coefficients of a holomorphic inverse when an analytic germ is available.

## Two equations to try

For $\phi(u)=(1+u)^2$, the equation is $w=t+2tw+tw^2$. Its first three coefficients are $1,2,5$. Adding $1$ to $w$ gives the usual Catalan generating series. For $\phi(u)=\exp(u)$, the first three coefficients are $1,1,3/2$. In either case one can square the resulting series. The theorem will let us extract coefficients of that square without first finding the coefficients of $w$.

## Coefficients, truncation, and substitution

**Definitions.** Write $K[[u]]$ for arrays $\sum_{j\ge0}f_j u^j$ with $f_j\in K$, and $[u^j]f=f_j$. Addition is coefficientwise and multiplication is the finite convolution $[u^n](fg)=\sum_{i=0}^n f_i g_{n-i}$. The ideal $(u^N)$ consists of arrays with their first $N$ coefficients zero. Write $T_N f=\sum_{j=0}^{N-1}f_j u^j$. Reduction modulo $(u^N)$ represents each class by this unique polynomial of degrees below $N$, with products truncated again after ordinary multiplication. The pinned Mathlib declarations `PowerSeries.coeff_mk`, `coeff_mul` and `coeff_trunc` implement the corresponding array, convolution and truncation rules. **[Lean, read]** [Source map](../sources/SOURCES.md#ch06-lagrange-burmann-sources)

**Lemma 1 (substitution and its finite degree bound) [Expository].** If $b\in tK[[t]]$, substitution of $b$ for $u$ defines a $K$-algebra map $K[[u]]\to K[[t]]$ with
$$
[t^n]F(b)=\sum_{j=0}^n f_j[t^n]b^j,\qquad [t^0]F(b)=f_0.
$$
Its value through degree $n$ depends only on $T_{n+1}F$ and $T_{n+1}b$. These substitutions associate when the inner series have zero constant term.

**Proof.** Because $b^j\in(t^j)$, in $K[t]/(t^{n+1})$ the element represented by $b$ is nilpotent and is killed by the $(n+1)$st power. Evaluating polynomials at it therefore factors through $K[u]/(u^{n+1})$. This gives the displayed finite sum. The maps for successive cutoffs agree after reduction since all send $u$ to the same compatible truncations of $b$. The coefficients define one array. The ring laws follow at every cutoff from polynomial evaluation, and the constant follows at cutoff one. If $c$ is another zero-constant series in a third variable, both ways of evaluating the nested substitution at each cutoff send $u$ to the truncation of $b(c)$. The two resulting arrays agree in every degree. $\square$

For this specialization `PowerSeries.HasSubst` says the constant coefficient is zero. The pinned hypothesis permits a nilpotent constant coefficient over more general coefficient rings. The formal operation reads `F.subst b` for $F(b)$. Its coefficient rule is a finite-support sum and its associativity is inherited from the substitution algebra homomorphism. **[Lean, read]** [Source map](../sources/SOURCES.md#ch06-lagrange-burmann-sources)

## The fixed point and the inverse coordinate

**Lemma 2 (triangular recursion) [Expository].** Over any field, for any $\phi=\sum_{j\ge0}\phi_j u^j$, there is a unique $w\in tK[[t]]$ with $w=t\phi(w)$.

**Proof.** Put $w=\sum_{i\ge1}a_i t^i$. Comparing degree $n\ge1$ gives
$$
a_n=\sum_{j=0}^{n-1}\phi_j
\sum_{\substack{i_1+\cdots+i_j=n-1\\ i_1,\ldots,i_j\ge1}}
a_{i_1}\cdots a_{i_j}.
$$
For $j=0$ the inner sum is $1$ at $n=1$ and $0$ otherwise, by the empty tuple convention. Every index in a nonempty tuple is at most $n-1$, and there are finitely many such tuples. The formula defines $a_1=\phi_0$ and then every $a_n$ in order. Lemma 1 and convolution give the equation at every positive degree, and its two constant coefficients are zero. A second solution has the same $a_1$ and recursively the same $a_n$. $\square$

Suppose now $\phi_0\ne0$. The [formal unit theorem](11-formal-series-unit-inverse.md) gives a multiplicative inverse for $\phi$. In one variable its coefficients $c_n$ satisfy $\phi_0 c_0=1$ and $\phi_0 c_n=-\sum_{j=1}^n\phi_j c_{n-j}$ for $n\ge1$, by isolating the constant factor in the convolution. Thus the inverse coordinate $g(u)=u/\phi(u)$ has $g(0)=0$ and $[u]g=\phi_0^{-1}$. Evaluating the product $\phi\phi^{-1}=1$ at $w$ gives $g(w)=t$.

For completeness the other composite follows by one cancellation. If $A,B$ have zero constant and $A-B$ first differs from zero in degree $d$, then for $j\ge2$,
$$
A^j-B^j=(A-B)\sum_{i=0}^{j-1} A^{j-1-i}B^i\in(u^{d+1}).
$$
Hence $[u^d](g(A)-g(B))=\phi_0^{-1}[u^d](A-B)\ne0$. Apply this injectivity to $A=w(g(u))$ and $B=u$. By Lemma 1, $g(w(g(u)))=(g(w(t)))(g(u))=g(u)$. It follows that $w(g(u))=u$.

**[Lean, read]** The pinned `PowerSeries.substInvFun` treats a general input $P$ with unit linear coefficient. It chooses the constant and linear coefficients first, then subtracts the current degree error divided by the linear coefficient of $P$. The proof that the full series composes to $X$ compares it with the corresponding truncation modulo a power of $X$. The other composition follows by constructing a right inverse a second time and applying associativity. A2 uses these identities on the integral rescaled logarithm in `LogarithmEquivalence.logRescale`, maps them to the fraction field, and uses the left composition in the reduction modulo $p$. This is a use of inverse existence and its identities. [Chapter 8 context](08-divisibility-at-inert-primes.md#8431-control-class-change-and-the-existence-and-uniqueness-of-the-rescaled-logarithm) · [Declarations and calls](../sources/SOURCES.md#ch06-lagrange-burmann-sources)

## Formal residues and change of variable

Let $K((u))$ be the Laurent series with an integer lower bound on their exponents. For any fixed degree the product again has only finitely many contributing pairs, because both factors have lower bounds. Define
$$
\operatorname{Res}_u H(u)\,du=[u^{-1}]H(u),\qquad
\left(\sum_j h_j u^j\right)'=\sum_j j h_j u^{j-1}.
$$
The symbol $du$ labels the variable of the residue. The coefficient of $u^{-1}$ in any derivative is zero because the coefficient comes from the derivative of the constant term. The product rule follows at each degree by using $i+j$ as the sum of the two multipliers $i$ and $j$ in the product convolution. For an invertible Laurent series $g$, differentiating $g g^{-1}=1$ then gives $(g^{-1})'=-g^{-2}g'$. The product rule and this identity give $(g^m)'=m g^{m-1}g'$ for every integer $m$.

**Lemma 3 (formal change of variable) [Expository].** If $K$ has characteristic zero and $g=uA(u)$ with $A(0)\ne0$, then
$$
\operatorname{Res}_t H(t)\,dt
=\operatorname{Res}_u H(g(u))g'(u)\,du
\quad\text{for }H\in K((t)).
$$

**Proof.** The series $A$ is a unit, so $g^j=u^j A^j$ is defined also for negative $j$. Each such power starts in degree $j$. Thus if $H$ starts in degree $L$, the sum $\sum_{j\ge L}h_j g^j$ starts in degree at least $L$, and the coefficient in degree $d$ uses only $L\le j\le d$. Multiplication by $g'\in K[[u]]$ still leaves only $L\le j\le -1$ relevant to the residue. We may compute it on those monomials.

For $j\ne-1$, $g^jg'=(g^{j+1})'/(j+1)$, so its residue is zero. For $j=-1$ the product rule on $uA$ gives
$$
g^{-1}g'=\frac1u+\frac{A'}{A}.
$$
The second term has only nonnegative powers, so the residue is $1$. This agrees with the residue of $t^j\,dt$ in each case. $\square$ [Gessel, §4.1, pp. 22–23](https://arxiv.org/abs/1609.05988v1)

## The Lagrange–Bürmann coefficient theorem

**Theorem [Expository].** Let $K$ be a characteristic-zero field, $\phi\in K[[u]]$ with $\phi(0)\ne0$, and $w\in tK[[t]]$ the unique solution of $w=t\phi(w)$. For every $F\in K[[u]]$ and $n\ge1$,
$$
[t^n]F(w(t))=\frac1n [u^{n-1}] F'(u)\phi(u)^n.
$$
For $n=0$ the coefficient is $F(0)$.

**Proof.** Apply Lemma 3 to $H(t)=t^{-n-1}F(w(t))$ with $g=u/\phi(u)$. In composing $H$ with $g$, the factor $t^{-n-1}$ becomes $g^{-n-1}$: this follows by substituting each monomial of $F(w(t))$, shifting its power of $g$ by $-n-1$, and using the finite degree bound. The other factor becomes $F(u)$ by Lemma 1 and $w(g(u))=u$. Thus
$$
[t^n]F(w(t))=\operatorname{Res}_u F(u)g(u)^{-n-1}g'(u)\,du.
$$
Taking the residue of the derivative of $F g^{-n}$ gives
$$
0=\operatorname{Res}_u F'(u)g(u)^{-n}\,du
    -n\operatorname{Res}_u F(u)g(u)^{-n-1}g'(u)\,du.
$$
Divide by $n$ and use $g^{-n}=u^{-n}\phi(u)^n$ to get the formula. The constant follows directly from Lemma 1. $\square$ [Gessel, Theorem 2.1.1, equation (2.1.1), p. 2](https://arxiv.org/abs/1609.05988v1)

In particular, for $F(u)=u^k$ with $k\ge1$, the answer is $\frac{k}{n}[u^{n-k}]\phi(u)^n$. A negative index of a power series denotes zero. This agrees with the degree bound $w^k\in(t^k)$.

## Worked coefficients and substitution checks

### The Catalan equation

For $\phi(u)=(1+u)^2$ and $F(u)=u$, the binomial theorem gives, for $n\ge1$,
$$
[t^n]w=\frac1n\binom{2n}{n-1}
=\frac{(2n)!}{(n+1)!\,n!}
=\frac1{n+1}\binom{2n}{n}.
$$
The coefficients in degrees $1,\ldots,5$ are $1,2,5,14,42$. With $a_0=0$, substitution into $w=t(1+2w+w^2)$ gives the check
$$
a_1=1,\quad a_2=2,\quad a_3=2\cdot2+1,\quad
a_4=2\cdot5+2\cdot2,\quad a_5=2\cdot14+2\cdot5+2^2.
$$
Equivalently $C=1+w$ satisfies $C=1+tC^2$, so $[t^n]C=[t^n]w$ for $n\ge1$ and $[t^0]C=1$. [Gessel, §2.3, pp. 5–6](https://arxiv.org/abs/1609.05988v1)

With $F(u)=u^2$, the formula instead gives
$$
[t^n]w^2=\frac2n\binom{2n}{n-2}\quad(n\ge2).
$$
In degrees $2,3,4,5$ the values are respectively $1,\frac23\cdot6=4,\frac24\cdot28=14,\frac25\cdot120=48$. Squaring the same $w$ gives $1^2$, $2\cdot1\cdot2$, $2\cdot1\cdot5+2^2$, and $2\cdot1\cdot14+2\cdot2\cdot5$, which agree. The constant and linear coefficients are both zero.

### The exponential equation

Define $\exp(u)=\sum_{j\ge0}u^j/j!$ formally. For scalars $a,b$, the coefficient in $\exp(au)\exp(bu)$ is $\sum_{j=0}^m a^j b^{m-j}/(j!(m-j)!)=(a+b)^m/m!$ in degree $m$, by the binomial theorem. Therefore $\exp(u)^n=\exp(nu)$ for each positive integer $n$. With $F(u)=u$ this gives $[t^n]w=n^{n-1}/n!$, in particular
$$
w\equiv t+t^2+\frac32t^3+\frac83t^4+\frac{125}{24}t^5\pmod{t^6}.
$$
Indeed the five coefficient evaluations are $1$, $2/2!$, $3^2/3!$, $4^3/4!$, and $5^4/5!$. To check the equation, truncate $\exp(w)$ through degree four. With the displayed $w$, the terms $1,w,w^2/2,w^3/6,w^4/24$ give, in order of target degree,
$$
\begin{aligned}
[t^0]\exp(w)&=1,\\
[t^1]\exp(w)&=1,\\
[t^2]\exp(w)&=1+1/2=3/2,\\
[t^3]\exp(w)&=3/2+2/2+1/6=8/3,\\
[t^4]\exp(w)&=8/3+(2\cdot3/2+1)/2+3/6+1/24=125/24 .
\end{aligned}
$$
Multiplication by $t$ returns exactly the five coefficients. [Gessel, §3.2, p. 11](https://arxiv.org/abs/1609.05988v1)

For $F(u)=u^2$, the answer is $2n^{n-3}/(n-2)!$ for $n\ge2$, equivalently $(2/n)n^{n-2}/(n-2)!$. The first values are $1,2,4,25/3$ in degrees $2$ to $5$. Direct convolution gives the same values $1$, $2\cdot1$, $2\cdot(3/2)+1^2$, and $2\cdot(8/3)+2\cdot1\cdot(3/2)$.

## Hypotheses and analytic interpretation

**Positive characteristic.** Lemma 2 is division-free and still holds in characteristic $p$. For example, over $\mathbb F_p$ take $\phi(u)=1+u$. The recurrence gives $w=t/(1-t)=\sum_{m\ge1}t^m$, and $g=u/(1+u)$ is its compositional inverse. With $F(u)=u$ and $n=p$, the actual coefficient is $1$ while $[u^{p-1}](1+u)^p=0$ by the binomial theorem in $\mathbb F_p$. Division by $n$ has no meaning there. With the same $w$ and $F(u)=u^p$, the derivative is zero but $[t^p]w^p=1$.


For a fixed positive $n$, the identity with $n$ moved to the left is valid in every characteristic. By Lemmas 1–2 both sides of
$n[t^n]F(w)=[u^{n-1}]F'\phi^n$ are integer polynomials in $\phi_0,\ldots,\phi_{n-1},f_0,\ldots,f_n$. Give these coefficients independent indeterminate values. In the fraction field of the resulting polynomial ring over $\mathbb Z$, the characteristic-zero theorem applies and $\phi_0$ is nonzero. Both expressions belong to the polynomial ring, which embeds into its fraction field. Therefore the equality specializes to any field, and division recovers the coefficient precisely when $n$ is invertible in that field. The examples at $n=p$ show the loss of coefficient information when $n=0$ in the field.

The unit linear coefficient is the premise for inverting a prescribed $g$ by degrees. For $g(u)=u^p$ over $\mathbb F_p$ and any $b\in t\mathbb F_p[[t]]$, $g(b)=b^p\in(t^p)$, so the degree-one equation would read $0=1$. In the fixed-point problem, dropping $\phi_0\ne0$ gives the unique solution $w=0$ by the same recursion and leaves no coordinate $u/\phi(u)$ with unit linear coefficient. The zero constant of the inner series is also essential for arbitrary outer series over a field. For instance the putative substitution of $1$ into $\sum_{j\ge0}u^j$ would ask for an infinite sum of $1$ in the constant coefficient.

**Analytic germs.** Over $\mathbb C$, suppose $\phi$ is the Taylor series of a holomorphic germ at $0$ with $\phi(0)\ne0$. On a small disk $\phi$ is nonvanishing and $g(u)=u/\phi(u)$ is holomorphic with $g'(0)=1/\phi(0)$. The existing holomorphic local inverse theorem gives a holomorphic germ $W$, with $W(0)=0$, such that $g(W(t))=t$. Shrink the neighborhoods so $W$ lands where $\phi$ is nonvanishing. Then $W=t\phi(W)$. The Taylor series of a composite of these germs uses the same finite coefficient formula as Lemma 1. In degree at most $n$, the Taylor remainder of the outer germ is a multiple of $u^{n+1}$ and, after substitution, a multiple of $t^{n+1}$. Formal uniqueness identifies the Taylor series of $W$ with $w$. In particular $w$ converges on some disk of positive radius. If $F$ is also holomorphic near $0$, shrink again so $W$ lands in its domain and the theorem computes the Taylor coefficients of $F(W(t))$. For an arbitrary formal $F$ the assertion remains a formal coefficient identity. For example, $\phi=1$ gives the entire inverse $w=t$, but $F(u)=\sum_{j\ge0}j!u^j$ gives $F(w)$ of radius zero by the ratio test. [Holomorphic local coordinate](HOLOMORPHIC_SCALAR_RAMIFICATION_NORMAL_FORM_TEXTBOOK_EN.md) · [Existing inverse-series radius proof](12-galois-representations-and-local-langlands.md#a-positive-radius-for-the-inverse-series)

The complete residue and coefficient theorem here is a classical proof **[Expository]**. The fixed source search located coefficient, truncation, unit, substitution, and compositional inverse bodies and their consumers. A declaration or A2 call for the full Lagrange–Bürmann coefficient theorem was not located. [Declaration and source map](../sources/SOURCES.md#ch06-lagrange-burmann-sources)
