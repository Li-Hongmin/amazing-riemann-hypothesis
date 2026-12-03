# 18.3.44 The fraction field of a DVR by inverting one element

<a id="ch18-dvr-fraction-field-away"></a>

## Motivation

Let $V$ be the discrete valuation ring in the original construction, with irreducible uniformizer $\varpi$, and let $K=\operatorname{Frac}(V)$ be its fraction field. The map used to take the generic fiber is the original inclusion $i:V\to K$. The general principal-open theorem applies to $V[1/\varpi]$. To use it for this particular $K$, we need the comparison over $V$. Every nonzero denominator of $K$ is a unit times a power of $\varpi$. The power becomes the new denominator, and the inverse of the unit goes into the numerator in $V$. The calculation also explains why different representatives and different uniformizers give the same map on the original scalars. The valuation-ring case of the field description already appears in §6.4.40. Here we follow the three localization fields and the canonical map on the fraction-ring model used in A2. [Valuation-ring case](06-stepanovs-method-and-multiplicity.md#discrete-valuation-ring-production) · [Fixed declarations](../sources/SOURCES.md#ch18-dvr-fraction-field-away-sources)

## Two calculations [Expository]

**The integers localized at $p$.** Let $p$ be any rational prime. Take $V=\mathbb Z_{(p)}=\{a/b\in\mathbb Q:p\nmid b\}$ with its given inclusion into $K=\mathbb Q$. Every rational is a quotient of integers in $V$, so this is the fraction field for that inclusion. Reduction of $a/b$ modulo $p$ uses the inverse of $b$ modulo $p$. Its kernel is $pV$, and the fractions outside that kernel have inverse $b/a$ in $V$. The localization is a PID since each ideal is the extension of its contraction to $\mathbb Z$, so this nonfield local PID is a DVR. Use $\varpi=p$ and $\varpi'=(1+2p)p$. Put $u=1+p$ and $w=1+2p$. Both are nonidentity units of $V$, with inverses $1/(1+p)$ and $1/(1+2p)$ in the original ring.

Use the original $K$-fraction $z=1/(up^2)$, with numerator $1\in V$ and denominator $up^2\in V$. It satisfies $zi(up^2)=1$ and $zi(p^2)=i(1/(1+p))$. Its inverse image under the canonical comparison is the fraction with numerator $1/(1+p)\in V$ and power denominator $p^2$. The forward comparison sends it to $(1/(1+p))/p^2=z$. For example $p/(up^3)$ is the same original $K$-fraction and produces the same away class, since
$$
\frac{1}{1+p}\,p^3=\frac{p}{1+p}\,p^2\qquad\text{in } V.
$$
With $\varpi'$ the same denominator is $up^2=(u/w^2)(\varpi')^2$. The unit $u/w^2$ has inverse $(1+2p)^2/(1+p)\in V$. The two directions of the comparison now send
$$
z\longleftrightarrow
\frac{(1+2p)^2/(1+p)}{(\varpi')^2}.
$$
Indeed the forward image cancels $(1+2p)^2$ in the original $K$. The canonical change of uniformizer sends the $p^2$ representative to this $({\varpi'})^2$ representative by multiplying its numerator by $w^2$. The inverse change multiplies that numerator by $1/(1+2p)^2$. Exponent zero leaves $a/b$ as the original scalar $(a/b)/1$ in both rings.

**Polynomials localized at $t$.** Let $k$ be any field. Take $V=k[t]_{(t)}=\{f/g\in k(t):g(0)\ne0\}$ with its given inclusion into $K=k(t)$. Quotients of polynomials already exhaust $K$. Evaluation at zero has kernel $tV$, and a fraction $f/g$ with $f(0)\ne0$ has inverse $g/f$ in $V$. As above the localization of the PID $k[t]$ is a local PID and $t$ generates its nonzero maximal ideal. Use $\varpi=t$, $\varpi'=wt$ with $w=1+t+t^2$, and $u=1+t$. Their unit denominators are visible in the original ring: $u^{-1}=1/(1+t)$ and $w^{-1}=1/(1+t+t^2)$ both have denominators of constant term $1$.

For $z=(1-t)/(ut^3)$ in $K$, multiplication by $i(ut^3)$ gives $i(1-t)$ and multiplication by $i(t^3)$ gives $i((1-t)/(1+t))$. The comparison in the two directions gives
$$
z\longleftrightarrow\frac{(1-t)/(1+t)}{t^3}.
$$
Using the alternative $K$-fraction $w(1-t)/(wut^3)$ yields the same away numerator because $(wu)^{-1}=1/((1+t+t^2)(1+t))$ in $V$, and $w(1-t)(wu)^{-1}=(1-t)/(1+t)$. In the new coordinate the denominator is $ut^3=(u/w^3)(\varpi')^3$, with inverse unit $w^3/u\in V$. Thus the two directions give
$$
z\longleftrightarrow
\frac{(1-t)(1+t+t^2)^3/(1+t)}{(\varpi')^3}.
$$
Its image is $(1-t)/((1+t)t^3)$ after cancelling $w^3$ in $K$. The change between away rings multiplies the first numerator by $w^3$, and its inverse multiplies by $1/w^3$. An original scalar $f/g$ is again fixed with exponent zero.

These examples use noncomplete DVRs with their respective adic topologies. For $\mathbb Z_{(p)}$, compatible residues of sums $\sum_{j<N}\epsilon_jp^j$ with digits $\epsilon_j\in\{0,1\}$ give Cauchy sequences with uncountably many distinct residue systems. The first differing digit distinguishes two systems modulo its next power of $p$. The ring itself is countable, so some sequences have no limit in it. For $k[t]_{(t)}$, the partial sums of $\sum_{j\ge2}t^{j!}$ are $t$-adically Cauchy. If they converged to $f/g$ with $g(0)\ne0$, the coefficients of $g\sum_{j\ge2}t^{j!}$ would equal those of $f$ by reduction modulo every power of $t$. At sufficiently large $j!$, consecutive gaps exceed $\deg g$, so the coefficient there equals $g(0)\ne0$, contrary to $f$ being a polynomial.

## The away model on the same ring map

**Definition.** For a commutative ring $V$ with identity, an element $\varpi$, and a $V$-algebra $B$ with structure map $i_B$, write $S_\varpi=\{\varpi^n:n\in\mathbb N\}$, including $1=\varpi^0$. An *away model* for $\varpi$ is the given $B$ with the following properties.

1. For every $s\in S_\varpi$, $i_B(s)$ is a unit.
2. For every $z\in B$ there are $a\in V$, $s\in S_\varpi$ with $z i_B(s)=i_B(a)$.
3. For all $a,b\in V$ with $i_B(a)=i_B(b)$ there is $c\in S_\varpi$ with $ca=cb$ in $V$.

These are the three fields of $\operatorname{IsLocalization.Away}(\varpi,B)$. The quotient model $A_\varpi=V[1/\varpi]$ has representatives $[a,\varpi^n]$ and structure map $j_\varpi(a)=[a,1]$. Two pairs $(a,s),(b,t)$ are equivalent if $c at=c bs$ for some $c\in S_\varpi$. In a domain with $\varpi\ne0$ this is equivalent to $at=bs$. In that case the same cross-product test holds for the fraction field with any nonzero denominators. In particular $i(a)=a/1$ is injective, and for each $z\in K$ a fraction $x/y$ with $y\ne0$ satisfies $zi(y)=i(x)$. This last equation is the orientation of the fixed library's <code>IsLocalization.surj</code>. [Fraction construction](12-galois-representations-and-local-langlands.md#how-localization-fractions-determine-the-extension-map) · [Fixed statements and bodies](../sources/SOURCES.md#ch18-dvr-fraction-field-away-sources)

**Lemma 18.3.44A (the three fields on the original fraction field) [Lean, read].** Let $V$ be a commutative domain and a DVR, with $\varpi\in V$ irreducible. On the original $V$-algebra $K=\operatorname{Frac}(V)$, the three away fields hold for $S_\varpi$.

*Proof.* Irreducibility gives $\varpi\ne0$, so $\varpi^n\ne0$ for every $n\ge0$. By injectivity $i(\varpi^n)\ne0$ and its inverse in $K$ is $1/\varpi^n$. This supplies the unit field, including $n=0$.

For any $z\in K$, let $x,y\in V$ with $y\ne0$ be a witness from the fraction-field presentation, so the equation is $zi(y)=i(x)$. Use the DVR normal form $y=u\varpi^n$ for $u\in V^\times$, $n\ge0$. Here and below $u$ and $u^{-1}$ in expressions in $V$ are the underlying ring elements of the unit and its inverse. Write $d=i(\varpi^n)$. Applying $i$ to $uu^{-1}=1$ gives $i(u)i(u^{-1})=i(uu^{-1})=i(1)=1$. The input equation becomes $zi(u)d=i(x)$. The required output equation, with the same orientation, is
$$
\begin{aligned}
z d
 &= z\bigl(i(u)i(u^{-1})\bigr)d \\
 &= \bigl(zi(u)d\bigr)i(u^{-1}) \\
 &= i(x)i(u^{-1}) \\
 &= i(xu^{-1}).
\end{aligned}
$$
In the middle step commutativity lets the inverse pass across $d$. In the Lean rewrite the equation $zi(u)d=i(x)$ is used backwards on $i(x)$ after expanding $i(xu^{-1})$. Both readings give the witness $(xu^{-1},\varpi^n)$ with numerator in the original $V$. The argument works for $z=0$ and for unit denominators, in which case $n=0$.

Finally $i(a)=i(b)$ implies $a=b$ by injectivity, so the original-ring witness is $c=\varpi^0=1$, with $1a=1b$. This proves the third field. In particular equality of two power fractions in $K$ can be cleared by multiplying by $i(\varpi^{n+m})$, and injectivity gives $a\varpi^m=b\varpi^n$ in $V$, again with witness $1$. The normal form of the original denominator is the DVR input. [Chapter 15 normal form](15-two-proofs-side-by-side.md#154313-the-canonical-discrete-value-group-of-a-local-field) · [A2 and Mathlib declarations](../sources/SOURCES.md#ch18-dvr-fraction-field-away-sources)

## The canonical comparison and both inverses

**Theorem 18.3.44B.** Under the hypotheses of Lemma 18.3.44A the canonical $V$-algebra isomorphism $E_\varpi:A_\varpi\to K$ and its inverse $F_\varpi$ are
$$
E_\varpi([a,\varpi^n])=i(a)i(\varpi^n)^{-1}=a/\varpi^n,
\qquad
F_\varpi(x/y)=[xu^{-1},\varpi^n]\quad\text{if }y=u\varpi^n\ne0.
$$
The forward comparison is the unique $V$-algebra map $A_\varpi\to K$. The inverse formula uses an arbitrary representative of the given element of $K$. [Fixed comparison and representative laws](../sources/SOURCES.md#ch18-dvr-fraction-field-away-sources)

*Proof.* The forward formula is well defined by the cross-product test and invertibility of the image denominators. It preserves addition because
$$
\bigl(i(a)i(s)^{-1}+i(b)i(t)^{-1}\bigr)i(st)=i(at+bs),
$$
which is precisely the cleared equation for the image of $[at+bs,st]$. The product has numerator $ab$ and denominator $st$ by multiplicativity of $i$. The class $[1,1]$ maps to $1$, and $E_\varpi(j_\varpi(a))=i(a)$. Its uniqueness follows since any $V$-algebra map sends $j_\varpi(a)$ to $i(a)$ and $j_\varpi(\varpi)^{-1}$ to $i(\varpi)^{-1}$, and these determine the image of every fraction.

For the inverse, suppose $x/y=x'/y'$ in $K$. Allow any decompositions $y=u\varpi^n$, $y'=v\varpi^m$ with $u,v\in V^\times$. Clearing denominators in $K$ and using injectivity gives
$$
xy'=x'y\quad\Longrightarrow\quad xv\varpi^m=x'u\varpi^n\qquad\text{in }V.
$$
Multiplication in $V$ by $u^{-1}v^{-1}$ yields
$$
(xu^{-1})\varpi^m=(x'v^{-1})\varpi^n .
$$
This is the equality test in $A_\varpi$, with witness $1$. It covers the choice of representative and of decomposition, including two decompositions of a single $y$.

The composite $E_\varpi F_\varpi$ takes $x/y$ to $i(xu^{-1})i(\varpi^n)^{-1}$. Its product with $i(y)=i(u)i(\varpi^n)$ is $i(x)$, so it is $x/y$. For $F_\varpi E_\varpi$ use the representative $a/\varpi^n$ and the factorization $\varpi^n=1\cdot\varpi^n$, which returns $[a,\varpi^n]$. Thus $E_\varpi$ is a bijective $V$-algebra map. Its inverse preserves the ring operations by applying the injective $E_\varpi$ to the two sides of each operation, and it carries $i(a)$ to $j_\varpi(a)$.

**Change of uniformizer.** Let $w\in V^\times$ and $\varpi'=w\varpi$. The unique $V$-algebra comparison $A_\varpi\to A_{\varpi'}$ is $F_{\varpi'}E_\varpi$. In the original fraction $a/\varpi^n$, write $\varpi^n=w^{-n}(\varpi')^n$, where $w^{-n}=(w^{-1})^n$ in $V^\times$. The inverse of this unit factor is $w^n$. Consequently
$$
[a,\varpi^n]\longmapsto[aw^n,(\varpi')^n],
\qquad
[b,(\varpi')^m]\longmapsto[bw^{-m},\varpi^m]
$$
are the two directions. The formulas compose to the identity by $w^nw^{-n}=1$ and send every original scalar representative $[a,1]$ to $[a,1]$. The triangle with $K$ commutes, since $i(aw^n)i((\varpi')^n)^{-1}=i(a)i(\varpi^n)^{-1}$. A $V$-algebra map between the two away models is forced on the original scalars and the inverse of the uniformizer in its source, so this comparison is canonical. The library's associated-element lemma gives the same numerator change on a fixed target: multiply the cleared equation by the image of the same unit power.

## Scope and the original consumer

**The DVR hypothesis.** Take $R=k[x,y]_{(x,y)}$, a two-dimensional local domain with fraction field $k(x,y)$ for the given inclusion. Its maximal ideal is $(x,y)R$, and its dimension is two by the dimension of $k[x,y]$ and the chain $(0)\subsetneq(x)R\subsetneq(x,y)R$. The element $x$ is a nonzero nonunit generating a prime ideal, since $R/(x)R\cong k[y]_{(y)}$. Thus $x$ is irreducible: if $x=ab$, primality puts one factor, say $a$, in $(x)R$, and cancellation of $x$ makes $b$ a unit. The element $1/y$ of the same fraction field cannot be written as $a/x^n$ with $a\in R$. Such an equality gives $x^n=ay$ in $R$. Modulo $(y)R$ this would give $x^n=0$ in $k[x]_{(x)}$, where every such power, including $1$, is nonzero. The unit and equality fields still hold with witness $1$ for equality. The presentation field fails. In a DVR every nonzero denominator lies in the principal family of uniformizer powers up to a unit, which is exactly the property used for that field. [Dimension of the polynomial local ring](https://stacks.math.columbia.edu/tag/00OP)

**The same comparison in A2 [Lean, read].** The original <code>Bl.general_b_fact_further.goal1</code> builds the away fields on the existing algebra <code>FractionRing V</code>, starting with <code>IsFractionRing.injective</code>. Its immediate wrapper <code>GlobalFunctionsDvrOpen.isLocalization_frac</code> supplies that very instance in both subsequent declarations. In <code>isOpenImmersion_frac</code> the named equivalence <code>IsLocalization.algEquiv</code> goes from <code>Localization.Away ϖ</code> to <code>FractionRing V</code>. Its scalar equation is $E_\varpi(j_\varpi(a))=i(a)$, so uniqueness identifies it with the map in Theorem 18.3.44B. On representatives with power denominators both library directions keep the numerator and denominator, interpreted in the corresponding model. The formula for $F_\varpi$ on an arbitrary fraction first uses Lemma 18.3.44A to produce such a representative.

Spec reverses the scalar factorization $i=E_\varpi\circ j_\varpi$. The original $\operatorname{Spec}K\to\operatorname{Spec}V$ first passes through $\operatorname{Spec}A_\varpi$ by an isomorphism, then through the principal-open immersion. <code>opensRange_frac</code> calls the range result for the away structure on $K$ itself and gives the same $D_V(\varpi)$. For the original flat, quasi-compact and quasi-separated $p:X\to\operatorname{Spec}V$, the first pullback projection is the inclusion of the open of the pulled-back uniformizer, up to the canonical open-subscheme identification. Its map on global sections factors as restriction followed by the open-subscheme section isomorphism supplied in §18.3.43. The injectivity proof there also uses flatness for regularity and quasi-compactness and quasi-separatedness for the restriction result. [Localized spectrum](18-auditing-the-published-layer-case-studies.md#18342-why-localization-gives-the-spectrum-of-a-principal-open) · [Stalks and the pullback](18-localization-stalk-isomorphism.md#ch18-localization-stalk-isomorphism) · [Original consumer lines](../sources/SOURCES.md#ch18-dvr-fraction-field-away-sources)

The section uses the algebraic DVR hypothesis and the specified irreducible throughout. Local source reading covers the declarations cited in the source register. [Open] Independent review of this section, kernel replay and compiled reachability from <code>Main</code>.
