# Laurent series and norms on a closed non-Archimedean annulus

**[Expository] · Chapter 6 non-Archimedean companion**

## Motivation

On the closed unit disc the coordinate $t$ has norm one. To cut out the part where $|t|\ge |a|>0$, introduce a second coordinate $Y=a/t$ and require it to have norm at most one as well. The relation $XY=a$ in the closed bidisc expresses both bounds. It also gives a way to combine every mixed monomial into a single power of one coordinate. The issue for restricted series is whether this elimination converges and whether it leaves exactly one representative with no mixed monomials. [Chapter 6 reading entry](06-stepanovs-method-and-multiplicity.md)

## Two calculations to keep in view

Over $\mathbb Q_p$, set $a=p$ and use $|p|=p^{-1}$. At the outer point $t=1$ the two coordinates are $(1,p)$, while at the inner point $t=p$ they are $(p,1)$. Each coordinate has norm one on the annulus, even though their product is the constant $p$. For a series example, the product of the two geometric series in $pX$ and $pY$ has infinitely many terms contributing to its constant Laurent coefficient. On the diagonal $X^iY^i=p^i$, that coefficient is $\sum_{i\ge0}p^{3i}$. We compute the full product below.

## Definitions and the closed-disc input

Let $K$ be a field complete for a real-valued non-Archimedean absolute value $|\cdot|$, and take $a\in K$ with $0<|a|<1$. Write $r=|a|$. The restricted algebra $B=K\langle X,Y\rangle$ consists of series $\sum_{i,j\ge0}f_{ij}X^iY^j$ for which $|f_{ij}|\to0$ as $i+j\to\infty$. Its Gauss norm $\|f\|_B=\sup_{i,j}|f_{ij}|$ is complete and submultiplicative, and polynomials are dense. We use these facts from the finite-variable Tate algebra companion. The one-variable book entries give the division, preparation, and ideal theory on the closed disc. [Finite-variable Tate algebras](NOETHERIANITY_OF_FINITE_VARIABLE_TATE_ALGEBRAS_TEXTBOOK_EN.md) · [Closed-disc division and preparation](WEIERSTRASS_DIVISION_AND_PREPARATION_ON_THE_CLOSED_DISC_TEXTBOOK_EN.md) · [One-variable ideals](IDEALS_IN_THE_ONE_VARIABLE_TATE_ALGEBRA_TEXTBOOK_EN.md)

Set $I=(XY-a)B$ and define the quotient seminorm on $A=B/I$ by
$$
\|[F]\|_A=\inf_{H\in I}\|F+H\|_B.
$$
Write $x=[X]$ and $y=[Y]$. Let $V\subset B$ consist of the series with all strictly mixed coefficients zero, meaning $f_{ij}=0$ for $i,j>0$. It is a closed $K$-linear subspace because every coefficient map is continuous.

## Lemma 1. The contractive elimination and its kernel

There are contractive $K$-linear maps $R:B\to V$ and $D:B\to B$ with
$$
F=R(F)+(XY-a)D(F),\qquad R|_V=\mathrm{id}_V,\qquad \ker R=I.
$$
In particular $I$ is closed. Every class has a unique representative
$$
c_0+\sum_{n\ge1} b_n X^n+\sum_{n\ge1} c_n Y^n
$$
with $|b_n|,|c_n|\to0$. Its norm in $B$ is exactly the quotient norm of the class, so $A$ is a Banach $K$-algebra.

**Proof.** For a monomial $X^iY^j$, put $m=\min(i,j)$ and $U=X^{i-m}Y^{j-m}$. Define
$$
R(X^iY^j)=a^m U,\qquad
D(X^iY^j)=U\sum_{k=0}^{m-1}(XY)^{m-1-k}a^k.
$$
The sum is zero for $m=0$. The difference-of-powers identity gives $X^iY^j-R(X^iY^j)=(XY-a)D(X^iY^j)$. All coefficients on the right of each defining formula have absolute value at most one. The strong triangle inequality makes both linear maps contractive on polynomials. By completeness and density both extend as claimed. The identity extends by continuity, and $R$ is the identity on $V$ because pure polynomials are dense in $V$.

For a monomial $M$, the formula gives $R(XYM)=aR(M)$, so $R((XY-a)P)=0$ for every polynomial $P$. Since multiplication by $XY-a$ and $R$ are continuous, $R$ vanishes on $(XY-a)B$. Conversely, when $R(F)=0$, the identity exhibits an actual factor $D(F)\in B$. Thus $I=\ker R$ and is closed. The kernel statement and $R|_V=\mathrm{id}_V$ give existence and uniqueness of the representative. Its coefficients satisfy the required decay by the definition of $B$. More explicitly, for $F=\sum_{i,j\ge0} f_{ij}X^iY^j$, the three coefficient formulas are
$$
c_0=\sum_{k\ge0} f_{kk}a^k,\qquad
b_n=\sum_{k\ge0} f_{n+k,k}a^k,\qquad
c_n=\sum_{k\ge0} f_{k,n+k}a^k\quad(n\ge1).
$$
These follow by truncation and continuity of the coefficient maps. Each sum converges by the strong triangle inequality and decay of its summands. For example $|b_n|\le\sup_{i+j\ge n}|f_{ij}|$.

For every representative $G$ of $[F]$ we have $\|R(F)\|_B=\|R(G)\|_B\le\|G\|_B$. Taking $G=R(F)$ attains the infimum, giving
$$
\|[F]\|_A=\max\bigl(|c_0|,\sup_{n\ge1}|b_n|,\sup_{n\ge1}|c_n|\bigr).
$$
Thus $A$ is isometric as a normed space to the complete space $V$. The product of two minimal representatives is a representative of the product, so $\|uv\|_A\le\|u\|_A\|v\|_A$. The same isometry gives the strong triangle inequality. $\square$

## Lemma 2. The Laurent coefficients and their convolution

Write $t=x$, so $y=at^{-1}$. There is an isometric algebra identification with bilateral series
$$
f=\sum_{n\in\mathbb Z}d_n t^n,\qquad
|d_n|\longrightarrow0,\qquad |d_{-n}|r^{-n}\longrightarrow0
\quad(n\to+\infty).
$$
The coefficient maps from the normal form are $d_0=c_0$, $d_n=b_n$, $d_{-n}=a^nc_n$ for $n\ge1$. Define the positive weight $w(n)=\max(1,r^n)$. The norm and product are
$$
\|f\|_A=\sup_{n\in\mathbb Z}|d_n|w(n),\qquad
(fg)_k=\sum_{i\in\mathbb Z}d_i e_{k-i}\quad
\left(g=\sum_{j\in\mathbb Z}e_j t^j\right).
$$

**Proof.** The relation $xy=a\ne0$ makes $t$ invertible. The displayed coefficient map has inverse $c_n=a^{-n}d_{-n}$ on the negative side. It is an isometry by Lemma 1 and carries the complete normal-form space onto the stated Laurent space. Truncations in $\lvert n\rvert$ converge in this norm by the two tail conditions. On finite Laurent sums the multiplication rule is the finite convolution, since $t^i t^j=t^{i+j}$ in $A$ and the coefficient representation is injective.

To pass to infinite sums, write $u_i=|d_i|w(i)$ and $v_j=|e_j|w(j)$. Since $w(i+j)\le w(i)w(j)$, the summand at index $i$ for the coefficient of $t^k$ satisfies $|d_i e_{k-i}|w(k)\le u_i v_{k-i}$. This tends to zero as $|i|\to\infty$. The sum over $\mathbb Z$ exists in $K$, independently of finite exhaustion, since every finite omitted sum is bounded by the largest omitted term. Furthermore
$$
|(fg)_k|w(k)\le\sup_{i\in\mathbb Z}u_i v_{k-i}\le \|f\|_A\|g\|_A.
$$
The middle bound tends to zero as $|k|\to\infty$. Indeed, for any $\epsilon>0$ choose $N$ with $u_i<\epsilon/\max(1,\|g\|_A)$ and $v_i<\epsilon/\max(1,\|f\|_A)$ whenever $|i|>N$. For $|k|>2N$ at least one of $|i|,|k-i|$ exceeds $N$, giving the bound $\epsilon$ on the supremum. Thus convolution stays in the Laurent space. Products of two finite truncations converge in $A$ by Lemma 1, and in each coefficient they converge to the infinite sum just found. This identifies the products. In particular the Laurent space is complete, and it is the completion of $K[t,t^{-1}]$ for this norm. $\square$

**Decay at the two ends.** For every $r\le s\le1$ the weighted terms $|d_n|s^n$ tend to zero as $|n|\to\infty$. For $n\ge0$ use $s^n\le1$ and for $n<0$ use $s^n\le r^n$. The positive-tail condition at $1$ and the negative-tail condition at $r$ are therefore together equivalent to weighted decay in both directions at both endpoints. Each of the two conditions is necessary. The formal sum $\sum_{n\ge1}(a/t)^n$ converges for $|t|=1$ but its terms have norm one at $t=a$. The sum $\sum_{n\ge1}t^n$ converges at the inner endpoint and fails the outer test.

## Lemma 3. Two multiplicative Gauss seminorms

For $s\in\{1,r\}$ put
$$
|f|_s=\sup_{n\in\mathbb Z}|d_n|s^n.
$$
Each is a multiplicative Gauss seminorm and is definite on $A$. The annulus norm satisfies
$$
\|f\|_A=\max(|f|_1,|f|_r).
$$

**Proof.** The supremum defining $|f|_s$ is finite by decay, and for $f\ne0$ it is a positive maximum. The coefficient definitions give scalar homogeneity and the strong triangle inequality. For Laurent polynomials, the weighted convolution gives $|fg|_s\le |f|_s|g|_s$, because $s^{i+j}=s^is^j$. If both polynomials are nonzero, let $i_0,j_0$ be the largest maximizing indices. In the coefficient at $i_0+j_0$, any other pair has one index larger than the corresponding maximizing index and hence strictly smaller weighted product. Thus the term $d_{i_0}e_{j_0}$ dominates the sum at that degree and gives equality. This proves multiplicativity for the finite sums, including zero. Now $|f|_s\le\|f\|_A$, so the ordinary reverse triangle inequality gives continuity for $\|\cdot\|_A$. Truncation, continuity of multiplication, and the finite identity give multiplicativity on $A$. The maximum formula follows by taking suprema against $w(n)=\max(1,r^n)$. $\square$

**The annulus norm.** The two ends can maximize different factors. In fact
$$
|x|_1=1,\quad |x|_r=r,\quad |y|_1=r,\quad |y|_r=1,\qquad
\|x\|_A=\|y\|_A=1,\quad \|xy\|_A=r<1.
$$
Thus the common Banach-algebra norm is strictly submultiplicative in this example. A single multiplicative endpoint norm already implies that $A$ is a domain. Its existence is compatible with the failure of multiplicativity for the maximum of the two.

## Bounded points and the maximum on a boundary circle

A bounded $K$-point means a unital $K$-algebra map $\varphi:A\to K$ with $|\varphi(f)|\le C\|f\|_A$ for some constant $C>0$. Such a map is contractive. Indeed $|\varphi(f)|^m\le C\|f^m\|_A\le C\|f\|_A^m$, and taking $m$th roots gives the assertion. Set $z=\varphi(t)$. Since $\varphi(x)\varphi(y)=a$, we have $z\ne0$ and $\varphi(y)=a/z$. Contractivity gives $r\le |z|\le1$. Conversely, for such $z$, the assignment
$$
\varphi_z(f)=\sum_{n\in\mathbb Z}d_nz^n
$$
converges by the two weighted tail bounds and is contractive. It is multiplicative since it agrees with polynomial evaluation on Laurent polynomials and both products are continuous. As Laurent polynomials are dense, $\varphi$ is determined by $z$ and equals $\varphi_z$. This proves the bijection for every complete $K$ in the theorem, including algebraically closed $K$. For algebraically closed $K$ it also classifies all maximal ideals, by the published closed-polydisc classification applied to the preimage in $B$. The strong Nullstellensatz supplies the corresponding general radical statement. [Weak Nullstellensatz](AFFINOID_WEAK_NULLSTELLENSATZ_TEXTBOOK_EN.md) · [Strong Nullstellensatz](AFFINOID_STRONG_NULLSTELLENSATZ_TEXTBOOK_EN.md)

**Maximum modulus for these $K$-points.** For any $z$ in the annulus, $|\varphi_z(f)|\le\|f\|_A$. Suppose in addition that the residue field $k=K^\circ/K^{\circ\circ}$ is infinite, where $K^\circ=\{u:|u|\le1\}$ and $K^{\circ\circ}=\{u:|u|<1\}$. For the circle of radius $s\in\{1,r\}$ choose $\lambda\in K^\times$ of norm $s$, using $1$ or $a$. For $f\ne0$ choose a maximizing index $m$ and set $\delta=d_m\lambda^m$. The coefficients of $f(\lambda U)/\delta$ have norm at most one and tend to zero in both directions. Their reductions form a nonzero Laurent polynomial $P\in k[U,U^{-1}]$, with coefficient $1$ at $m$. After multiplication by a power of $U$, an ordinary nonzero polynomial has only finitely many roots. Thus there is $\bar u\in k^\times$ with $P(\bar u)\ne0$. Lift it to $u\in K^\circ$ with $|u|=1$. Evaluation at $u$ reduces to $P(\bar u)$. Indeed the weighted coefficients tending to zero give a tail of norm strictly below one, and every finite omitted coefficient reduces to zero. Consequently $|f(\lambda u)|=|\delta|=|f|_s$. The zero function also attains its norm on each circle. It follows that $\|f\|_A$ is the maximum of $|f(z)|$ on the annulus and is achieved on one of the boundary circles.

If $K$ is algebraically closed, its residue field is algebraically closed and in particular infinite. To see this, lift any monic polynomial over $k$ to a monic polynomial over $K^\circ$. Each root in $K$ has norm at most one, since at any root of norm greater than one the leading term would strictly dominate. Reduction of the factorization into linear factors gives a splitting over $k$. The pointwise maximum argument uses residue-field infinitude and the fact that both radii are in $|K^\times|$. The Gauss norm identities hold over finite residue fields as well.

## Worked examples over the $p$-adic field

Use $K=\mathbb Q_p$, $a=p$, and $r=p^{-1}$.

**1. A finite mixed product and its values at the two ends.** Set $F=x+y^2=t+p^2t^{-2}$ and $G=x^2+y=t^2+pt^{-1}$. The two off-diagonal products collapse to constants, $xy=p$ and $x^2y^2=p^2$. Hence
$$
FG=x^3+(p+p^2)+y^3=t^3+(p+p^2)+p^3t^{-3}.
$$
Each of $F,G,FG$ has both Gauss seminorms equal to one, with a positive-degree coefficient attaining it at $1$ and a negative-degree coefficient attaining it at $r$. At $t=1$ we get $F(1)=1+p^2$, $G(1)=1+p$. At $t=p$ the values are $F(p)=p+1$, $G(p)=p^2+1$. On either end the product value is $1+p+p^2+p^3$, a unit. For the individual factors $t$ and $pt^{-1}$ themselves the endpoint values are $(1,p)$ and $(p,1)$ and the product has norm $p^{-1}$, as predicted by the strict norm inequality.

**2. Infinite Laurent multiplication and the exact tail.** Let $F=\sum_{i\ge0}p^i x^i=(1-px)^{-1}$ and $G=\sum_{j\ge0}p^j y^j=(1-py)^{-1}$. The geometric sums converge since $\|px\|_A=\|py\|_A=p^{-1}$. For $n\ge0$ the terms with $i=j+n$ have coefficient $p^{j+n+j}$ on $x^{j+n}y^j=p^j x^n$, giving $\sum_{j\ge0}p^{3j+n}=p^n/(1-p^3)$ on $x^n$. For $n\ge1$ the terms with $j=i+n$ give $p^n/(1-p^3)$ on $y^n$ by the same identity with $x$ and $y$ exchanged. Therefore
$$
FG=\frac{1}{1-p^3}\left(1+\sum_{n\ge1}p^n t^n+\sum_{n\ge1}p^{2n}t^{-n}\right).
$$
The positive coefficients have norm $p^{-n}$ and the negative coefficients have inner-weighted norm $p^{-2n}p^n=p^{-n}$. The constant term is a unit, so both endpoint norms are one. At $t=1$ the product of the geometric values is $1/((1-p)(1-p^2))$, and at $t=p$ the factors exchange. Direct substitution in the Laurent expansion at either point gives
$$
\frac{1}{1-p^3}\left(1+\frac{p}{1-p}+\frac{p^2}{1-p^2}\right)
=\frac{1}{(1-p)(1-p^2)}.
$$

## Remarks on the hypotheses

**Finite residue field and rational points.** On this $\mathbb Q_p$ annulus consider $H=(t^{p-1}-1)(y^{p-1}-1)$. Every $\mathbb Q_p$-point has $|t|=1$ or $|t|=p^{-1}$ because the value group is discrete. In the first case $t$ is a unit and in the second case $y$ is a unit. Thus one of the two factors has value of norm at most $p^{-1}$, by reduction to $\mathbb F_p^\times$. The other factor has norm at most one. Yet $H=1+p^{p-1}-t^{p-1}-y^{p-1}$ has norm one by its normal form. The supremum over base-field points can therefore be strictly smaller than the Banach-algebra norm.

**At $a=0$.** The formulas for $R,D$ and their norm bounds still hold with $0^0=1$ in the monomial formula. Here the ideal is $(XY)$, and the normal representative discards all mixed monomials. The two disc restrictions give the isometric algebra identification
$$
B/(XY)\ \cong\
\{(f,g)\in K\langle X\rangle\times K\langle Y\rangle:f(0)=g(0)\}
$$
with the maximum of the two disc norms. Indeed the pair with common constant $c$ comes from $f(X)+g(Y)-c$, and the normal form gives injectivity and the norm equality. Multiplication is coordinatewise on the pairs. A bounded point is contractive by the power bound above. Its two coordinates lie in the closed unit disc and their product is zero, so at least one coordinate is zero. Conversely $(z,0)$ and $(0,z)$ for $|z|\le1$ give bounded points by the two restrictions. The discs meet at the common evaluation at the origin. The nonzero classes $x,y$ have product zero. In particular $x$ has no inverse and the substitution $Y=a/t$ no longer represents the second disc.

**At the other boundary.** The elimination proof works for $|a|=1$. In that case both Laurent tail weights are one, both endpoint seminorms coincide, and the resulting norm is multiplicative. If $|a|>1$, then $XY-a=-a(1-XY/a)$ is a unit in $B$ by the geometric series for $XY/a$, and the quotient is zero.

## Classical sources and the archive comparison

Tate's bounded-inverse construction is in §2 of *Rigid analytic spaces*, pp. 258–259. Bosch's Laurent-domain condition and its algebra presentation are in *Lectures on Formal and Rigid Geometry*, §3.3, Definition 7(ii) and Proposition 11, pp. 48 and 50–52. In Bosch's notation take $g=t/a$ in the unit disc. The relation $1-gY$ differs from $tY-a$ by an invertible scalar. The calculation above supplies an explicit contractive elimination and the exact norm for this special presentation. [Sources and fixed declaration ledger](../sources/SOURCES.md#closed-annulus-laurent-sources)

**[Lean, read]** In the pinned archive, `GlobalTheory.BSP.PreDisc` is localization at the prime $\ell$ with a gauge. `BSP.Disc` is its uniform completion. `BSP.DiscSer.exists_coeff_disc` supplies natural-index coefficients in the Breuil–Kisin Witt disc and compares their weights at one radius. `BSP.GaussMul.norm_mul_disc` uses the ordinary finite coefficient antidiagonal before extending by prime-power rescaling and density. Its actual consumers include the norm for multiplication by $E$ and cancellation in the weighted disc. The fixed Mathlib Laurent polynomial, uniform-ring completion and quotient norm constructions are separate comparison inputs. The annulus theorem and both example calculations above are classical exposition. [Pinned declarations and actual calls](../sources/SOURCES.md#closed-annulus-laurent-sources) · [Chapter 6](06-stepanovs-method-and-multiplicity.md)
