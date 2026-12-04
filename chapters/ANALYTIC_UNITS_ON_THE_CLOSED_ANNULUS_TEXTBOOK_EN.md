# Analytic units on a closed non-Archimedean annulus

**[Expository] · Chapter 6 non-Archimedean companion**

## Motivation

The coordinate $x$ vanishes on the closed unit disc and is a unit on the annulus $|a|\le |x|\le1$. Its inverse is $a^{-1}y$, since $xy=a$. More generally, a Laurent monomial can supply the whole size of a function, leaving a small error that a geometric series can invert. A different monomial can be largest on each boundary, so the test has to remember the exponent as well as the norm. [Chapter 6](06-stepanovs-method-and-multiplicity.md) · [Laurent normal form and endpoint norms](CLOSED_ANNULUS_LAURENT_SERIES_AND_NORMS_TEXTBOOK_EN.md)

On a closed disc, Weierstrass preparation records the last index of maximal size in a monic polynomial. The polynomial Newton factorization groups algebraic roots by valuation. They motivate the use of weighted coefficients here. With exponents in both directions, a unit may have any integer dominant index. We will need both ends of the set of maximizing indices at a given radius. [Closed-disc preparation](WEIERSTRASS_DIVISION_AND_PREPARATION_ON_THE_CLOSED_DISC_TEXTBOOK_EN.md) · [Newton slope factorization](NEWTON_SLOPE_FACTORIZATION_TEXTBOOK_EN.md)

## Two examples to keep in view

Take $K=\mathbb Q_3$, $a=3$, and $|3|=1/3$. The element $3x^{-1}+9x+27x^{-2}$ is largest at index $-1$ on both ends. In contrast, $1+y^2$ has two largest terms on the inner boundary, and $1+x^2$ has two on the outer boundary. Each of the last two has no zero over $\mathbb Q_3$. The calculations below locate their zeros and give an exact inverse error for the first element.

## Definitions and inherited facts

Let $K$ be complete for a real-valued non-Archimedean absolute value. Fix $a\in K$ with $0<r=|a|<1$ and set $A=K\langle X,Y\rangle/(XY-a)$. Denote the images of $X,Y$ by $x,y$. Thus for $k\ge1$,
$$
y^k=a^k x^{-k},\qquad x^{-k}=a^{-k}y^k .
$$
We use the Laurent normal form $f=\sum_{n\in\mathbb Z}d_n x^n$ from the preceding companion. Its two tails satisfy $|d_n|\to0$ and $|d_{-n}|r^{-n}\to0$ as $n\to+\infty$. Multiplication uses the convergent convolution with coefficient $(fg)_k=\sum_{i\in\mathbb Z}d_i e_{k-i}$ when $g=\sum_j e_j x^j$. The algebra is complete for the quotient Banach norm $\|f\|_A=\max(|f|_r,|f|_1)$. [Normal form and norm](CLOSED_ANNULUS_LAURENT_SERIES_AND_NORMS_TEXTBOOK_EN.md)

For every real $\rho\in[r,1]$, define the **Gauss norm at radius $\rho$** by
$$
|f|_\rho=\sup_{n\in\mathbb Z}|d_n|\rho^n .
$$
For $n\ge0$ the size is bounded by $|d_n|$, and for $n<0$ by $|d_n|r^n$. Hence the weighted terms tend to zero in both directions. For $f\ne0$ the norm is a positive maximum, attained at a nonempty finite set of indices $S_\rho(f)$. Write $\ell_\rho(f)=\min S_\rho(f)$ and $u_\rho(f)=\max S_\rho(f)$. These are the extremal indices of the **maximizing** terms. The full set of nonzero coefficients may be unbounded in both directions. We leave $\ell_\rho(0)$ and $u_\rho(0)$ undefined. The definition uses every real radius in the interval, including one outside $|K^\times|$.

## Lemma 1. The two extremal indices add

For nonzero $f,g\in A$ and each $\rho\in[r,1]$,
$$
\begin{aligned}
|fg|_\rho&=|f|_\rho |g|_\rho,\\
\ell_\rho(fg)&=\ell_\rho(f)+\ell_\rho(g),\\
u_\rho(fg)&=u_\rho(f)+u_\rho(g).
\end{aligned}
$$

**Proof.** Put $M=|f|_\rho$ and $N=|g|_\rho$. A term in the convolution at exponent $k$ has weighted size
$$
|d_i e_{k-i}|\rho^k=(|d_i|\rho^i)(|e_{k-i}|\rho^{k-i})\le MN.
$$
Equality requires both indices to maximize. At $k=\ell_\rho(f)+\ell_\rho(g)$ there is exactly one such pair, consisting of the two least indices. Any larger maximizing index in one factor would force an index below the minimum in the other. Every other term is strictly smaller. The strict bound survives summation: along this fixed diagonal the weighted summands tend to zero as $|i|\to\infty$, so the tail can be bounded by $MN/2$. The finitely many remaining competitors have a maximum strictly below $MN$. By the strong triangle inequality the coefficient at $k$ has weighted size $MN$. Likewise at the sum of the greatest indices there is a unique maximizing pair, and the corresponding coefficient has size $MN$.

At any exponent below the sum of the least indices, or above the sum of the greatest, no maximizing pair exists. The same tail bound and finite maximum show that the coefficient has weighted size strictly below $MN$. Every coefficient has weighted size at most $MN$, which proves all three formulas. $\square$

## Lemma 2. The dominant index is ordered by radius

If $r\le s<t\le1$, every $i\in S_s(f)$ is at most every $j\in S_t(f)$.

**Proof.** If $i>j$, the maximizing inequality at $s$ gives $|d_i|s^i/(|d_j|s^j)\ge1$. Passing to $t$ multiplies the ratio by $(t/s)^{i-j}>1$. This contradicts the maximizing inequality for $j$ at $t$. Both coefficients are nonzero by the definition of the sets. $\square$

## Theorem. The closed-annulus unit criterion

For $f\in A$, the following are equivalent.

1. $f$ has an inverse in $A$.
2. The same monomial $d_m x^m$, with $d_m\ne0$, strictly dominates every other term at both $\rho=r$ and $\rho=1$.
3. The same monomial strictly dominates at every $\rho\in[r,1]$.
4. $f=c x^m(1+h)$ for $m\in\mathbb Z$, $c\in K^\times$, and $h\in A$ with $\|h\|_A<1$.

The integer $m$ is unique. For this $m$ the allowed scalars are exactly the $c$ with $|c/d_m-1|<1$. In particular the normalization with zero constant coefficient in $h$ gives $c=d_m$.

**Necessity.** Suppose $fg=1$. At either endpoint the nonnegative integer $u_\rho-\ell_\rho$ adds under multiplication by Lemma 1. Its value on $1$ is zero, so at each endpoint each factor has exactly one maximizing index. Call those for $f$ the indices $m_r,m_1$. The corresponding indices of $g$ are $-m_r,-m_1$. By Lemma 2 applied to $f$ we have $m_r\le m_1$, and applied to $g$ we have $-m_r\le -m_1$. Thus $m_r=m_1$. This gives strict dominance of one monomial at both endpoints over the original field.

**From the endpoints to a uniformly small error.** Given (2), set $H=d_m^{-1}x^{-m}f-1$. Its coefficient at exponent zero is zero. For each endpoint $\rho\in\{r,1\}$ the other weighted coefficients are the ratios
$$
\frac{|d_n|\rho^n}{|d_m|\rho^m}\quad(n\ne m).
$$
They are all strictly below one and tend to zero as $|n|\to\infty$, so their supremum is strictly below one. This includes the case $H=0$. It follows that $q=\|H\|_A<1$, giving (4) with $c=d_m$. For an individual nonzero coefficient the ratio is the function $(|d_n|/|d_m|)\rho^{n-m}$, monotone in $\rho$ with maximum at one endpoint. Consequently it is at most $q$ on the whole interval. This gives (3). Conversely (3) includes both endpoints.

**The inverse and the scalar.** In (4) let $q=\|h\|_A<1$. Then $\|h^j\|_A\le q^j$. The strong triangle inequality bounds every finite tail of $\sum_{j\ge0}(-h)^j$ starting at index $N+1$ by $q^{N+1}$, so completeness gives a sum in $A$. Set
$$
S_N=c^{-1}x^{-m}\sum_{j=0}^N(-h)^j.
$$
The finite identity $f S_N=1-(-h)^{N+1}$ gives
$$
f^{-1}=c^{-1}x^{-m}\sum_{j\ge0}(-h)^j,\qquad
\|1-fS_N\|_A\le q^{N+1},\qquad
\|f^{-1}-S_N\|_A\le |c|^{-1}\max(1,r^{-m})q^{N+1}.
$$
The inverse monomial uses $x^{-m}=a^{-m}y^m$ when $m>0$ and the ordinary power $x^{|m|}$ when $m<0$. For the forward monomial with $m<0$, $c x^m=c a^m y^{|m|}$.

If $h=\sum_k h_k x^k$, then $|h_{0}|<1$ for its constant coefficient and $|1+h_{0}|=1$. At either endpoint all other coefficients of $1+h$ have weighted size less than one. Multiplication by $c x^m$ shifts the unique maximizing index to $m$. This proves uniqueness and gives $d_m=c(1+h_{0})$, equivalent to $|c/d_m-1|<1$. Conversely if this scalar inequality holds then $|d_m/c|=1$, and the canonical error $H=d_m^{-1}x^{-m}f-1$ can be replaced by $(d_m/c-1)+(d_m/c)H$, of norm less than one. The zero constant term gives the asserted normalization. $\square$

## Worked examples

### 1. A mixed unit with exact inverse errors

Use $K=\mathbb Q_3$, $a=3$, and write $f=3x^{-1}+9x+27x^{-2}$. The weighted sizes are

| Radius | $3x^{-1}$ | $9x$ | $27x^{-2}$ |
| --- | ---: | ---: | ---: |
| $1/3$ | $1$ | $1/27$ | $1/3$ |
| $1$ | $1/3$ | $1/9$ | $1/27$ |

Here $f=y(1+h)$ with $h=3x^2+3y=3x^2+9x^{-1}$. Indeed $y(3x^2)=9x$ and $y(3y)=27x^{-2}$. The two sizes of $h$ at radius $1/3$ are $1/27,1/3$, and at radius $1$ they are $1/3,1/9$. Thus $|h|_{1/3}=|h|_1=1/3$. The inverse is $(x/3)\sum_{j\ge0}(-h)^j$. For $N=1$ we get $S_1=x/3-x^3-3$. The product is $1-h^2=1-9x^4-54x-81x^{-2}$. At the inner end the largest error term is $81x^{-2}$, of size $1/9$, and at the outer end it is $9x^4$, of the same size. This agrees with the exact general residual $\|1-fS_N\|_A=3^{-(N+1)}$ by Lemma 1.

At each endpoint $|1+h|_\rho=1$. By multiplicativity $|f^{-1}|_{1/3}=1$ and $|f^{-1}|_1=3$. Multiplying the residual by $f^{-1}$ therefore gives the exact inverse error $\|f^{-1}-S_N\|_A=3^{-N}$. For example $S_1$ has inverse error $1/3$. The coefficient $c=3$ can be replaced by $12=3(1+3)$. In this case the new error is $(h-3)/4$, still of norm $1/3$, with nonzero constant coefficient.

### 2. Two boundary ties over the same field

For the inner boundary use $F=1+y^2=1+9x^{-2}$. The constant term has size one throughout. The other term has size one at $1/3$ and size $1/9$ at $1$. Thus $S_{1/3}(F)=\{-2,0\}$ and $S_1(F)=\{0\}$. For the outer boundary use $G=1+x^2$. Its second term has size $1/9$ at $1/3$ and size one at $1$, giving $S_{1/3}(G)=\{0\}$ and $S_1(G)=\{0,2\}$. The tied endpoint has index difference two in each case, so an inverse would contradict Lemma 1.

A solution of $u^2=-1$ over $\mathbb Q_3$ would have $|u|=1$, but its residue would have square $2$ in $\mathbb F_3$. Both nonzero residue classes square to $1$. Consequently $G$ has no rational zero, and $F$ has none either, since a zero would give $(3/x)^2=-1$. Over the quadratic extension $\mathbb Q_3(i)$ with $i^2=-1$, one has $|i|=1$. The outer zeros are $x=\pm i$. The inner zeros are $x=3/(\pm i)$, of absolute value $1/3$. These fields carry the extended absolute value.

### 3. Different endpoints can each have a unique largest term

For $J=x^2-3$ the endpoint sizes of $x^2$ are $1/9,1$, while the constant size is $1/3$ at either end. The inner index is zero and the outer index is two. The tie is at the real radius $3^{-1/2}$, outside $|\mathbb Q_3^\times|$. In $\mathbb Q_3(\sqrt{3})$ the two roots have that radius. This calculation is also the single segment of the polynomial Newton polygon from $(0,1)$ to $(2,0)$ in the valuation $v(3)=1$.

## Remarks

**Which points detect units?** Evaluation at an annulus point over a finite extension of $K$ is a unital $K$-algebra map, so a unit takes nonzero values there. Conversely, a nonunit lies in a maximal ideal. Pull this ideal back to the bidisc algebra. The affinoid weak Nullstellensatz gives a finite residue extension $L/K$, and the residue homomorphism is contractive for the extended absolute value by the cited companion. The images $z,w$ of $X,Y$ satisfy $|z|,|w|\le1$ and $zw=a$, so $r\le |z|\le1$ and $w=a/z$. The residue map is evaluation at $(z,w)$ by continuity and polynomial density, giving an annulus zero in $L$. This argument is an additional geometric consequence. The unit criterion itself was proved from coefficient multiplication. [Finite extensions and contractive residue evaluation](AFFINOID_WEAK_NULLSTELLENSATZ_TEXTBOOK_EN.md)

**Endpoint reduction.** For $\rho\in\{r,1\}$ choose $\lambda=a$ or $1$ respectively, and put $x=\lambda U$. Choose a scalar $\delta$ of absolute value $|f|_\rho$, for instance $d_m\lambda^m$ at a maximizing index $m$. The reduction of $f(\lambda U)/\delta$ over the residue field is the finite Laurent polynomial supported exactly on $S_\rho(f)$. Coefficient reduction on the radius-one norm ball respects multiplication. Tails of norm less than one reduce to zero, and finite Laurent sums multiply by ordinary convolution. The units in the resulting residue-field Laurent algebra are exactly the nonzero monomials. Indeed the least and greatest exponents add by the unique extreme products, so the difference of exponents in a unit must be zero. This explains why a tie survives even when the reduced polynomial has no root in the base residue field.

**The boundary $|a|=1$.** The preceding normal form then has both weights equal to one, and $x$ remains invertible. There is one radius. The extremal-index proof at that radius gives the single-radius monomial test, and completeness gives the same geometric inverse when the normalized error has norm less than one. For instance $1-x$ ties at indices $0,1$ and is a nonunit on this circle. [Single-circle normal form](CLOSED_ANNULUS_LAURENT_SERIES_AND_NORMS_TEXTBOOK_EN.md#remarks-on-the-hypotheses)

**The boundary $a=0$.** The quotient is the pair of closed-disc algebras with equal constant values, as in the preceding companion. A pair is a unit precisely when each component is a disc unit: the two component inverses then have the common reciprocal constant value. By the disc criterion this means a common nonzero constant strictly dominates the nonconstant terms on both discs. Here $xy=0$ and $x$ itself is a nonunit. [Two discs meeting at the origin](CLOSED_ANNULUS_LAURENT_SERIES_AND_NORMS_TEXTBOOK_EN.md#remarks-on-the-hypotheses) · [Disc criterion](WEIERSTRASS_DIVISION_AND_PREPARATION_ON_THE_CLOSED_DISC_TEXTBOOK_EN.md#restricted-power-series-and-the-gauss-norm)

## Sources and fixed Lean comparisons

Ducros gives the unit criterion on a circle and an interval in §§3.6.5.1–3.6.5.2 and 3.6.6.1 of *La structure des courbes analytiques*. Gaulhiac states it in Proposition 2.12 and Remark 2.13 under the paper's complete, algebraically closed mixed-characteristic hypotheses. The proof above works over the stated complete base field and tests the two endpoints directly. [Classical references and declaration ledger](../sources/SOURCES.md#closed-annulus-unit-sources)

**[Lean, read]** The fixed A2 proof constructs natural-index coefficients for a weighted Breuil–Kisin disc and uses a least maximizing index in a finite antidiagonal. Its product identity passes through localization at the coefficient prime into the completion, then supplies the Eisenstein norm and weighted-disc cancellation. Mathlib's finite Laurent algebra uses the opposite exponent to produce a monomial unit and shifts Laurent polynomials into ordinary polynomials in its localization proof. The analytic unit criterion, endpoint reduction and inverse-error calculations above are [Expository]. [Actual proof bodies and calls](../sources/SOURCES.md#closed-annulus-unit-sources) · [Chapter 6](06-stepanovs-method-and-multiplicity.md)
