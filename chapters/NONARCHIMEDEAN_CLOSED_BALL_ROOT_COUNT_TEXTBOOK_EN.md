# Last dominant coefficients and roots in a closed ball

## Motivation

The exact root tower in Chapter 6 gives successive roots in a specified field. The Eisenstein companion tells us when a polynomial such as $X^n-\pi$ stays irreducible over the base field. Now suppose we have a polynomial in a field where it splits. How many of its roots lie in a given closed ball? The coefficients already determine the answer, including multiplicities on the boundary. The same choice of the largest maximizing index appears in the crystalline Gauss slope lesson. Here the finite polynomial calculation gives that choice a root-counting interpretation. [Exact root towers](06-stepanovs-method-and-multiplicity.md#perfection-exact-root-towers) · [Eisenstein](EISENSTEIN_IRREDUCIBILITY_AND_SHIFTED_POLYNOMIALS_TEXTBOOK_EN.md) · [Gauss slopes](06-stepanovs-method-and-multiplicity.md#acris-gauss-slope)

## Two calculations [Expository]

**Over $\mathbb Q_5$.** Normalize $|5|_5=1/5$. Expanding gives $f=(X-5)(X-1)=X^2-6X+5$. The constant $5$ has norm $1/5$, and $-6$ and $1$ are units of norm $1$. The roots $5$ and $1$ have norms $1/5$ and $1$. All candidate weights, in order of degree, are $(1/5,\rho,\rho^2)$. At degrees above two every weight is zero.

| $\rho$ | All weights in degrees $0,1,2$ | Maximizing degrees | Roots in the closed ball |
|---|---|---|---|
| $1/25$ | $(1/5,1/25,1/625)$ | $0$ | none |
| $1/5$ | $(1/5,1/5,1/25)$ | $0,1$ | $5$ |
| $1/2$ | $(1/5,1/2,1/4)$ | $1$ | $5$ |
| $1$ | $(1/5,1,1)$ | $1,2$ | $5,1$ |
| $2$ | $(1/5,2,4)$ | $2$ | $5,1$ |

Below $1/5$, the constant wins because $\rho^2<\rho<1/5$. Between $1/5$ and $1$, $\rho$ beats both other weights. Above $1$, $\rho^2>\rho>1/5$. At $\rho=1/5$ the earliest maximizing degree is $0$, but the closed ball contains the root $5$. At $\rho=1$ the earliest degree is $1$, while the root of norm exactly $1$ brings the count to $2$.

**Over $\mathbb Q_2$.** Normalize $|2|_2=1/2$. Take $g=(X-2)(X-1)=X^2-3X+2$ and multiply by $X-2$ again. This gives $f=X^3-5X^2+8X-4$. In increasing order the coefficients have norms $(1/4,1/8,1,1)$. In particular the linear coefficient is $2+6=8$ and has norm $1/8$, whereas both summands have norm $1/2$. The roots are $2,2,1$, with norms $1/2,1/2,1$. The weights are $(1/4,\rho/8,\rho^2,\rho^3)$ and vanish in higher degrees.

| $\rho$ | All weights in degrees $0,1,2,3$ | Maximizing degrees | Roots in the closed ball |
|---|---|---|---|
| $1/4$ | $(1/4,1/32,1/16,1/64)$ | $0$ | none |
| $1/2$ | $(1/4,1/16,1/4,1/8)$ | $0,2$ | $2,2$ |
| $3/4$ | $(1/4,3/32,9/16,27/64)$ | $2$ | $2,2$ |
| $1$ | $(1/4,1/8,1,1)$ | $2,3$ | $2,2,1$ |
| $2$ | $(1/4,1/4,4,8)$ | $3$ | $2,2,1$ |

For $0<\rho<1/2$, the last three weights are all strictly below $1/4$. For $1/2<\rho<1$, $\rho^2$ beats $1/4$, $\rho/8$ and $\rho^3$. Above $1$, $\rho^3$ beats all the others. At $\rho=1/2$ the weights of $g$ were $(1/2,1/2,1/4)$, so its last maximizing degree was $1$. On adding the boundary factor, the two contributions at degree $1$ tie and partially cancel. At degree $2$, the contributions $-3$ and $-2$ have norms $1$ and $1/2$, so the coefficient $-5$ still has norm $1$. Its weight $1/4$ protects the new last index $2$, even though degree $1$ has dropped out of the tie. The earliest maximizing index $0$ now misses both copies of the boundary root.

## Definitions [Expository]

Let $K$ be a field with a real-valued nonarchimedean absolute value $|\cdot|$. It is multiplicative, vanishes exactly at zero, and satisfies $|x+y|\le\max(|x|,|y|)$. Fix a real radius $\rho>0$, and put $B_\rho=\{z\in K:|z|\le\rho\}$. The radius can be any positive real number.

For a nonzero polynomial $f=\sum_{j=0}^n a_jX^j$ put $a_j=0$ for $j>n$. Define its weights, weighted maximum and **last dominant index** by

$$
w_j(f;\rho)=|a_j|\rho^j,\qquad M_\rho(f)=\max_{j\ge0}w_j(f;\rho),\qquad
d_\rho(f)=\max\{j:w_j(f;\rho)=M_\rho(f)\}.
$$

The positive weight of the leading coefficient ensures that the maximum is positive and the maximizing set is finite. Equivalently $d_\rho(f)=d$ when every weight is at most $w_d$ and every weight with $j>d$ is strictly smaller than $w_d$. This pair of inequalities is the interface used by the Lean declarations. Write $N_\rho(f)$ for the cardinality of the multiset of roots of $f$ in $B_\rho$. Each root occurs as many times as the exponent of its factor $X-z$. In Mathlib this is $\operatorname{card}(\operatorname{filter}_{|z|\le\rho}(f.\mathrm{roots}))$, with multiplicity specified by `Polynomial.count_roots`. [Declaration map](../sources/SOURCES.md#closed-ball-root-count-source)

## Two linear-factor lemmas [Expository]

**Strict inequality protects the larger summand.** If $|u|>|v|$, then $|u-v|=|u|$. The strong triangle inequality gives the upper bound. Applying it to $u=(u-v)+v$ gives $|u|\le\max(|u-v|,|v|)$. Since $|v|<|u|$, this gives the reverse bound. The same reasoning with the summands exchanged applies when $|v|>|u|$.

For both lemmas write $g=\sum_{j\ge0}b_jX^j\ne0$, $d=d_\rho(g)$, $M=M_\rho(g)$ and $v_j=|b_j|\rho^j$ for $j\ge0$. Set $b_{-1}=0$ and $v_{-1}=0$. Let $h=(X-a)g$. Multiplying the two terms of $X-a$ gives $h_0=-ab_0$, and $h_j=b_{j-1}-ab_j$ for $j\ge1$. The two contributions at degree $j$ have weights $\rho v_{j-1}$ and $|a|v_j$, with the first interpreted as zero at degree zero. In particular

$$
w_j(h;\rho)\le\max(\rho v_{j-1},|a|v_j).
$$

At a degree with unequal contribution weights, dividing by $\rho^j>0$ gives unequal coefficient norms and the strict inequality rule makes this bound an equality.

**Lemma 1 (inside or on the boundary).** If $|a|\le\rho$, then $d_\rho(h)=d+1$ and $M_\rho(h)=\rho M$.

*Proof.* Every degree has weight at most $\rho M$, since $v_{j-1},v_j\le M$ and $|a|\le\rho$. At degree $d+1$ the shifted contribution has weight $\rho v_d=\rho M$. The contribution from the constant term of the factor has weight $|a|v_{d+1}\le\rho v_{d+1}<\rho M$. The strict comparison comes from $v_{d+1}<M$ and holds even at $|a|=\rho$. Thus no cancellation can lower the weight at $d+1$. For $j>d+1$, both $j-1$ and $j$ exceed $d$, so both contributions have weight strictly below $\rho M$. The last maximum is therefore exactly at $d+1$. At a boundary factor, contributions at earlier degrees can have equal weight and cancel, as the linear coefficient in the $\mathbb Q_2$ calculation shows. Those degrees use only the upper bound.

**Lemma 2 (outside).** If $|a|>\rho$, then $d_\rho(h)=d$ and $M_\rho(h)=|a|M$.

*Proof.* Every shifted contribution is bounded by $\rho M<|a|M$, using $M>0$. The scalar contributions are bounded by $|a|M$ everywhere. At degree $d$ the scalar contribution has weight $|a|v_d=|a|M$ and strictly dominates the shifted one. When $d=0$ this scalar contribution is the entire coefficient. So $w_d(h;\rho)=|a|M$. For each $j>d$ the scalar contribution is strictly smaller since $v_j<M$, and the shifted contribution already satisfies the strict bound. This gives the asserted last index.

## The root count [Expository]

**Theorem.** If $\rho>0$ and $f\ne0$ splits over the nonarchimedean field $K$, then $N_\rho(f)=d_\rho(f)$.

*Proof.* Write $f=c\prod_{i=1}^n(X-z_i)$ with $c\ne0$, where repetitions list multiplicities. The constant $c$ starts with last dominant index zero and no roots. Each intermediate product is nonzero, since we are in a polynomial ring over a field. Multiplying by $X-z_i$ adds one to the last index exactly when $|z_i|\le\rho$, by the two lemmas. Filtering the list of roots adds one to its cardinality for exactly the same factors, including separate copies of a repeated root. This proves the equality. In Mathlib, the roots of a nonzero product are the multiset sum, the roots of $X-C(z)$ form the singleton $\{z\}$, and a nonzero scalar factor contributes the empty multiset.

If $K$ is algebraically closed, apply the same result in the original $K$ to every nonzero $f\in K[X]$. The Lean body `card_roots_closedBall_eq_dominantIndex` takes $f.\mathrm{roots}$ in that $K$, uses `IsAlgClosed.card_roots_eq_natDegree`, and rewrites $C(f.\mathrm{leadingCoeff})\prod_{z\in f.\mathrm{roots}}(X-C(z))$ to $f$ by the pinned factorization theorem. It obtains the two inequalities at the filtered cardinality by multiset induction in `dominantIndex_prod_X_sub_C`. [Lean, read] [Declaration map](../sources/SOURCES.md#closed-ball-root-count-source)

## Remarks

**Constants, the zero polynomial and radius zero [Expository].** A nonzero constant has last index zero and empty root multiset at every positive radius. For the zero polynomial all weights are zero, so over all nonnegative degrees there is no last maximizer. Every field element is an evaluation zero, and the polynomial has no finite root count with ordinary multiplicities. Mathlib defines `Polynomial.roots 0` to be empty by convention. At radius zero the ball is $\{0\}$, and for any nonzero $f$ the count is the least degree with a nonzero coefficient. Indeed, if that degree is $m$, then $f=X^m q$ with $q(0)\ne0$. If $f(0)\ne0$ this gives zero, including for nonzero constants. If $f(0)=0$, the weights obtained by setting $\rho=0$ and $0^0=1$ are all zero. For instance $X^2$ has count two at radius zero, while its zero-radius weights have no last maximizer. The theorem at positive radius uses positivity of every $\rho^j$.

**The slope dictionary [Expository].** Put $v(x)=-\log|x|$ for $x\ne0$ and $t=-\log\rho$. With points $(j,v(a_j))$ for $a_j\ne0$, maximizing $w_j$ is minimizing $v(a_j)+tj$. The lower supporting line of slope $-t$ has its rightmost contact at $d_\rho(f)$. If the least nonzero degree is $m$, start at abscissa $m$ and add the horizontal lengths of the lower edges of slope at most $-t$. The resulting abscissa is the rightmost contact. Indeed along each edge of slope $s$, the objective $y+tx$ changes by $(s+t)$ times the horizontal displacement, and the lower-edge slopes increase from left to right. For a split polynomial, the two lemmas give $M_\rho(f)=|c|\prod_i\max(\rho,|z_i|)$. In the variable $u=\log\rho$, $\log M_\rho(f)$ is therefore $\log|c|+\sum_i\max(u,\log|z_i|)$, where the contribution of a zero root is $u$. Its right derivative counts the roots with $|z_i|\le\rho$, and its left derivative counts those with $|z_i|<\rho$. On the coefficient side these derivatives are the last and first maximizing indices, respectively. The finitely many strict gaps persist near $u$ and, among the tied affine functions, the largest slope wins on the right and the smallest on the left. Thus the edge at slope $\log\rho=-t$ has horizontal length equal to the number of nonzero roots of norm $\rho$, and zero roots contribute the initial offset $m$. Kedlaya uses the reflected abscissa $-j$, in which the edge records $v(z_i)$ instead. [Kedlaya, *Newton polygons*, §§1–2](https://kskedlaya.org/18.787/newton-poly.pdf)

The crystalline endpoint calculation in §6.4.19 also chooses the largest maximizing index to the right, after controlling the Witt tail and the approximation error. The root count here requires a polynomial over a nonarchimedean normed field and a splitting in the field where roots are counted. The crystalline family supplies a different weighted-coefficient calculation on a period ring. Any application of the polynomial theorem there would need separate field and splitting data. Likewise the split hypothesis matters over a base field such as $\mathbb Q_5$. The Eisenstein example $X^2-5$ has no root there, while at $\rho=1$ its weights $(1/5,0,1)$ give last index $2$. [Gauss endpoint and slope](06-stepanovs-method-and-multiplicity.md#acris-gauss-slope) · [Eisenstein companion](EISENSTEIN_IRREDUCIBILITY_AND_SHIFTED_POLYNOMIALS_TEXTBOOK_EN.md)

**What the archive spends [Lean, read].** The immediate consumer `card_roots_le_radius_bounds` fixes the same $f,\rho$, and takes a nonzero coefficient at some degree $d$. If $w_d$ is globally maximal, then $d\le N_\rho(f)$. If all weights at degrees greater than $d$ are strictly below $w_d$, then $N_\rho(f)\le d$. The first assertion would fail only if $d$ lay to the right of the last maximum, and the second would fail only if the last maximum lay to the right of $d$. Each contradicts its corresponding weight comparison. The public forwarding theorem makes both tests available to the following bodies. [Declaration map](../sources/SOURCES.md#closed-ball-root-count-source)

- `FewRootsSmallDisc.lean:50–96` takes $G=\sum_{k=0}^E a_kX^{\ell^k}$ over $\mathbb C_\ell$, and $H(X)=G(X+W)$. The root multiset translates by $z\mapsto z-W$, so the original closed ball about $W$ at $\rho$ becomes the ball of radius $\rho$ about zero for $H$. On that $H$ and at the same $0<\rho<1$, the supplied Taylor estimate and $\rho^j<1$ for $j\ge1$ make the weighted coefficient changes strictly smaller than $|\ell|$. At $d=\ell^M$ the original weight is $|\ell|$, so the new weight is unchanged and positive. For $j>d$ both the original weight and the change are strictly less than $|\ell|$. The upper test on $H,\rho$ gives at most $\ell^M$ roots of $G$ in the original ball.
- `OntoOCAdditivePoly.lean:5–46` uses $f=G-b$ with $|b|\le1$. At radius $1$ its coefficient at $d=\ell^N$ has weight $1$, and every weight is at most $1$. The lower test for this $f,1$ supplies at least $\ell^N>0$ roots counted with multiplicity. Taking a member gives $W$ with $|W|\le1$ and $G(W)=b$.
- `SeparatedRootsAdditivePoly.lean:10–51` first uses $G$ itself at radius $1$ and $d=\ell^{M+h}$, where the weight is $1$. This supplies at least $\ell^{M+h}$ roots in the unit ball, with multiplicity. For this same $G$ and each center $W$ in that multiset, the small-ball result at the original $\rho$ bounds the size of a cluster by $\ell^M$. The named multiset-selection input turns these two bounds into at least $\ell^h$ distinct roots with pairwise distance greater than $\rho$.

The next assembly calls the unit-ball result at the target $b=t^{\prime}/t$ and the separated-root result with the same coefficient list, the same $G$, and the original $\rho$. In the first branch it untilts a preimage of the solution $W$ and uses the polynomial approximation at that preimage. In the second it transports the separated roots to the prescribed tilt quotient. [Source ranges](../sources/SOURCES.md#closed-ball-root-count-source)

The Taylor coefficient estimate and the separated-point selection are used as named [Lean] inputs. The exact root tower, simple-root Hensel lifting, Eisenstein irreducibility and the crystalline norm results retain their existing scope. The R3 label here records reading of the specified source bodies. Kernel replay, compiled reachability from `Main` and independent mathematical review are [Open]. [Reading scope and source fingerprints](../sources/SOURCES.md#closed-ball-root-count-source) · [Simple-root lifting](06-stepanovs-method-and-multiplicity.md#64171-from-adic-completeness-to-a-local-norm-solution) · [Chapter 6](06-stepanovs-method-and-multiplicity.md)

For a complete discretely valued base field of characteristic zero, the slope groups descend to monic factors over the base and give a single-segment test. [Newton slope factorization and single-segment irreducibility](NEWTON_SLOPE_FACTORIZATION_TEXTBOOK_EN.md)

A restricted power series on the closed unit disc has the same zeros and orders as its monic prepared polynomial, to which the count above applies. [Weierstrass division and preparation on the closed unit disc](WEIERSTRASS_DIVISION_AND_PREPARATION_ON_THE_CLOSED_DISC_TEXTBOOK_EN.md)
