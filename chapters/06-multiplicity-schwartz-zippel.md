# Chapter 6 companion. Multiplicity Schwartz–Zippel on a finite grid

## Motivation

Stepanov’s method constructs a nonzero auxiliary function and forces its initial local Taylor coefficients to vanish. Order at least $m$ at $N$ points on a smooth projective curve costs at least $mN$ in the zero divisor. In Chapter 6, §6.4.2, Step 1 uses Lemma 6.1(4) to obtain this order at the rational points where the clearing factor is nonzero. The degree of the pole divisor then bounds the total zero degree. On a product grid the corresponding budget uses the total degree of a polynomial and the side length of the grid. [Stepanov’s motivation](06-stepanovs-method-and-multiplicity.md#611-why-multiplicity-beats-the-trivial-bound-without-algebraic-geometry) · [Chapter 6, §6.4.2](06-stepanovs-method-and-multiplicity.md#stepanov-auxiliary-vanishing)

## A grid by hand

Take $a,b\in\mathbb F_5$ and $P(X,Y)=(X-a)^2(Y-b)$. At $(u,v)$ the translated polynomial is
$$
((u-a)+S)^2((v-b)+T).
$$
The first factor starts in degree two at $u=a$ and has nonzero constant term otherwise. The second starts in degree one at $v=b$ and has nonzero constant term otherwise. Multiplying gives the complete count.

| Points | Number | First nonzero total degree | Contribution |
| --- | ---: | ---: | ---: |
| $(a,b)$ | 1 | 3 | 3 |
| $u=a$, $v\ne b$ | 4 | 2 | 8 |
| $u\ne a$, $v=b$ | 4 | 1 | 4 |
| $u\ne a$, $v\ne b$ | 16 | 0 | 0 |

The intersection has initial term $S^2T$. The total is $3+8+4=15=3\cdot5$, with nine distinct zeros. In the fiber $X=a$ the original polynomial in $Y$ is identically zero. Taking the coefficient of $S^2$ in $P(a+S,Y)$ recovers $Y-b$. This is the operation the proof uses on a general fiber.

## Definitions

Let $K$ be any field and $X=(X_1,\ldots,X_n)$. For $\alpha\in\mathbb N^n$ write $X^\alpha=\prod_iX_i^{\alpha_i}$ and $|\alpha|=\sum_i\alpha_i$. A polynomial has finite support, the set of indices with nonzero coefficient. Its total degree for a nonzero polynomial is the greatest $|\alpha|$ in its support. [Chevalley–Warning, degree convention](05-chevalley-warning.md#definitions-expository)

For $a\in K^n$, **translation at $a$** is the $K$-algebra map $K[X]\to K[Z]$ given by $X_i\mapsto a_i+Z_i$. The map $Z_i\mapsto X_i-a_i$ is its inverse, since both compositions fix the generators and scalars. Expanding each monomial shows that translation cannot raise total degree. The same fact for the inverse gives degree preservation. For $P\ne0$ the translated support is therefore nonempty and finite, and we define
$$
\operatorname{mult}(P,a)=\min\{|\alpha|:[Z^\alpha]P(a+Z)\ne0\}.
$$
It lies between $0$ and $\deg P$, and is zero exactly when the constant coefficient $P(a)$ is nonzero.

The **Hasse derivative** $D^\alpha P$ is the coefficient $[Z^\alpha]P(X+Z)$ in $K[X][Z]$, with $X$ and $Z$ independent. By the binomial theorem,
$$
D^\alpha X^\gamma=
\begin{cases}
\displaystyle\left(\prod_i\binom{\gamma_i}{\alpha_i}\right)X^{\gamma-\alpha}
 & \text{if }\alpha_i\le\gamma_i\text{ for every }i,\\
0 & \text{otherwise}.
\end{cases}
$$
The binomial coefficients are natural numbers mapped into $K$. Evaluating coefficients at $X=a$ gives $(D^\alpha P)(a)=[Z^\alpha]P(a+Z)$. Order at least $m$ means that all these coefficients with $|\alpha|<m$ vanish. That condition also makes sense for zero, whose entire translated polynomial vanishes. [Definition 2, equation (1), and Definition 3, PDF pp. 6–7](https://arxiv.org/pdf/0901.2529v2#page=6)

## Local facts and the one-variable budget

<a id="multiplicity-product"></a>

**Multiplicities add under products.** Let $P,Q\ne0$, and let $P_r,Q_s$ be the first nonzero homogeneous parts of their translations at $a$. The translation of $PQ$ is the product of the translations. It has no terms below degree $r+s$, and its homogeneous part in degree $r+s$ is $P_rQ_s\ne0$, since $K[Z]$ is a domain. Hence
$$
\operatorname{mult}(PQ,a)=\operatorname{mult}(P,a)+\operatorname{mult}(Q,a).
$$

<a id="hasse-order-loss"></a>

**Hasse differentiation lowers order by at most the order of the operator.** For $P$ and $D^\alpha P$ nonzero,
$$
\operatorname{mult}(D^\alpha P,a)\ge\max\{0,\operatorname{mult}(P,a)-|\alpha|\}.
$$
Indeed, translation commutes with $D^\alpha$. Extracting $[U^\alpha]$ from $P(a+Z+U)$ gives both the translate of $D^\alpha P$ and the Hasse derivative in $Z$ of the translate of $P$. By the binomial formula each surviving monomial loses exactly $|\alpha|$ in total degree. Cancellation can only raise the least surviving degree. The resulting vanishing of coefficients below the stated bound holds also when the derivative is zero. [Lemma 5, PDF p. 8](https://arxiv.org/pdf/0901.2529v2#page=8)

<a id="restriction-order"></a>

**Restriction to the last coordinate can raise order.** Write $X=(X',T)$. If $Q(u,T)$ is a nonzero polynomial, then
$$
\operatorname{mult}(Q,(u,b))\le\operatorname{mult}(Q(u,T),b).
$$
Setting $Z'=0$ in $Q(u+Z',b+W)$ deletes all terms involving $Z'$ and preserves the degrees of the rest. This cannot lower the least surviving degree. [Corollary 7, PDF p. 9](https://arxiv.org/pdf/0901.2529v2#page=9)

<a id="univariate-budget"></a>

**One variable.** For $f\in K[T]$ nonzero and $b\in K$, write $f(b+W)=W^rg(W)$ with $g(0)\ne0$. Substituting $W=T-b$ shows that $r=\operatorname{mult}(f,b)$ is the exponent of the irreducible $T-b$ in $f$. The factor-exponent description from Mason–Stothers applies over any field. For distinct $b$ in a finite set $A$ the monic linear factors are distinct, so the product of their powers divides $f$. Taking degrees gives
$$
\sum_{b\in A}\operatorname{mult}(f,b)\le\deg f.
$$
[Mason–Stothers, factor exponents](06-mason-stothers.md#definitions) · [Lemma 8, base case, PDF p. 9](https://arxiv.org/pdf/0901.2529v2#page=9)

## Multiplicity Schwartz–Zippel

<a id="grid-theorem"></a>

**Theorem [Expository].** Let $K$ be any field, $n\ge1$, and $P\in K[X_1,\ldots,X_n]$ nonzero of total degree $d$. For every nonempty finite $A\subseteq K$,
$$
\sum_{a\in A^n}\operatorname{mult}(P,a)\le d|A|^{n-1}.
$$

**Proof.** Put $s=|A|$. The case $n=1$ is the one-variable budget. For $n\ge2$ separate the last variable $T=X_n$ and write
$$
P(X',T)=\sum_{j=0}^t P_j(X')T^j,\qquad P_t\ne0.
$$
Each monomial of $P_t$ acquires $t$ extra degrees in $P$, so $\deg P_t\le d-t$. Fix $u\in A^{n-1}$ and let $r_u=\operatorname{mult}(P_t,u)$. Choose $\alpha\in\mathbb N^{n-1}$ of order $r_u$ with $(D^\alpha P_t)(u)\ne0$. The translated support of $P_t$ guarantees such an index.

Use this same $\alpha$ for the whole fiber above $u$. Extracting the Hasse coefficient in the first $n-1$ variables gives
$$
Q(X',T)=D^{(\alpha,0)}P(X',T)=\sum_{j=0}^t (D^\alpha P_j)(X')T^j.
$$
Thus $q_u(T)=Q(u,T)$ has degree exactly $t$, since its leading coefficient is $(D^\alpha P_t)(u)$. In particular $q_u$ and $Q$ are nonzero, even if the original slice $P(u,T)$ is the zero polynomial. For every $b\in A$, order loss and restriction give
$$
\operatorname{mult}(P,(u,b))\le r_u+\operatorname{mult}(Q,(u,b))
\le r_u+\operatorname{mult}(q_u,b).
$$
Sum on $b$ and use the one-variable budget to obtain the fiber bound $sr_u+t$. Sum next on $u$ using the product-set grouping of Chevalley–Warning, now with values in $\mathbb N$. The induction hypothesis on $P_t$ gives
$$
\begin{aligned}
\sum_{(u,b)\in A^{n-1}\times A}\operatorname{mult}(P,(u,b))
&\le s\sum_{u\in A^{n-1}}r_u+t s^{n-1}\\
&\le s(d-t)s^{n-2}+t s^{n-1}=d s^{n-1}.
\end{aligned}
$$
$\square$ [Chevalley–Warning, Lemma 2](05-chevalley-warning.md#lemmas-expository) · [Lemma 8 and its fiber inequality (2), PDF pp. 9–10](https://arxiv.org/pdf/0901.2529v2#page=9)

## Zeros, sampling and interpolation

<a id="grid-consequences"></a>

**Ordinary zero count.** Each zero contributes at least one, giving at most $d s^{n-1}$ zeros on the grid. More generally the number of grid points of order at least $m\ge1$ is at most $d s^{n-1}/m$.

**Uniform independent coordinates.** Each of the $n$ coordinates is uniform on $A$, independently, so each point has probability $s^{-n}$. For fixed nonzero $P$ the probability of detecting nonzeroness by evaluation satisfies
$$
\Pr(P(a)\ne0)\ge\max\{0,1-d/s\}.
$$
The probability of a zero is at most $\min\{1,d/s\}$. Normalizing the weighted count gives $\mathbb E[\operatorname{mult}(P,a)]\le d/s$.

**Interpolation threshold.** Let $m\ge1$ be an integer and $P$ a polynomial of degree at most $d$. Suppose every translated coefficient of degree less than $m$ vanishes at every grid point. If $P\ne0$, then $m s^n\le d s^{n-1}$ and $ms\le d$. Thus $d<ms$ forces $P=0$. Applied to a difference, this proves uniqueness among polynomials of degree at most $d<ms$ with the same Hasse coefficients of orders less than $m$ on the grid. [Corollary 9 for the full field, PDF p. 10](https://arxiv.org/pdf/0901.2529v2#page=10)

**An ordinary interpolation calculation.** In the running example take $U=\{a,a+1,a+2\}$ and $V=\{b,b+1\}$. Apply the weighted coefficient formula from Cauchy–Davenport with degrees $(2,1)$. The contributing pairs $(a+1,b+1)$ and $(a+2,b+1)$ have values $1$ and $4$, and denominators $-1$ and $2$. Their weighted sum is $-1+4/2=1$ in $\mathbb F_5$, recovering $[X^2Y]P$. The grid coefficient formula uses ordinary values on the smaller rectangle. The multiplicity count uses the translated coefficients on the full grid. [Cauchy–Davenport’s grid coefficient lemma](17-cauchy-davenport.md#lemma-the-highest-coefficient-detected-by-a-grid)

## Characteristic and boundary cases

- **Positive characteristic.** For $P=X^p$ in characteristic $p$, the translation at zero is $Z^p$ and has order $p$. Every positive-order iterated ordinary derivative is zero, since the first one is $pX^{p-1}=0$. Yet $D^pP=1$. The relation $p!D^pP=(d/dX)^pP$ gives $0=0$ in characteristic $p$. The coefficient definition works in every characteristic.
- **Nonzero constants.** The order is zero everywhere, $d=0$, and evaluation detects nonzeroness with probability one.
- **One variable.** The result is exactly the root-multiplicity budget, with $s^0=1$. Roots outside $A$ are unnecessary for the bound.
- **$d\ge s$.** The probability lower bound clips to zero. The nonzero polynomial $\prod_{c\in A}(X_1-c)$ of degree $s$ vanishes everywhere on $A^n$. Its $m$th power has order exactly $m$ at every grid point and degree $ms$. Thus strictness in the interpolation threshold is necessary.
- **The zero polynomial.** Its translated support is empty, so the finite least-degree definition and the nonzero-polynomial bound are inapplicable. The coefficient condition in the interpolation statement still makes sense.

## Return to Chapter 6

Step 1 of §6.4.2 uses Lemma 6.1(4) on $\Phi$ after proving $\Phi\ne0$. This converts the coefficient conditions at eligible points to zero-divisor contributions, which are compared with the pole budget. In A2, directional Hasse coefficients also enter the term bound for theta substitutions. The integer-chain <code>LowTermBound</code> concerns a lattice after iterating integral and local estimates and is used in the ramified lattice estimate. The grid theorem is classical finite-field-method background and supplies no RH input. [Lemma 6.1](06-stepanovs-method-and-multiplicity.md#641-hasseschmidt-derivations-and-the-multiplicity-criterion) · [Actual integer-chain estimate, Chapter 8](08-divisibility-at-inert-primes.md#845-from-the-single-kernel-expansion-to-the-low-term-lattice-bound-lowtermbound)

The pinned Lean proof of ordinary Schwartz–Zippel separates fibers according to whether the leading coefficient vanishes. Its numerator counts distinct zeros. The weighted induction above follows Dvir, Kopparty, Saraf and Sudan. [Source map](../sources/SOURCES.md#ch06-multiplicity-schwartz-zippel-sources)
