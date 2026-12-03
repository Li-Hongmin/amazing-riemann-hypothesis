# 8.4.10.3 Hasse iteration, prime-power generators, and common kernels

**Motivation [Expository].** In characteristic $p$, the ordinary $p$-fold derivative of every polynomial is zero. Yet the coefficient of $U^p$ in $(X+U)^p$ is $1$. Translation keeps the coefficient that ordinary iteration multiplies by $p!$. Which translation coefficients suffice to detect that a polynomial depends only on $X^{p^r}$? There are exactly $r$ prime-power orders to test. The distinction matters for reading the jet pairing and the minor-capacity bounds in Chapter 8. [Lemma 6.1](06-stepanovs-method-and-multiplicity.md#641-hasseschmidt-derivations-and-the-multiplicity-criterion) · [Directional pairing and capacity](08-divisibility-at-inert-primes.md#84101-from-directional-hasse-coefficients-to-minor-capacity)

## Two hand calculations

**Example 1 [Expository].** Over $\mathbb F_2$, take $F=X^4+X^2$. One translation gives
$$
F(X+U)=X^4+X^2+U^2+U^4.
$$
Thus $H_0F=F$, $H_2F=H_4F=1$, and every other positive-order Hasse coefficient is zero. Every positive ordinary derivative of $F$ vanishes. At the origin the multiplicity is exactly two by Lemma 6.1(4). The first prime-power test, $H_1F=0$, places $F$ in $\mathbb F_2[X^2]$. The next test, $H_2F=1$, detects that $F$ fails to lie in $\mathbb F_2[X^4]$. Also $H_1\circ H_1=0$ as an operator, while $H_2$ is nonzero. A carry from the units digit has erased the composition coefficient $2$. In contrast $H_2\circ H_1=H_3$, since $\binom{3}{1}=1$ in $\mathbb F_2$. For example, on $X^3$ this composition sends $X^3$ to $X^2$ and then to $1$. [Multiplicity criterion](06-stepanovs-method-and-multiplicity.md#641-hasseschmidt-derivations-and-the-multiplicity-criterion)

**Example 2 [Expository].** Take $K=\mathbb F_p(t)$ with $t$ transcendental and use $U$ for the translation parameter. For $A=tX^{p^2}$ and $B=X^{2p-1}$ the complete translations are
$$
\begin{aligned}
 A(X+U)&=tX^{p^2}+tU^{p^2},\\
 B(X+U)&=(X^p+U^p)\sum_{i=0}^{p-1}\binom{p-1}{i}X^{p-1-i}U^i.
\end{aligned}
$$
In particular $H_1A=H_pA=0$ and $H_{p^2}A=t$. All positive ordinary derivatives of $A$ are zero. Since $t$ has order one at $t=0$ and a $p^2$-th power in $K$ has order divisible by $p^2$, $t$ has no $p^2$-th root in $K$. The coefficient of $X^{p^2}$ in a polynomial $p^2$-th power would be the $p^2$-th power of its coefficient at $X$. Thus $A$ lies in $K[X^{p^2}]$ and has no polynomial $p^2$-th root in $K[X]$.

The second translation gives $H_pB=X^{p-1}$ and $H_{2p-1}B=1$. Applying $H_1$ another $p-1$ times to $H_pB$ gives $(p-1)!$, a unit in $K$. In this case the order $2p-1$ is built from the digit $p-1$ at position zero and the digit $1$ at position one. Ordinary iteration to order $2p-1$ gives zero on $B$, since the ordinary $p$-fold derivative is already zero.

## Definitions and the iteration identity

For a field $K$ and $F\in K[X]$, put $H_nF=[U^n]F(X+U)$. For a finite list of directions $b_i\in K^d$ and a polynomial $Q$ in $d$ coordinates, set
$$
 H^b_\beta Q=[\mathbf U^\beta]Q\left(\mathbf X+\sum_i b_i U_i\right).
$$
A2 calls the nested polynomial before coefficient extraction `shiftPoly b Q` and calls its coefficient `hasseDir b β Q`. Write $H_{i,n}$ for the order $n$ operator in coordinate direction $e_i$. The order zero operator is the identity and $H_1$ is the ordinary derivative. [A2 translation and pinned library](../sources/SOURCES.md#ch08-hasse-iteration-sources) · [Dvir–Kopparty–Saraf–Sudan, arXiv:0901.2529v2, printed PDF p. 6, Definition 2 and (1)](https://arxiv.org/pdf/0901.2529v2#page=6)

**Lemma (iteration) [Expository].** For nonnegative $a,b$,
$$
H_a\circ H_b=\binom{a+b}{a}H_{a+b}.
$$
Here and below integer coefficients in operator identities are interpreted in the coefficient field.

**Proof (the coefficient comparison of Lemma 6.1(2)).** In $F((X+S)+T)$, first take $[T^b]$ and then $[S^a]$. The result is $[S^a](H_bF)(X+S)=H_a(H_bF)$. In the same polynomial written as $\sum_m(H_mF)(X)(S+T)^m$, only $m=a+b$ contributes to $[S^aT^b]$, with coefficient $\binom{a+b}{a}$. This proves the identity and also shows that the operators commute. The same comparison in a fixed direction $v$ uses $Q(\mathbf X+Sv+Tv)$ and gives the same scalar law. $\square$ [Chapter 6, Lemma 6.1(2)](06-stepanovs-method-and-multiplicity.md#641-hasseschmidt-derivations-and-the-multiplicity-criterion) · [Dvir–Kopparty–Saraf–Sudan, arXiv:0901.2529v2, pp. 7–8, Proposition 4(4)](https://arxiv.org/pdf/0901.2529v2#page=7)

**The two library proofs [Lean, read].** In the pinned Mathlib file, `Polynomial.hasseDeriv` starts with a linear sum on monomials. The coefficient rule is $[X^i]H_kF=\binom{i+k}{k}[X^{i+k}]F$. The body of `hasseDeriv_comp` tests the two linear maps on $X^m$. It compares $\binom{m}{b}\binom{m-b}{a}$ with $\binom{a+b}{a}\binom{m}{a+b}$. When $m<a+b$ the proof splits at $m<b$ to see which binomial on the left is zero. In range it proves the equality of natural-number products by injecting them into $\mathbb Q$ and using the factorial formula `Nat.cast_choose`. The identity then acts over the original semiring. The divisions occur in the rational arithmetic proof. For `factorial_smul_hasseDeriv`, Mathlib inducts on $k$ and compares coefficients using `coeff_derivative`, `hasseDeriv_coeff`, binomial symmetry and `Nat.choose_succ_right_eq`. Its conclusion is $D^{\circ k}=k!H_k$ for the ordinary derivative $D$, including when the scalar $k!$ is zero. [Pinned proofs and direct inputs](../sources/SOURCES.md#ch08-hasse-iteration-sources) · [Mathlib, HasseDeriv.lean:128–173](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Polynomial/HasseDeriv.lean#L128-L173)

## Prime-power generators

**Lemma [Expository].** Suppose $\operatorname{char}K=p>0$. Write the base-$p$ digits of $n$ as $n=\sum_{j\ge0}n_jp^j$, with $0\le n_j<p$, and set $E_j=H_{p^j}$. Then
$$
 H_n=\left(\prod_{j\ge0}n_j!\right)^{-1}\prod_{j\ge0}E_j^{\circ n_j}.
$$
All products are finite after removing the zero digits, and the operator product is composition in any order. For $n=0$ it is the identity. Moreover $E_j^{\circ p}=0$ for every $j$.

**Proof.** Use Lucas's theorem as the input from §8.4.19, Lemma 8.19a(1), in its full digit form. Each binomial cast to $K$ is the product of binomials of the corresponding digits. At the first carry when adding $a$ and $b$, the corresponding digit of $a+b$ is smaller than the digit of $a$, so $\binom{a+b}{a}=0$ in $K$. Without carries each digit binomial is a unit because its top digit is less than $p$. The congruence passes through the prime field $\mathbb F_p\subseteq K$. For $1\le d<p$, the binomial $\binom{d p^j}{p^j}$ has value $d$ in $K$. Starting with $E_j^{\circ 0}=H_0$, the step from $d-1$ to $d$ multiplies by $d$. This gives
$$
 E_j^{\circ d}=d! H_{d p^j}\qquad(0\le d<p).
$$
At the next step, $\binom{p^{j+1}}{p^j}$ has value zero because its top digit at position $j$ is zero and the bottom digit there is one. Thus the $p$-th composition vanishes.

For the product over $j$, let $s=\sum_{i<j}n_i p^i$ be the partial index before inserting the block $n_jp^j$. In $\binom{s+n_j p^j}{n_jp^j}$ each digit binomial is either $\binom{n_j}{n_j}$ or a binomial with lower digit zero. Hence the scalar is $1$ in $K$. Repeatedly combining the disjoint blocks gives the factor $\prod_j n_j!$ times $H_n$. Every integer factor of each $n_j!$ is strictly less than $p$ and positive, so all the factorials are invertible in $K$. The scalar to invert is the product of the digit factorials, which can be a unit even when $n!$ vanishes. $\square$ [Chapter 8, Lemma 8.19a(1)](08-divisibility-at-inert-primes.md#8419-classifying-slice-coboundaries-and-the-lemmaone-supply) · [Mathlib, Lucas.lean:89–103](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Nat/Choose/Lucas.lean#L87-L103)

## The common kernel in one and several coordinates

**Theorem [Expository].** Let $K$ be any field of characteristic $p$ and let $r\ge0$. Then, as subspaces of $K[X]$,
$$
 \bigcap_{0\le j<r}\ker E_j
 =\bigcap_{1\le n<p^r}\ker H_n
 =K[X^{p^r}].
$$
In $K[X_1,\dots,X_d]$ for finite $d$, the coordinate version is
$$
 \bigcap_{\substack{1\le i\le d\\0\le j<r}}\ker H_{i,p^j}
 =K[X_1^{p^r},\dots,X_d^{p^r}].
$$
It is also the common kernel of the mixed coordinate operators $H_\alpha^{(e_1,\dots,e_d)}$ with $0\le\alpha_i<p^r$ for all $i$ and $\alpha\ne0$. Empty intersections mean the whole ambient ring.

**Proof.** Write $F=\sum_m c_m X^m$. From the monomial coefficient rule, the contribution of $c_mX^m$ to $H_{p^j}F$ is zero when $m<p^j$. Otherwise it is $\binom{m}{p^j}c_m X^{m-p^j}$. Lucas identifies the binomial in $K$ with the digit $m_j$ at position $j$. For a fixed $j$, the map $m\mapsto m-p^j$ is injective on $m\ge p^j$, so different monomials cannot cancel. A monomial with $c_m\ne0$ survives precisely when $m_j\ne0$. Consequently $H_{p^j}F=0$ for every $j<r$ exactly when every exponent in the support has its first $r$ digits zero. These exponents are the multiples of $p^r$, which yields $K[X^{p^r}]$.

Each $E_j$ for $j<r$ belongs to the set of operators with $1\le n<p^r$. Conversely, if the first $r$ generators kill $F$, write any such $H_n$ as the digit product just proved. Some digit is positive, and commutativity lets its generator act first on $F$. The result is zero. This proves the middle equality.

In several variables, for fixed $i$ and $j$ every monomial with exponent vector $\mathbf m$ and $m_i\ge p^j$ is sent to the monomial with exponent vector $\mathbf m-p^j e_i$, multiplied by the $j$-th digit of $m_i$. Other monomials contribute zero. Again the shift is injective on its domain, so the test imposes the same digit condition on each exponent vector separately. Testing every $i,j$ means that each coordinate exponent is a multiple of $p^r$. For the mixed family, distinct coordinate translations commute, and extracting their separate parameter coefficients gives $H_\alpha^{(e_1,\dots,e_d)}=\prod_i H_{i,\alpha_i}$. If one $\alpha_i$ is positive and less than $p^r$, that factor kills the polynomial in the displayed subring and may act first. Conversely, the mixed family contains every $H_{i,p^j}$ for $j<r$. This proves both coordinate descriptions. $\square$

## Boundaries and the Chapter 8 consumers

**The hypotheses of the kernel theorem [Expository].**

- Each digit test matters. If order $p^j$ is omitted for some $j<r$, $X^{p^j}$ passes the remaining prime-power tests and fails to lie in $K[X^{p^r}]$. In several variables the same example in coordinate $i$ isolates a missing test in that coordinate. In characteristic zero and $r\ge1$, the first ordinary derivative alone has kernel $K$ in one variable.
- The kernel uses polynomial identities. Evaluating the prime-power tests only at a point does not suffice for multiplicity $p^r$. In characteristic two, $X^3$ has $H_1(X^3)(0)=H_2(X^3)(0)=0$ but $H_3(X^3)(0)=1$, so its multiplicity there is three. Lemma 6.1(4) uses all orders below the requested multiplicity, including order zero. [Lemma 6.1(4)](06-stepanovs-method-and-multiplicity.md#641-hasseschmidt-derivations-and-the-multiplicity-criterion)
- A basis of directions gives the coordinate calculation in that basis, by writing $\mathbf X=\sum_i Y_i b_i$. A family spanning a proper subspace can leave untreated variables. For example, in two variables take both directions equal to $(1,1)$. The translation fixes $X-Y$ for every parameter, so all its positive directional coefficients vanish. For $r\ge1$, $X-Y$ has a degree-one term and lies outside $K[X^{p^r},Y^{p^r}]$. The number of direction labels alone cannot justify the coordinate conclusion.
- With $q=p^r$, write $K^q=\{c^q:c\in K\}$. By the Frobenius power law, the image $\{F^q:F\in K[X_1,\ldots,X_d]\}$ is $K^q[X_1^q,\ldots,X_d^q]$. Indeed coefficients in the image are $q$-th powers, and a polynomial with those coefficients has a preimage by taking a coefficient root for each of its finitely many terms and dividing the exponents by $q$. The kernel uses all of $K$ as coefficients. Equality with the power image for $r>0$ requires $K$ to be perfect, as the constant terms already show. Example 2 exhibits the coefficient obstruction. [Frobenius power law, Lemma 6.1(3)](06-stepanovs-method-and-multiplicity.md#641-hasseschmidt-derivations-and-the-multiplicity-criterion)

**The jet pairing [Lean, read].** For the archive's $Q,b,\beta,G$, `e_one_identity_of` supplies
$$
 \big\langle Q,\left(\prod_i\ell_{b_i}^{\beta_i}\right)G\big\rangle_{\rm jet}
   =\left(\prod_i\beta_i!\right)\big\langle H_\beta^b Q,G\big\rangle_{\rm jet}.
$$
The variable $\ell_{b_i}$ here denotes the linear form in the series variables formed from $b_i$. Write $\beta!=\prod_i\beta_i!$. With $D_i=\sum_h(b_i)_h\partial_{X_h}$, the coefficient recursion `hasseDir_dirD` also gives $\prod_i D_i^{\circ\beta_i}Q=\beta! H_\beta^b Q$ by successive unit increments from order zero. The derivations commute because they have constant coefficients. The scalar $\beta!$ in characteristic $p$ is zero exactly when some $\beta_i\ge p$. Thus a zero Hasse polynomial forces the left pairing to vanish, and a nonzero pairing forces a nonzero Hasse polynomial. If $\beta!$ is zero, the left pairing is zero for every $G$, even when $H_\beta^bQ$ is nonzero. This already occurs for $Q=X^4+X^2$, the coordinate direction, and $\beta=2$ in Example 1. When the multiplier is a unit, vanishing of the left pairing gives vanishing of the pairing with $H_\beta^bQ$ against the same $G$. This equation tests just that pairing for a fixed $G$. [Pairing proof and original notation](08-divisibility-at-inert-primes.md#84101-from-directional-hasse-coefficients-to-minor-capacity) · [A2 consumers](../sources/SOURCES.md#ch08-hasse-iteration-sources)

**Minor capacity and the low operator [Lean, read].** In the published capacity lemmas, exceeding the sum of the allowed hits forces the Hasse coefficient of the product of minors to be zero. Therefore a nonzero Hasse coefficient gives a necessary budget inequality. The two-copy minor example in §8.4.10.1 has allowed order two and a mixed coefficient $2AB$ that vanishes in characteristic two. An allowed budget by itself guarantees no nonvanishing. `Top.hitsCapPos` feeds the two Gauss entry bounds, and both it and `Top.hitsColumnsPos` feed `Top.entryB`. Independently, `Top.termBound` takes `e_one_identity` and `e_one_integral`. At each finite term `ETerm.term_bound` fixes $\beta$ from the low-linear-factor multiplicities, moves the factors across the pairing, and takes the coefficient $[X^n]H_\beta^b Q$ of the same low operator. The term proof uses the integrality projection on that coefficient. The subsequent `EntryStar_of` uses the separate support-degree input `HasseDegree` to recover an original exponent $n_0$. The normalization $\lVert(p:K)\rVert=p^{-1}$ of `TermBound` requires $(p:K)\ne0$ for its own prime $p$. The positive-characteristic examples here explain the algebra of Hasse detection. The displayed digit generation and kernel proofs are textbook background to these uses. [Finite term bound](08-divisibility-at-inert-primes.md#8452-from-a-finite-jet-expansion-to-entrystar) · [Capacity wrappers](08-divisibility-at-inert-primes.md#84101-from-directional-hasse-coefficients-to-minor-capacity) · [Integrality consumer](08-divisibility-at-inert-primes.md#84102-integral-hasse-coefficients-and-the-two-degrees-of-a-translation)

**Reading and review.** The cited production bodies are local source readings. The proofs of prime-power generation and the common kernel above are the book's [Expository] arguments. Independent review of this page is [Open]. The source register gives the archive and library pins and the scope of earlier technical evidence. [Source register](../sources/SOURCES.md#ch08-hasse-iteration-sources)
