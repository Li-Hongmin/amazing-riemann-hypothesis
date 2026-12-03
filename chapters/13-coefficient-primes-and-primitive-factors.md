<a id="ch13-coefficient-primes"></a>

# 13.4.35 Coefficient primes and primitive polynomial factors

Over a field, the leading coefficient and the monic irreducible factors recover a nonzero polynomial. Over a unique factorization domain, passing to the fraction field makes every nonzero constant invertible. Thus the field factorization forgets the primes common to the coefficients. It can also replace a polynomial such as $2X+1$ by $X+1/2$, whose coefficients lie outside the original ring. To recover the original polynomial, we read the constant exponents from its coefficients, carry the field exponents back to primitive representatives, and then determine the unit for those representatives.

## Two calculations

**An integer polynomial.** Start with
$$
f=-144X^3-192X^2-84X-12.
$$
Its coefficients in ascending order have the respective forms $-12$, $-12\cdot7$, $-12\cdot16$, $-12\cdot12$. Their positive gcd is $12$, since each is a multiple of $12$ and the constant coefficient has absolute value $12$. The exponents of $2$ in this order are $(2,2,6,4)$ and those of $3$ are $(1,1,1,2)$. The minima give $2$ and $1$. Every other prime has minimum zero by the constant coefficient. The actual primitive part is $h=-(12X^3+16X^2+7X+1)$.

In $\mathbb Q[X]$ let $P=X+1/2$ and $Q=X+1/3$. Their primitive representatives over $\mathbb Z$ are $p=2X+1$ and $q=3X+1$. Both are primitive by their constant coefficient $1$. Their distinct monic images up to scalars are linear and irreducible. Direct multiplication gives
$$
p^2=4X^2+4X+1,\qquad p^2q=12X^3+16X^2+7X+1,\qquad
f=-144P^2Q\quad\text{in }\mathbb Q[X].
$$
The quotient by $P^2$ is $-144Q$, which at $-1/2$ has value $24$. The quotient by $Q$ is $-144P^2$, which at $-1/3$ has value $-4$. Thus the next powers fail, and the displayed product accounts for every field factor. Back over $\mathbb Z[X]$, the quotients by $p^2$ and $q$ are $-12q$ and $-12p^2$. One further power in either case would survive the injection into $\mathbb Q[X]$, where it has just been ruled out. The coefficient product $2^2\cdot3$ is the chosen content and the primitive part is $-p^2q$, so the exact unit is $-1$:
$$
f=C(-1)C(2)^2C(3)p^2q.
$$
The leading coefficient identity is $-144=(-1)\cdot12\cdot2^2\cdot3$. The factors $2$ and $3$ coming from the leading coefficients of $p$ and $q$ contribute to this identity as scalars, even though $p$ and $q$ have content $1$.

**A polynomial with two coefficient variables.** Let $k$ be any field and let $u,v$ be independent indeterminates. Set $R=k[u,v]$, $K=k(u,v)$, and fix $\lambda\in k^\times$. Consider the polynomial in the separate variable $X$ given by
$$
f=\lambda u^2v\bigl(u^2vX^3+(u^2+2uv)X^2+(2u+v)X+1\bigr).
$$
The ring $k[u,v]$ is a UFD by two applications of the polynomial UFD theorem. The variable $u$ is prime because $R/(u)=k[v]$ is a domain, and the same test gives primality of $v$ using $k[u]$. The two primes are nonassociated, since the image of $v$ in $R/(u)$ is nonzero. Normalize coefficient polynomials by making the leading term's coefficient $1$ in a chosen monomial ordering on $u,v$. Every coefficient of $f$ is divisible by $u^2v$ and the constant coefficient is $\lambda u^2v$. Thus the respective minima for $u,v$ are $2,1$, attained at that coefficient, and every other minimum is zero. The chosen content is $u^2v$.

Put $p=uX+1$ and $q=vX+1$. The constant coefficients make both primitive. Squaring $p$ gives $u^2X^2+2uX+1$. Multiplying this by $q$ gives the polynomial in parentheses, so the actual primitive part is $h=\lambda p^2q$. In $K[X]$ the monic irreducibles $P=X+1/u$ and $Q=X+1/v$ are distinct, and
$$
f_K=\lambda u^4v^2P^2Q .
$$
After division by $P^2$, evaluation at $-1/u$ gives $\lambda u^4v^2(1/v-1/u)\ne0$. After division by $Q$, evaluation at $-1/v$ gives $\lambda u^4v^2(1/u-1/v)^2\ne0$. These tests hold in every characteristic because $u\ne v$. The exact quotients by $p^2$ and $q$ over $R$ are $\lambda u^2v q$ and $\lambda u^2v p^2$. The failed next powers over $K$ also fail over $R$. Thus the complete product is
$$
f=C(\lambda)C(u)^2C(v)p^2q .
$$
Here $\lambda=\operatorname{lc}(f)/(u^2v\cdot u^2\cdot v)$, a unit of $R$. The coefficient variables occur in the content and again in the leading coefficients of the primitive representatives. Their powers in the leading coefficient alone would give $4,2$, where the constant prime exponents are $2,1$.

## Definitions and inputs

Let $R$ be a UFD, meaning a domain in which each nonzero element has a finite prime factorization up to order and a unit, and let $K=\operatorname{Frac}(R)$. Write $a\sim b$ for association by a unit, $C(a)$ for the constant polynomial with value $a$, and $s_K$ for the image of $s$ under the injective coefficient map. The units of $R[X]$ are exactly $C(R^\times)$, since the degrees of nonzero products add. A prime is a nonzero nonunit that divides a product only if it divides at least one factor. Write $\nu_\pi(a)$ for the exponent of the associate class of a prime $\pi$ in $a\ne0$. Equivalently, $\pi^j\mid a$ exactly when $j\le\nu_\pi(a)$. We use this usual consequence of the existing prime-factor matching and cancellation in a UFD.

A nonzero polynomial is primitive if the common divisors of its coefficients are units. Fix a coefficient normalization and take $c=\operatorname{content}(f)$ to be the normalized gcd of the nonzero coefficients of the original $f\ne0$. Put $h=\operatorname{primPart}(f)$. The existing content theorem gives $c\ne0$, $f=C(c)h$ and $h$ primitive. The existing product and divisibility theorems say that products of primitive polynomials are primitive and that, for primitive $a\in R[X]$ and any $s\in R[X]$, $a_K\mid s_K$ implies $a\mid s$. They also give the equivalence of irreducibility of a primitive polynomial and of its image over $K$. These results apply with a nonmonic divisor. [Content, primitive part and quotient descent in §13.4.33](13-primitive-polynomial-lcm.md) · [The Gauss step of §19.3.18](19-published-layer-case-studies-ii.md#19318-cyclotomic-irreducibility-and-the-primitive-roots-minimal-polynomial)

For factorization existence and prime matching we use the existing polynomial UFD result. In the pinned Mathlib, the `Polynomial.uniqueFactorizationMonoid` instance at `UniqueFactorization.lean:92–94` chooses a normalized GCD structure on $R$ and applies `ufm_of_decomposition_of_wfDvdMonoid` using the polynomial GCD construction and the existing well-founded divisibility instance. Chapter 13 has already explained the degree and leading-coefficient measure, the ACCP supply of finite irreducible factorizations, and the additional prime input. The monic field factorization gives a monic irreducible $P$ its exponent $e_P(s_K)$, the largest $j$ with $P^j\mid s_K$ for $s\ne0$. [Field factorization and instance routes in §13.4.32](13-monic-polynomial-factorization.md) · [ACCP and the finite factorization supply in §13.4.34](13-principal-ideal-accp.md)

## Lemma — The two kinds of prime

The prime elements of $R[X]$ are precisely the constants $C(\pi)$ with $\pi$ prime in $R$, and the primitive positive-degree polynomials $q$ with $q_K$ irreducible in $K[X]$. The constant classes correspond bijectively to prime classes of $R$. The positive-degree classes correspond bijectively to the monic irreducibles of $K[X]$, by sending $q$ to $q_K/\operatorname{lc}(q_K)$.

**Proof.** The constant case uses `Polynomial.prime_C_iff`. Its forward direction applies the retraction given by evaluation at zero. For the reverse direction, reduction modulo $\pi$ gives the domain $(R/(\pi))[X]$, and its kernel is $(C(\pi))$ by coefficientwise divisibility. The pinned proof uses the image of the same principal ideal. Its extension lemma uses the first coefficient outside the prime ideal in each factor to detect a coefficient outside the ideal in their product. Constant associates correspond exactly, because units of $R[X]$ are constant. Equivalently, under the two UFD instances, $C(a)$ is irreducible precisely when $a$ is irreducible. [Mathlib, Polynomial/Basic.lean:686–695](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Polynomial/Basic.lean#L686-L695)

If $q$ is a positive-degree prime, it is irreducible. In $q=C(\operatorname{content}(q))\operatorname{primPart}(q)$ the primitive part still has positive degree, hence is a nonunit. Irreducibility forces the content factor to be a unit, so $q$ is primitive. Its image is irreducible by the primitive Gauss criterion. Conversely the same criterion makes a primitive $q$ with irreducible image irreducible in $R[X]$. In the existing polynomial UFD, irreducibles are prime.

For every monic irreducible $P\in K[X]$, clear its finitely many denominators with a single nonzero $d\in R$. Take $b\in R[X]$ with $b_K=C(d)P$. The original content split of $b$ makes $q=\operatorname{primPart}(b)$ a primitive polynomial with $q_K=C(d/\operatorname{content}(b))P$. In particular $q$ has positive degree and gives the required prime class. If $q$ and $r$ are two primitive representatives of the same $P$, then $q_K$ and $r_K$ divide each other. Primitive-divisor descent in both directions gives $q\mid r$ and $r\mid q$. Multiplicative cancellation gives a unit relating them, which is a constant in $R^\times$. Conversely an $R[X]$-unit relating the two becomes a scalar in $K^\times$, and the two monic field associates then agree. Degree separates the two kinds of classes. $\square$

[§13.4.36](13-finite-common-denominator-polynomial-lift.md#ch13-common-denominator) constructs the pair $d,b$ used above from the finite support of the original $P$. Its image equation determines $b$ for the chosen $d$, and $b$ has the same degree as $P$.

## Theorem — Both sets of exponents and the exact unit

Fix one representative $\pi$ of every prime class of $R$ and one primitive representative $q_P$ of every monic irreducible $P$ of $K[X]$. For each nonzero $f=\sum_i f_i X^i\in R[X]$ define
$$
m_\pi=\min_{i:\, f_i\ne0}\nu_\pi(f_i),\qquad n_P=e_P(f_K).
$$
For every $j\in\mathbb N$,
$$
\begin{aligned}
 C(\pi)^j\mid f
  &\quad\Longleftrightarrow\quad \pi^j\mid c
   \quad\Longleftrightarrow\quad j\le m_\pi,\\
 q_P^j\mid f
  &\quad\Longleftrightarrow\quad q_P^j\mid h
   \quad\Longleftrightarrow\quad P^j\mid f_K
   \quad\Longleftrightarrow\quad j\le n_P .
\end{aligned}
$$
Both families have finite support. Put $A=\prod_\pi\pi^{m_\pi}$ and $B=\prod_P q_P^{n_P}$, using just the positive exponents and taking an empty product to be $1$. There are unique $\epsilon_c,\epsilon_h\in R^\times$ with $c=\epsilon_c A$ and $h=C(\epsilon_h)B$. In particular
$$
 f=C(\epsilon)C(A)B,\qquad
 \epsilon=\epsilon_c\epsilon_h,\qquad
 \epsilon=\frac{\operatorname{lc}(f)}
 {A\prod_P\operatorname{lc}(q_P)^{n_P}}\quad\text{in }K .
$$
The quotient in $K$ is the image of a unit of $R$. The displayed exponents give multiplicities in the original $R[X]$ prime factorization, including a zero count for each class absent from $f$.

**Proof of the exponent statements.** The power $C(\pi)^j$ is $C(\pi^j)$. Divisibility by it is precisely the condition $\pi^j\mid f_i$ for every coefficient $f_i$. Zero coefficients satisfy this at all $j$. The remaining index set is finite and nonempty, and $\pi^j\mid f_i$ on it exactly when $j\le\nu_\pi(f_i)$ everywhere. The gcd property identifies the same condition with $\pi^j\mid c$. This proves the first line and $m_\pi=\nu_\pi(c)$ for every coefficient prime.

For the second line, $q_P^j$ is primitive by closure under products, including $q_P^0=1$. Extension of coefficients carries any quotient in $R[X]$ to a quotient in $K[X]$. In $K[X]$, the image of $q_P^j$ differs from $P^j$ by a nonzero constant and $f_K=C(c)h_K$ differs from $h_K$ by a nonzero constant. Thus any one of these divisibilities over $K$ gives the others. Apply primitive-divisor descent with divisor $q_P^j$ and dividend $f$ or $h$. This gives divisibility of each of the same two polynomials over $R$, reflecting every power test. In particular $n_P=e_P(h_K)$, and the failure at $j=n_P+1$ holds on both original objects. The field power theorem gives the equivalence with $j\le n_P$.

The quotient descends on the same objects as well. If $f_K=P^j S$ and $\alpha=\operatorname{lc}((q_P)_K)$, write $f=q_P^j D$ and $h=q_P^j E$ with the quotients supplied by descent. Cancellation gives $D=C(c)E$. Over $K$ the exact identities are $D_K=C(\alpha^{-j})S$ and $E_K=C(c^{-1}\alpha^{-j})S$. These scalar corrections retain $q_P$ as the divisor over $R$.

The constant support is finite by factorization of $c$ in $R$, and the other support is finite by factorization of $f_K$. By the lemma every prime class of $R[X]$ is indexed exactly once. In any prime factorization, the exponent of a prime equals the largest power dividing the element, by the existing uniqueness of prime matching applied to a factorization of a quotient. Thus the two sets of powers identify every occurrence of every prime class. In the factorization of $h$, no constant prime occurs because $h$ is primitive, and the exponents of the other primes are precisely the same $n_P$. Consequently $c\sim A$ and $h\sim B$. Their units exist by these associations and, since $A$ and $B$ are nonzero, are unique by cancellation. Substituting both exact equalities into $f=C(c)h$ proves the unit formula, and taking leading coefficients gives the quotient in $K$.

Multiplying a representative $\pi$ by a unit $u$ or a representative $q_P$ by a constant unit $C(w)$ leaves all the power tests unchanged. The corresponding change in $\epsilon$ is multiplication by $u^{-m_\pi}$ or $w^{-n_P}$, respectively. The multiset of associate classes, and the polynomial obtained after restoring the unit, are independent of these choices. $\square$

**The pinned normalized multiset [Lean, read].** If we use the pinned coefficient normalization and choose $C(\pi)$ and $q_P$ fixed by polynomial normalization, the same counts specify exactly `normalizedFactors f`. The first choice is possible because polynomial normalization multiplies by the constant normalizing unit of the leading coefficient. For the second, normalizing a primitive representative leaves it in the same class and preserves primitivity. The pinned `normalizedFactors` maps `normalize` over the chosen prime multiset. The power tests above give the counts in `count_normalizedFactors_eq`, including count zero. Its product is associated to $f$ by `prod_normalizedFactors`. The formula for $\epsilon$ tells which constant unit recovers $f$ itself from that product. Polynomial normalization over $R$ normalizes the leading coefficient within its associate class. It gives a monic associate exactly when that coefficient is a unit. [Mathlib normalization and count declarations](../sources/SOURCES.md#ch13-coefficient-primes-sources)

## Return to the original consumers

**The field case in the Green-label construction [Lean, read].** If $R=F$ is a field, there are no coefficient prime classes, $c=1$ and $h=f$. The primitive representatives can be chosen monic, so $\epsilon=\operatorname{lc}(f)$. For the original $f\in(\mathbb Z/g\mathbb Z)[X]$ in A2's `squarefree_series` at `HarishChandraSeriesLabelExistsUniqueGLn.lean:178–226`, $g$ is prime, $f$ is monic, $f(0)\ne0$, and $f$ is squarefree. At line 187 the source takes the actual `normalizedFactors f`. Lines 191–199 use membership to recover an irreducible normalized divisor $P$ of the same $f$. Normalization makes $P$ monic, and $f(0)=P(0)q(0)$ forces $P(0)\ne0$. The product of the projected list is associated to $f$ at line 217, and the two monic polynomials agree at line 219. This is the field case of the exact recovery with $\epsilon=1$. The source uses the same product for the rank sum at line 221 and the same multiset for absence of repetitions at line 225. In the reverse comparison, line 256 calls the original `factors_prod` at lines 116–127 on the projected list of the other witness, returning the same factor multiset up to list order. The third clause in `label_main` at lines 271–273 forwards that list. The weight estimate `wtC_eJ_le` at `HarishChandraSeriesWeightLeSquarefree.lean:88–95` uses its degree sum and the singleton series for the original $f$. The general-ring exponent and unit formulas explain this field specialization. [Original Green-label proof](13-greens-theorem-and-the-literature-layer.md#13426-unique-polynomial-labels-and-squarefree-harishchandra-series) · [Fixed declarations](../sources/SOURCES.md#ch13-coefficient-primes-sources)

**The two Gauss inputs in the existing chapters.** In §19.3.18 the primitive irreducibility and divisibility steps apply to the monic integer minimal polynomials of $z$ and $z^p$ before reduction modulo $p$. Because they are monic, they are their own primitive representatives. This makes their original classes agree with the corresponding monic rational classes used in the proof. Chapter 12 uses the integrally closed, monic-dividend lift. In A2's `ExistsCoprimeMulIsIntegralOfPadicIntegral.lean:13–23` the local minimal polynomial divides a monic integral equation. Its leading coefficient is $1$, so the lifted polynomial maps to that same local minimal polynomial, and the source obtains the integral coordinate of the original rational coefficient. The calculation here with $2X+1$ uses primitive-divisor descent and retains the nonmonic representative. [Chapter 19, §19.3.18](19-published-layer-case-studies-ii.md#19318-cyclotomic-irreducibility-and-the-primitive-roots-minimal-polynomial) · [Chapter 12, monic fraction-field factors](12-galois-representations-and-local-langlands.md#why-monic-fraction-field-factors-descend-to-the-coefficient-ring)

## Remarks on the hypotheses

- **Primitivity is needed for the field test.** Over $\mathbb Z$ the polynomial $2(X+1)$ maps to an irreducible in $\mathbb Q[X]$, where $2$ is a unit. It is reducible over $\mathbb Z[X]$. Its image divides $(X+1)_K$, but $2(X+1)$ cannot divide $X+1$ in $\mathbb Z[X]$ because the constant coefficient of every multiple of $2(X+1)$ is even. The primitive representative $X+1$ passes the descent test. The primitive $2X+1$ has no monic integral associate since its leading coefficient is a nonunit.
- **Zero and constants.** For $f=0$ every power of every prime divides it and the coefficient support is empty. The finite exponent reconstruction therefore has domain $f\ne0$. The pinned conventions `primPart 0 = 1` and `normalizedFactors 0 = 0` (the empty multiset) give no finite maximal exponents for zero. For a nonzero constant $C(a)$, the only coefficient is $a$, its image in $K[X]$ is a unit, and the proof gives just the coefficient-ring factorization with its unit.
- **A GCD domain can lack irreducible factorizations.** For a field $k$, let $t_n=t^{1/2^n}$ be compatible indeterminates with $t_n=t_{n+1}^2$. Take the increasing union $V=\bigcup_{n\ge0} k[t_n]_{(t_n)}$ inside the union of their fraction fields. The embeddings preserve the local rings because a denominator nonzero at $t_n=0$ remains nonzero at $t_{n+1}=0$. Every nonzero element at stage $n$ is $t_n^m$ times a unit there, with $m\ge0$. The order $m/2^n$ is independent of stage, adds under multiplication, and is zero precisely for units of $V$. For any two nonzero elements use a common stage. The one with smaller order divides the other there, and hence is their gcd in $V$. The gcd with zero is represented by the other input. Each nonzero nonunit $a=t_n^m b$ has $m>0$ and splits as $t_{n+1}^m(t_{n+1}^m b)$, two positive-order nonunits. There are no irreducible elements in $V$. The constant polynomial $C(t)$ has no finite factorization into irreducibles in $V[X]$, because all factors in such a factorization would have degree zero and a nonunit constant still splits. Content and primitive-divisor descent survive, while factorization existence and reconstruction of $C(t)$ by the stated products fail.

## Attribution and status

The classical background is Gauss's lemma and the polynomial UFD theorem. The Stacks Project gives the localization comparison and the polynomial-ring theorem in *Commutative Algebra*, Lemmas 120.7 and 120.10, printed pp. 289–290. J. S. Milne gives the integer–rational Gauss comparison in *Fields and Galois Theory*, v5.10, Propositions 1.13–1.14, printed p. 12. Green's original finite general linear group result is Theorem 14 and its first remark, pp. 443–444. The two sets of power tests, recovery of the unit, and examples here are the book's exposition of classical mathematics. [Stacks](https://stacks.math.columbia.edu/tag/0BC1) · [Milne](https://www.jmilne.org/math/CourseNotes/FT.pdf) · [Green](https://doi.org/10.1090/S0002-9947-1955-0072878-2)

[Lean, read] marks local author-level R3 for the cited bodies, using A2 SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc` and its Mathlib pin `0df444a360eaa60ab8c11dca51a86af692955474`. The general recovery theorem has an author-level textbook proof. [Expository] marks the explanation and examples. [Open] Independent mathematical review of this section, pinned Lean kernel replay, the elaborated A2 instance path, and compiled reachability from `Main.lean` are separate. The book preface records peer-review status. [Sources](../sources/SOURCES.md#ch13-coefficient-primes-sources) · [Contributions](../CONTRIBUTIONS.md#ch13-coefficient-primes-credits)
