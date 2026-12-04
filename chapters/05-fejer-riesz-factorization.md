# Fejér–Riesz factorization of nonnegative trigonometric polynomials

[Expository] Classical companion to [Chapter 5's finite Fourier calculation](05-the-square-root-barrier-core-gm.md#toy-finite-fourier-projection).

## Motivation

A trigonometric polynomial uses finitely many Fourier modes on the whole circle. Its coefficients can be complex even when every value is real. What additional structure follows when every value is nonnegative? Fejér–Riesz gives a polynomial in the nonnegative powers alone whose squared modulus recovers the original function at every angle. The proof uses the roots of an ordinary polynomial obtained by clearing the negative powers. The geometry of those roots determines which factor can extend to the disk without a zero there. [Classical sources and fixed-source record](../sources/SOURCES.md#fejer-riesz-factorization-sources)

## Three calculations by hand

Write $z=e^{i\theta}$, so $\bar z=z^{-1}$. We use $c_k$ for the coefficient of $z^k$.

### A double boundary zero

Start with $2-2\cos\theta=2-z-z^{-1}$. Clearing by $z$ gives $2z-z^2-1=-(z-1)^2$. The root $1$ occurs twice and we take it once. Choose $p(z)=1-z$, which has $p(0)=1$. The multiplication is
$$
(1-z)(1-z^{-1})=1-z-z^{-1}+1=2-z-z^{-1}.
$$
The three coefficients $(c_{-1},c_0,c_1)$ are $(-1,2,-1)$. The factor has a zero on the circle, and the original function vanishes at $\theta=0$ modulo $2\pi$.

### A quadratic with complex coefficients

Start with
$$
L(z)=-6i z^{-2}+(-20+15i)z^{-1}+50+(-20-15i)z+6i z^2.
$$
To solve for the roots of $P(z)=z^2L(z)$, factor it as
$$
P(z)=6i(z^2-\tfrac52 z+1)(z^2+\tfrac{10i}{3}z-1).
$$
In descending order the product inside the scalar has coefficients $1$, $-5/2+10i/3$, $-25i/3$, $5/2+10i/3$, $-1$, which recover $P$. The first quadratic is $(z-2)(z-1/2)$ and the second is $(z+3i)(z+i/3)$. The reciprocal-conjugate pairs are $2,1/2$ and $-3i,-i/3$. Choosing the two exterior roots gives
$$
p(z)=(2-z)(3-iz)=6+(-3-2i)z+i z^2 .
$$
The prefactor $i$ relative to the monic product $(z-2)(z+3i)$ has modulus one and makes the constant term $6>0$. Multiplying by the conjugate on the circle gives
$$
\begin{aligned}
c_0&=36+13+1=50,\\
c_1&=6(-3-2i)+i(-3+2i)=-20-15i,\\
c_2&=6i,\\
c_{-1}&=6(-3+2i)-i(-3-2i)=-20+15i,\\
c_{-2}&=-6i .
\end{aligned}
$$
Both roots have modulus greater than one, so $L$ is strictly positive on the circle. There is also a factor $q(z)=(1-2z)(3-iz)$ with $q(0)=3>0$. Indeed $|2-z|^2=5-2(z+z^{-1})=|1-2z|^2$ there. The root $1/2$ of $q$ shows why normalizing the constant term alone leaves a choice.

### A boundary zero of order six

Take
$$
L(z)=20-15(z+z^{-1})+6(z^2+z^{-2})-(z^3+z^{-3}).
$$
The cleared polynomial is $-z^6+6z^5-15z^4+20z^3-15z^2+6z-1=-(z-1)^6$. Take half of the six occurrences of $1$, with $p(z)=(1-z)^3=1-3z+3z^2-z^3$. Multiplication gives
$$
\begin{aligned}
c_0&=1+9+9+1=20,\\
c_1&=(-3)(1)+(3)(-3)+(-1)(3)=-15,\\
c_2&=(3)(1)+(-1)(-3)=6,\\
c_3&=(-1)(1)=-1,\\
(c_{-1},c_{-2},c_{-3})&=(\bar c_1,\bar c_2,\bar c_3)=(-15,6,-1).
\end{aligned}
$$
In particular $L(e^{i\theta})=(2-2\cos\theta)^3$. Since $(2-2\cos\theta)/\theta^2\to 1$ as $\theta\to0$, the zero has order six in the real parameter as well.

## Definitions

Let $n\ge0$ be an integer and let $c_{-k}=\overline{c_k}$ for $-n\le k\le n$. Use the Laurent polynomial $L(z)=\sum_{k=-n}^n c_k z^k$ for $z\ne0$, and the symbol $t(\theta)=L(e^{i\theta})$. Conjugating the sum on the circle and replacing $k$ by $-k$ shows that $t$ is real. The coefficients are unique by integration against $e^{-ik\theta}$ with $d\theta/(2\pi)$.

For a nonzero $L$, let $m=\max\{|k|:c_k\ne0\}$ be the actual bandwidth. When $m>0$, both $c_m$ and $c_{-m}$ are nonzero. The polynomial
$$
P(z)=z^m L(z)=\sum_{j=0}^{2m} c_{j-m}z^j
$$
has degree $2m$ and $P(0)=c_{-m}\ne0$. Clearing by $z^n$ instead gives $z^{n-m}P(z)$, with a zero of multiplicity exactly $n-m$ at the origin when $n>m$. That zero comes solely from the chosen power of $z$. For example, recording $2-z-z^{-1}$ with $n=3$ gives $z^3L(z)=-z^2(z-1)^2$. The factor $1-z$ uses the root $1$ once. A factor with an extra $z^2$, namely $z^2(1-z)$, has the same modulus on the circle. The same observation about clearing applies when $L$ is nonzero constant and $m=0$. The zero polynomial will be handled separately.

For a polynomial $F(z)=\sum_{j=0}^d b_jz^j$ of degree at most $d$, define its reversed conjugate at length $d$ by
$$
F^{\sharp_d}(z)=\sum_{j=0}^d\overline{b_j}z^{d-j}.
$$
At $z\ne0$ this is $z^d\overline{F(1/\bar z)}$. The coefficient operation makes sense at $z=0$ too. For $F(z)=z$, the two lengths give $F^{\sharp_1}(z)=1$ and $F^{\sharp_2}(z)=z$. For the cleared $P$ we have $P^{\sharp_{2m}}=P$, because $\overline{c_{m-j}}=c_{j-m}$.

## Lemmas on the roots

**Lemma 1 (reflection and multiplicity).** Let $F$ have degree $d$ and nonzero constant term. Its reversed conjugate has degree $d$, and for each root $\alpha$ of multiplicity $r$, it has a root $\alpha^\ast=1/\bar\alpha$ of multiplicity $r$.

**Proof.** The fundamental theorem of algebra gives $F(z)=b_d\prod_{j=1}^d(z-\alpha_j)$ with roots repeated according to their multiplicities. All $\alpha_j\ne0$. Conjugating the product at $1/\bar z$ and multiplying by $z^d$ gives
$$
F^{\sharp_d}(z)=\overline{b_d}\prod_{j=1}^d(1-\bar\alpha_j z).
$$
The two polynomials agree for nonzero $z$, so the equality extends to $0$. Each reflected factor has a nonzero leading coefficient and a single root at $1/\bar\alpha_j$. The reflection is an involution, so distinct roots remain distinct and all multiplicities are as stated. In particular for $P$, the roots off the circle pair with equal multiplicities, one inside and one outside. On the circle the reflection fixes each point. [Complex root theorem](06-stepanovs-method-and-multiplicity.md#complex-polynomial-roots) · [Polynomial and reversal sources](../sources/SOURCES.md#fejer-riesz-factorization-sources)

**Lemma 2 (parity on the circle).** If $L\ne0$ and $t(\theta)\ge0$ for every real $\theta$, every unit-circle root of $P$ has even multiplicity.

**Proof.** Let $\alpha=e^{i\theta_0}$ be such a root of multiplicity $r\ge1$. Write $P(z)=(z-\alpha)^r R(z)$ with $R(\alpha)\ne0$. For real $h$ we have $e^{i(\theta_0+h)}-\alpha=i\alpha h+O(h^2)$, so
$$
\lim_{h\to0,\,h\ne0}\frac{t(\theta_0+h)}{h^r}
  = e^{-im\theta_0}(i\alpha)^r R(\alpha)\ne0 .
$$
The quotient is real for every such $h$, so the limit is real. For $h>0$ the quotient is nonnegative, forcing its nonzero limit to be positive. If $r$ were odd, then for $h<0$ the quotient would be nonpositive, contrary to the same positive limit. Thus $r$ is even. This argument uses the original nonnegative boundary values on both sides of the root.

## The Fejér–Riesz theorem and its proof

**Theorem [Expository].** Under the coefficient symmetry above, $t(\theta)\ge0$ for every real $\theta$ if and only if there is a complex polynomial $p$ of degree at most $n$, allowing $p=0$, such that $t(\theta)=|p(e^{i\theta})|^2$ for every real $\theta$. When $t$ is nonzero, the factor can be chosen to have degree $m$ and no zeros in the open disk. That choice is unique after requiring $p(0)>0$.

**Proof of existence.** A squared modulus is nonnegative. For the converse, if $t\equiv0$, coefficient uniqueness gives $L=0$ and we take $p=0$. Any factor then vanishes at every point on the circle and hence is the zero polynomial. If $m=0$ and $L\ne0$, the real constant $c_0$ must be strictly positive and we take $p=\sqrt{c_0}$. Suppose now that $m>0$.

For each off-circle pair of roots of $P$ take the exterior root with the pair's common multiplicity, say $r$. For each unit-circle root of multiplicity $2s$, take $s$ copies. Each pair contributes $r$ copies to the selection out of $2r$ in $P$, and the same half-count holds at each boundary root. Thus the selected multiset has $m$ entries. Let $Q$ be the monic polynomial with these roots. In particular $Q(0)\ne0$. By Lemma 1, $Q Q^{\sharp_m}$ has degree $2m$ and exactly the multiset of roots of $P$. Hence $P=\lambda Q Q^{\sharp_m}$ with $\lambda\ne0$ a complex constant. On the circle, $Q^{\sharp_m}(z)=z^m\overline{Q(z)}$, and cancellation of $z^m$ gives
$$
t(\theta)=\lambda |Q(e^{i\theta})|^2 .
$$
Choose a circle point with $Q(z)\ne0$, which exists because $Q$ has finitely many roots. At this point $t$ is nonnegative and, by the displayed identity and $\lambda\ne0$, nonzero. Division by $|Q(z)|^2$ proves $\lambda>0$ as a real number. Therefore $p=\sqrt\lambda Q$ works. Multiplication by the unit scalar $\overline{Q(0)}/|Q(0)|$ makes $p(0)>0$ without changing its squared modulus. This proves existence with no open-disk roots, including the case of boundary roots. [Classical references](../sources/SOURCES.md#fejer-riesz-factorization-sources)

**Proof of uniqueness.** First take any nonzero factor $p(z)=\sum_{j=0}^d a_j z^j$, with $a_d\ne0$, and let $s$ be its least occupied exponent. The maximum frequency in $p(z)\overline{p(z)}$ on the circle is $d-s$, with coefficient $a_d\overline{a_s}\ne0$, since only that pair of exponents has this difference. Hence $d-s=m$. A factor with no open-disk zeros has $s=0$, so $d=m$. This also proves that a nonzero constant symbol has only monomial factors, of which the nonzero constant is the sole one with no open-disk zeros and positive value at the origin.

For $m>0$ and $s=0$, on the circle $P=p p^{\sharp_m}$. As an equality of polynomials it holds everywhere because the circle has infinitely many points. For a factor with no open-disk zeros, Lemma 1 implies that each exterior root of $P$ comes entirely from $p$ and each boundary root obtains equal multiplicities from the two factors. Thus any two factors with no open-disk zeros have the same roots with the same multiplicities and differ by a nonzero constant. Their equal squared moduli at any circle point where they are nonzero force that constant to have modulus one. Positive constant terms force the constant to be one. The requirement $p(0)>0$ applies to nonzero symbols. The zero symbol has the unique factor $0$.

## Remarks on the hypotheses and Fourier positivity

**Outer and strictly positive.** For a nonzero polynomial factor, the outer choice here means that it has no zeros in $|z|<1$. Its roots may lie on the circle. Strict positivity of $t$ on the circle is equivalent to absence of boundary zeros of its factor. For the outer factor in that strict case, $1/p$ is holomorphic on a neighborhood of the closed disk. Without the outer requirement, the $r$ occurrences to be selected from an off-circle pair of multiplicity $r$ at each point can be distributed in any way between the two points. Boundary multiplicities must still be halved. Repeating the proportionality argument realizes every such selection. Multiplying by $z^s$ for $0\le s\le n-m$ preserves the boundary modulus. The identity $d-s=m$ and Lemma 1 applied to $z^{-s}p(z)$ show that these choices and unit scalar multiplication exhaust the factors. Consequently, among factors with $p(0)>0$ of degree at most $n$ for a nonzero symbol, uniqueness holds exactly when all roots of $P$ are on the circle. This includes the nonzero constant case by the empty root multiset.

**Coefficient recovery and field of coefficients.** Extend $(a_j)$ by zero outside its range. Pairing exponents of $p$ and its conjugate gives $c_k=\sum_j a_{j+k}\overline{a_j}$ for every integer $k$. Rational $c_k$ can require irrational coefficients in the normalized outer factor. For $t=3+2\cos\theta$, that factor has degree one, say $a+bz$, with $a>0$. The equations $ab=1$ and $a^2+|b|^2=3$ make $b=1/a>0$ and $(a+b)^2=5$. Thus $a,b$ cannot both be rational. In fact $a^2=(3+\sqrt5)/2$ for the outer choice, since the root $-a/b$ must have modulus at least one. The positive pair $a=\sqrt{(3+\sqrt5)/2}$ and $b=1/a$ gives coefficients $(ab,a^2+b^2,ab)=(1,3,1)$. For a sign counterexample, $(z-z^{-1})/i=2\sin\theta$ has the required coefficient symmetry and a simple zero at $1$ after clearing. The symbol $-(2-2\cos\theta)$ has the same even boundary multiplicity as the first example and gives $\lambda=-1$ with monic $Q=z-1$. It isolates the need for the sign of the overall constant.

**Toeplitz positivity uses all sizes.** Extend $c_k=0$ outside $[-n,n]$. For $N\ge1$, put $T_N=(c_{j-k})_{0\le j,k<N}$. For any $v\in\mathbb C^N$, orthogonality gives
$$
v^\dagger T_N v
 =\int_0^{2\pi}t(\theta)\left|\sum_{k=0}^{N-1}v_k e^{ik\theta}\right|^2\frac{d\theta}{2\pi}.
$$
Indeed the integrand uses a product $v_k\bar v_j e^{i(k-j)\theta}$, and its mean selects $c_{j-k}$. Therefore pointwise nonnegativity makes every $T_N$ PSD. If $t$ is nonnegative and nonzero, it is positive on some open arc. The polynomial from a nonzero $v$ has only finitely many zeros in that arc, so the integral is strictly positive. Each $T_N$ can therefore be positive definite even if $t$ vanishes at a circle point.

Conversely, suppose every $T_N$ is PSD. At any fixed real $\theta_0$, use $v_j=e^{-ij\theta_0}/\sqrt{N}$. There are $N-|\ell|$ pairs with $j-k=\ell$ for $|\ell|<N$, so
$$
0\le v^\dagger T_N v
 =\sum_{|\ell|<N}(1-|\ell|/N)c_\ell e^{i\ell\theta_0}.
$$
For $N>n$ only the original finite set of frequencies contributes. Sending $N$ to infinity yields $t(\theta_0)\ge0$ for every $\theta_0$. The same implication holds from PSD at any unbounded sequence of sizes. These consecutive blocks also test every finite set of integer indices, by translation and taking a principal submatrix of a large block.

For any prescribed size $M\ge1$, choose $2\cos(\pi/(M+1))<a<2$ and take $t(\theta)=a-2\cos\theta$. The size-$M$ matrix has diagonal $a$ and adjacent entries $-1$. The columns indexed by $r=1,\dots,M$ with entries $\sin(jr\pi/(M+1))$ for $1\le j\le M$ are nonzero eigenvectors with eigenvalues $a-2\cos(r\pi/(M+1))$, by the sine addition formula and the zero values at $j=0,M+1$. They have distinct eigenvalues and span. Thus this fixed matrix is positive definite while $t(0)=a-2<0$. For $M=2$, $a=3/2$ gives eigenvalues $1/2$ and $5/2$ and $t(0)=-1/2$. This counterexample already has bandwidth one.

**Relation to finite Bochner and disk Herglotz.** On a finite abelian group, the full difference matrix is diagonalized by the character table. Its PSD condition tests nonnegativity at every character of that finite group in one matrix. In the integer-indexed Toeplitz case above, the set of angles is the whole circle and the required condition runs over arbitrarily large blocks. Under the circle convention of Chapter 14, the positive measure $d\mu=t(\theta)\,d\theta/(2\pi)$ has Fourier moments $\widehat\mu(k)=c_k$ for all integers $k$. Its Herglotz integral with imaginary constant zero equals $c_0+2\sum_{k=1}^n c_k z^k$ in the disk, by the kernel expansion. Fejér–Riesz identifies a polynomial whose squared modulus equals this particular measure's density. Herglotz also allows singular measures, such as a point mass. [Finite Bochner and the circulant Gram spectrum](FINITE_ABELIAN_BOCHNER_AND_GRAM_SPECTRUM_TEXTBOOK_EN.md) · [Disk Herglotz representation](14-disk-herglotz-representation.md)

## Fixed-source reading

[Lean, read] The pinned complex root theorem uses the reciprocal of a root-free polynomial and Liouville's theorem. Splitting gives a product over the root multiset. The multiplicity API removes the maximum power of a linear factor and returns a residual polynomial nonvanishing at that root. Coefficient reflection and coefficient mapping are separate operations in the pin. In A2, complex splitting is used for a Mahler-measure comparison, multiplicity is used to remove a power of $X$ from a minimal polynomial, and ordinary reversal is used with a nonzero constant coefficient. [Declarations and direct calls](../sources/SOURCES.md#fejer-riesz-factorization-sources)

[Lean, read] The pinned Laurent evaluator sends the Laurent variable to a unit and evaluates its integer powers. A2 uses this operation at a nonzero complex power in its local zeta integral development. A2 also takes finite sums of circle characters with Fejér weights obtained from counting differences in boxes. It proves positivity from a positive-definite lattice table, uses those sums to construct densities, and tests their limit on torus characters. [Declarations and direct calls](../sources/SOURCES.md#fejer-riesz-factorization-sources)

[Expository] The factorization, parity, normalization and Toeplitz statements above are the classical supplement. The search of the fixed Mathlib and A2 sources located component declarations and the indicated calls. A direct Fejér–Riesz declaration was not located at the pin. The record covers the named source bodies and calls. [Reading scope](../sources/SOURCES.md#fejer-riesz-factorization-sources)
