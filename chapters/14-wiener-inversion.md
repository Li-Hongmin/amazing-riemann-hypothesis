# Wiener's inverse theorem for absolutely convergent Fourier series

[Expository] This companion to [Chapter 14](14-masullos-trace-formula-route.md#14421-fourier-completeness-on-the-circle-and-pointwise-reconstruction) uses the circle normalization of period $2\pi$. It proves Wiener's theorem for the unital convolution algebra of complex sequences on $\mathbb Z$. The proof needs both positive and negative Fourier modes.

## Motivation

If $f$ is continuous and nowhere zero on the circle, its reciprocal is continuous. Suppose further that $f$ is given by an absolutely convergent Fourier series. Does the reciprocal have an absolutely convergent Fourier series as well? Uniform convergence of the series for $f$ gives control in the supremum norm. The question asks for control in the stronger norm given by summing the magnitudes of the coefficients. Wiener's theorem gives membership of the reciprocal in that stronger space. It also decides when the integer translates of one summable sequence approximate every summable sequence.

## Examples by hand

Write $z=e^{it}$, so $z^{-1}=\bar z$.

**The rational Poisson kernel.** For $0\le r<1$, expanding both factors gives
$$
P_r(t)=\frac{1-r^2}{(1-rz)(1-rz^{-1})}
      =(1-r^2)\sum_{j,k\ge0}r^{j+k}z^{j-k}.
$$
The double sum is absolutely convergent. For $n\ge0$ its coefficient of $z^n$, including the prefactor, is $(1-r^2)\sum_{k\ge0}r^{2k+n}=r^n$. Interchanging the roles of $j$ and $k$ gives $r^{|n|}$ for $n<0$. The denominator is $|1-rz|^2>0$. Thus
$$
P_r^{-1}(t)=\frac{1+r^2-r(z+z^{-1})}{1-r^2}.
$$
The sum of coefficient magnitudes for each of $P_r$ and $P_r^{-1}$ is $(1+r)/(1-r)$. At $r=1/3$, the three reciprocal coefficients are $5/4,-3/8,-3/8$ at $0,1,-1$. Direct multiplication gives coefficient $1$ at zero, since $5/4-2(3/8)(1/3)=1$. For $n\ge1$, the coefficient is $(1/3)^{n-1}\bigl(5/12-(3/8)(1+1/9)\bigr)=0$. Symmetry gives zero at all negative indices.

**A first-order factor with phase.** Take $\alpha=(1+i)/2$ and $f(t)=1-\alpha z$. The reciprocal has coefficients $\alpha^n$ for $n\ge0$ and zero for $n<0$. The first three coefficients are $1,(1+i)/2,i/2$, and the full reciprocal coefficient sequence has norm $1/(1-1/\sqrt{2})$. Multiplying by $1-\alpha z$ leaves coefficient $1$ at zero and $\alpha^n-\alpha\alpha^{n-1}=0$ at each positive index. The series is absolutely convergent because $|\alpha|=1/\sqrt{2}<1$.

**A factor outside the smallness condition at the origin.** Let $f(t)=1-2z$. Then $|f(t)|\ge1$ on the circle. The power series at $z=0$ for its reciprocal has coefficients $2^n$ and diverges at every point of the circle. The perturbation $2z$ also has coefficient norm $2$. In fact no scalar $c\ne0$ gives coefficient norm less than $1$ for $1-f/c$, since that norm is $|1-1/c|+2/|c|\ge 1+1/|c|$. Factor out $-2z$ and expand in negative powers.
$$
\frac1{1-2z}
=-\frac{z^{-1}}{2}\frac{1}{1-z^{-1}/2}
=-\sum_{m=1}^{\infty}2^{-m}z^{-m}.
$$
This series has coefficient norm $1$. Multiplication by $-2z$ supplies the constant coefficient $1$, and the two contributions at $-m$ cancel for each $m\ge1$. The factorization solves this example. The theorem will handle functions given by arbitrary summable two-sided series.

## Definition and the Banach algebra structure

Use $\mathbb T=\mathbb R/(2\pi\mathbb Z)$ with probability Haar measure $dt/(2\pi)$ on one period. Let $B=\ell^1(\mathbb Z)$ be the space of complex families $a=(a_n)_{n\in\mathbb Z}$ with $\|a\|_1=\sum_n|a_n|<\infty$. For $a\in B$ write
$$
\mathcal F a(t)=\sum_{n\in\mathbb Z}a_ne^{int},
\qquad
A(\mathbb T)=\{\mathcal F a:a\in B\}.
$$
Here and below a sum over $\mathbb Z$ is the sum over all finite subsets in the limit. The sum of absolute values outside $[-N,N]$ tends to zero, so in this case symmetric partial sums give the same value.

**Lemma 1 (uniqueness and completeness).** Each $\mathcal F a$ is continuous and its unique coefficient at $m$ is
$$
a_m=\frac1{2\pi}\int_0^{2\pi}\mathcal F a(t)e^{-imt}\,dt .
$$
The coefficient norm $\|\mathcal F a\|_{A(\mathbb T)}=\|a\|_1$ makes $A(\mathbb T)$ complete, and $\|\mathcal F a\|_\infty\le\|a\|_1$.

*Proof.* Since $|e^{int}|=1$, the tail of the series is bounded uniformly by the corresponding absolute tail of $a$. The uniform limit is continuous and the same estimate gives the supremum norm bound. For each finite sum, integration against $e^{-imt}$ with probability measure extracts the coefficient at $m$. The average of $e^{i(n-m)t}$ is zero for $n\ne m$ by its antiderivative and one for $n=m$. The integral passes to the uniform limit because multiplying by this character preserves the uniform error and the measure has mass one. This proves uniqueness and hence defines the norm.

For completeness take a Cauchy sequence $a^{(j)}$ in $B$. Each coordinate is Cauchy because its difference is bounded by the norm of a difference of sequences. Denote the coordinate limits by $a_n$. Given $\varepsilon>0$, choose $J$ such that $\|a^{(j)}-a^{(k)}\|_1\le\varepsilon$ for all $j,k\ge J$. For each finite $F\subset\mathbb Z$, let $k\to\infty$ in the corresponding finite sum to get $\sum_{n\in F}|a^{(j)}_n-a_n|\le\varepsilon$ for $j\ge J$. Taking the supremum over $F$ proves that the difference belongs to $B$ with norm at most $\varepsilon$. Adding it to one fixed $a^{(j)}$ proves $a\in B$, and the same bound proves convergence in $B$. The map $\mathcal F$ is a linear isometric bijection from $B$ onto $A(\mathbb T)$ with the coefficient norm. $\square$

**Lemma 2 (multiplication).** With convolution
$$
(a\ast b)_n=\sum_{k\in\mathbb Z}a_k b_{n-k},
$$
the space $B$ is a commutative unital Banach algebra, with unit $\delta_0$. Here $\delta_j$ has coefficient $1$ at $j$ and zero elsewhere. The map $\mathcal F$ carries convolution to pointwise multiplication.

*Proof.* The double family $(|a_k||b_l|)_{k,l\in\mathbb Z}$ sums to $\|a\|_1\|b\|_1$. Finite rectangles factor, and every finite set of pairs lies in a rectangle. Each diagonal $k+l=n$ is therefore absolutely summable. Partitioning the pairs by $n=k+l$ gives
$$
\sum_n |(a\ast b)_n|\le \sum_{k,l}|a_k||b_l|=\|a\|_1\|b\|_1 .
$$
The complex sum may be grouped by the same diagonals, since the absolute mass outside sufficiently large finite sets of pairs is arbitrarily small. Multiplying finite Fourier sums and passing to the limit on rectangles, then grouping along diagonals, gives
$$
(\mathcal F a)(t)(\mathcal F b)(t)
=\sum_{k,l}a_k b_l e^{i(k+l)t}
=\mathcal F(a\ast b)(t).
$$
Associativity, bilinearity and commutativity now follow from the corresponding pointwise laws and injectivity. Directly $\delta_j\ast\delta_k=\delta_{j+k}$ and $\delta_0\ast a=a$. The unit has norm one, and completeness was proved above. $\square$

## From a nonunit to a character

The next argument works in a nonzero commutative unital complex Banach algebra $D$ with $\|1\|=1$ and submultiplicative norm. A **character** is a unital complex algebra homomorphism from $D$ to $\mathbb C$. We derive continuity from this algebraic definition.

**Neumann inversion.** For $\|h\|<1$, the sums of $\sum_{n\ge0}h^n$ converge in $D$, since the norm of the $n$-th term is at most $\|h\|^n$. Multiplication by $1-h$ on either side of the $N$-th partial sum gives $1-h^{N+1}$. Passing to the limit gives a two-sided inverse and the bound $\|(1-h)^{-1}\|\le(1-\|h\|)^{-1}$. In particular every element within distance strictly less than $1$ of the unit is invertible.

**Lemma 3 (maximal ideals and their quotient).** Every nonunit belongs to a maximal ideal, every maximal ideal is closed, and its quotient is a nonzero complex Banach algebra in which every nonzero element is invertible.

*Proof.* If $x$ is a nonunit, the principal ideal $xD$ is proper, since $1=xy$ would give an inverse by commutativity. Every chain of proper ideals containing $xD$ has a proper union that is an ideal. Indeed finite ideal operations land in a common member of the chain, and the union cannot contain $1$. The empty chain has $xD$ as an upper bound. Zorn's lemma gives a maximal ideal $M$ above $xD$.

The closure of an ideal is an ideal by continuity of addition, scalar multiplication and multiplication by a fixed algebra element. If a proper ideal were dense in $D$, it would have an element within distance less than $1$ of $1$. This element would be a unit, so the ideal would contain $1$. Thus the closure of a proper ideal stays proper, and maximality gives $\overline M=M$.

Let $q:D\to E=D/M$ be the quotient map. The quotient norm is $\|q(y)\|=\inf_{m\in M}\|y+m\|$. It is independent of the representative, and vanishing implies $y\in M$ by closedness. Choosing representatives with norms within $\varepsilon$ of their infima and adding or multiplying them gives the triangle inequality and submultiplicativity after $\varepsilon\downarrow0$. Homogeneity for nonzero scalars follows because multiplication by a nonzero scalar maps $M$ onto itself, and it is immediate for the zero scalar. The map $q$ is contractive. The quotient has a nonzero unit with norm at most one. Its norm is also at least one by $\|1_E\|\le\|1_E\|^2$.

For completeness, take a Cauchy sequence $(u_j)$ in $E$ and choose a subsequence $(u_{j_k})$ with $\|u_{j_{k+1}}-u_{j_k}\|<2^{-k}$ for $k\ge1$. Lift each difference to $v_k\in D$ with $\|v_k\|<2^{1-k}$. Choose a lift $v$ of $u_{j_1}$. The sum $v+\sum_{k\ge1}v_k$ exists in $D$ and maps to the subsequence's limit by continuity and telescoping. The full Cauchy sequence converges to the same limit. Finally if $q(y)\ne0$, maximality gives $M+Dy=D$. Thus $1=m+by$ for $m\in M$ and $b\in D$, so $q(b)$ inverts $q(y)$. $\square$

**Lemma 4 (Gelfand–Mazur for this quotient).** In any nonzero unital complex Banach algebra $E$ with normalized unit and every nonzero element invertible, each element is a unique scalar multiple of the unit.

*Proof.* For $y\in E$ define the spectrum $\sigma_E(y)$ to be the set of $\lambda\in\mathbb C$ for which $\lambda1_E-y$ is a nonunit. We prove that this set is nonempty. Suppose the resolvent $R(\lambda)=(\lambda1_E-y)^{-1}$ exists for all complex $\lambda$. At any $\lambda_0$, write $R_0=R(\lambda_0)$. Factoring the shift and applying Neumann inversion gives
$$
R(\lambda_0+h)=\sum_{n\ge0}(-h)^nR_0^{n+1}
\quad\text{for } |h|\|R_0\|<1 .
$$
The expansion converges in norm and uniformly on smaller closed disks. For $|\lambda|>\|y\|$, factoring the scalar $\lambda$ gives $\|R(\lambda)\|\le (|\lambda|-\|y\|)^{-1}$. For every continuous complex linear functional $\ell$ on $E$, the local power series makes $\ell(R(\lambda))$ entire. The estimate at infinity and continuity on compact disks make it bounded, and its limit at infinity is zero. Scalar Liouville's theorem makes it identically zero. Since continuous linear functionals separate points by Hahn–Banach, $R(0)=0$. This contradicts that $R(0)$ is an inverse in a nonzero algebra.

Choose $\lambda\in\sigma_E(y)$. In the present division algebra $\lambda1_E-y$ must then be zero. The scalar is unique because $1_E\ne0$. The map $\lambda\mapsto\lambda1_E$ is consequently an algebra isomorphism from $\mathbb C$ onto $E$, and is isometric by homogeneity and normalization of the unit. $\square$

**Lemma 5 (the character criterion).** Every character satisfies $|\chi(x)|\le\|x\|$ and has norm one. An element is a nonunit exactly when some character takes value zero on it.

*Proof.* A character sends units to nonzero scalars, since it sends a product of an element and its inverse to $1$. If $|\chi(x)|>\|x\|$, then $\lambda=\chi(x)$ is nonzero and $\lambda1-x$ is a unit by Neumann inversion applied to $x/\lambda$. Its character value is zero, a contradiction. This proves the bound, and $\chi(1)=1$ proves the norm statement. If $x$ is a nonunit, choose $M$ as in Lemma 3. Follow $q:D\to D/M$ by the inverse of the scalar isomorphism in Lemma 4. The resulting character has kernel $M$ and vanishes at $x$. In the other direction a character cannot vanish at a unit. $\square$

## Wiener inversion and integer translates

**Lemma 6 (all characters are evaluations).** On $B=\ell^1(\mathbb Z)$ the characters are exactly
$$
\chi_z(a)=\sum_{n\in\mathbb Z}a_n z^n,\qquad |z|=1.
$$

*Proof.* Given a character $\chi$, set $z=\chi(\delta_1)$. Since $\delta_1\ast\delta_{-1}=\delta_0$, one has $\chi(\delta_{-1})=z^{-1}$. Both point masses have norm one. Lemma 5 yields $|z|\le1$ and $|z|^{-1}\le1$, hence $|z|=1$. The power laws for the point masses give $\chi(\delta_n)=z^n$ for every integer, including negative integers. The finite truncations $\sum_{|n|\le N}a_n\delta_n$ converge in coefficient norm. By continuity, $\chi(a)=\sum_n a_nz^n$. Conversely for $z=e^{it}$ this formula is evaluation at $t$ after $\mathcal F$. Lemma 2 and the unit identity make this a character. Distinct points give distinct values on $\delta_1$. $\square$

**Theorem (Wiener's inverse theorem).** For $f\in A(\mathbb T)$, the pointwise reciprocal exists on the whole circle and belongs to $A(\mathbb T)$ if and only if $f$ is nowhere zero.

*Proof.* Write $f=\mathcal F a$. If $f$ is nowhere zero, Lemma 6 gives $\chi(a)\ne0$ for every character. By Lemma 5, $a$ has an inverse $b$ in $B$. Then $f\mathcal F b=1$, so $\mathcal F b=1/f$ everywhere. Conversely an identity $fg=1$ in $A(\mathbb T)$ implies $f(t)\ne0$ at each $t$ by evaluation. $\square$

Applying the same criterion to $\lambda\delta_0-a$ yields $\sigma_B(a)=\{\mathcal F a(t):t\in\mathbb T\}$. The spectrum–range equality here is a consequence of the character construction and classification.

**Corollary (cyclicity for all integer translates).** Set $(\tau_j a)_n=a_{n-j}$ for $j\in\mathbb Z$. The complex linear span of $\{\tau_j a:j\in\mathbb Z\}$ is dense in $B$ if and only if $\mathcal F a$ is nowhere zero.

*Proof.* Since $\tau_j a=\delta_j\ast a$, the span is the image of the finitely supported sequences under multiplication by $a$. Their norm density and boundedness of multiplication show that the closure of the span is $\overline{B\ast a}$, the closed ideal generated by $a$. Multiplication by any element carries $B\ast a$ into itself and is continuous, so it carries the closure into itself. This ideal is all of $B$ exactly when it contains $\delta_0$. If $a$ is a unit, certainly $\delta_0\in B\ast a$. If $\delta_0\in\overline{B\ast a}$, some $b\ast a$ is within distance less than $1$ of $\delta_0$ in coefficient norm. Then $b\ast a$ is a unit by Neumann inversion, and $a$ has inverse $(b\ast a)^{-1}\ast b$ by commutativity. The theorem gives the stated zero criterion. Explicitly, if $b=a^{-1}$ and $b^{(N)}$ is its finite truncation, then $b^{(N)}\ast a$ is a finite combination of translates and $\|b^{(N)}\ast a-\delta_0\|_1\le\|a\|_1\sum_{|j|>N}|b_j|$.

If $f(t_0)=0$, the functional $L(b)=\sum_n b_n e^{int_0}$ has norm one by the coefficient estimate and $L(\delta_0)=1$. It annihilates every translate, since $\mathcal F(\tau_j a)(t_0)=e^{ijt_0}f(t_0)=0$. Its proper closed kernel contains the closed span. For example $a=\delta_0-\delta_1$ has $f(0)=0$, and the obstructing functional is the ordinary sum of the coefficients. $\square$

## Notes on hypotheses and sources

The coefficient norm differs from the supremum norm. For example $1+iz+z^2=z(2\cos t+i)$ has coefficient norm $3$ and supremum norm $\sqrt{5}$. Consequently the $C^{\ast}$-identity for the coefficient norm fails. The product of this polynomial with its pointwise conjugate is $3+z^2+z^{-2}$, of norm $5$ while the squared norm is $9$. The [parent's continuous functional calculus](14-masullos-trace-formula-route.md#continuous-functional-calculus-and-the-positive-square-root) takes place in a $C^{\ast}$-algebra. The argument here works in the coefficient norm using commutative Banach algebra characters.

The [real-line Paley–Wiener theorem](REAL_LINE_L2_PALEY_WIENER_TEXTBOOK_EN.md) concerns compact Fourier support and entire extension. The [disk Herglotz theorem](14-disk-herglotz-representation.md) represents positive real parts by positive measures. [Finite Bochner](FINITE_ABELIAN_BOCHNER_AND_GRAM_SPECTRUM_TEXTBOOK_EN.md) concerns positive-definite functions on finite groups. The reciprocal and cyclicity proofs above use the convolution unit $\delta_0\in\ell^1(\mathbb Z)$. Real-line convolution on $L^1(\mathbb R)$ has a different unitization problem. The point mass at zero is outside $L^1(\mathbb R)$. The theorem gives qualitative existence in the coefficient norm. The explicit inverse bounds above concern the geometric series and the calculated examples.

[Lean, read] The pinned Mathlib supplies normed-ring Neumann inversion, absolute products of summable families, and the general Banach-algebra construction of characters from maximal ideals. In A2, `euler_finite` uses scalar geometric sums and arbitrary-index summable products for finite Euler factors. The operator argument in `LConv.lean` uses an attained spectral radius and spectral reality, and `TraceClass.lean` uses the positive square root through the existing functional calculus. The circle theorem and its translate corollary are classical supplements [Expository]. [Declaration and attribution register](../sources/SOURCES.md#chapter-14-wiener-inversion-on-the-circle)
