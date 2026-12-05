# The Müntz–Szász theorem: which powers of $x$ span $C[0,1]$

**Status.** [Expository] throughout, except where a sentence names a pinned Mathlib or archive declaration and says so. The pinned library at commit `0df444a` has no Müntz theorem and no Cauchy determinant; the classical proof below is complete and consumes from the mother chapter only the interval Weierstrass theorem of [§14.4.2.2.1](14-masullos-trace-formula-route.md#144221-bernstein-polynomials-and-interval-weierstrass-approximation) and the density of continuous functions in $L^2$ from [§14.4.2.3](14-masullos-trace-formula-route.md#14423-continuous-functions-are-dense-in-l2-of-the-circle) and [§14.4.2.5](14-masullos-trace-formula-route.md#14425-compactly-supported-continuous-functions-are-dense-in-l2). The reading level of the mother chapter and of its deep inputs is unchanged. [Source map](#source-map)

## Motivation

The Weierstrass theorem says that the monomials $1,x,x^2,x^3,\dots$ span a dense subspace of $C[0,1]$. The Stone–Weierstrass theorem of [§14.4.2.2](14-masullos-trace-formula-route.md#14422-stoneweierstrass-for-the-circle-character-algebra) explains this through multiplication: the polynomials form an algebra that separates points. Müntz's theorem answers a different question, posed by Bernstein in 1912: how many monomials can be thrown away? If one keeps only $1,x^{\lambda_1},x^{\lambda_2},\dots$ with $0<\lambda_1<\lambda_2<\dots\to\infty$, the surviving functions no longer form an algebra, so Stone–Weierstrass gives nothing. The answer is arithmetical: the span is dense exactly when $\sum 1/\lambda_n$ diverges. Odd powers suffice; squares do not.

The method is also different. Instead of multiplying functions, one computes an exact distance in $L^2[0,1]$. The inner products of two powers are $\int_0^1 x^{a+b}\,dx=1/(a+b+1)$, so the Gram matrix of a family of powers is a Cauchy matrix, and its determinant has a closed form. The distance from $x^q$ to a finite span of powers is then an explicit product, and the question becomes whether an infinite product of factors $1-u_n$ tends to zero, which is controlled by $\sum u_n$. This is the harmonic-analysis background of the chapter in a different guise: in the coordinate $x=e^{-t}$ the powers $x^\lambda$ are the exponentials $e^{-\lambda t}$ on $[0,\infty)$, the inner products are Laplace transforms, and the Mellin transform of [§14.4.2.6](14-masullos-trace-formula-route.md#14426-mellinplancherel-on-the-positive-multiplicative-group) appears at the end as the frequency picture. The last section says what this does and does not have to do with zeros of $\zeta$.

Throughout, $\Lambda=(\lambda_n)_{n\ge0}$ is a real sequence with
$$
 0=\lambda_0<\lambda_1<\lambda_2<\cdots,\qquad \lambda_n\to\infty .
$$
We write $\Pi(\Lambda)=\operatorname{span}\{x^{\lambda_n}:n\ge0\}$ and $\Pi_N(\Lambda)=\operatorname{span}\{x^{\lambda_n}:0\le n\le N\}$, with real coefficients. All functions live on $[0,1]$, and $x^0=1$ at $x=0$.

## First examples

**Example 1 (all integers).** $\lambda_n=n$. Then $\sum_{n\ge1}1/n=\infty$ and $\Pi(\Lambda)$ is the polynomial space, dense by Weierstrass. The theorem below recovers this with an exact rate in $L^2$: the squared distance from $x$ to $\operatorname{span}\{1,x^2,\dots,x^N\}$ is $3/(N(N+1)(N+2))^2$, computed in Example 7.

**Example 2 (squares).** $\lambda_n=n^2$, so the powers are $1,x,x^4,x^9,\dots$ and $\sum_{n\ge1}1/n^2=\pi^2/6<\infty$. The theorem says the span is not dense. Example 8 exhibits the function $x^2$ at $L^2$-distance greater than $0.0024$ from the whole span, hence at uniform distance greater than $0.0024$.

**Example 3 (powers of two).** $\lambda_0=0$, $\lambda_n=2^{n-1}$ for $n\ge1$, so the powers are $1,x,x^2,x^4,x^8,\dots$ and $\sum_{n\ge1}2^{1-n}=2$. Not dense; Example 9 shows that $x^3$ stays at distance greater than $0.00035$.

**Example 4 (why the constant is needed).** If $\lambda_0$ were positive, every element of the span would vanish at $x=0$, so $\sup_{[0,1]}\lvert 1-p\rvert\ge\lvert 1-p(0)\rvert=1$ for every $p$ in the span, and the constant function $1$ could never be approximated. This is why the theorem is stated with $\lambda_0=0$. The constant plays no other role: the proof of sufficiency approximates each $x^q$ with $q\ge1$ without using $1$, and in fact without using any fixed finite set of the other powers.

## Definitions

**Norms and distances.** For $f\in C[0,1]$ put $\lVert f\rVert_\infty=\max_{[0,1]}\lvert f\rvert$ and $\lVert f\rVert_2=(\int_0^1 f^2\,dx)^{1/2}$, with $\langle f,g\rangle=\int_0^1 fg\,dx$. Since the interval has length $1$, $\lVert f\rVert_2\le\lVert f\rVert_\infty$. For a subspace $V$ write $d_\infty(f,V)=\inf_{p\in V}\lVert f-p\rVert_\infty$ and $d_2(f,V)=\inf_{p\in V}\lVert f-p\rVert_2$, so $d_2\le d_\infty$. The function $x^\alpha$ is in $L^2[0,1]$ exactly when $2\alpha>-1$, since $\int_0^1 x^{2\alpha}dx=1/(2\alpha+1)$ for $2\alpha>-1$ and the integral diverges otherwise. [Pinned `integral_rpow`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Integrals/Basic.lean#L147-L165) gives $\int_a^b x^r\,dx=(b^{r+1}-a^{r+1})/(r+1)$ for $r>-1$ and $0\le a\le b$, the only case we use. [Lean, read]

**Power inner products.** For $\alpha,\beta>-1/2$,
$$
 \langle x^\alpha,x^\beta\rangle=\int_0^1 x^{\alpha+\beta}\,dx=\frac{1}{\alpha+\beta+1},
$$
because $\alpha+\beta>-1$.

**Gram matrix.** For vectors $f_1,\dots,f_n$ in a real inner product space, $G(f_1,\dots,f_n)$ denotes the determinant of the $n\times n$ matrix with entries $\langle f_i,f_j\rangle$. The pinned library defines this matrix as `Matrix.gram` and proves that its determinant is nonzero exactly when the vectors are linearly independent ([`det_gram_ne_zero_iff_linearIndependent`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/InnerProductSpace/GramMatrix.lean#L126-L128), read; we reprove what we need below).

**Cauchy matrix.** For real numbers $a_1,\dots,a_n$ and $b_1,\dots,b_n$ with every $a_i+b_j\neq0$, the Cauchy matrix is $C=(1/(a_i+b_j))_{i,j}$. The Gram matrix of $x^{\alpha_1},\dots,x^{\alpha_n}$ is the Cauchy matrix with $a_i=b_i=\alpha_i+\tfrac12$.

## Lemma 1: the Cauchy determinant

**Lemma 1.** With $a_i+b_j\neq0$ for all $i,j$,
$$
 \det\Bigl(\frac{1}{a_i+b_j}\Bigr)_{1\le i,j\le n}
 =\frac{\prod_{1\le i<j\le n}(a_j-a_i)(b_j-b_i)}{\prod_{i=1}^n\prod_{j=1}^n(a_i+b_j)} .
$$
In particular the determinant is nonzero exactly when the $a_i$ are distinct and the $b_j$ are distinct.

*Proof.* Induction on $n$; for $n=1$ both sides equal $1/(a_1+b_1)$. Let $n\ge2$ and write $D_n$ for the determinant. Subtract the last row from each row $i<n$. The new entry in position $(i,j)$ is
$$
 \frac{1}{a_i+b_j}-\frac{1}{a_n+b_j}=\frac{a_n-a_i}{(a_i+b_j)(a_n+b_j)} .
$$
Pull the factor $a_n-a_i$ out of row $i$ for each $i<n$ and the factor $1/(a_n+b_j)$ out of column $j$ for each $j$. The matrix left behind has entries $1/(a_i+b_j)$ in rows $i<n$ and the constant $1$ in the last row, so
$$
 D_n=\frac{\prod_{i<n}(a_n-a_i)}{\prod_{j=1}^n(a_n+b_j)}\;\det\begin{pmatrix}\bigl(\tfrac{1}{a_i+b_j}\bigr)_{i<n,\ j\le n}\\ 1\ \cdots\ 1\end{pmatrix}.
$$
In the remaining matrix subtract the last column from each column $j<n$. In rows $i<n$ the entry becomes $\frac{1}{a_i+b_j}-\frac{1}{a_i+b_n}=\frac{b_n-b_j}{(a_i+b_j)(a_i+b_n)}$, and in the last row it becomes $1-1=0$. Pull $b_n-b_j$ out of column $j<n$ and $1/(a_i+b_n)$ out of row $i<n$. The last row is now $(0,\dots,0,1)$ and expanding along it leaves the $(n-1)\times(n-1)$ Cauchy determinant on $a_1,\dots,a_{n-1}$ and $b_1,\dots,b_{n-1}$:
$$
 D_n=\frac{\prod_{i<n}(a_n-a_i)\prod_{j<n}(b_n-b_j)}{\prod_{j\le n}(a_n+b_j)\prod_{i<n}(a_i+b_n)}\,D_{n-1}.
$$
The denominator is the product of $a_i+b_j$ over all pairs in which at least one index equals $n$, and the numerator is the product of the differences in which the larger index is $n$. Multiplying by the induction hypothesis for $D_{n-1}$ gives the formula. The last sentence of the statement follows because every factor in the denominator is nonzero by hypothesis. $\square$

**Corollary 1 (Gram determinant of powers).** For distinct $\alpha_1,\dots,\alpha_n>-1/2$,
$$
 G(x^{\alpha_1},\dots,x^{\alpha_n})=\frac{\prod_{i<j}(\alpha_j-\alpha_i)^2}{\prod_{i,j}(\alpha_i+\alpha_j+1)}>0 .
$$
*Proof.* Lemma 1 with $a_i=b_i=\alpha_i+\tfrac12$, so $a_i+b_j=\alpha_i+\alpha_j+1>0$ and $(a_j-a_i)(b_j-b_i)=(\alpha_j-\alpha_i)^2$. $\square$

**Example 5.** For $1,x,x^2,x^3$ the Gram matrix is the $4\times4$ Hilbert matrix $(1/(i+j+1))_{0\le i,j\le3}$. Corollary 1 gives $\prod_{i<j}(j-i)^2=(1\cdot2\cdot3\cdot1\cdot2\cdot1)^2=144$ over $\prod_{i,j}(i+j+1)=1\cdot2\cdot3\cdot4\cdot2\cdot3\cdot4\cdot5\cdot3\cdot4\cdot5\cdot6\cdot4\cdot5\cdot6\cdot7=870912000$, so the determinant is $144/870912000=1/6048000$. Exact elimination in `verify_muntz.py` returns the same value.

## Lemma 2: the distance to a finite-dimensional subspace

**Lemma 2.** Let $f_1,\dots,f_n$ be linearly independent in a real inner product space $H$ and $V=\operatorname{span}\{f_1,\dots,f_n\}$. For every $g\in H$ there is a unique $p\in V$ with $g-p\perp V$, this $p$ is the unique nearest point of $V$ to $g$, and
$$
 d(g,V)^2=\lVert g-p\rVert^2=\frac{G(g,f_1,\dots,f_n)}{G(f_1,\dots,f_n)} .
$$

*Proof.* Write $M=(\langle f_i,f_j\rangle)$ for the Gram matrix. If $Mc=0$ for a vector $c\in\mathbb R^n$, then $\lVert\sum c_if_i\rVert^2=c^{\mathsf T}Mc=0$, so $\sum c_if_i=0$ and $c=0$ by linear independence. Hence $M$ is invertible, and the normal equations $\sum_j c_j\langle f_i,f_j\rangle=\langle f_i,g\rangle$ for $i=1,\dots,n$ have a unique solution $c$. Put $p=\sum_j c_jf_j$; the equations say exactly that $\langle g-p,f_i\rangle=0$ for all $i$, so $g-p\perp V$, and the solution is unique. For any $v\in V$, Pythagoras gives $\lVert g-v\rVert^2=\lVert g-p\rVert^2+\lVert p-v\rVert^2\ge\lVert g-p\rVert^2$ with equality only at $v=p$, so $p$ is the unique nearest point.

For the determinant formula, consider the $(n+1)\times(n+1)$ Gram matrix of $(g,f_1,\dots,f_n)$. Subtracting $c_j$ times the row of $f_j$ from the row of $g$, for $j=1,\dots,n$, replaces that row by $(\langle g-p,g\rangle,\langle g-p,f_1\rangle,\dots,\langle g-p,f_n\rangle)=(\langle g-p,g\rangle,0,\dots,0)$ and does not change the determinant. Doing the same with columns replaces the corner entry by $\langle g-p,g-p\rangle=\lVert g-p\rVert^2$ and leaves the zeros. The matrix is now block diagonal with blocks $\lVert g-p\rVert^2$ and $M$, so $G(g,f_1,\dots,f_n)=\lVert g-p\rVert^2\,G(f_1,\dots,f_n)$, and $G(f_1,\dots,f_n)=\det M\neq0$. $\square$

**Remark (the Gram–Schmidt form).** Applying Lemma 2 successively to $f_k$ against $\operatorname{span}\{f_1,\dots,f_{k-1}\}$ gives $G(f_1,\dots,f_n)=\prod_k d(f_k,\operatorname{span}\{f_1,\dots,f_{k-1}\})^2$, the product of the squared norms of the Gram–Schmidt vectors. The archive proves exactly this identity for complex inner product spaces as `det_gram_eq_prod_gramSchmidt` and uses it to bound a Gram determinant from below by a product of distances (`prod_le_re_det_gram`), the same mechanism as here in the other direction. A real version is `det_gram_eq` in `ReducedBases/TBInjective.lean`. [Lean, read] Both proofs factor the Gram matrix as $A^{\mathsf H}DA$ with $A$ unitriangular, which is the matrix form of the row and column operations above. Neither has anything to do with powers of $x$; their consumers are height and lattice bounds listed in the [source map](#source-map).

## Proposition 3: the exact distance of a power to a finite span of powers

**Proposition 3.** Let $\alpha_0,\dots,\alpha_N>-1/2$ be distinct and let $q>-1/2$ with $q\notin\{\alpha_0,\dots,\alpha_N\}$. Then
$$
 d_2\bigl(x^q,\operatorname{span}\{x^{\alpha_0},\dots,x^{\alpha_N}\}\bigr)^2
 =\frac{1}{2q+1}\prod_{i=0}^N\Bigl(\frac{q-\alpha_i}{q+\alpha_i+1}\Bigr)^2 .
$$
If $q=\alpha_i$ for some $i$ the distance is $0$ and the right side is $0$ as well.

*Proof.* The powers $x^{\alpha_i}$ are linearly independent by Corollary 1, so Lemma 2 applies. Both Gram determinants are Cauchy determinants (Corollary 1), the numerator for the exponents $q,\alpha_0,\dots,\alpha_N$ and the denominator for $\alpha_0,\dots,\alpha_N$. Every factor involving two of the $\alpha_i$ cancels in the quotient. What survives in the numerator is $\prod_i(q-\alpha_i)^2$ from the differences, and in the denominator the factor $2q+1$ from the diagonal pair $(q,q)$ and $\prod_i(q+\alpha_i+1)^2$ from the pairs $(q,\alpha_i)$ and $(\alpha_i,q)$. $\square$

**Example 6 (one power).** The distance from $x$ to the constants: $q=1$, $\alpha_0=0$, so $d_2^2=\frac13\cdot(\frac12)^2=\frac1{12}$, which is $\int_0^1(x-\tfrac12)^2dx$. The distance from $x$ to $\operatorname{span}\{1,x^2\}$: $d_2^2=\frac13(\frac12)^2(\frac{1-2}{1+2+1})^2=\frac13\cdot\frac14\cdot\frac1{16}=\frac1{192}$. The normal equations give the nearest point $\frac3{16}+\frac{15}{16}x^2$, and $\int_0^1(x-\frac3{16}-\frac{15}{16}x^2)^2dx=\frac1{192}$; both are checked exactly in `verify_muntz.py`.

## Lemma 4: infinite products of factors $1-u_n$

**Lemma 4.** Let $0\le u_n<1$ for all $n$ and $P_N=\prod_{n\le N}(1-u_n)$.

1. If $\sum u_n=\infty$ then $P_N\to0$.
2. If $\sum u_n<\infty$ then $\inf_N P_N>0$.
3. For any finite family with $u_n\in[0,1]$, $\prod_n(1-u_n)\ge1-\sum_n u_n$.

*Proof.* (1) $1-u\le e^{-u}$ for all real $u$, since $e^{-u}-(1-u)$ has derivative $1-e^{-u}$, negative for $u<0$ and positive for $u>0$, and vanishes at $0$. Hence $0\le P_N\le\exp(-\sum_{n\le N}u_n)\to0$.

(2) Choose $M$ with $\sum_{n>M}u_n\le\tfrac12$; then $u_n\le\tfrac12$ for $n>M$. For $0\le u\le\tfrac12$, $-\log(1-u)=\sum_{k\ge1}u^k/k\le\sum_{k\ge1}u^k=u/(1-u)\le2u$. So for $N>M$, $\prod_{M<n\le N}(1-u_n)\ge\exp(-2\sum_{n>M}u_n)\ge e^{-1}$, and $P_N\ge e^{-1}P_M>0$, while $P_N\ge P_M$ for $N\le M$ is a finite positive product. (Part 3 gives the same conclusion without logarithms: the tail product is at least $1-\tfrac12$.)

(3) Induction on the number of factors. One factor: equality. If $\prod_{n<m}(1-u_n)\ge1-S$ with $S=\sum_{n<m}u_n$ and $S\le1$, then $\prod_{n\le m}(1-u_n)\ge(1-S)(1-u_m)=1-S-u_m+Su_m\ge1-S-u_m$. If $S>1$ the claimed bound is negative and trivial. $\square$

## Theorem 5: the $L^2$ criterion

**Theorem 5.** Let $\Lambda$ be as fixed above ($0=\lambda_0<\lambda_1<\dots\to\infty$).

1. For every $q>-1/2$ with $q\notin\Lambda$, $d_2(x^q,\Pi_N(\Lambda))\to0$ as $N\to\infty$ if and only if $\sum_{n\ge1}1/\lambda_n=\infty$. When the sum converges, $d_2(x^q,\Pi(\Lambda))^2=\frac1{2q+1}\prod_{n\ge0}\bigl(\frac{q-\lambda_n}{q+\lambda_n+1}\bigr)^2>0$, a convergent infinite product.
2. $\Pi(\Lambda)$ is dense in $L^2[0,1]$ if and only if $\sum_{n\ge1}1/\lambda_n=\infty$.

*Proof.* (1) By Proposition 3, $d_2(x^q,\Pi_N)^2=\frac1{2q+1}\prod_{n\le N}r_n$ with $r_n=\bigl(\frac{q-\lambda_n}{q+\lambda_n+1}\bigr)^2$. Fix $M$ with $\lambda_n>q$ for $n>M$; this exists because $\lambda_n\to\infty$. For $n>M$,
$$
 r_n=\Bigl(\frac{\lambda_n-q}{\lambda_n+q+1}\Bigr)^2=(1-u_n)^2,\qquad u_n=\frac{2q+1}{\lambda_n+q+1}\in(0,1).
$$
The finitely many factors $r_n$ with $n\le M$ are positive since $q\notin\Lambda$. So $d_2(x^q,\Pi_N)\to0$ exactly when $\prod_{M<n\le N}(1-u_n)\to0$, which by Lemma 4 happens exactly when $\sum u_n=\infty$. Finally, for $n$ large enough that $\lambda_n\ge q+1$ (hence also $\lambda_n\ge 1$),
$$
 \frac{2q+1}{2\lambda_n}\le u_n\le\frac{2q+1}{\lambda_n},
$$
because $\lambda_n\le\lambda_n+q+1\le2\lambda_n$. So $\sum u_n=\infty$ if and only if $\sum1/\lambda_n=\infty$. When the sum converges, the partial products decrease (each $r_n\le1$ for $n>M$) to the positive limit given by Lemma 4(2), and the distance to $\Pi(\Lambda)=\bigcup_N\Pi_N$ is the limit of the distances to $\Pi_N$.

(2) Suppose $\sum1/\lambda_n=\infty$. By (1) every monomial $x^q$ with $q\in\mathbb N$ lies in the $L^2$-closure of $\Pi(\Lambda)$ (if $q\in\Lambda$ it lies in $\Pi(\Lambda)$ itself). The closure is a closed subspace, so it contains all polynomials. Polynomials are uniformly dense in $C[0,1]$ ([§14.4.2.2.1](14-masullos-trace-formula-route.md#144221-bernstein-polynomials-and-interval-weierstrass-approximation), consumed), uniform convergence on $[0,1]$ implies $L^2$ convergence since $\lVert f\rVert_2\le\lVert f\rVert_\infty$, and continuous functions are dense in $L^2[0,1]$ ([§14.4.2.3](14-masullos-trace-formula-route.md#14423-continuous-functions-are-dense-in-l2-of-the-circle) for the compact-space argument and [§14.4.2.5](14-masullos-trace-formula-route.md#14425-compactly-supported-continuous-functions-are-dense-in-l2) for the real-line form, consumed). Hence the closure is all of $L^2[0,1]$.

Conversely suppose $\sum1/\lambda_n<\infty$. Then $\Lambda$ cannot contain every positive integer, for otherwise $\sum_{n\ge1}1/\lambda_n\ge\sum_{m\ge1}1/m=\infty$. Pick an integer $q\ge1$ not in $\Lambda$. By (1), $d_2(x^q,\Pi(\Lambda))>0$, so $\Pi(\Lambda)$ is not dense. $\square$

## Theorem 6: Müntz's theorem in $C[0,1]$

**Theorem 6 (Müntz 1914, Szász 1916).** Let $0=\lambda_0<\lambda_1<\lambda_2<\dots\to\infty$. Then $\operatorname{span}\{1,x^{\lambda_1},x^{\lambda_2},\dots\}$ is dense in $C[0,1]$ for the uniform norm if and only if $\sum_{n\ge1}1/\lambda_n=\infty$. More precisely:

1. (Necessity, with a bound.) If $\sum1/\lambda_n<\infty$, then for every $q>0$ with $q\notin\Lambda$, in particular for some integer $q\ge1$,
$$
 d_\infty(x^q,\Pi(\Lambda))\ \ge\ d_2(x^q,\Pi(\Lambda))=\Bigl(\frac1{2q+1}\prod_{n\ge0}\Bigl(\frac{q-\lambda_n}{q+\lambda_n+1}\Bigr)^2\Bigr)^{1/2}>0 .
$$
2. (Sufficiency, with a finite prefix removed.) If $\sum1/\lambda_n=\infty$, then for every integer $q\ge1$ and every $N_0$, $x^q$ lies in the uniform closure of $\operatorname{span}\{x^{\lambda_n}:n\ge N_0\}$; and $\Pi(\Lambda)$ is dense in $C[0,1]$.

*Proof of (1).* The restriction $q>0$ keeps $x^q$ in $C[0,1]$, where $d_\infty$ is defined; for $-1/2<q<0$ the function $x^q$ is unbounded near $0$ and only the $L^2$ distance of Theorem 5(1) is meaningful. Next, $d_2\le d_\infty$ because $\lVert f\rVert_2\le\lVert f\rVert_\infty$, and $d_2(x^q,\Pi(\Lambda))>0$ with the stated value by Theorem 5(1). The existence of an integer $q\notin\Lambda$ was shown in the proof of Theorem 5(2). This is the necessity direction: a dense span would have $d_\infty(x^q,\Pi(\Lambda))=0$. $\square$

*Proof of (2).* Fix an integer $q\ge1$ and $N_0$. Choose $N_1\ge N_0$ with $\lambda_n\ge1$ for all $n\ge N_1$; this exists because $\lambda_n\to\infty$. Consider the shifted exponents
$$
 \mu_n=\lambda_n-1\ \ (n\ge N_1),\qquad 0\le\mu_{N_1}<\mu_{N_1+1}<\dots\to\infty,\qquad \sum_{n\ge N_1}\frac1{\mu_n}\ \ge\ \sum_{n\ge N_1}\frac1{\lambda_n}=\infty
$$
(if some $\mu_n=0$ drop that one term from the comparison; a finite prefix never changes divergence). The argument of Theorem 5(1) applies verbatim to the family $(\mu_n)_{n\ge N_1}$: it only used that the exponents are distinct, exceed $-1/2$, tend to infinity, and have divergent reciprocal sum. The target exponent is $q-1\ge0>-1/2$. If $q-1=\mu_n$ for some $n\ge N_1$, then $x^q=x^{\lambda_n}$ is already in the span and there is nothing to prove. Otherwise, for every $\varepsilon>0$ there are finitely many $n\ge N_1$ and real coefficients $c_n$ with
$$
 \Bigl\lVert\, q\,t^{q-1}-\sum_n c_n\,t^{\mu_n}\Bigr\rVert_{L^2[0,1]}<\varepsilon .
$$
Now integrate from $0$ to $x$. For $\lambda\ge1$ the function $t^{\lambda-1}$ is continuous on $[0,1]$ and $\int_0^x t^{\lambda-1}dt=x^\lambda/\lambda$ (pinned `integral_rpow` with $r=\lambda-1\ge0>-1$), while $\int_0^x q\,t^{q-1}dt=x^q$. Hence for every $x\in[0,1]$,
$$
 x^q-\sum_n\frac{c_n}{\lambda_n}\,x^{\lambda_n}=\int_0^x\Bigl(q\,t^{q-1}-\sum_nc_n\,t^{\lambda_n-1}\Bigr)dt .
$$
Bound the right side by the integral of the absolute value over all of $[0,1]$, then by the Cauchy–Schwarz inequality against the constant $1$ on an interval of length $1$:
$$
 \Bigl\lvert x^q-\sum_n\frac{c_n}{\lambda_n}x^{\lambda_n}\Bigr\rvert
 \le\int_0^1\Bigl\lvert q\,t^{q-1}-\sum_nc_nt^{\lambda_n-1}\Bigr\rvert dt
 \le\Bigl\lVert q\,t^{q-1}-\sum_nc_nt^{\lambda_n-1}\Bigr\rVert_{L^2[0,1]}<\varepsilon .
$$
The bound is uniform in $x$, so $d_\infty\bigl(x^q,\operatorname{span}\{x^{\lambda_n}:n\ge N_1\}\bigr)\le\varepsilon$ for every $\varepsilon$. This is the first claim, since $N_1\ge N_0$.

For density: the uniform closure $X$ of $\Pi(\Lambda)$ is a closed subspace of $C[0,1]$. It contains $1=x^{\lambda_0}$ and, by what was just shown, every $x^q$ with $q\ge1$, hence every polynomial. Polynomials are dense in $C[0,1]$ (Weierstrass, [§14.4.2.2.1](14-masullos-trace-formula-route.md#144221-bernstein-polynomials-and-interval-weierstrass-approximation), consumed), so $X=C[0,1]$. $\square$

**What was paid where.** The passage from the $L^2$ statement to the uniform statement costs three things, each visible in the proof. (i) *Derivative shift*: the uniform target $x^q$ is replaced by the $L^2$ target $q\,t^{q-1}$, and the approximating exponents by $\lambda_n-1$; the harmonic-sum condition is invariant under the shift, but the exponents must stay above $-1/2$, which is why a prefix is discarded and why the hypothesis $\lambda_n\to\infty$ (or at least $\inf_{n\ge1}\lambda_n>0$ after rescaling $x\mapsto x^\delta$) is used in this direction. (ii) *From an $L^2$ error of the derivative to a uniform error*: integration from $0$ and the Cauchy–Schwarz inequality on an interval of length $1$; the two inequalities $d_2\le d_\infty$ (used for necessity) and $d_\infty(\text{integral})\le d_2(\text{derivative})$ (used for sufficiency) are the two halves of Szász's simplification of Müntz's original Fejér-summation argument. (iii) *Constants and prefixes*: the constant $1$ is never used in approximating $x^q$ with $q\ge1$ but is indispensable for $q=0$ (Example 4); removing finitely many of the positive exponents $\lambda_n$ ($n\ge1$) does not affect either direction, provided $\lambda_0=0$ is kept. Removing $\lambda_0$ always destroys density, by Example 4: when $\sum1/\lambda_n=\infty$, the uniform closure of $\operatorname{span}\{x^{\lambda_n}:n\ge1\}$ is exactly $\{f\in C[0,1]:f(0)=0\}$, because every $x^{\lambda_n}$ vanishes at $0$ and the closure contains every $x^q$ with $q\ge1$ by (2), hence every polynomial vanishing at $0$.

**Remark (scope).** The theorem as stated requires $\lambda_n\to\infty$; the proof of sufficiency used only that all but finitely many $\lambda_n$ exceed $1$, and a change of variable $x\mapsto x^\delta$ extends it to $\inf_{n\ge1}\lambda_n>0$. Sequences accumulating at $0$, or at a finite positive point, need the "full Müntz theorem" of Borwein and Erdélyi, whose criterion is $\sum\lambda_n/(\lambda_n^2+1)=\infty$; for $\lambda_n\to\infty$ this is equivalent to $\sum1/\lambda_n=\infty$. Szász's 1916 paper already treats complex exponents (his Satz I). With $\lambda_0=0$ and $\operatorname{Re}\lambda_n>0$ for $n\ge1$, the condition $\sum\operatorname{Re}\lambda_n/(1+\lvert\lambda_n\rvert^2)=\infty$ is sufficient for density, and $\sum(1+\operatorname{Re}\lambda_n)/(1+\lvert\lambda_n\rvert^2)<\infty$ forces non-density; the first condition is necessary and sufficient only under the extra hypothesis $\liminf\operatorname{Re}\lambda_n>0$, and between the two conditions the theorem decides nothing (Almira 2007, Theorem 2). Rudin's textbook proof is different in nature: it shows through the Hahn–Banach theorem and Blaschke products in a half-plane that $\sum1/\lambda_n<\infty$ forces $x^q\notin X$ for every $q\notin\Lambda$, not only for one integer. We do not reproduce it. [Rudin, Theorem 15.26, p. 313](#source-map)

## Example 7: all integers, exact rate

Take $\lambda_n=n$ and remove the single power $x$, so $V_N=\operatorname{span}\{1,x^2,x^3,\dots,x^N\}$. Proposition 3 with $q=1$ gives
$$
 d_2(x,V_N)^2=\frac13\Bigl(\frac{1}{2}\Bigr)^2\prod_{i=2}^N\Bigl(\frac{i-1}{i+2}\Bigr)^2
 =\frac1{12}\Bigl(\frac{1\cdot2\cdots(N-1)}{4\cdot5\cdots(N+2)}\Bigr)^2
 =\frac1{12}\Bigl(\frac{6}{N(N+1)(N+2)}\Bigr)^2=\frac{3}{\bigl(N(N+1)(N+2)\bigr)^2}.
$$
For $N=1$ this is $1/12$ (Example 6), for $N=2$ it is $3/576=1/192$, and it tends to $0$ like $3/N^6$, as the divergence of $\sum1/n$ predicts. The script checks the closed form exactly for $N\le8$. The factor $(1/2)^2$ comes from the constant; here the constant does help, since without it the distance from $x$ to $\operatorname{span}\{x^2,\dots,x^N\}$ would be $\frac13\prod_{i=2}^N(\frac{i-1}{i+2})^2=\frac{12}{(N(N+1)(N+2))^2}$, four times larger.

The shift step of Theorem 6(2) can also be watched here. For $q=1$ the derivative target is the constant $1$ and the shifted family is $t^{1},t^{2},\dots$; Proposition 3 with target exponent $0$ gives $d_2(1,\operatorname{span}\{t,\dots,t^K\})^2=\prod_{k=1}^K(\frac{k}{k+1})^2=\frac1{(K+1)^2}$, which tends to $0$, and integrating the approximant gives polynomials in $x^2,\dots,x^{K+1}$ converging uniformly to $x$.

## Example 8: squares, a function that is not approximated

Take $\lambda_n=n^2$ ($1,x,x^4,x^9,\dots$) and $q=2$, which is not a square. By Theorem 5(1),
$$
 d_2(x^2,\Pi(\Lambda))^2=\frac15\prod_{n\ge0}\Bigl(\frac{2-n^2}{n^2+3}\Bigr)^2
 =\frac15\cdot\Bigl(\frac23\Bigr)^2\Bigl(\frac14\Bigr)^2\Bigl(\frac27\Bigr)^2\Bigl(\frac7{12}\Bigr)^2\Bigl(\frac{14}{19}\Bigr)^2\cdots .
$$
For $n\ge2$ the factor is $(1-u_n)^2$ with $u_n=5/(n^2+3)$. For $n\ge11$, $u_n<5/(n(n-1))=5(\frac1{n-1}-\frac1n)$, so $\sum_{n\ge11}u_n<\frac5{10}=\frac12$ and Lemma 4(3) gives $\prod_{n\ge11}(1-u_n)^2\ge\frac14$. The exact product of the factors with $n\le10$ (a rational number with a seventeen-digit numerator, computed in `verify_muntz.py`) is about $2.41\times10^{-5}$. Therefore
$$
 d_\infty(x^2,\Pi(\Lambda))\ \ge\ d_2(x^2,\Pi(\Lambda))\ >\ \sqrt{6\times10^{-6}}\ >\ 0.0024 .
$$
The partial product to $n=200$ is about $9.78\times10^{-6}$, an upper bound for the exact squared distance, so the true $L^2$ distance is between $0.0024$ and $0.0032$. No linear combination of $1,x,x^4,x^9,\dots$, however long, comes uniformly within $0.0024$ of $x^2$ on $[0,1]$.

## Example 9: powers of two

Take the exponents $0,1,2,4,8,16,\dots$ and $q=3$. The factors for the six exponents up to $16$ are
$$
 \frac17\Bigl(\frac34\Bigr)^2\Bigl(\frac25\Bigr)^2\Bigl(\frac16\Bigr)^2\Bigl(\frac18\Bigr)^2\Bigl(\frac5{12}\Bigr)^2\Bigl(\frac{13}{20}\Bigr)^2=\frac{169}{412876800}\approx4.09\times10^{-7}.
$$
For the exponents $2^k$ with $k\ge5$ the factor is $(1-u_k)^2$ with $u_k=7/(2^k+4)<7\cdot2^{-k}$, so $\sum_{k\ge5}u_k<7/16$ and the tail product is at least $(9/16)^2$ by Lemma 4(3). Hence
$$
 d_2(x^3,\Pi(\Lambda))^2\ \ge\ \frac{169}{412876800}\cdot\frac{81}{256}=\frac{1521}{11744051200}>1.29\times10^{-7},
 \qquad d_\infty(x^3,\Pi(\Lambda))\ \ge\ d_2>0.00035 .
$$
The partial product through $2^{39}$ is about $1.72\times10^{-7}$. The sparser the exponents, the larger the obstruction: compare $0.0024$ for the squares with $0.00035$ here, where the deficit is concentrated in the two factors $(1/6)^2(1/8)^2$ coming from the neighbours $2$ and $4$ of $q=3$.

## The exponential and Mellin picture, and why there is no conclusion about $\zeta$

**Exponentials on a half-line.** Put $x=e^{-t}$, $t\in[0,\infty)$. Then $x^\lambda=e^{-\lambda t}$, and $f\mapsto f(e^{-t})$ identifies $C[0,1]$ with the continuous functions on $[0,\infty)$ that have a limit at $+\infty$. Theorem 6 says: the exponentials $1,e^{-\lambda_1t},e^{-\lambda_2t},\dots$ span this space uniformly if and only if $\sum1/\lambda_n=\infty$. The inner products become Laplace transforms,
$$
 \langle x^\alpha,x^\beta\rangle=\int_0^\infty e^{-(\alpha+\beta+1)t}\,dt=\frac1{\alpha+\beta+1},
$$
and the Cauchy matrix of Lemma 1 is the Laplace transform of the constant function evaluated at the sums $\alpha_i+\alpha_j+1$. In the Mellin language of [§14.4.2.6](14-masullos-trace-formula-route.md#14426-mellinplancherel-on-the-positive-multiplicative-group), $\langle x^\alpha,x^\beta\rangle=\int_0^1x^{\alpha}\,x^{(\beta+1)-1}dx$ is the Mellin transform of $x^\alpha\mathbf 1_{(0,1]}$ at $s=\beta+1$, and the half-density normalization of §14.4.2.6 is the shift $a_i=\alpha_i+\tfrac12$ that made the Cauchy matrix symmetric.

**Where the harmonic sum comes from.** In the frequency picture the condition $\sum1/\lambda_n=\infty$ is a Blaschke condition for the right half-plane. A bounded linear functional on $C[0,1]$ annihilating all $x^{\lambda_n}$ is a measure $\mu$ with $F(s)=\int_0^1x^s\,d\mu(x)=0$ at $s=\lambda_n$; $F$ is bounded and holomorphic on $\operatorname{Re}s>0$, and the zeros $\{s_n\}$ of a nonzero bounded holomorphic function on the right half-plane satisfy $\sum\operatorname{Re}s_n/(1+\lvert s_n\rvert^2)<\infty$. For real $\lambda_n\to\infty$ this is $\sum1/\lambda_n<\infty$. That is Rudin's route, and it explains the shape of Szász's two complex conditions. [Expository]

**Why this gives nothing about the Riemann hypothesis.** It is tempting to read "a completeness statement for exponentials $e^{-\lambda t}$, decided by the real parts of the $\lambda$'s" as a tool for the zeros $\rho$ of $\zeta$. Three facts block every such reading. (i) Müntz's theorem concerns a *given* real sequence tending to infinity and decides *density*; it has no mechanism that produces the real part of a zero of an *unknown* function. (ii) The half-plane Blaschke condition is a statement about zeros of a *bounded* holomorphic function. The completed zeta function is of order one and unbounded in every half-plane that contains zeros; the information one gets from Jensen-type arguments is the counting estimate $\sum_\rho1/\lvert\rho\rvert^{1+\varepsilon}<\infty$ and $\sum_\rho1/\lvert\rho\rvert=\infty$, which is already classical and says nothing about $\operatorname{Re}\rho$. (iii) The Mellin side of Chapter 14 (Masullo's strip filtration) and the Laplace-transform criterion of Chapter 3 both test *growth* of a transform along vertical lines, which Müntz's theorem never sees: its exponents are real, its functions are monotone, and its only analytic input is the integral of a power. The theorem is used in this book as a second, non-algebraic criterion for density of a span, to be contrasted with Stone–Weierstrass; it is not used, here or anywhere in the archive, as an input to any zero-free region. [Expository]

## Return to Chapter 14

[§14.4.2.2](14-masullos-trace-formula-route.md#14422-stoneweierstrass-for-the-circle-character-algebra) proves density by algebra: closure under products and conjugation plus separation of points. This page proves density by exact Hilbert-space geometry: a Gram determinant, a Cauchy determinant and an infinite product. The two criteria are logically independent. Stone–Weierstrass says nothing about $\{x^{n^2}\}$, which is not an algebra, and Müntz says nothing about trigonometric polynomials on the circle, whose frequencies are not a half-line sequence (Szász's §4 extends his method to $1,x,\cos\varrho_\nu x,\sin\varrho_\nu x$ on a finite interval, a direction we do not pursue). The interval Weierstrass theorem of [§14.4.2.2.1](14-masullos-trace-formula-route.md#144221-bernstein-polynomials-and-interval-weierstrass-approximation) is the one shared input: both the $L^2$ statement and the uniform statement reduce "all monomials" to "all continuous functions" through it. The $L^2$ density of continuous functions, read in [§14.4.2.3](14-masullos-trace-formula-route.md#14423-continuous-functions-are-dense-in-l2-of-the-circle) and [§14.4.2.5](14-masullos-trace-formula-route.md#14425-compactly-supported-continuous-functions-are-dense-in-l2), enters only in Theorem 5(2). Nothing on this page changes the status of any [Open] item of the mother chapter.

## Source map
<a id="source-map"></a>

| Statement here | Status | Where it comes from |
|---|---|---|
| Power integrals, $\int_0^x t^{r}dt=x^{r+1}/(r+1)$ for $r>-1$ | [Lean, read] | Pinned Mathlib `Analysis/SpecialFunctions/Integrals/Basic.lean:147–165` (`integral_rpow`, proof via `integral_cpow` and real parts), author Benjamin Davidson. The archive consumes `integral_rpow` in `ReciprocityTheory/ReductiveGroups/DiscreteSeries/TailIntegrals/PlanarKernelBound.lean:23–31` and `SlowWeightBound.lean:20` for radial kernel integrals, not for Müntz. |
| Gram matrix, positivity, nonzero determinant iff linear independence | [Lean, read] at statement and proof level | Pinned `Analysis/InnerProductSpace/GramMatrix.lean:40–128` (`Matrix.gram`, `posSemidef_gram`, `posDef_gram_iff_linearIndependent`, `det_gram_ne_zero_iff_linearIndependent`), author Peter Pfaffelhuber. Reproved here inside Lemma 2. |
| Gram determinant equals the product of squared Gram–Schmidt norms | [Lean, read] | Archive A2 `src/ReciprocityTheory/SemistableReduction/DetGramEqProdGramSchmidt.lean:13–64` (`det_gram_eq_prod_gramSchmidt`, complex case, via `A^H D A` with unitriangular `A`) and `:66–79` (`prod_le_re_det_gram`), consumed by `GramOfLinearOrder.lean:90`; real case `src/ReciprocityTheory/ReducedBases/TBInjective.lean:29–63` (`det_gram_eq`), consumed by `ReducedBases/PrefixProdGeOne.lean:52`. Pinned Mathlib suppliers `GramSchmidtOrtho.lean:68,83,155` (`gramSchmidt_def''`, `gramSchmidt_orthogonal`, `span_gramSchmidt_Iio`), authors Jiale Miao, Kevin Buzzard, Alexander Bentkamp. These are the remark after Lemma 2; the Müntz application is ours. |
| Existence and orthogonality characterization of the nearest point in a subspace | [Lean] (statement level; not needed, finite-dimensional case reproved in Lemma 2) | Pinned `Analysis/InnerProductSpace/Projection/Minimal.lean:231–235, 244–` (`exists_norm_eq_iInf_of_complete_subspace`, `norm_eq_iInf_iff_real_inner_eq_zero`), authors Zhouhang Zhou, Frédéric Dupuis, Heather Macbeth. |
| Cauchy determinant (Lemma 1) | [Expository], classical | Absent from the pinned Mathlib (only `det_vandermonde`, `LinearAlgebra/Vandermonde.lean:218`, exists). Statement and the 1841 attribution to Cauchy: Szász 1916 §1, pp. 485–486; Almira 2007 eq. (3), p. 155. Proof above is the standard row–column reduction. |
| Exact distance formula (Proposition 3) | [Expository], classical | Szász 1916 §2, pp. 486–487 (minimum of the Hermitian form, value from the determinant theorem); Almira 2007 p. 154 (formula for $E(x^q,\Pi(\Lambda_n))_2$); Borwein–Erdélyi 1996 p. 6, proof of Theorem 2.2. |
| Infinite products (Lemma 4), $L^2$ criterion (Theorem 5) | [Expository], classical | Szász 1916 Satz A, pp. 486–488; Almira 2007 p. 155; Borwein–Erdélyi 1996 Theorem 2.2 and its proof, pp. 3, 6. |
| Müntz theorem in $C[0,1]$ (Theorem 6), derivative-shift sufficiency | [Expository], classical | Müntz 1914 (statement; original Fejér-summation proof not reproduced); Szász 1916 Satz I p. 484 and "Beweis des Satzes I" pp. 489–491 (the shift $\varrho_\nu-1$, inequality (7), uniform bound via the mean); Almira 2007 Theorem 1 p. 153 and inequality (4) p. 155; Borwein–Erdélyi 1996 p. 6–7 ("Proof of Theorem 2.1 assuming Theorem 2.2 and each $\lambda_i\ge1$"); Rudin RCA 3rd ed. Theorem 15.26 p. 313 (statement; proof via Blaschke products, not reproduced). |
| Interval Weierstrass theorem (consumed) | [Lean, read] in the mother chapter | [§14.4.2.2.1](14-masullos-trace-formula-route.md#144221-bernstein-polynomials-and-interval-weierstrass-approximation); pinned `Topology/ContinuousMap/Weierstrass.lean:35–60` (`polynomialFunctions_closure_eq_top'`, `polynomialFunctions_closure_eq_top`), author Kim Morrison, via `bernsteinApproximation_uniform` (`Analysis/SpecialFunctions/Bernstein.lean:182`). No archive consumer of these two declarations was found by name. |
| Continuous functions dense in $L^2$ (consumed) | [Lean, read] in the mother chapter | [§14.4.2.3](14-masullos-trace-formula-route.md#14423-continuous-functions-are-dense-in-l2-of-the-circle), [§14.4.2.5](14-masullos-trace-formula-route.md#14425-compactly-supported-continuous-functions-are-dense-in-l2). |
| Examples 5–9, numerical bounds | [Checked] | `verify_muntz.py` in run `rhbook-ch14-muntz-1205aa-12050930`, exact rational arithmetic; log `verify_muntz.log`. |
| Blaschke-condition explanation and the three obstructions to a $\zeta$ reading | [Expository] | Rudin RCA 3rd ed. §15.25–15.26, pp. 312–313 (the half-plane connection); Szász 1916 Satz I (complex exponents: a sufficient condition and a non-density condition, Almira 2007 Theorem 2). |

Full bibliographic records with retrieval dates and hashes are in [the source ledger](../sources/SOURCES.md#chapter-14-muntz-szasz-sources).
