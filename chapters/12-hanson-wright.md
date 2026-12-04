# The Hanson–Wright inequality for quadratic forms

**Chapter 12 · P14 probability companion · [Expository]**

## Motivation

For a linear statistic of independent centered variables, the exponential moment factors into one-coordinate terms. In a quadratic form, even products on different pairs can share a coordinate. The Hoeffding–ANOVA decomposition identifies the one-coordinate squares and two-coordinate interactions. Its variance identity measures their combined size. An exponential estimate also needs to control how much the matrix amplifies a single direction. The two sizes that appear are the Frobenius norm and the operator norm. [Efron–Stein and Hoeffding–ANOVA](12-efron-stein-and-hoeffding-anova.md#theorem-hoeffdinganova-and-efronstein)

## Examples

**Rank one.** For $A=uu^{\mathsf T}$ with $u\ne0$ and $G$ standard Gaussian in $\mathbb R^n$, the quadratic form is $(u^{\mathsf T}G)^2$. The linear projection has variance $r=\|u\|_2^2$, so the centered form has law $r(Z^2-1)$ with $Z$ standard normal. Both matrix norms equal $r$. Direct integration against the density of $Z$ gives the centered MGF $e^{-sr}(1-2sr)^{-1/2}$ for $s<1/(2r)$, and divergence for $s\ge1/(2r)$.

**Diagonal.** Take $A=\operatorname{diag}(2,-1)$ and independent standard Gaussians. The mean is $2-1=1$, the centered variable is $2(G_1^2-1)-(G_2^2-1)$, and its variance is $4\cdot2+2=10$. Multiplying the two one-dimensional integrals gives $e^{-s}/\sqrt{(1-4s)(1+2s)}$ on $-1/2<s<1/4$. Here $\|A\|_F^2=5$ and $\|A\|_{\mathrm{op}}=2$. For independent fair signs, the same diagonal form is the constant $1$.

**A two-point interaction.** Let $X_1,X_2$ be independent fair signs and $A=\begin{pmatrix}0&a\\ a&0\end{pmatrix}$ with $a\ne0$. The four sign pairs yield $2a$ on $(+,+),(-,-)$ and $-2a$ on $(+,-),(-,+)$. The mean is zero, the MGF is $\cosh(2as)$, and the absolute tail is $1$ for $0\le t\le2|a|$ and $0$ above. The norms are $\sqrt2|a|$ and $|a|$. Both coordinates have squared value $1$, and all the variation comes from the interaction.

## Definitions and theorem

For $p\in\{1,2\}$ use the exponential Orlicz convention
$$
\|Y\|_{\psi_p}=\inf\{b>0:\ \mathbb E\exp(|Y|^p/b^p)\le2\}.
$$
If the infimum is positive and finite, the estimate holds at the infimum by monotone convergence along admissible $b$ decreasing to it. A zero norm forces $Y=0$ almost surely by the same argument at $b=0$ interpreted as a limit. For a real matrix $A=(a_{ij})$, $\|A\|_F^2=\sum_{i,j}a_{ij}^2$ and $\|A\|_{\mathrm{op}}=\sup_{\|x\|_2=1}\|Ax\|_2$, also for a rectangular matrix. The MGF of $Y$ at $s$ is $\mathbb E e^{sY}$.

**Hanson–Wright.** Let $X=(X_1,\ldots,X_n)$ have jointly independent real coordinates with $\mathbb E X_i=0$ and $\|X_i\|_{\psi_2}\le K$. For each deterministic real $n\times n$ matrix $A$ and $t\ge0$,
$$
\mathbb P\{|X^{\mathsf T}AX-\mathbb E X^{\mathsf T}AX|\ge t\}
\le 2\exp\left[-\frac{1}{16512}
\min\left\{\frac{t^2}{K^4\|A\|_F^2},\frac{t}{K^2\|A\|_{\mathrm{op}}}\right\}\right].
$$
If $K=0$ or the symmetric part of $A$ is zero, the centered form is identically zero. In zero-denominator cases interpret the bound for $t>0$ using $+\infty$ for a positive numerator divided by zero. At $t=0$ use the bound $2$. The estimate holds with the norms of the symmetric part as well.

## Lemma 1. Linear exponential moments

If $\mathbb EY=0$ and $\|Y\|_{\psi_2}\le K$ with $K>0$, then for every $s\in\mathbb R$,
$$
\mathbb E e^{sY}\le e^{8K^2s^2}.
$$
Consequently, for independent $Y_i$ satisfying the same assumptions and real constants $b_i$, the MGF of $\sum_i b_iY_i$ is at most $\exp(8K^2s^2\sum_i b_i^2)$. In the convention $e^{vs^2/2}$ the single-coordinate proxy is $v=16K^2$. Conversely, a bound $\mathbb E e^{sY}\le e^{vs^2/2}$ for all real $s$ implies $\|Y\|_{\psi_2}\le\sqrt{6v}$.

**Proof.** Take an independent copy $Y'$. Jensen with respect to $Y'$ gives $\mathbb E e^{sY}\le\mathbb E e^{s(Y-Y')}$. For $W=Y-Y'$ we have
$$
\mathbb E e^{W^2/(4K^2)}
\le (\mathbb E e^{Y^2/(2K^2)})^2\le2,
$$
by $(Y-Y')^2\le2(Y^2+(Y')^2)$, independence and Cauchy–Schwarz. In particular $\mathbb E W^{2m}\le2m!(4K^2)^m$. Symmetry of $W$ turns its exponential moment into the mean of $\cosh(sW)$. The nonnegative even series and $(2m)!\ge(m!)^2$ give
$$
\mathbb E e^{sW}\le 1+2\sum_{m\ge1}\frac{(4K^2s^2)^m}{m!}
=2e^{4K^2s^2}-1\le e^{8K^2s^2}.
$$
This also proves finiteness. On a product law the linear exponential moment is the product of the corresponding one-coordinate moments. This is the MGF multiplication used in the published bounded-differences companion. [Conditional range length and exponential moments](12-exponential-tails-for-bounded-martingale-differences.md#lemma-the-bound-from-a-conditional-range-length)

For the converse with $v>0$, exponential Markov at $s=\pm u/v$ yields $\mathbb P(|Y|>u)\le2e^{-u^2/(2v)}$ for $u>0$. Put $U=e^{Y^2/(6v)}\ge1$. Its tail above $z\ge1$ is at most $2z^{-3}$. Integrating gives $\mathbb E U\le1+\int_1^\infty2z^{-3}\,dz=2$. If $v=0$, letting the positive and negative Markov parameters diverge gives $Y=0$ almost surely. $\square$

## Lemma 2. Centered squares and Bernstein's MGF bound

If $\|Y\|_{\psi_2}\le K$ then $Z=Y^2-\mathbb E Y^2$ satisfies $\|Z\|_{\psi_1}\le 2K^2$. More generally, for independent centered $Z_i$ with $\|Z_i\|_{\psi_1}\le L$ and real weights $d_i$,
$$
\log\mathbb E\exp\left(s\sum_i d_iZ_i\right)
\le 4L^2s^2\sum_i d_i^2
\qquad (|s|L\max_i|d_i|\le1/2).
$$

**Proof.** For $K=0$ the square is zero almost surely. Otherwise write $V=Y^2\ge0$. Jensen gives $\mathbb EV\le K^2\log2$, and $|V-\mathbb EV|\le V+\mathbb EV$. Consequently,
$$
\mathbb E e^{|Z|/(2K^2)}
\le e^{\mathbb EV/(2K^2)}\,\mathbb E e^{V/(2K^2)}\le2.
$$
For a centered $Z_i$, the exponential norm gives $\mathbb E|Z_i|^m\le2m!L^m$ for $m\ge1$. For $|u|L\le1/2$ the power series can be integrated absolutely, and centering removes the first-order term. The rest is bounded by $2\sum_{m\ge2}(|u|L)^m\le4u^2L^2$. Thus $\mathbb E e^{uZ_i}\le e^{4u^2L^2}$. Apply this with $u=sd_i$ and multiply. A vanishing $L$ or all-zero weights give a constant sum. This is the local exponential step of the published Bernstein-type bound for weighted sub-exponential sums. As in the book's predictable-variance companion, the series remainder gives the quadratic term, and the allowed exponential parameter controls the large-deviation scale. [Bernstein-type inequality and sources](../sources/SOURCES.md#ch12-hanson-wright-sources) · [Variance-compensated exponential](12-freedman-predictable-variance.md#lemma-the-variance-compensated-exponential)

## Lemma 3. The interaction MGF from a random partition

For a symmetric $A$ and $S=\sum_{i\ne j}a_{ij}X_iX_j$, write $F=\|A\|_F$ and $M=\|A\|_{\mathrm{op}}$. If $K,M>0$ then
$$
\log\mathbb E e^{sS}\le2048K^4s^2F^2
\qquad (|s|\le1/(128K^2M)).
$$

**Proof.** On an independent finite probability space let $\delta_1,\ldots,\delta_n$ be fair Bernoulli variables. Put $I=\{i:\delta_i=1\}$ and $J=[n]\setminus I$. For a fixed partition write $B=A_{I,J}$, the matrix from $J$ to $I$, and $H_I=X_I^{\mathsf T}BX_J$. The sum defining $S$ uses ordered pairs, and each ordered pair $i\ne j$ is in $I\times J$ with probability $1/4$. Thus $S=4\mathbb E_\delta H_I$ for each $X$. Jensen applies for either sign of $s$ and gives
$$
\mathbb E e^{sS}\le \mathbb E_\delta \mathbb E_X e^{4sH_I}.
$$
For each fixed $I$, condition on $X_I$. The law of $X_J$ is its original product law since the two blocks are disjoint and independent. Lemma 1 with coefficients $B^{\mathsf T}X_I$ gives
$$
\mathbb E_{X_J} e^{4sH_I}\le\exp(128K^2s^2\|B^{\mathsf T}X_I\|_2^2).
$$
The inequality is pointwise in the value of $X_I$. Introduce a standard Gaussian vector $g$ on $\mathbb R^J$ independent of the original variables. Completing the square in the one-dimensional Gaussian density gives $\mathbb E e^{uZ}=e^{u^2/2}$ for standard normal $Z$. Multiplying these identities over $J$ gives
$$
e^{128K^2s^2\|B^{\mathsf T}X_I\|_2^2}
=\mathbb E_g e^{16Ks X_I^{\mathsf T}Bg}.
$$
The integrands are nonnegative, so Tonelli allows us to integrate in $X_I$ first, before knowing a finite joint moment. With $g$ fixed, another application of Lemma 1, this time with coefficients $Bg$, gives
$$
\mathbb E_X e^{4sH_I}\le \mathbb E_g e^{2048K^4s^2\|Bg\|_2^2}.
$$

For any real rectangular $B$, the singular value decomposition writes $\|Bg\|_2^2$ in law as $\sum_{k=1}^{|J|}\sigma_k^2 g_k^2$, with zeros included. The right orthogonal change of coordinates preserves the standard Gaussian density $(2\pi)^{-|J|/2}\exp(-\|g\|_2^2/2)$ and Lebesgue measure. Hence the transformed Gaussian coordinates have the same independent product law. Integrating a single Gaussian square gives, for $q\ge0$ and $2q\|B\|_{\mathrm{op}}^2<1$,
$$
\mathbb E_g e^{q\|Bg\|_2^2}
=\prod_k(1-2q\sigma_k^2)^{-1/2}
=\det(I_J-2q B^{\mathsf T}B)^{-1/2}.
$$
Indeed the one-dimensional density becomes proportional to $e^{-(1-2q\sigma_k^2)x^2/2}$, and rescaling gives the factor shown. A nonpositive coefficient makes that integral infinite. If either block is empty, the exponent from $B$ vanishes and the formula is $1$.

Now take $q=2048K^4s^2$. Since $B$ is a restriction to columns followed by a projection to rows, $\|B\|_{\mathrm{op}}\le M$, and entrywise $\|B\|_F\le F$. Thus $2q\sigma_k^2\le4096/128^2=1/4$ throughout the claimed closed parameter interval. Using $-\log(1-x)\le2x$ for $0\le x\le1/2$ gives
$$
\log\mathbb E_g e^{q\|Bg\|_2^2}
\le 2q\sum_k\sigma_k^2=4096K^4s^2\|B\|_F^2.
$$
By symmetry the transposed block $A_{J,I}$ contributes the same squared Frobenius norm as $B$ and lies in disjoint entries of $A$. Thus $2\|B\|_F^2\le F^2$. Every cut satisfies the bound in the lemma, so the average over cuts does as well. $\square$

## Proof of Hanson–Wright

For the original matrix, put $A_s=(A+A^{\mathsf T})/2$. A scalar equals its transpose, so $x^{\mathsf T}Ax=x^{\mathsf T}A_s x$. Each norm of $A_s$ is bounded by the corresponding norm of $A$ by the triangle inequality and invariance under transpose. We use the symmetric matrix from now on and denote it by $A$. Handle $K=0$, $t=0$ and $A=0$ as in the statement. For the remaining cases $K,F,M,t$ are positive.

The fourth moments of the coordinates are finite by the exponential norm, so the form is square integrable. Independence and centering give $\mathbb E X_iX_j=0$ for $i\ne j$. Its centered version $Q$ is $D+S$, where
$$
D=\sum_i a_{ii}(X_i^2-\mathbb E X_i^2),\qquad S=\sum_{i\ne j}a_{ij}X_iX_j .
$$
Each $|a_{ii}|=|e_i^{\mathsf T}Ae_i|$ is at most $M$. Lemma 2 with $L=2K^2$ yields
$$
\log\mathbb E e^{sD}\le16K^4s^2F^2\qquad (|s|\le1/(4K^2M)).
$$
Both estimates can now be used at $2s$ whenever $|s|\le b=1/(256K^2M)$. Cauchy–Schwarz on $e^{sD}$ and $e^{sS}$ uses their finite second moments on this common interval and gives
$$
\log\mathbb E e^{sQ}
\le \tfrac12\log\mathbb E e^{2sD}+\tfrac12\log\mathbb E e^{2sS}
\le a s^2,\qquad a=4128K^4F^2 .
$$
For either $Q$ or $-Q$, take $s=\min(t/(2a),b)>0$ in exponential Markov. If $t\le2ab$, the exponent $-st+as^2$ equals $-t^2/(4a)$. If $t\ge2ab$, it is at most $-bt/2$. Therefore each one-sided probability is at most
$$
\exp\left[-\min\left\{\frac{t^2}{16512K^4F^2},\frac{t}{512K^2M}\right\}\right].
$$
Adding the two tails and taking the smaller numerical coefficient gives the asserted bound. The same formula with the original norms follows by increasing the denominators. $\square$

## Exact MGF for Gaussian coordinates

Let the independent centered Gaussian coordinates have variances $v_i\ge0$. In law $X=T G$, where $T=\operatorname{diag}(\sqrt{v_i})$ and $G$ has independent standard Gaussian coordinates. Diagonalize $C=TA_sT$ with eigenvalues $\lambda_i$. Orthogonal invariance of $G$ puts the centered form in law as $\sum_i\lambda_i(G_i^2-1)$. The mean before centering is $\operatorname{tr} C$ because $\mathbb E G_iG_j$ is $1$ for $i=j$ and $0$ otherwise. The one-dimensional square integrals in Lemma 3, with a real parameter of either sign, give
$$
\mathbb E e^{sQ}
=e^{-s\operatorname{tr} C}\prod_i(1-2s\lambda_i)^{-1/2}
=\frac{e^{-s\operatorname{tr} C}}{\sqrt{\det(I_n-2sC)}}
\qquad (I_n-2sC\text{ positive definite}).
$$
The moment is infinite when some $1-2s\lambda_i\le0$. The condition comes from each eigenvalue, since a positive determinant alone can allow two negative factors. If $C=0$ the formula is $1$ for all $s$. This covers zero variances and both signs of eigenvalues.

## Notes on the scales and assumptions

**The variance calculation.** In the published Hoeffding–ANOVA decomposition the singleton piece of $Q$ on $i$ is $a_{ii}(X_i^2-\mathbb E X_i^2)$. The piece on $\{i,j\}$ for $i<j$ is $2a_{ij}X_iX_j$. Each listed piece averages to zero in each of its own coordinates, so the uniqueness in that theorem identifies them and all higher pieces vanish. With $v_i=\mathbb E X_i^2$, orthogonality gives
$$
\operatorname{Var}(Q)=
\sum_i a_{ii}^2\operatorname{Var}(X_i^2)+4\sum_{i<j}a_{ij}^2 v_i v_j .
$$
The Efron–Stein sum of expected conditional variances replaces the last coefficient $4$ by $8$ because every pair contributes twice. The exponential norm gives $v_i\le2K^2$ and $\mathbb E X_i^4\le4K^4$, by comparing the first two terms of the series for $\exp(X_i^2/K^2)$ separately to its mean. Thus the variance is at most $8K^4F^2$. For standard Gaussians $v_i=1$ and $\operatorname{Var}(G_i^2)=2$, so the variance is exactly $2F^2$. [ANOVA variance and multiplicity identities](12-efron-stein-and-hoeffding-anova.md#theorem-hoeffdinganova-and-efronstein)

**The two regimes.** In the bound, the exponents meet at $t=K^2F^2/M$. The quadratic regime reflects the accumulation of squared coefficients and has fluctuation scale $K^2F$. For $A=I_n$ and standard Gaussians, $F=\sqrt n$ and $M=1$, giving order-$\sqrt n$ standard deviation and an order-$n$ crossover for fixed $K$. The linear regime reflects the finite MGF window imposed by the largest singular value. In the rank-one Gaussian example, $t>r$ implies $\mathbb P(|Q|\ge t)=\mathbb P(|Z|\ge\sqrt{1+t/r})$. Writing $w=\sqrt{1+t/r}$, the integral of the normal density over $[w,w+1/w]$ bounds this tail below by $2(2\pi)^{-1/2}w^{-1}e^{-(w+1/w)^2/2}$. The linear Gaussian MGF and Markov give the upper bound $2e^{-w^2/2}$. Thus the negative logarithm of the tail grows as $t/(2r)$ as $t/r\to\infty$, which rules out a uniform purely quadratic exponent for large deviations.

**Deleting independence.** Let one shared fair variable $R$ take values $0,1$ and take independent fair signs $\varepsilon_1,\ldots,\varepsilon_n$ independent of $R$. Put $X_i=R\varepsilon_i$. These coordinates are centered, bounded by one, and pairwise uncorrelated since $\mathbb E\varepsilon_i\varepsilon_j=0$ for $i\ne j$. Each has exponential square moment $\mathbb E e^{X_i^2/K^2}=(1+e^{1/K^2})/2$, so its exact $\psi_2$ norm is $K=(\log3)^{-1/2}$. The squares are all equal to $R$. For $A=I_n$, the centered form is $n(R-1/2)$, whose absolute tail at $t=n/2$ is $1$. The two candidates in the minimum are $n/(4K^4)$ and $n/(2K^2)$, both growing linearly in $n$. Hence no fixed $c>0$ gives the proposed bound for this family.

**Changing coordinates.** For independent fair signs, the rotated coordinates $U=(X_1+X_2)/\sqrt2$ and $V=(X_1-X_2)/\sqrt2$ satisfy $UV=0$ surely. Each is nonzero with probability $1/2$, so they are dependent. The proof rotates only a standard Gaussian vector. The original coordinate blocks come from the Bernoulli partition.

**Scope and sources.** The result concerns fixed real matrices and independent sub-Gaussian coordinates, with an explicit universal constant. It is classical probability background for Chapter 12. The arithmetic Galois representation row follows its own published input and consumer. The source map records the fixed-pin independent-family, Gaussian and integration proofs and their actual uses. [Statement-by-statement source map](../sources/SOURCES.md#ch12-hanson-wright-sources) · [Chapter 12](12-galois-representations-and-local-langlands.md#hanson-wright-probability-companion)
