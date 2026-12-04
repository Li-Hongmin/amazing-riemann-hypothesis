# Shannon entropy and finite Fourier uncertainty

## Motivation

Support size counts a tiny coefficient and a large one in the same way. Parseval gives a different way to describe the Fourier coefficients of a unit vector. Their squared moduli form a probability distribution, as do the squared moduli of the original coordinates. Shannon entropy measures how spread out each distribution is by using all its probabilities. Their entropies add to at least the logarithm of the group order.

At exponent $2$ the norm comparison is an equality for every vector. The information comes from how fast the two log norms change as the input exponent approaches $2$ from below. The proof uses the constants already established in the preceding companions. [Hausdorff–Young](FINITE_ABELIAN_HAUSDORFF_YOUNG_TEXTBOOK_EN.md) · [Finite-matrix interpolation](FINITE_MATRIX_RIESZ_THORIN_INTERPOLATION_TEXTBOOK_EN.md#the-finite-matrix-theorem)

## Two hand calculations [Expository]

Use the counting convention throughout. Each Fourier coefficient is the sum against the conjugate character divided by the square root of the group order. All logarithms are natural. A probability of zero contributes zero to $H(r)=-\sum_j r_j\log r_j$.

### Equality from a modulated coset in $\mathbb Z/6\mathbb Z$

Let $\zeta=\exp(2\pi i/6)$ and $\chi_k(x)=\zeta^{kx}$. Take the subgroup $K=\{0,3\}$ and the coset $1+K=\{1,4\}$. Set $f=\chi_1\mathbf 1_{1+K}/\sqrt 2$. Its coordinates at $0,\ldots,5$ are $(0,\zeta,0,0,\zeta^4,0)/\sqrt 2$, so $\|f\|_2=1$ and
$$
p=(0,1/2,0,0,1/2,0).
$$
The two nonzero input coordinates give
$$
(Uf)(\chi_k)=\frac{\zeta^{1-k}}{\sqrt{12}}\bigl(1+(-1)^{1-k}\bigr).
$$
Thus the output coordinates in increasing $k$ are $(0,1,0,\zeta^{-2},0,\zeta^{-4})/\sqrt 3$ and
$$
q=(0,1/3,0,1/3,0,1/3).
$$
The annihilator consists of the even frequencies, since $\chi_k(3)=(-1)^k$. Multiplication by $\chi_1$ shifts the surviving frequencies to the odd ones. The two entropies are $-2(1/2)\log(1/2)=\log 2$ and $-3(1/3)\log(1/3)=\log 3$. Their sum is $\log 6$.

### A strict inequality in $\mathbb Z/3\mathbb Z$

Let $\omega=\exp(2\pi i/3)$ and use $\chi_k(x)=\omega^{kx}$. The non-flat vector $f=(2,1,0)/\sqrt 5$ has norm one. The Fourier coefficients in order are
$$
\frac{1}{\sqrt{15}}(3,\,2+\omega^{-1},\,2+\omega^{-2}).
$$
For $k=1,2$, the square of the modulus of the numerator is $5+2(\omega^k+\omega^{-k})=3$. The complete pair of probability vectors is
$$
p=(4/5,1/5,0),\qquad q=(3/5,1/5,1/5).
$$
Both sums of probabilities are one. The entropy calculations give
$$
\begin{aligned}
H(p)&=-\tfrac45\log(4/5)-\tfrac15\log(1/5)
      =\log 5-\tfrac45\log 4,\\
H(q)&=-\tfrac35\log(3/5)-\tfrac25\log(1/5)
      =\log 5-\tfrac35\log 3.
\end{aligned}
$$
The excess over the lower bound is
$$
H(p)+H(q)-\log 3=\tfrac25\log\!\left(\frac{5^5}{6^4}\right)>0,
$$
because $5^5=3125>1296=6^4$.

## Definitions and normalization [Expository]

Let $G$ be a finite abelian group, written additively, of order $N\ge 1$. Its dual $\widehat G$ consists of unit-circle-valued characters $\chi$ and has $N$ elements. For any function $v$ on a nonempty finite index set, use $\|v\|_r=(\sum_j |v_j|^r)^{1/r}$ for finite $r\ge 1$ and $\|v\|_\infty=\max_j |v_j|$. The Fourier matrix on these counting spaces is
$$
U_{\chi,x}=N^{-1/2}\overline{\chi(x)},\qquad
(Uf)(\chi)=N^{-1/2}\sum_{x\in G}f(x)\overline{\chi(x)}.
$$
Character orthogonality gives $UU^\dagger=I$, where $\dagger$ denotes the conjugate transpose. Indeed, the product at row $\chi$ and column $\psi$ averages the character $\psi\chi^{-1}$ on $G$, giving one for equal characters and zero otherwise. Since $U$ is square, it is unitary. Hence $\sum_\chi |(Uf)(\chi)|^2=\sum_x |f(x)|^2$ by Parseval. [Pinned orthogonality and duality](../sources/SOURCES.md#finite-fourier-shannon-entropy-sources)

The support companion uses the averaged transform $\widehat f_{\mathrm{av}}(\chi)=N^{-1}\sum_x f(x)\overline{\chi(x)}$. For the same $f$, we have $Uf=\sqrt N\,\widehat f_{\mathrm{av}}$ and $\sum_\chi|\widehat f_{\mathrm{av}}(\chi)|^2=N^{-1}\sum_x|f(x)|^2$. The Hausdorff–Young companion writes the undivided sum $Ff=N\widehat f_{\mathrm{av}}=\sqrt N\,Uf$. For $\|f\|_2=1$ the probability masses in the three notations are
$$
p_x=|f(x)|^2,\qquad
q_\chi=|(Uf)(\chi)|^2=N|\widehat f_{\mathrm{av}}(\chi)|^2
       =\frac{|(Ff)(\chi)|^2}{N}.
$$
Equivalently, $g=\sqrt N f$ has norm one under the probability measure on $G$ and gives $p_x=|g(x)|^2/N$ and $q_\chi=|\widehat g_{\mathrm{av}}(\chi)|^2$. [Averaged Parseval](FINITE_ABELIAN_FOURIER_SUPPORT_AND_EQUALITY_TEXTBOOK_EN.md#definitions-and-normalization) · [Norm conventions](FINITE_ABELIAN_HAUSDORFF_YOUNG_TEXTBOOK_EN.md#averaged-normalization-expository)

For a probability vector $r$ put $H(r)=-\sum_j r_j\log r_j$ and set $0\log 0=0$. This defines a continuous function on the finite probability simplex because $t\log t\to 0$ as $t\downarrow 0$. To keep the exponent distinct from the probability vector $p$, use $s$ for the input exponent (denoted $p$ in Hausdorff–Young). Its conjugate is $s'=s/(s-1)$ for $s>1$. In particular,
$$
\frac{d}{ds}s=1,\qquad \frac{d}{ds}s'=-\frac{1}{(s-1)^2},\qquad
s'\big|_{s=2}=2,\qquad \left.\frac{d}{ds}s'\right|_{s=2}=-1.
$$

## Lemma. The log norm at exponent two [Expository]

If $\|v\|_2=1$ and $r_j=|v_j|^2$, then
$$
\left.\frac{d}{ds}\log\|v\|_s\right|_{s=2}=-\frac14 H(r).
$$

**Proof.** Put $A_v(s)=\sum_{j:r_j>0}r_j^{s/2}$ for $s$ near $2$. A zero coordinate contributes the identically zero function of $s$ there, with derivative zero. At a fixed positive $s$, the formula for the derivative also extends to a zero coordinate since $r^{s/2}\log r\to0$ as $r\downarrow0$. All sums are finite and $A_v(s)>0$. Differentiate
$$
\frac{d}{ds}\log\|v\|_s
=-\frac{\log A_v(s)}{s^2}
+\frac{\sum_{j:r_j>0}r_j^{s/2}\log r_j}{2s A_v(s)}.
$$
At $s=2$, $A_v(2)=1$. The first term vanishes and the second equals $\tfrac14\sum_j r_j\log r_j$. $\square$

## Theorem. Shannon uncertainty for a unitary matrix [Expository]

Let $T$ be a unitary matrix on nonempty finite counting spaces and let $c=\max_{i,j}|T_{ij}|$. If $\|v\|_2=1$, $p_j=|v_j|^2$ and $q_i=|(Tv)_i|^2$, then
$$
H(p)+H(q)\ge -2\log c.
$$
For $T=U$ the result reads $H(p)+H(q)\ge\log |G|$.

**Proof.** The endpoint operator norms are $\|T\|_{1\to\infty}=c$ and $\|T\|_{2\to 2}=1$. The first follows from the triangle inequality with equality on a coordinate vector in a column containing a largest entry. The second follows from unitarity, which also gives $0<c\le 1$. The finite-matrix theorem with parameter $\theta=2(1-1/s)$ gives, for $1<s\le 2$,
$$
\|Tv\|_{s'}\le c^{\,1-\theta}\|v\|_s=c^{\,2/s-1}\|v\|_s.
$$
For the Fourier specialization this is also exactly the published counting Hausdorff–Young estimate for $F$ divided by $\sqrt N$, since $1/s'-1/2=1/2-1/s$. [Matrix theorem](FINITE_MATRIX_RIESZ_THORIN_INTERPOLATION_TEXTBOOK_EN.md#the-finite-matrix-theorem) · [Sharp Fourier norm](FINITE_ABELIAN_HAUSDORFF_YOUNG_TEXTBOOK_EN.md#theorem-the-sharp-hausdorffyoung-norm-expository)

Take logarithms and write the difference with the upper bound first.
$$
D(s)=(2/s-1)\log c+\log\|v\|_s-\log\|Tv\|_{s'}\ge 0\qquad(1<s<2).
$$
At $s=2$, both vector norms equal one and $D(2)=0$. Since $s-2<0$, the difference quotient $(D(s)-D(2))/(s-2)$ is nonpositive. Its left limit is therefore nonpositive. The lemma, the derivative of $2/s-1$ at $2$, and the chain rule for $s'$ give
$$
0\ge D'_-(2)=-\frac12\log c-\frac14H(p)-\frac14H(q).
$$
In particular the output log norm has derivative $+H(q)/4$ as a function of the input exponent $s$. Moving terms gives the claimed bound. For $U$ every entry has modulus $c=N^{-1/2}$, so $-2\log c=\log N$. $\square$

## Notes

### Why the Fourier bound is sharp [Expository]

For any subgroup $K\le G$, let $k=|K|$, take $a\in G$ and $\chi_0\in \widehat G$, and put $f=k^{-1/2}\chi_0\mathbf 1_{a+K}$. Its counting $\ell^2$ norm is one. The coset transform lemma, converted to $U$, gives the coefficient $\sqrt{k/N}\,(\chi_0\chi^{-1})(a)$ on $\chi_0K^\perp$ and zero elsewhere. The annihilator has $N/k$ elements. Thus $p$ is uniform on $k$ points and $q$ is uniform on $N/k$ points, giving $H(p)+H(q)=\log k+\log(N/k)=\log N$. This includes the trivial group. These calculations establish sharpness by a family of equality examples. The full classification in the support companion concerns support-product equality. [Coset transform lemma](FINITE_ABELIAN_FOURIER_SUPPORT_AND_EQUALITY_TEXTBOOK_EN.md#lemma-annihilators-and-the-transform-of-a-coset-expository)

### Recovering the support product [Expository]

If $r$ is a probability vector with $m$ positive coordinates, Jensen's inequality for the concave logarithm, using weights $r_j$ on that support, gives
$$
H(r)=\sum_{r_j>0}r_j\log(1/r_j)
\le \log\!\left(\sum_{r_j>0} r_j/r_j\right)=\log m .
$$
Apply this to $p$ and $q$ and exponentiate to get $|\operatorname{supp}f|\,|\operatorname{supp}Uf|\ge N$. Every nonzero $f$ can be divided by $\|f\|_2$, and both supports are unchanged by that scaling and by the nonzero Fourier normalization factors. [Support theorem and its equality cases](FINITE_ABELIAN_FOURIER_SUPPORT_AND_EQUALITY_TEXTBOOK_EN.md#theorem-support-product-and-equality-expository)

### The actual host averages in P6

**The signed colour sum [Lean, read].** For the A2 group $E_0\times H$, the half $\Phi$ is determined by the first sign coordinate. The production body of `colour_sum` expands $\mathbf 1_{\Phi^c}=(1-\mathrm{ch}_C)/2$ and sums against the conjugated character. Its undivided sum gives $+|\Phi|$ at the trivial character, $-|\Phi|$ at $\mathrm{ch}_C$, and zero elsewhere. In `ChBalance.lean`, `hsplit` separates the trivial character. Then `hcol` calls `colour_sum` on the nontrivial terms against $-a\ell(\psi)$. After division by $|\Phi|$ the two signs give $+a\ell(\mathrm{ch}_C)$ in `MAIN`. [Chapter 5, §5.4.1](05-the-square-root-barrier-core-gm.md#prime-to-character-fourier-identity) · [Declaration map](../sources/SOURCES.md#finite-fourier-shannon-entropy-sources)

**The atom average [Lean, read].** For $A_0\le H$ put $B=\{(0,u):u\in A_0\}$ and $e_1(t)=((1,0),t)$. In `sum_A`, for $s\in A_0$ the phase being summed over $u\in A_0$ is $\psi(e_1(t)+(0,-s)+(0,-u))$. If $\psi$ restricts trivially to $B$, the sum is $|A_0|\psi(e_1(t))$. Otherwise, reindexing $u\mapsto -u$ reduces the sum to a nontrivial character sum on $A_0$, which vanishes. The filter `PsiA A0` is precisely $B^\perp$. The body of `sum_Th` applies this test to each $s\in T_2\subseteq A_0$. Its prefactor is $|A_0|b|T_2|/|\Phi|$, written $|A_0|b\,\delta_2(T_2)/2$, multiplying the surviving sum of $\psi(e_1(t))\,\mathrm{GPsi}(D,\ell,\psi,y)$. [Chapter 5, §5.4.2](05-the-square-root-barrier-core-gm.md#atom-subgroup-average) · [Declaration map](../sources/SOURCES.md#finite-fourier-shannon-entropy-sources)

**The arithmetic input [Lean, read].** The body of `core` uses `ch_balance` for the real-part discrepancy estimate and `sum_Th` for the exact atom sum. Its hypothesis `hY` bounds $|TT|Y$ by a sum of real parts of the surviving weighted character expressions over $TT$. The theorem `ch_core` obtains that bound using `one_char` with the `CharsA` assumptions. In particular `CharsA` controls certain complex sums $\sum_{t\in TT}\psi(0,t)$ near a prescribed multiple of $|TT|$. The host theorem `core_gm` supplies `charsA` along with the other host and window data. [Declaration map](../sources/SOURCES.md#finite-fourier-shannon-entropy-sources)

**What the entropy measures [Expository].** A lower bound on the entropy sum allows individual Fourier coefficients to vanish, as the equality example shows. Squared moduli also discard the phase. Even a sum of surviving complex terms can vanish by cancellation. The P6 estimates for the actual host averages use exact filters, phases and arithmetic hypotheses. The Shannon theorem gives no nonvanishing statement for those averages and supplies no new input to P6 or the claimed RH proof.

### Classical sources

The unitary bound is the Shannon case of Maassen and Uffink's finite-dimensional entropic uncertainty relation, expressed here by differentiating the log norms. The finite Fourier normalization agrees with the counting convention of Gilbert and Rzeszotnik. The entropy argument and the worked examples are [Expository]. [Classical references and pinned sources](../sources/SOURCES.md#finite-fourier-shannon-entropy-sources)
