# Finite abelian Hausdorff–Young inequality

## Motivation

The [coset calculation in §5.2.1](05-the-square-root-barrier-core-gm.md#toy-finite-fourier-projection) determines which character coefficients survive and what their signs are. The [support companion](FINITE_ABELIAN_FOURIER_SUPPORT_AND_EQUALITY_TEXTBOOK_EN.md) gives the smallest possible product of the spatial and Fourier support sizes and classifies its equality cases. Here we ask how large the entire vector of coefficients can be. The triangle inequality controls the largest coefficient, and Parseval determines the sum of their squares. Interpolating those two estimates gives the sharp norm for every conjugate pair between them.

## Two hand calculations [Expository]

In both examples, the coefficient $F(\chi)=\sum_x f(x)\overline{\chi(x)}$ is a sum and the vector norms use counting measure.

### A modulated coset in $C_4$

Write $C_4=\mathbb Z/4\mathbb Z$ and $\chi_k(x)=i^{kx}$. The coset $1+\{0,2\}$ contains $1,3$. Take $f=\chi_1\mathbf 1_{\{1,3\}}$, so the values at $0,1,2,3$ are $(0,i,0,-i)$. The two odd inputs give all the terms in the coefficient sum.

| $k$ | $i\,i^{-k}+(-i)i^{-3k}$ | $F(\chi_k)$ |
| --- | --- | --- |
| $0$ | $i-i$ | $0$ |
| $1$ | $1+1$ | $2$ |
| $2$ | $-i+i$ | $0$ |
| $3$ | $-1-1$ | $-2$ |

The input has two entries of modulus one and the output has two of modulus two. For conjugate exponents $p,p'$ this gives $\|f\|_p=2^{1/p}$ and $\|F\|_{p'}=2\cdot2^{1/p'}$, using $2^{1/\infty}=1$. Their ratio is $2^{1+1/p'-1/p}=4^{1/p'}$. At $p=1$ the maximum is $2=\|f\|_1$. At $p=2$ we get $2\sqrt 2=2\|f\|_2$. At $p=4/3$ the output norm and the asserted bound $4^{1/4}\|f\|_{4/3}$ both equal $2^{5/4}$.

### A sign pattern in $C_2\times C_2$

Use $x,y\in\{0,1\}$ and $\chi_{a,b}(x,y)=(-1)^{ax+by}$. The function $f(x,y)=(-1)^{xy}$ has values $(1,1,1,-1)$ in the order $(0,0),(1,0),(0,1),(1,1)$. The characters are real, so the coefficient sum is $1+(-1)^a+(-1)^b-(-1)^{a+b}$.

| $(a,b)$ | Contributions in spatial order | $F(\chi_{a,b})$ |
| --- | --- | --- |
| $(0,0)$ | $1+1+1-1$ | $2$ |
| $(1,0)$ | $1-1+1+1$ | $2$ |
| $(0,1)$ | $1+1-1+1$ | $2$ |
| $(1,1)$ | $1-1-1-1$ | $-2$ |

Here $\|f\|_p=4^{1/p}$ and $\|F\|_{p'}=2\cdot4^{1/p'}$. At $p=1$ the maximum is $2<4=\|f\|_1$, and at $p=2$ we have $4=2\|f\|_2$. At $p=4/3$ the output norm is $2\sqrt2$ and the asserted bound is $4^{1/4}4^{3/4}=4$. The ratio of output norm to bound is $2/4^{1/p}$, strictly less than one for $1\le p<2$. Products of this sign pattern will demonstrate the failure beyond $p=2$.

## Definitions [Expository]

Let $A$ be a finite abelian group written additively, with $N=|A|\ge1$. Its dual $\widehat A$ consists of homomorphisms $\chi:A\to\mathbb T$, where $\mathbb T$ is the complex unit circle. Characters multiply pointwise and their trivial element is written $1$. Lean writes the trivial additive character as $0$. For a function $u$ on either finite set, use
$$
\|u\|_r=\left(\sum_z |u(z)|^r\right)^{1/r}\quad(1\le r<\infty),
\qquad \|u\|_\infty=\max_z |u(z)|.
$$
The conjugate exponent satisfies $1/p+1/p'=1$, with $1/\infty=0$. Thus $p'=p/(p-1)$ for $1<p<\infty$, $1'=\infty$ and $\infty'=1$.

The Fourier operator $\mathcal F$ is the matrix with row $\chi$, column $x$ and entry $\overline{\chi(x)}$. Set
$$
\widehat f(\chi)=(\mathcal F f)(\chi)=\sum_{x\in A} f(x)\overline{\chi(x)}.
$$
The support companion uses the averaged coefficient $\widehat f_{\mathrm{av}}=\widehat f/N$. Its inversion and Parseval identities give
$$
|\widehat A|=N,\qquad
f(x)=\frac1N\sum_{\chi\in\widehat A}\widehat f(\chi)\chi(x),\qquad
\sum_{\chi\in\widehat A}|\widehat f(\chi)|^2=N\sum_{x\in A}|f(x)|^2.
$$
For the last identity, multiplying averaged Parseval by $N^2$ leaves one factor $N$ on the spatial side. [Inversion and Parseval in the support companion](FINITE_ABELIAN_FOURIER_SUPPORT_AND_EQUALITY_TEXTBOOK_EN.md#definitions-and-normalization)

## Lemma. Exact endpoint norms [Expository]

The operator norms $\|\mathcal F\|_{1\to\infty}$ and $\|\mathcal F\|_{2\to2}$ are $1$ and $\sqrt N$ respectively.

**Proof.** At each $\chi$,
$$
|\widehat f(\chi)|
\le \sum_x |f(x)\overline{\chi(x)}|
=\sum_x |f(x)|\,|\chi(x)|
=\sum_x |f(x)|
=\|f\|_1.
$$
Taking the maximum gives the first upper bound. The point mass $\delta_a$, which is one at $a$ and zero elsewhere, has $\|\delta_a\|_1=1$ and transform $\overline{\chi(a)}$ at each $\chi$. Its maximum is one, so the first bound is attained. At the other endpoint, rescaled Parseval gives
$$
\|\widehat f\|_2^2
=\sum_{\chi\in\widehat A}|\widehat f(\chi)|^2
=N\sum_{x\in A}|f(x)|^2
=N\|f\|_2^2.
$$
Taking the nonnegative square root gives $\|\widehat f\|_2=\sqrt N\|f\|_2$ for every $f$. Any nonzero input attains the operator norm. $\square$

## Theorem. The sharp Hausdorff–Young norm [Expository]

For $1\le p\le2$ and every $f:A\to\mathbb C$,
$$
\|\widehat f\|_{p'}\le N^{1/p'}\|f\|_p.
$$
On each $A$ and for every such $p$, the operator norm is exactly $N^{1/p'}$.

**Proof.** The zero function gives zero on both sides. The endpoint lemma gives the result at $p=1,2$, since $N^{1/\infty}=1$ and $N^{1/2}=\sqrt N$. For $1<p<2$ set $\theta=2(1-1/p)$, so $0<\theta<1$. Apply the [finite-matrix Riesz–Thorin theorem](FINITE_MATRIX_RIESZ_THORIN_INTERPOLATION_TEXTBOOK_EN.md#the-finite-matrix-theorem) to $\mathcal F$ with $(p_0,q_0)=(1,\infty)$, $(p_1,q_1)=(2,2)$ and $M_0=1$, $M_1=\sqrt N$. The reciprocal exponents are
$$
\frac{1-\theta}{1}+\frac{\theta}{2}=1-\frac{\theta}{2}=\frac1p,
\qquad
\frac{1-\theta}{\infty}+\frac{\theta}{2}=\frac{\theta}{2}=1-\frac1p=\frac1{p'}.
$$
The interpolated constant is $M_0^{1-\theta}M_1^\theta=N^{\theta/2}=N^{1/p'}$.

**Sharpness by a point mass.** All $N$ coefficients of $\widehat{\delta_a}$ have modulus one, so $\|\widehat{\delta_a}\|_{p'}=N^{1/p'}$ while $\|\delta_a\|_p=1$, including the maximum norm when $p'=\infty$. This gives the matching lower bound on every group, including $N=1$.

**Sharpness by a modulated coset.** Let $K\le A$, $k=|K|$, $a\in A$, $\chi_0\in\widehat A$ and $c\in\mathbb C$ with $c\ne0$. Put $f=c\,\chi_0\mathbf 1_{a+K}$. Multiplying the [coset transform lemma](FINITE_ABELIAN_FOURIER_SUPPORT_AND_EQUALITY_TEXTBOOK_EN.md#lemma-annihilators-and-the-transform-of-a-coset-expository) by $N$ gives
$$
\widehat f(\chi)=
\begin{cases}
c\,k\,(\chi_0\chi^{-1})(a),&\chi\in\chi_0 K^\perp,\\
0,&\chi\notin\chi_0 K^\perp.
\end{cases}
$$
Here $K^\perp$ is the group of characters trivial on $K$ and has order $N/k$. Hence $\|f\|_p=|c|k^{1/p}$ and
$$
\|\widehat f\|_{p'}=|c|k(N/k)^{1/p'}
=N^{1/p'}|c|k^{1/p}=N^{1/p'}\|f\|_p.
$$
At $p'=\infty$ the formula reads $\|\widehat f\|_\infty=|c|k$. The support theorem already classifies the functions of minimal support product, and every member of that class attains equality here. The endpoint $p=2$ has equality for all inputs. $\square$

## Notes

### Averaged normalization [Expository]

Give $A$ probability measure and keep counting measure on $\widehat A$. On either set let $\|u\|_{r,\mathrm{av}}=N^{-1/r}\|u\|_r$, using the same maximum for $r=\infty$. Set $\widehat f_{\mathrm{av}}=N^{-1}\widehat f$. Then
$$
\|\widehat f_{\mathrm{av}}\|_{p'}
=N^{-1}\|\widehat f\|_{p'}
\le N^{-1+1/p'}\|f\|_p
=N^{-1/p}\|f\|_p
=\|f\|_{p,\mathrm{av}}.
$$
The equality examples make this constant exactly one. In particular, $\|\widehat f_{\mathrm{av}}\|_\infty\le N^{-1}\|f\|_1$ at $p=1$ and $\|\widehat f_{\mathrm{av}}\|_2=N^{-1/2}\|f\|_2$ at $p=2$. If the dual norm also uses probability measure, multiplying by $N^{-1/p'}$ gives the sharp bound $\|\widehat f_{\mathrm{av}}\|_{p',\mathrm{av}}\le N^{-1/p'}\|f\|_{p,\mathrm{av}}$. With counting norms on both sides and the unitary matrix $N^{-1/2}\mathcal F$, the constant is $N^{1/p'-1/2}$, in agreement with the Fourier example in the interpolation companion.

### Why the same constant fails for $p>2$ [Expository]

For $m\ge1$ take $A_m=(C_2\times C_2)^m$ and $N_m=4^m$. Define
$$
f_m((x_j,y_j)_{j=1}^m)=\prod_{j=1}^m (-1)^{x_jy_j}.
$$
Every character is a product of the two-coordinate characters from the second example. The Fourier sum factors into $m$ four-term sums from that calculation, so all $N_m$ coefficients have modulus $2^m=N_m^{1/2}$ while $|f_m|=1$ everywhere. For fixed $2<p\le\infty$ with $p'=1$ when $p=\infty$,
$$
\|f_m\|_p=N_m^{1/p},\qquad
\|\widehat f_m\|_{p'}=N_m^{1/2+1/p'},\qquad
\frac{\|\widehat f_m\|_{p'}}{N_m^{1/p'}\|f_m\|_p}=N_m^{1/2-1/p}.
$$
The ratio tends to infinity as $m\to\infty$. Even a factor depending only on $p$ times $N_m^{1/p'}$ cannot give an extension to this range. With probability measure on the input and counting measure on the dual the same ratio is $\|\widehat f_{m,\mathrm{av}}\|_{p'}/\|f_m\|_{p,\mathrm{av}}$.

### Norm estimates and exact identities in P6

**Colour and inertia [Lean, read].** For the archive group $G=E_0\times H$, $\Phi$ is the kernel of the first sign coordinate and $|G|=2|\Phi|$. In counting normalization the transform of $\mathbf 1_{\Phi^c}$ is the sum in `colour_sum`, with values $+|\Phi|$ at $1$, $-|\Phi|$ at $\mathrm{ch}_C$ and zero elsewhere. Division by $|\Phi|$ yields $1,-1,0$. In `ch_balance`, `hsplit` separates the trivial character and `hcol` applies the signed sum to $-a\,\ell(\psi)$, leaving $+a\,\ell(\mathrm{ch}_C)$ in the expansion of $\mathrm{ASK}$ as $\mathrm{MAIN}+\mathrm{De}$.

For a prime power $v^i$ with $i\ge1$, set $h=i\,\mathrm{frob}(v)$ and $I_v=D.\mathrm{inertia}(v)$. The inner `cosetMean` in `primVal` uses the positive phase $\psi(h+u)$ with divisor $|I_v|$. It is the counting coefficient of $\mathbf 1_{h+I_v}$ at $\psi^{-1}$ divided by $|I_v|$. The sum against $\overline{\psi(g)}$ in `Kc` uses $1/|\Phi|=2/|G|$. Inversion yields $2\,\mathbf 1_{h+I_v}(g)/|I_v|$, with the conjugation and factor two of `orthogonality_ramified`. For $v\in S_0$, the split Frobenius and inertia hypotheses put the entire coset in $\Phi$. The proof of `lsplit` uses the resulting zero at each $g\in\Phi^c$, and `askExp` feeds that zero into `ch_balance`. [Chapter 5, §5.4.1](05-the-square-root-barrier-core-gm.md#prime-to-character-fourier-identity)

**The consumer [Lean, read].** `CharacterBalanceMoves.core` takes the real part of `ch_balance` to rewrite the character discrepancy as $\mathrm{ASK}-\mathrm{MAIN}$ in its chain estimate. It then calls `sum_Th` for the exact atom-subgroup average. That sum uses `sum_A` and retains precisely `PsiA A0`, the characters trivial on $\{(0,u):u\in A_0\}$. `Deduction.ch_core` calls this result, and `UpperTheory.Comparison₂.core_gm` applies `ch_core` with the host data. [Chapter 5, §5.4.2](05-the-square-root-barrier-core-gm.md#atom-subgroup-average) · [Source map](../sources/SOURCES.md#finite-abelian-hausdorff-young-sources)

**Norm control [Expository].** Hausdorff–Young controls the collective size of coefficients. In the second hand calculation the norm bound can be strict while every coefficient is nonzero. The P6 identities give exact support and signs, including the negative colour coefficient and the split-prime zero. The substitutions in P6 require the coefficients themselves, including their phases and exact zeros. The norm estimate is background for reading the finite Fourier calculation.

[Classical reference and declaration map](../sources/SOURCES.md#finite-abelian-hausdorff-young-sources)
