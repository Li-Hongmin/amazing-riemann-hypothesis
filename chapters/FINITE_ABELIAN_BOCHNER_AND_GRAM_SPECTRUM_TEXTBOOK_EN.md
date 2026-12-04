# Finite Bochner representation and the circulant Gram spectrum

## Motivation

Chapter 5 evaluates an inertia average by restricting a host character to a subgroup. A trivial restriction survives, and the surviving character value can be negative or nonreal. What kind of positivity does such an average possess? Regard it as a function of the **character** and test its matrix of differences on the dual group. The probability weights in the original average become the nonnegative Fourier weights of that matrix. [Inertia averaging in §5.3.1.1](05-the-square-root-barrier-core-gm.md#inertia-average-character)

The same character table gives the [finite quotient inversion and Parseval formulas](03-landau-window-criterion.md#local-fourier-plancherel), the [Fourier support calculation](FINITE_ABELIAN_FOURIER_SUPPORT_AND_EQUALITY_TEXTBOOK_EN.md), and the [Hausdorff–Young norm bounds](FINITE_ABELIAN_HAUSDORFF_YOUNG_TEXTBOOK_EN.md). Here it diagonalizes the difference matrix and tells us which quadratic forms are nonnegative.

## Two hand calculations [Expository]

In these calculations $F_k$ is the forward **sum**, $\lambda_k$ is the eigenvalue on the column with entries $\chi_k(x)$, and $p_k=F_k/4$ is the coefficient in the character expansion. The lemma below proves $\lambda_k=F_k$. The formulas in the tables also give the eigenvalues directly by taking the row indexed by $0$ and multiplying it by the corresponding character column, whose entry at $0$ is $1$.

### The cyclic group $C_4$

Order the points as $0,1,2,3$. Put $\chi_k(x)=i^{kx}$, where $i^2=-1$, and take $\phi=(1,a,t,\overline a)$ with $a=(1+i)/2$ and $t$ real. The matrix and its four character columns are
$$
K_\phi=\begin{pmatrix}
1&\overline a&t&a\\
a&1&\overline a&t\\
t&a&1&\overline a\\
\overline a&t&a&1
\end{pmatrix},
\qquad (1,1,1,1)^t,\ (1,i,-1,-i)^t,\ (1,-1,1,-1)^t,\ (1,-i,-1,i)^t.
$$

The sum $F_k=1+a i^{-k}+t i^{-2k}+\overline a i^{-3k}$ gives the following values. For example $-ia+i\overline a=i(\overline a-a)=1$, while $ia-i\overline a=-1$.

| $k$ | Four terms combined | $F_k=\lambda_k$ at $t=0$ | $p_k$ at $t=0$ | $F_k=\lambda_k$ at $t=-1/2$ | $p_k$ at $t=-1/2$ |
| --- | --- | --- | --- | --- | --- |
| $0$ | $1+t+a+\overline a=2+t$ | $2$ | $1/2$ | $3/2$ | $3/8$ |
| $1$ | $1-t-ia+i\overline a=2-t$ | $2$ | $1/2$ | $5/2$ | $5/8$ |
| $2$ | $1+t-a-\overline a=t$ | $0$ | $0$ | $-1/2$ | $-1/8$ |
| $3$ | $1-t+ia-i\overline a=-t$ | $0$ | $0$ | $1/2$ | $1/8$ |

At $t=0$ the matrix is PSD of rank two and the expansion is $(\chi_0+\chi_1)/2$. Its value at $2$ vanishes because the two terms cancel there. At $t=-1/2$ it is Hermitian of rank four and indefinite. Indeed the unnormalized column for $k=2$ gives quadratic form $4(-1/2)=-2$. The listed eigenvalues sum to the trace $4$ in both cases. Conjugating the columns swaps $k=1$ and $k=3$, whose eigenvalues already differ at $t=0$.

### The Klein four group $C_2\times C_2$

Order points as $0,e_1,e_2,e_1+e_2$ and label the characters $00,10,01,11$ by $\chi_{bc}(x,y)=(-1)^{bx+cy}$. Take $\phi=(1,s,s,t)$, with $s=3/4$. All characters are real and each point is its own negative. The matrix and its character columns in the stated order are
$$
K_\phi=\begin{pmatrix}
1&s&s&t\\
s&1&t&s\\
s&t&1&s\\
t&s&s&1
\end{pmatrix},
\qquad (1,1,1,1)^t,\ (1,-1,1,-1)^t,\ (1,1,-1,-1)^t,\ (1,-1,-1,1)^t.
$$

| Character | Four terms combined | $F_{bc}=\lambda_{bc}$ at $t=1/2$ | $p_{bc}$ at $t=1/2$ | $F_{bc}=\lambda_{bc}$ at $t=1/4$ | $p_{bc}$ at $t=1/4$ |
| --- | --- | --- | --- | --- | --- |
| $00$ | $1+s+s+t=5/2+t$ | $3$ | $3/4$ | $11/4$ | $11/16$ |
| $10$ | $1-s+s-t=1-t$ | $1/2$ | $1/8$ | $3/4$ | $3/16$ |
| $01$ | $1+s-s-t=1-t$ | $1/2$ | $1/8$ | $3/4$ | $3/16$ |
| $11$ | $1-s-s+t=t-1/2$ | $0$ | $0$ | $-1/4$ | $-1/16$ |

At $t=1/2$ the rank is three and the matrix is PSD, with nullspace spanned by the $11$ column. At $t=1/4$ the rank is four and the $11$ column gives quadratic form $4(-1/4)=-1$. Every value of $\phi$ in this second case is positive and satisfies the pointwise bound $\lvert\phi(g)\rvert\le1$. The spectrum detects the failure of positive definiteness. In both cases the trace is $4$.

The [Fejér–Riesz companion](05-fejer-riesz-factorization.md#remarks-on-the-hypotheses-and-fourier-positivity) treats integer-indexed Toeplitz matrices and continuous circle symbols.

## Definitions and normalization

Let $G$ be a finite abelian group written additively, $N=\lvert G\rvert$, and $\widehat G$ its unit-circle-valued characters, with pointwise multiplication. Each character has $\chi(0)=1$ and $\chi(-g)=\overline{\chi(g)}$. Use the counting Fourier convention of Hausdorff–Young:
$$
F_f(\chi)=\sum_{x\in G} f(x)\overline{\chi(x)},\qquad
f(x)=\frac1N\sum_{\chi\in\widehat G} F_f(\chi)\chi(x).
$$
The support companion's coefficient is $F_f(\chi)/N$. Parseval in counting form is $\sum_x\lvert f(x)\rvert^2=N^{-1}\sum_\chi\lvert F_f(\chi)\rvert^2$. In §3.7 the finite character matrix uses the positive forward phase and the two cell weights $u,w$ with $uwN=1$. Replacing the forward character by its inverse and taking $u=1$, $w=1/N$ gives the formulas here at the level of the finite matrix.

We call $\phi:G\to\mathbb C$ **positive definite** when $K_\phi=(\phi(x-y))_{x,y\in G}$ is Hermitian and PSD. Its quadratic form is
$$
Q_\phi(c)=\sum_{x,y\in G}\overline{c(x)}\,\phi(x-y)c(y).
$$
Strict positive definiteness requires $Q_\phi(c)>0$ for every nonzero $c$. Testing the full matrix tests arbitrary finite lists of points as well. For a repeated point, add all the weights $c$ at that point before evaluating the form. In a strict test on lists one therefore uses distinct points.

## Lemma. Character columns diagonalize the difference matrix [Expository]

Use the counting inner product $\langle u,v\rangle=\sum_x\overline{u(x)}v(x)$, linear in the second argument. Orthogonality and finite duality give
$$
\sum_{x\in G}\overline{\chi(x)}\eta(x)=N\mathbf 1_{\chi=\eta},
\qquad \lvert\widehat G\rvert=N .
$$
Consequently the columns $u_\chi(x)=\chi(x)/\sqrt N$ form an orthonormal basis. Denote their unitary matrix by $U$. For every $\phi$, with no Hermitian hypothesis, set $g=x-y$. This bijective reindexing gives
$$
(K_\phi u_\chi)(x)
 =\frac1{\sqrt N}\sum_{g\in G}\phi(g)\chi(x-g)
 =u_\chi(x)\sum_{g\in G}\phi(g)\overline{\chi(g)}
 =F_\phi(\chi)u_\chi(x).
$$
Thus $U^\dagger K_\phi U=\operatorname{diag}(F_\phi(\chi))$, where $\dagger$ means conjugate transpose, and the spectrum counted with multiplicity has one entry for every character. Interchanging $x$ and $y$ in the kernel gives the eigenvalue indexed by $\chi^{-1}$ on the same column. Using $N^{-1}K_\phi$ instead divides every eigenvalue by $N$.

Writing $c$ in this basis gives the quadratic form and rank:
$$
Q_\phi(c)=\sum_\chi F_\phi(\chi)\lvert(U^\dagger c)(\chi)\rvert^2,
\qquad
(U^\dagger c)(\chi)=\frac{F_c(\chi)}{\sqrt N},\qquad
\operatorname{rank}K_\phi=\#\{\chi:F_\phi(\chi)\ne0\}.
$$
The rank formula follows because conjugation by a unitary preserves rank and the nonzero diagonal entries have independent images. The trace is $\sum_\chi F_\phi(\chi)=N\phi(0)$, also obtained by summing the diagonal in point coordinates. Entrywise, the conjugated column at $y$ contributes $\overline{\chi(y)}$, so the kernel expansion reads $K_\phi(x,y)=N^{-1}\sum_\chi F_\phi(\chi)\chi(x)\overline{\chi(y)}$.

## Theorem. Finite Bochner representation [Expository]

The function $\phi$ is positive definite if and only if every $F_\phi(\chi)$ is a nonnegative real number. In that case the unique representation by nonnegative character weights is
$$
\phi(g)=\sum_{\chi\in\widehat G}p_\chi\chi(g),\qquad
p_\chi=\frac{F_\phi(\chi)}N,\qquad
\sum_\chi p_\chi=\phi(0).
$$
In particular, $\phi(0)=1$ gives a probability distribution on $\widehat G$. Strict positive definiteness holds exactly when all the weights are positive.

**Proof.** If the matrix is PSD, test it on the unit column $u_\chi$ to get $F_\phi(\chi)=Q_\phi(u_\chi)\in[0,\infty)$. Conversely, a nonnegative real diagonal in the character basis gives a Hermitian matrix and a nonnegative form. Strictness follows from the same form since a nonzero vector has at least one nonzero basis coordinate, and a zero eigenvalue gives a null column. Fourier inversion gives the representation. Applying $F$ to any such character expansion recovers its weights multiplied by $N$, using orthogonality. Evaluation at $0$ gives the total weight. $\square$

**Bounds and boundary cases.** Hermitian symmetry gives $\phi(-g)=\overline{\phi(g)}$. The triangle inequality applied to the representation gives $\lvert\phi(g)\rvert\le\phi(0)$. If $\phi(0)=0$, all weights vanish, so $\phi$ and its matrix are zero. If $\phi(0)>0$, equality at $g$ occurs precisely when all characters of positive weight agree at $g$. Indeed, if equality holds and $\omega=\phi(g)/\lvert\phi(g)\rvert$, the nonnegative terms $p_\chi(1-\Re(\overline\omega\chi(g)))$ sum to zero. Each term with positive weight forces $\chi(g)=\omega$. The converse follows by summing. In the strict case every character occurs, so by separation equality holds only at $g=0$. A vanishing Fourier weight means a null direction, whereas a vanishing point value can arise from cancellation even for a strictly positive definite function. The point mass $\delta_0$ has matrix $I$, all $F_{\delta_0}=1$, and all its values away from $0$ are zero. On the one-element group the criterion reduces to the scalar $\phi(0)\ge0$, with strictness for $\phi(0)>0$.

## Lemma. Counting convolution for probability masses [Expository]

For functions $f,h$ define the **counting convolution** by
$$
(f\ast h)(x)=\sum_{y\in G} f(y)h(x-y).
$$
It is the convolution of probability masses when $f,h\ge0$ and each sums to one. Write $z=x-y$ in the forward transform. The identity $\overline{\chi(y+z)}=\overline{\chi(y)}\,\overline{\chi(z)}$ factors the double sum and gives $F_{f\ast h}(\chi)=F_f(\chi)F_h(\chi)$. In the averaged function convention the product rule for the averaged coefficient $F/N$ uses $f\ast_{\mathrm{av}}h=(f\ast h)/N$. The probability **density** relative to uniform probability on $G$ is $N\mu$ for a mass $\mu$. In particular $(N\mu)\ast_{\mathrm{av}}(N\mu)=N(\mu\ast\mu)$.

## Theorem. Idempotent probability masses [Expository]

Let $\mu:G\to[0,\infty)$ have $\sum_x\mu(x)=1$. Then $\mu\ast\mu=\mu$ if and only if $\mu=u_H=\mathbf 1_H/\lvert H\rvert$ for some subgroup $H\le G$.

**Proof.** Assume idempotence and set $S=\{x:\mu(x)>0\}$. This set is nonempty. If $s,t\in S$, the term $\mu(s)\mu(t)>0$ in $(\mu\ast\mu)(s+t)$ shows $s+t\in S$. For any $s\in S$ the positive multiples of $s$ lie in $S$. Taking its order gives $0\in S$, and adding $s$ to itself one fewer time gives $-s\in S$ when its order is greater than one. For $s=0$ the inverse is already present. Hence $S=H$ is a subgroup.

The Fourier product rule implies $F_\mu(\chi)^2=F_\mu(\chi)$, so each coefficient is $0$ or $1$. If $\chi$ is trivial on $H$, the coefficient is $1$. Conversely, if it is $1$, taking real parts gives
$$
0=\sum_{h\in H}\mu(h)\bigl(1-\Re\overline{\chi(h)}\bigr).
$$
All summands are nonnegative and the masses are strictly positive on $H$. Thus each $\chi(h)=1$. So $F_\mu=\mathbf 1_{H^\perp}$, where $H^\perp=\{\chi:\chi|_H=1\}$. Subgroup orthogonality gives exactly the same Fourier transform for $u_H$. Inversion proves $\mu=u_H$. Conversely, since $F_{u_H}=\mathbf 1_{H^\perp}$, its square equals itself, and the convolution rule and inversion give idempotence. Equivalently, at $x\in H$ exactly $\lvert H\rvert$ pairs from $H$ sum to $x$, each with mass $\lvert H\rvert^{-2}$, and at $x\notin H$ there are none. $\square$

**Translated cosets.** The mass $\mu_b=\mathbf 1_{b+H}/\lvert H\rvert$ has $F_{\mu_b}(\chi)=\overline{\chi(b)}\,\mathbf 1_{H^\perp}(\chi)$. It squares under convolution to the uniform mass on $2b+H$, by translation of the subgroup convolution. The two cosets agree exactly when $b\in H$. For $C_4$, take $H=\{0,2\}$ and $b=1$. In point order the mass is $(0,1/2,0,1/2)$, its four Fourier coefficients are $(1,0,-1,0)$, and its convolution square is $(1/2,0,1/2,0)$ with coefficients $(1,0,1,0)$. Nonnegativity of the masses is used both in support closure and in the real-part test. For example the signed array $(3/4,1/4,-1/4,1/4)$ on $C_4$ has total mass $1$ and transform $(1,1,0,1)$, so is idempotent with full support and unequal entries.

## Remarks. The positivity of a character average

**Positivity on the dual [Expository].** Let $I\le G$ be an inertia subgroup and $b$ a Frobenius multiple. On $\widehat G$ put
$$
A_{I,b}(\psi)=\frac1{\lvert I\rvert}\sum_{t\in I}\psi(b+t)
=\psi(b)\mathbf 1_{I^\perp}(\psi).
$$
The sign here is positive. Evaluation at $g$, written $e_g(\psi)=\psi(g)$, identifies $G$ with the double dual. Thus $A_{I,b}=\sum_g\mu_b(g)e_g$ and its matrix has entries $A_{I,b}(\psi\eta^{-1})$. By the theorem its weights are exactly $\mu_b(g)$, so it is PSD of rank $\lvert I\rvert$. The counting eigenvalue on the column $e_g$ is $N/\lvert I\rvert$ on $b+I$ and zero off it. Directly, a quadratic test with coefficients $d_\psi$ is $\sum_g\mu_b(g)\lvert\sum_\psi\overline{\psi(g)}d_\psi\rvert^2$. The phase $\psi(b)$ conjugates the matrix for $b=0$ by the diagonal unitary with entries $\psi(b)$, shifting the eigenvalue labels while preserving positivity and rank. For the odd coset above $A_{H,1}=(1,0,-1,0)$ in character order. It gives spectrum $(0,2,0,2)$ in evaluation order. The negative value at $\chi_2$ and the failed convolution idempotence are both compatible with this PSD matrix.

**Which formula the archive uses [Lean, read].** The host's `cosetMean` is $A_{I,b}$, using division by $\lvert I\rvert$. In `ortho_coset` the sum over characters uses the conjugated evaluation $\overline{\psi(g)}$. This is the forward counting coefficient of $A_{I,b}$ on the dual, subsequently divided by $\lvert\Phi\rvert=N/2$. Its two outputs are therefore $2/\lvert I\rvert$ and $0$. The proof exchanges the subgroup and character sums, uses double-dual orthogonality to require $b+t=g$, and uses the host index two to get the factor two. With $b=i\,\mathrm{frob}(p)$, `orthogonality_ramified` substitutes the local factor of `primVal`. In `lsplit` a putative surviving term would have $g$ in $\Phi$ by split inertia and Frobenius containment, while the sum is over its complement. Separately, `cosetMean_eq_primitive` identifies the two inertia branches with the primitive-value formula and feeds `primitive_value_primitive` and `prim_read`. [Original §5.3.1.1](05-the-square-root-barrier-core-gm.md#inertia-average-character) · [Declaration and source ledger](../sources/SOURCES.md#finite-bochner-sources)

The character-basis calculation and probability theorem are classical supplements. The fixed library separately supplies finite character orthogonality, circulant matrices and the generic Hermitian PSD criterion. The source ledger records their actual proof bodies and the arithmetic use of orthogonality. [Declaration and source ledger](../sources/SOURCES.md#finite-bochner-sources)
