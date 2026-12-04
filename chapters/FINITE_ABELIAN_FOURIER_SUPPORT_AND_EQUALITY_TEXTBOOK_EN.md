# Finite abelian Fourier support and all equality cases

The [Hausdorff–Young companion](FINITE_ABELIAN_HAUSDORFF_YOUNG_TEXTBOOK_EN.md) uses the inversion, Parseval identity and coset transform below to compute the sharp finite Fourier norm.

## Motivation

In [§5.2.1](05-the-square-root-barrier-core-gm.md#toy-finite-fourier-projection), averaging over the nonsplit half of the host group keeps just two character coefficients. In [§5.4.2](05-the-square-root-barrier-core-gm.md#atom-subgroup-average), the atom subgroup keeps exactly the characters whose restriction is trivial. Both are instances of the Fourier transform of a coset indicator. How small can the spatial and Fourier supports of the same function be? When their sizes have the smallest possible product, the coset construction accounts for every function.

## Two calculations [Expository]

Use the conjugated character in the forward transform and divide the sum by the group order throughout.

**A modulated coset in $\mathbb Z/8\mathbb Z$.** Let $\zeta=\exp(2\pi i/8)$ and $\chi_k(x)=\zeta^{kx}$. The spatial support is $1+K$ for $K=\{0,2,4,6\}$. Take $f(x)=\chi_1(x)\mathbf 1_{1+K}(x)$. Its eight values in order are $(0,\zeta,0,\zeta^3,0,\zeta^5,0,\zeta^7)$. With $r_k=\zeta^{2(1-k)}$,
$$
8\widehat f(\chi_k)=\zeta^{1-k}(1+r_k+r_k^2+r_k^3).
$$
The four possible inner sums are $1+1+1+1=4$, $1-1+1-1=0$, $1+i-1-i=0$ and $1-i-1+i=0$.

| $k$ | $r_k$ | Inner sum | $\widehat f(\chi_k)$ |
| --- | --- | --- | --- |
| $0$ | $i$ | $0$ | $0$ |
| $1$ | $1$ | $4$ | $1/2$ |
| $2$ | $-i$ | $0$ | $0$ |
| $3$ | $-1$ | $0$ | $0$ |
| $4$ | $i$ | $0$ | $0$ |
| $5$ | $1$ | $4$ | $-1/2$ |
| $6$ | $-i$ | $0$ | $0$ |
| $7$ | $-1$ | $0$ | $0$ |

A character is trivial on $K$ precisely when $\chi_k(2)=1$, so $K^\perp=\{\chi_0,\chi_4\}$. Modulation moves these indices to $1,5$. Translation to the odd coset gives the minus sign at $5$ through $\zeta^{-4}=-1$. The product is $4\cdot2=8$.

**A strict case in $(\mathbb Z/2\mathbb Z)^2$.** At points $(0,0),(1,0),(0,1),(1,1)$ take values $(1,1,1,0)$. For $\chi_{a,b}(x,y)=(-1)^{ax+by}$ the contribution from $(1,1)$ vanishes, and all coefficients follow from $4\widehat f(\chi_{a,b})=1+(-1)^a+(-1)^b$.

| $(a,b)$ | Three contributions | $\widehat f(\chi_{a,b})$ |
| --- | --- | --- |
| $(0,0)$ | $1+1+1$ | $3/4$ |
| $(1,0)$ | $1-1+1$ | $1/4$ |
| $(0,1)$ | $1+1-1$ | $1/4$ |
| $(1,1)$ | $1-1-1$ | $-1/4$ |

The product is $3\cdot4=12>4$. Here $|f|$ is constant on its support, but the three summands have mixed signs at each nontrivial frequency. The magnitudes of the Fourier coefficients also differ.

## Definitions and normalization

Let $A$ be a finite abelian group written additively, with $N=|A|$. Write $\widehat A$ for the group of characters $\chi:A\to\mathbb T$, where $\mathbb T$ is the complex unit circle and the group law on characters is pointwise multiplication. A complex-valued additive character sends $0$ to $1$ and sends sums to products. Its values are roots of unity because each $x\in A$ has finite order. Thus it belongs to this same dual. The trivial character is $1$ here and `0 : AddChar A ℂ` in Lean. For $K\le A$ define $K^\perp=\{\chi\in\widehat A:\chi(k)=1\text{ for every }k\in K\}$. For a subgroup of $\widehat A$, its annihilator in $A$ is defined by the same pairing with the arguments reversed.

Set $\operatorname{supp}f=\{x:f(x)\ne0\}$ and use
$$
\widehat f(\chi)=\frac1N\sum_{x\in A} f(x)\overline{\chi(x)},\qquad
f(x)=\sum_{\chi\in\widehat A}\widehat f(\chi)\chi(x),\qquad
\sum_{\chi\in\widehat A}|\widehat f(\chi)|^2=\frac1N\sum_{x\in A}|f(x)|^2 .
$$
The last two identities use the same orthogonality matrix calculation as the finite quotient lemma in §3.7. Here the rows are all the characters of $A$, which form an orthonormal basis for the averaged inner product by finite character orthogonality and $|\widehat A|=N$. In the finite matrix calculation the spatial and dual weights are $1/N$ and $1$, and the inverse character changes the positive phase in §3.7 to our conjugated phase. The finite character orthogonality used there is also the one in §5.3.1.1. [Finite quotient calculation](03-landau-window-criterion.md#local-fourier-plancherel) · [Source ledger](../sources/SOURCES.md#finite-abelian-fourier-support-sources)

## Lemma. Annihilators and the transform of a coset [Expository]

Pullback along $A\to A/K$ identifies $\widehat{A/K}$ with $K^\perp$. Indeed, a character trivial on $K$ takes the same value at $x$ and $x+k$ and therefore descends uniquely, and every pullback is trivial on $K$. The finite dual has the same order as its group, so $|K^\perp|=|A|/|K|$. If $x\notin K$ its image in $A/K$ is nonzero. A character of the quotient separates this image from zero, so $(K^\perp)^\perp=K$. The same conclusions hold for subgroups of $\widehat A$ using the evaluation identification $A\simeq\widehat{\widehat A}$. These are the finite duality inputs in the source ledger.

For $a\in A$, $\chi_0\in\widehat A$ and $c\in\mathbb C$,
$$
\widehat{c\,\chi_0\,\mathbf 1_{a+K}}(\chi)
=\begin{cases}
\displaystyle c\,\frac{|K|}{N}\,(\chi_0\chi^{-1})(a) & \chi\in\chi_0 K^\perp,\\
0 & \chi\notin\chi_0 K^\perp .
\end{cases}
$$
To compute it, write $x=a+k$ and factor $(\chi_0\chi^{-1})(a)$ out of the sum. The remaining sum is $|K|$ when the restricted character is trivial and zero otherwise, by subgroup orthogonality. When $c\ne0$ the displayed coefficient is nonzero at every point of $\chi_0 K^\perp$.

## Theorem. Support product and equality [Expository]

For every nonzero $f:A\to\mathbb C$,
$$
|\operatorname{supp}f|\,|\operatorname{supp}\widehat f|\ge N.
$$
Equality holds exactly for $f=c\,\chi_0\mathbf 1_{a+K}$ with $K\le A$, $a\in A$, $\chi_0\in\widehat A$ and $c\ne0$. For these functions the Fourier support is exactly $\chi_0 K^\perp$.

**Proof of the inequality.** Let $S=\operatorname{supp}f$, $T=\operatorname{supp}\widehat f$, $s=|S|$, $t=|T|$ and $P=\sum_{x\in S}|f(x)|^2>0$. Parseval gives $T\ne\varnothing$. For any $\chi\in T$ the triangle inequality and Cauchy–Schwarz give
$$
N|\widehat f(\chi)|
\le \sum_{x\in S}|f(x)|
\le \sqrt{sP}.
$$
Squaring and summing over $T$ gives $P/N\le tsP/N^2$ by Parseval. Cancelling $P/N^2$ gives $N\le st$.

**Equality forces a common modulus and aligned phases.** If $st=N$, the nonnegative deficits $sP-N^2|\widehat f(\chi)|^2$ over $\chi\in T$ sum to zero. Each deficit vanishes. Thus both inequalities in the pointwise chain are equalities at every $\chi\in T$. Cauchy–Schwarz compares the real vector $(|f(x)|)_{x\in S}$ with the all-ones vector, so $|f(x)|$ has the same positive value for all $x\in S$. For the triangle equality, fix $\chi\in T$ and let $u_\chi=\widehat f(\chi)/|\widehat f(\chi)|$. Each $z_x=f(x)\overline{\chi(x)}$ then satisfies
$$
\sum_{x\in S} \bigl(|z_x|-\Re(\overline{u_\chi}z_x)\bigr)=0.
$$
Each summand is nonnegative and hence zero. So each $z_x$ lies on the positive ray in direction $u_\chi$. With the common modulus this gives a single nonzero $c_\chi$ with $f(x)=c_\chi\chi(x)$ for every $x\in S$. Also $|\widehat f(\chi)|=\sqrt{sP}/N$ on $T$.

**The differences determine a subgroup.** Choose $a\in S$ and $\chi_0\in T$. For every $\chi\in T$, comparison with $\chi_0$ shows that $\chi\chi_0^{-1}$ is constant on $S$. Its value on every difference $x-y$ with $x,y\in S$ is $1$. Put $K=\langle S-S\rangle$, the subgroup generated by these differences. We get both inclusions
$$
S\subseteq a+K,\qquad T\subseteq\chi_0 K^\perp .
$$
The first follows from $x-a\in K$ for every $x\in S$. The second follows because a character trivial on generators is trivial on the subgroup they generate. The ambient cosets have product of sizes $|K|\,|K^\perp|=N$. Since $st=N$ and both sets are nonempty, both inclusions are equalities. In particular $S-S=K$ and $TT^{-1}=K^\perp$. The character comparison at $\chi_0$ now extends to the stated formula on all of $A$ by putting zero outside $a+K$.

**Converse.** Every function in that formula with $c\ne0$ has spatial support $a+K$. The coset lemma computes its Fourier support and gives product $N$. $\square$

## Remarks and the Chapter 5 reading path

**Prime order and hypotheses.** If $|A|=p$ is prime, $K=\{0\}$ gives a nonzero scalar point mass and $K=A$ gives a nonzero scalar multiple of a whole-group character. These are the only product-equality cases. For $|A|=1$ the two descriptions coincide. The zero function has both supports empty and is excluded. The proof uses all complex characters of a finite abelian group and the complex modulus with its phase equality. The Fourier support is unchanged if every Fourier coefficient is multiplied by the same nonzero normalization constant. The prime cyclic companion proves Tao's stronger support-sum inequality and its exact-support converse. [Additive Fourier uncertainty on a prime cyclic group](PRIME_CYCLIC_FOURIER_UNCERTAINTY_TEXTBOOK_EN.md)

**The two characters in `colour_sum` [Lean, read].** In Chapter 5 the group is $G=E_0\times H$ with $E_0=(\mathbb Z/2\mathbb Z)^2$ and $H$ finite abelian. The subset $\Phi$ is the kernel of the first $\mathbb Z/2\mathbb Z$ coordinate, and its other coset is $\Phi^c$. The annihilator of $\Phi$ consists of $1$ and the first-coordinate sign $\mathrm{ch}_C$. In our convention the two coefficients of $\mathbf 1_{\Phi^c}$ are $1/2$ and $-1/2$. The unnormalized sum in `colour_sum` multiplies these by $|G|$, giving $\pm|\Phi|$. Its proof writes $\mathbf 1_{\Phi^c}=(1-\mathrm{ch}_C)/2$ and applies orthogonality twice. In `ch_balance`, the zero character has already been separated in `hsplit`. The surviving nontrivial term in `hcol` gives $+a\ell(\mathrm{ch}_C)$ after the two minus signs and division by $|\Phi|$. The $\mathrm{GPsi}$ terms include a spatially varying weight and remain in `De`. [Chapter 5, §5.4.1](05-the-square-root-barrier-core-gm.md#prime-to-character-fourier-identity) · [Source ledger](../sources/SOURCES.md#finite-abelian-fourier-support-sources)

**Inertia and the split-prime branch [Lean, read].** At $p^i$ with $p$ prime and $i\ge1$, the source rewrites `primVal` as the average of $\psi$ on $h+I_p$ with $h=i\,\mathrm{frob}(p)$ and $I_p=D.\mathrm{inertia}(p)$. In our convention this positive-phase average is $|G|/|I_p|$ times the coefficient of $\mathbf 1_{h+I_p}$ at $\psi^{-1}$. It keeps exactly $I_p^\perp$. The reverse character summation in `ortho_coset` uses the conjugated phase at $g$ and $1/|\Phi|=2/|G|$, yielding $2\,\mathbf 1_{h+I_p}(g)/|I_p|$ in `Kc`. For $p\in S_0$, the two fields `split_inertia` and `split_frob` of `HostFactsS` imply $h+I_p\subseteq\Phi$. Thus `lsplit` makes every summand on $\Phi^c$ vanish. In the host construction the arithmetic identification of these averages with primitive Dirichlet values is the content read in §5.3.1.1. [Chapter 5, §5.3.1.1](05-the-square-root-barrier-core-gm.md#inertia-average-character)

**The atom subgroup [Lean, read].** In `ChCore`, use $B=\{(0,u):u\in A_0\}\le G$ from the subgroup $A_0\le H$. The actual filter `PsiA A0` is $B^\perp$. With $e_1(t)=((1,0),t)$ and $s\in A_0$, the phase summed in `sum_A` is $\psi(e_1(t)+(0,-s)+(0,-u))$. The change $u\mapsto-u$ leaves the subgroup sum invariant. For $\psi\in B^\perp$ the sum is $|A_0|\psi(e_1(t))$, and otherwise it is zero by nontrivial-character summation on $A_0$. `sum_Th` applies this with every $s\in T_2$ inside $A_0$ and then uses the outer $1/|\Phi|$ in `Th`. This is an exact restriction test for the unweighted subgroup sum. The weighted $TT$ calculation in §5.2.1 has its own character coefficients. Even the constant $|A_0|$ in the unweighted sum comes directly from the surviving restriction being identically one. [Chapter 5, §5.4.2](05-the-square-root-barrier-core-gm.md#atom-subgroup-average)

**Scope and attribution.** The classical support bound and equality cases are proved here as [Expository]. The pinned Lean declarations cover the character pairing, finite orthogonality, duality and the indicated archive applications. Host data, the split-prime hypotheses, the primitive-value identification, the thick/thin estimates and the $TT$ distribution are separate inputs to the arithmetic argument. The Fourier support theorem supplies none of those arithmetic inputs. [Classical references and Lean reading record](../sources/SOURCES.md#finite-abelian-fourier-support-sources)
