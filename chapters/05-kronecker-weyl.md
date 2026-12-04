# Weyl’s criterion and Kronecker–Weyl equidistribution

**[Expository]** A Chapter 5 companion after finite Fourier projection. The classical proofs below use normalized Haar measure and integer-frequency tests. The [source map](../sources/SOURCES.md#ch05-kronecker-weyl-sources) identifies the pinned components and their uses.

## Motivation

An average over a whole finite group kills each nontrivial character exactly. An average over the first $N$ points of a torus orbit can also kill a character in the limit. If this happens at each nonzero integer frequency, does it control how often the orbit visits a rectangle? The answer requires two approximation steps. First, extend character tests to continuous functions. Then squeeze the indicator of the rectangle between continuous functions with nearly equal integrals. [Chapter 5, finite Fourier projection](05-the-square-root-barrier-core-gm.md#toy-finite-fourier-projection)

## A finite calculation

Write $e(t)=\exp(2\pi i t)$. For step $1/4$ and frequency $1$, the first six character values are $i,-1,-i,1,i,-1$. The sum is $i-1$, so the mean is $(i-1)/6$. The same sum comes from
$$
\frac{i(1-i^6)}{1-i}=\frac{2i}{1-i}=i-1.
$$
The first four values cancel exactly. At frequency $-1$, the six-term mean is the conjugate $(-1-i)/6$. At frequency $4$, all six values are $1$. Thus cancellation at frequency $1$ coexists with a persistent obstruction at frequency $4$.

## Definitions and character integrals

Let $\mathbb T=\mathbb R/\mathbb Z$ and let $d$ be a nonnegative integer. Give $\mathbb T^d$ its quotient topology and normalized Haar measure $\mu$. In coordinates this measure is the push-forward of Lebesgue measure on $[0,1)^d$. Indeed, translating a periodic integrand preserves its integral on a unit interval by splitting at the wrap point, and applying this in each coordinate preserves the product integral. The push-forward therefore is a translation-invariant probability measure and equals normalized Haar measure. For $d=0$ the torus is a point of mass $1$, and $\mathbb Z^0=\{0\}$.

If $x=[t]$ with representative $t\in\mathbb R^d$, set
$$
\chi_m(x)=e(m\cdot t),\qquad m\in\mathbb Z^d.
$$
Replacing $t$ by $t+k$ for $k\in\mathbb Z^d$ changes the phase by an integer. The resulting continuous functions are characters, since $\chi_m(x+y)=\chi_m(x)\chi_m(y)$. They satisfy $\chi_0=1$, $\chi_m\chi_k=\chi_{m+k}$ and $\chi_{-m}=\overline{\chi_m}$.

**Lemma 1 (Haar character integrals).** $\int\chi_m\,d\mu$ equals $1$ for $m=0$ and $0$ otherwise.

**Proof.** For $m=0$ the integrand is $1$. Otherwise pick $j$ with $m_j\ne0$, and let $y$ have representative $y_j=1/(2m_j)$ and other coordinates zero. Then $\chi_m(y)=-1$. Translation by $y$ preserves $\mu$, so $I=\int\chi_m\,d\mu=\chi_m(y)I=-I$. This kills positive and negative frequencies alike. Applying the identity to $\chi_{m-k}$ also gives orthogonality. $\square$

For a sequence $(x_n)_{n\ge1}$ in $\mathbb T^d$, define $A_N(f)=N^{-1}\sum_{n=1}^N f(x_n)$ and $I(f)=\int f\,d\mu$. The sequence is **equidistributed** if $A_N(f)\to I(f)$ for every continuous $f:\mathbb T^d\to\mathbb C$. Testing real continuous functions would give the same definition by taking real and imaginary parts.

**Lemma 2 (uniform density).** The trigonometric polynomials $P=\sum_{m\in F}c_m\chi_m$, where $F\subset\mathbb Z^d$ is finite, are uniformly dense in $C(\mathbb T^d,\mathbb C)$.

**Proof.** These finite sums contain the constants and form a complex algebra by $\chi_m\chi_k=\chi_{m+k}$. The algebra is closed under conjugation because $\overline{c_m\chi_m}=\overline{c_m}\chi_{-m}$. If $x\ne y$, they differ in some circle coordinate $j$. The character $\chi_{e_j}$, where $e_j$ is the $j$th standard integer vector, distinguishes them because $e(s)=e(t)$ precisely when $s-t\in\mathbb Z$. The torus is compact Hausdorff, so the complex Stone–Weierstrass theorem applies to this unital, conjugation-closed, point-separating algebra. For $d=0$ all functions are constant. In particular, for each continuous $f$ and each $\eta>0$ there is such a finite $P$ with $\|f-P\|_\infty<\eta$. $\square$

## Weyl’s criterion

**Theorem 1.** The sequence $(x_n)$ is equidistributed if and only if $A_N(\chi_m)\to0$ for every $m\in\mathbb Z^d\setminus\{0\}$.

**Proof.** If the sequence is equidistributed, apply the definition to the continuous function $\chi_m$ and use Lemma 1. Conversely suppose the character limits hold. Combine repeated frequencies in a trigonometric polynomial $P$, taking $c_0=0$ if the constant term is absent. Lemma 1 gives $I(P)=c_0$. Since $A_N(1)=1$ for every $N$, the constant term cancels exactly in
$$
A_N(P)-I(P)=\sum_{m\in F\setminus\{0\}}c_m A_N(\chi_m).
$$
The sum is finite, so it tends to zero. In fact, if $\sum_{m\ne0}|c_m|>0$, each character mean in this finite sum eventually has modulus below any prescribed positive threshold, and we may take the maximum of their finitely many starting indices. If the coefficient sum is zero the error is already zero.

Given continuous $f$ and $\delta>0$, choose $P$ from Lemma 2 with $\|f-P\|_\infty<\delta/3$. The empirical average and $I$ both have total mass $1$, so
$$
|A_N(f)-I(f)|\le 2\|f-P\|_\infty+|A_N(P)-I(P)|<\delta
$$
for all sufficiently large $N$. This proves the converse, including the vacuous character test when $d=0$. $\square$

## Kronecker–Weyl for integer time

**Theorem 2.** For $\alpha\in\mathbb R^d$, the sequence $x_n=[n\alpha]$ is equidistributed in $\mathbb T^d$ if and only if $1,\alpha_1,\ldots,\alpha_d$ are linearly independent over $\mathbb Q$.

**Proof.** For a fixed $m\ne0$ put $z=e(m\cdot\alpha)$. If the listed numbers are independent, then $m\cdot\alpha\notin\mathbb Z$ and $z\ne1$. Multiplying $\sum_{n=1}^N z^n$ by $1-z$ leaves $z-z^{N+1}$. Since $|z|=1$,
$$
A_N(\chi_m)=\frac{z(1-z^N)}{N(1-z)},\qquad
|A_N(\chi_m)|\le \frac{2}{N|1-e(m\cdot\alpha)|}.
$$
The denominator apart from $N$ is a positive constant for this fixed $m$. Theorem 1 gives equidistribution.

Conversely clear denominators in any nontrivial rational relation to get $b+m\cdot\alpha=0$ with $b\in\mathbb Z$ and $m\in\mathbb Z^d$. If $m=0$ then $b=0$, contrary to nontriviality. Therefore $m\ne0$ and $\chi_m(x_n)=1$ for every $n$. Its Haar integral is zero, so Theorem 1 rules out equidistribution. If $\alpha_j=a/q$ with integers $a$ and $q>0$, the frequency $m=qe_j$ gives this obstruction. For $d=0$ the list is just $1$, and the orbit is the single point of mass $1$. $\square$

**Independent steps.** Let $\alpha=(\sqrt2,\sqrt3)$. Clearing denominators, suppose $a+b\sqrt2+c\sqrt3=0$ with $a,b,c\in\mathbb Z$. The three numbers $\sqrt2,\sqrt3,\sqrt6$ are irrational. Indeed, a rational number squared has even exponent at every prime in its factorization, whereas each of $2,3,6$ has a prime of odd exponent. If $bc\ne0$, squaring $a=-b\sqrt2-c\sqrt3$ gives $a^2=2b^2+3c^2+2bc\sqrt6$, which would make $\sqrt6$ rational. Thus $bc=0$. If precisely one of $b,c$ is nonzero the original equation would make its corresponding square root rational. Consequently $b=c=0$ and then $a=0$.

**A proper subtorus.** For $\alpha=(\sqrt2,2\sqrt2)$ both coordinates are irrational. Nevertheless $m=(2,-1)$ gives $m\cdot\alpha=0$. Every point lies on $\{(s,2s):s\in\mathbb T\}$, the graph of doubling and a closed proper subtorus. For instance $(0,1/2)$ lies outside it. The orbit character $\chi_{(2,-1)}$ is identically $1$.

## From continuous averages to visit frequencies

**Lemma 3 (continuous bounds on an indicator).** Let $B\subseteq\mathbb T^d$ be Borel and suppose $\mu(\partial B)=0$. For an equidistributed sequence,
$$
\lim_{N\to\infty}\frac{\#\{1\le n\le N:x_n\in B\}}{N}=\mu(B).
$$

**Proof.** Use the metric $\rho(x,y)=\max_j\|t_j-s_j\|_{\mathbb R/\mathbb Z}$ for representatives $t,s$, where $\|u\|_{\mathbb R/\mathbb Z}=\min_{k\in\mathbb Z}|u-k|$. The empty and full sets have constant indicators, which also handles the point torus. Otherwise the closed sets $\overline B$ and $\mathbb T^d\setminus B^\circ$ are nonempty. For $\eta>0$ use the continuous cutoffs
$$
L_\eta(x)=\min\{1,\rho(x,\mathbb T^d\setminus B^\circ)/\eta\},\qquad
U_\eta(x)=\max\{0,1-\rho(x,\overline B)/\eta\},
$$
where $\rho(x,C)=\inf_{y\in C}\rho(x,y)$. Distance to a nonempty closed set is continuous by the triangle inequality. The lower cutoff vanishes outside $B^\circ$, and the upper one is $1$ on $\overline B$, so $0\le L_\eta\le\mathbf 1_B\le U_\eta\le1$ everywhere, including at boundary hits. As $\eta\downarrow0$ these functions tend pointwise to $\mathbf 1_{B^\circ}$ and $\mathbf 1_{\overline B}$, respectively. Dominated convergence applies with the constant bound $1$, and both integrals tend to $\mu(B)$ since $\overline B\setminus B^\circ=\partial B$. For each fixed $\eta$ equidistribution bounds the liminf of the frequency below by $\int L_\eta\,d\mu$ and the limsup above by $\int U_\eta\,d\mu$. Taking $\eta\downarrow0$ proves the limit. $\square$

**Corollary (rectangles and simultaneous approximation).** For a product of circle arcs $B=\prod_j B_j$, the boundary lies in the union of the coordinate endpoint sets. Each has Haar measure zero by the product description, and $\mu(B)=\prod_j |B_j|$, where $|B_j|$ is the arc length. This includes arcs crossing $0$, either endpoint convention, point arcs of length zero, and full circle factors of length one. Empty factors give frequency zero. Lemma 3 gives the product of lengths as the limiting frequency for an equidistributed sequence. In particular, changing endpoint inclusion does not change the limit. When $d=0$, the empty product is the whole point torus with frequency $1$.

Suppose $1,\alpha_1,\ldots,\alpha_d$ are rationally independent. Given a target $[t]$ and $\varepsilon>0$, take $r=\min(\varepsilon/2,1/4)$ and $B_j=\{x\in\mathbb T:\|x-[t_j]\|_{\mathbb R/\mathbb Z}<r\}$, with the norm on a circle class evaluated on any representative. The frequency of this rectangle is $(2r)^d>0$. There are infinitely many positive integers $n$ that hit it, since finitely many hits would have limiting frequency zero. Each hit gives integers $k_j$ satisfying $|n\alpha_j-t_j-k_j|<\varepsilon$ simultaneously. For $d=0$ every $n$ satisfies the empty list of inequalities.

## Remarks and the two chapter interfaces

**Exact group averages and orbit limits.** On a finite abelian group $G$ with normalized counting measure, the mean of a character over a coset $h+H$ equals $\chi(h)$ if the restriction to $H$ is trivial and $0$ otherwise. Indeed, factor out $\chi(h)$ and translate the full sum over $H$ by an element at which the restricted character differs from $1$. In outline P6, §5.2.1 uses the conjugated character on $\Phi^c$, so the only survivors are the trivial character with coefficient $+1$ and the colour character with coefficient $-1$. The atom sum §5.4.2 restricts to the atom subgroup, keeping the characters in its annihilator. The inertia calculation §5.3.1.1 also uses exact finite averaging, and the weighted list $TT$ in §5.2.1 has its own nonvanishing coefficients. In Theorem 2 the finite prefix need not be a group or a coset. The geometric sum gives asymptotic cancellation for each fixed nonzero $m$, and Lemma 2 extends those tests to arbitrary continuous functions. The comparison is background for the finite arithmetic averages in P6. [Finite Fourier support companion](FINITE_ABELIAN_FOURIER_SUPPORT_AND_EQUALITY_TEXTBOOK_EN.md) · [Inertia average](05-the-square-root-barrier-core-gm.md#inertia-average-character) · [Atom average](05-the-square-root-barrier-core-gm.md#atom-subgroup-average)

**Integer time and the literature-layer signpost.** Chapter 13 §13.5.2 points to Masullo’s Appendix B. There Theorem B.5.2.1 on pp. 627–631 treats a continuous linear flow, with Haar measure on the closure of the flow. The full-torus time-average criterion uses $m\cdot\tau\ne0$ for every nonzero $m$, which is rational independence of the coordinates of $\tau$. In fact a nonzero phase $\beta=m\cdot\tau$ has time mean $(e(T\beta)-1)/(2\pi i T\beta)$, which tends to zero, and a zero phase has time mean $1$. Lemma 2 extends those time means to continuous functions by the same two probability bounds. Integer time instead requires $m\cdot\alpha\notin\mathbb Z$. For example, the continuous flow with $\tau=1$ winds around the circle, while the integer-time orbit with step $1$ stays at $0$. Masullo’s Remark B.5.2.5 on p. 631 points to the discrete theorem in Humphries’s thesis. Masullo’s Lemma B.5.2.2 on pp. 627–628 supplies a related continuous sandwich for open sets, and Appendix B applies its continuous-time results to recurrence of reciprocal Euler factors. [Chapter 13, literature layer](13-greens-theorem-and-the-literature-layer.md#1352-masullos-counterpart-396-pages-of-human-written-appendices-ae) · [Masullo source record](../sources/SOURCES.md#a4)

**Rates and attribution.** The geometric-series bound depends on the fixed frequency and step through $|1-e(m\cdot\alpha)|$. Even at $m=1$ in one dimension, for any fixed $N$ the mean tends to $1$ as the irrational step tends to zero. The proof gives qualitative frequencies and no discrepancy rate uniform over arbitrary irrational steps. Weyl’s 1916 paper gives the multidimensional test and discrete theorem in §2, Sätze 3–4 on pp. 318–319, and treats continuous time in Satz 5 on pp. 319–320. Weyl distinguishes the density conclusion of Kronecker’s approximation theorem from the frequency conclusion. [Original papers and fixed Lean source map](../sources/SOURCES.md#ch05-kronecker-weyl-sources)
