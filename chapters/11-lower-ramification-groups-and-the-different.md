# Lower ramification groups and the different (§11.4.3.5.4)

<a id="lower-ramification-and-the-different"></a>

## Motivation

A tame model tells us how an automorphism can multiply a chosen uniformizer. A wild automorphism can fix both the residue field and the first residue of that multiplier, yet still act nontrivially on the integers. To measure its action, we let it act on successively thicker quotients of the integer ring. The first quotient sees inertia, the second sees wild inertia, and every further quotient can detect another change. The exponent of the different adds up the contributions of these layers. [Chapter 11](11-the-window-bound-vwin.md#11435-norms-of-local-units-in-unramified-extensions) · [Tame models](11-tame-local-extension-models.md)

## Two calculations to keep in view

The preceding tame example used the splitting field of $X^3-5$ over $\mathbb Q_5$. An inertia element sends a root $A$ to $\zeta A$, where $\zeta$ has order three even after reduction. Thus the multiplier is already visible in the residue field. A different automorphism fixes $A$ and sends $\zeta$ to $\zeta^{-1}$. Testing that automorphism on $A$ alone would miss its action on the residues.

Over $\mathbb Q_2$ take $i^2=-1$ and $\pi=1+i$. Conjugation sends $\pi$ to $1-i$ and their difference is $-2i$. The normalized valuation of this difference upstairs is $2$, since $\pi^2=2i$. Conjugation survives at two successive levels of the filtration. We will compute both examples on the full integer rings.

## Definition and inputs

Let $L/K$ be a finite Galois extension of nonarchimedean local fields with finite residue fields. Write $G=\operatorname{Gal}(L/K)$, $\mathcal O_F$ for the integers of a local field $F$, $\mathfrak m_F$ for its maximal ideal and $k_F=\mathcal O_F/\mathfrak m_F$. Bars denote reduction. Write $p=\operatorname{char} k_L$, $e=e(L/K)$ and $f=[k_L:k_K]$. Use the normalized additive valuation $v_F$ with $v_F(0)=+\infty$ and $v_F(F^\times)=\mathbb Z$. For an upper uniformizer $\pi$ we have $v_L(\pi)=1$ and $\mathfrak m_L=(\pi)$. For $a\in K^\times$, $v_L(a)=e v_K(a)$. By uniqueness of the extended valuation, the group acts on $\mathcal O_L$ and preserves every power of $\mathfrak m_L$. [Valuation and tower formulas](11-ramification-residue-tower.md#ramification-residue-tower)

**Definition.** Put $G_{-1}=G$. For each integer $n\ge0$ the **lower ramification group** $G_n$ is the kernel of the action on $\mathcal O_L/\mathfrak m_L^{n+1}$. Equivalently,
$$
G_n=\{\sigma\in G:v_L(\sigma x-x)\ge n+1\text{ for every }x\in\mathcal O_L\}.
$$
The actions are well-defined because the ideals are preserved. Their kernels are normal, and reduction from one quotient to the previous gives $G_{n+1}\subseteq G_n$. A **lower break** is an integer $n\ge-1$ with $G_n\ne G_{n+1}$. With this convention $-1$ records a nontrivial residue quotient. In the different formula the first summand is at $0$. [Serre, Chapter IV, §1, pp. 61–62](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Serre-Local.pdf#page=68)

We use the published residue correspondence in the following form. The maximal unramified intermediate field $E$ has $[E:K]=f$, and $k_E\to k_L$ is an isomorphism. An automorphism of $E/K$ is determined by its residue action, and all automorphisms of $k_E/k_K$ lift to $E$. The inertia group $G_0$ is the kernel of $G\to\operatorname{Gal}(k_L/k_K)$ by the defining test at level zero. In particular it is $\operatorname{Gal}(L/E)$: each automorphism of $L/K$ preserves $E$ by its defining maximality and can be tested for trivial residue action on $k_E$. Conversely, fixing $E$ fixes $k_L$ because every residue class lifts to $\mathcal O_E$. The degree and index identities give $[L:E]=e(L/E)=e$, hence $|G_0|=e$. [Unramified classification](UNRAMIFIED_EXTENSIONS_AND_FROBENIUS_TEXTBOOK_EN.md#the-layer-and-its-frobenius) · [Maximal unramified layer](11-tame-local-norm-images.md#the-unramified-layer-and-the-prime-to-p-power-map)

## The uniformizer test and the last nontrivial group

**Lemma 1.** [Expository] For every uniformizer $\pi$ of $L$ and every $n\ge0$,
$$
G_n=\{\sigma\in\operatorname{Gal}(L/E):v_L(\sigma\pi-\pi)\ge n+1\}.
$$
Under the inclusion $\operatorname{Gal}(L/E)\subseteq G$, the lower groups of $L/E$ agree with those of $L/K$ at every integer $n\ge0$.

**Proof.** By the integral power-coordinate lemma of the tame-model companion, $\mathcal O_L=\mathcal O_E[\pi]$. That lemma uses $[L:E]=e(L/E)$ and distinguishes the values $e v_E(a_j)+j$ modulo $e$, so its use here includes wild extensions. If $\sigma\in G_n$, then $\sigma\in G_0=\operatorname{Gal}(L/E)$ and the required inequality holds at $x=\pi$. In the other direction write $x=P(\pi)$ for $P\in\mathcal O_E[X]$. The coefficients are fixed and the polynomial identity
$$
P(\sigma\pi)-P(\pi)=(\sigma\pi-\pi)Q(\sigma\pi,\pi),
\qquad Q\in\mathcal O_E[X,Y],
$$
shows that every integral $x$ satisfies the inequality. Indeed $P(X)-P(Y)$ is divisible by $X-Y$ over $\mathcal O_E$ by the difference-of-powers identity. The subgroup comparison follows directly from the action on the same quotients of $\mathcal O_L$. Both calculations use the valuation normalized on $L$, so there is no change of scale when $K$ is replaced by $E$ in the test. $\square$ [Integral power coordinates](11-tame-local-extension-models.md#normalizing-a-uniformizer-and-identifying-the-integer-ring) · [Fesenko and Vostokov, Chapter II, (4.3), pp. 57–58](https://ivanfesenko.org/wp-content/uploads/2021/10/vol.pdf)

**Corollary 2.** [Expository] Set $a(\sigma)=\min_{x\in\mathcal O_L}v_L(\sigma x-x)$, allowing $+\infty$. Then
$$
a(\sigma)=
\begin{cases}
+\infty & \sigma=1,\\
0 & \sigma\notin G_0,\\
v_L(\sigma\pi-\pi) & \sigma\in G_0\setminus\{1\}.
\end{cases}
$$
If $N=\max(\{0\}\cup\{a(\sigma):\sigma\in G\setminus\{1\}\})$, then $G_n=\{1\}$ for all $n\ge N$.

**Proof.** Outside inertia a moved residue has an integral lift with unit displacement. Inside inertia, the difference-of-powers identity gives a lower bound by $v_L(\sigma\pi-\pi)$ for every integral test, and $x=\pi$ attains it. A nonidentity automorphism in $G_0$ moves $\pi$ because $L=E(\pi)$. Thus every nonidentity value is finite. For $n\ge N$ its value is strictly less than $n+1$, excluding the automorphism from $G_n$. The definition of $N$ also covers a trivial inertia group and a trivial extension. $\square$

## The positive quotients

The known tame quotient maps $G_0/G_1$ injectively to $k_L^\times$ by $\sigma\mapsto\overline{\sigma\pi/\pi}$. In positive degrees the first nonzero coefficient of that ratio gives an additive map. [Chapter 10 tame inertia background](10-congruence-modules-to-sha.md#104731-choosing-a-tame-inertia-witness-for-the-auxiliary-prime-construction)

**Lemma 3.** [Expository] For $n\ge1$ the assignment
$$
c_{n,\pi}(\sigma)=\overline{\frac{\sigma\pi-\pi}{\pi^{n+1}}}
\qquad(\sigma\in G_n)
$$
is a homomorphism to $(k_L,+)$ with kernel $G_{n+1}$. Thus $G_n/G_{n+1}$ injects into $(k_L,+)$ as an $\mathbb F_p$-subspace. If $\pi'=u\pi$ with $u\in\mathcal O_L^\times$, then $c_{n,\pi'}=\bar u^{-n}c_{n,\pi}$.

**Proof.** Put $w_\sigma=\sigma\pi/\pi$. The uniformizer test gives $w_\sigma\in 1+\mathfrak m_L^n$. As $\sigma\in G_n$, any $y\in\mathcal O_L$ satisfies $\sigma y\equiv y\pmod{\mathfrak m_L^{n+1}}$. In particular
$$
w_{\sigma\tau}=w_\sigma\sigma(w_\tau)
\equiv w_\sigma w_\tau\pmod{\mathfrak m_L^{n+1}}.
$$
Write $w_\sigma=1+\pi^n b_\sigma$. The product has first-order term $\pi^n(b_\sigma+b_\tau)$ and cross term $\pi^{2n}b_\sigma b_\tau\in\mathfrak m_L^{n+1}$ because $n\ge1$. Subtraction of $1$, division by $\pi^n$ and reduction give $c_{n,\pi}(\sigma\tau)=c_{n,\pi}(\sigma)+c_{n,\pi}(\tau)$. Its value vanishes exactly when $\sigma\pi-\pi\in\mathfrak m_L^{n+2}$, which by Lemma 1 means $\sigma\in G_{n+1}$. The induced map is well-defined and injective by this kernel equality. Any additive subgroup of $k_L$ is closed under multiplication by the prime field through repeated addition. Finally,
$$
\sigma(u\pi)-u\pi=u(\sigma\pi-\pi)+(\sigma u-u)\sigma\pi.
$$
The second term belongs to $\mathfrak m_L^{n+2}$ since $\sigma u-u\in\mathfrak m_L^{n+1}$. Dividing by $(u\pi)^{n+1}$ and reducing gives the asserted rescaling. $\square$ [Serre, Chapter IV, §2, Propositions 6–7, pp. 66–67](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Serre-Local.pdf#page=74) · [Milne, Corollary 7.59, p. 131](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

**Connection with the tame criterion.** The positive quotients and the finite cutoff show how the successive indices contribute powers of $p$ to $|G_1|$. The inherited wild-inertia result identifies $G_1$ as the unique Sylow $p$-subgroup of $G_0$. With the prime-to-$p$ index of $G_1$ in $G_0$ and $|G_0|=e$, the inherited tame criterion reads $p\nmid e$ if and only if $G_1=\{1\}$. The finite residue fields already ensure separability of the residue extension. [Fesenko and Vostokov, Chapter II, (4.4), pp. 58–59](https://ivanfesenko.org/wp-content/uploads/2021/10/vol.pdf) · [Chapter 10 tame inertia background](10-congruence-modules-to-sha.md#104731-choosing-a-tame-inertia-witness-for-the-auxiliary-prime-construction)

## Hilbert's different formula

Define the codifferent by $\{y\in L:\operatorname{Tr}_{L/K}(y\mathcal O_L)\subseteq\mathcal O_K\}$ and the different $\mathfrak D_{L/K}$ as its inverse ideal. Let $d(L/K)$ be the integer with $\mathfrak D_{L/K}=\mathfrak m_L^{d(L/K)}$. We use the monogenic different formula $\mathfrak D_{M/F}=(P'(z))$ when $\mathcal O_M=\mathcal O_F[z]$ and $P$ is the monic minimal polynomial of $z$ over $F$. We also use the different tower law and the criterion $\mathfrak D_{E/K}=\mathcal O_E$ for the unramified edge. [Trace duality and the different](17-behrends-sphere-lemma-and-host-geometry.md#174182-integral-trace-duals-and-the-different) · [Different tower law](05-the-square-root-barrier-core-gm.md#53130-how-codifferents-multiply-in-a-tower) · [Local different criterion](05-the-square-root-barrier-core-gm.md#53131-how-the-different-detects-ramification-and-residue-separability) · [Serre, Chapter III, §6, Corollary 2 to Proposition 11, pp. 56–57](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Serre-Local.pdf#page=63)

**Theorem 4.** [Expository] In the above setting,
$$
d(L/K)=\sum_{\sigma\in G\setminus\{1\}}a(\sigma)
      =\sum_{n\ge0}(|G_n|-1).
$$
The second sum equals $\sum_{n=0}^{N-1}(|G_n|-1)$ for any $N\ge0$ with $G_N=\{1\}$.

**Proof.** In the tower $K\subseteq E\subseteq L$, extending $\mathfrak m_E^j$ to $\mathcal O_L$ makes its exponent $e(L/E)j$. The different tower law therefore gives
$$
d(L/K)=d(L/E)+e(L/E)d(E/K)=d(L/E).
$$
The second equality uses $d(E/K)=0$. The top ideal on each side is measured by $v_L$. In particular $v_L|_{E^\times}=e(L/E)v_E$ and $v_E|_{K^\times}=v_K$. A valuation on $L$ scaled to give a $K$-uniformizer value $1$ would instead be $v_L/e$.

Now $L/E$ is Galois with group $G_0$, and $\pi$ generates its integer ring. The minimal polynomial $P$ of $\pi$ over $E$ factors over $L$ as $\prod_{\sigma\in G_0}(X-\sigma\pi)$. The roots are distinct because $\pi$ generates $L/E$. In the derivative at $\pi$ only the term obtained by differentiating $X-\pi$ survives. The monogenic different formula gives
$$
d(L/E)=v_L(P'(\pi))
      =\sum_{\sigma\in G_0\setminus\{1\}}v_L(\pi-\sigma\pi)
      =\sum_{\sigma\in G\setminus\{1\}}a(\sigma).
$$
Here negating the displacement preserves its value, and every element outside $G_0$ adds zero by Corollary 2. The product for the trivial top edge is empty and gives value zero.

Count the pairs $(\sigma,n)$ with $\sigma\ne1$ and $0\le n<N$ such that $\sigma\in G_n$. For fixed $\sigma$, membership means $n+1\le a(\sigma)$. Since $G_N=\{1\}$ implies $a(\sigma)\le N$, there are exactly $a(\sigma)$ such integers, even when $a(\sigma)=0$. For fixed $n$, there are $|G_n|-1$ choices of $\sigma$. The two finite counts give the equality. All $n\ge N$ have zero summand. $\square$ [Serre, Chapter IV, §1, Proposition 4, p. 64](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Serre-Local.pdf#page=71)

**Tame value and wild excess.** The inertia term is $e-1$. Every positive term is nonnegative, and all positive terms vanish precisely when $G_1=\{1\}$. Thus $d(L/K)=e-1$ in the tame case, including $d=0$ when $L/K$ is unramified. If $p\mid e$, then $G_1$ is nontrivial and
$$
d(L/K)-(e-1)=\sum_{n\ge1}(|G_n|-1)>0.
$$

## Worked examples

### A tame Galois splitting field over the 5-adics

[Expository] Use the preceding tame model with $K=\mathbb Q_5$, $E=K(\zeta)$ for $\zeta^2+\zeta+1=0$, and $L=E(A)$ with $A^3=5$. The polynomial of $\zeta$ has residues $1,3,2,3,1$ at $0,1,2,3,4$, so $E/K$ is unramified quadratic and $k_E=\mathbb F_{25}$. The polynomial of $A$ is Eisenstein over $E$, with $v_L(A)=1$ and $v_L(5)=3$. We have $\mathcal O_L=\mathcal O_E[A]$, and $E$ is the maximal unramified layer by the tower degrees. As in the published model, $\tau$ fixes $\zeta$ and sends $A$ to $\zeta A$, and $\phi$ fixes $A$ and sends $\zeta$ to $\zeta^{-1}$. The six products $\tau^j\phi^h$ for $0\le j<3$, $0\le h<2$ exhaust $G$, and inertia is $\langle\tau\rangle$. [The cubic and its normal closure](11-tame-local-extension-models.md#a-tame-cubic-and-its-normal-closure)

For $j=1,2$ the residue $\bar\zeta^j-1$ is nonzero, so
$$
v_L(\tau^j A-A)=v_L((\zeta^j-1)A)=1.
$$
For the three elements $\tau^j\phi$, the displacement of $\zeta$ is $\zeta^{-1}-\zeta$. This is a unit because $\bar\zeta$ has order three. The three corresponding lower indices are zero. For the edge $E/K$ alone the nonidentity element also moves this residue, so its inertia is trivial and $d(E/K)=0$. Consequently
$$
G_{-1}=G,\quad G_0=\langle\tau\rangle,\quad G_n=\{1\}\quad(n\ge1).
$$
The breaks are $-1$ and $0$. The tame quotient sends $\tau$ to $\bar\zeta$, and every positive quotient is trivial. The two finite nonzero displacement values contribute $1+1=2$, equivalently $d(L/K)=3-1=2$. For a direct ideal check, the derivative of $X^3-5$ at $A$ is $3A^2$, with $3$ a unit, and the lower unramified different is the unit ideal. Thus $\mathfrak D_{L/K}=(A^2)$ in the upper integers.

### The wild quadratic extension $\mathbb Q_2(i)/\mathbb Q_2$

[Expository] Set $\pi=1+i$. Then $\pi$ satisfies $X^2-2X+2=0$, Eisenstein at $2$. The field has degree two, is Galois with nonidentity element $\sigma(i)=-i$, and is totally ramified with $k_L=\mathbb F_2$. The integers are $\mathbb Z_2[\pi]$, since the two coordinate values of $a+b\pi$ are $2v_2(a)$ and $2v_2(b)+1$, with distinct parity for nonzero summands. The normalized valuation has $v_L(\pi)=1$ and $v_L(2)=2$. Because $i$ is a unit, the difference $\sigma\pi-\pi=-2i=-\pi^2$ has value $2$. More explicitly, for $a,b\in\mathbb Z_2$ we get $\sigma(a+b\pi)-(a+b\pi)=-b\pi^2$, always of value at least $2$, with equality when $b$ is odd. This gives
$$
G_{-1}=G_0=G_1=\{1,\sigma\},\qquad G_n=\{1\}\quad(n\ge2).
$$
The unique break is $1$. The coefficient $c_{1,\pi}(\sigma)=\overline{-1}=1$ identifies $G_1/G_2$ with $(\mathbb F_2,+)$, while $G_0/G_1$ is trivial. Hilbert's formula gives $d(L/K)=(2-1)+(2-1)=2$. The derivative at $\pi$ is $2\pi-2=2i$, so the different is $(2i)=\mathfrak m_L^2$. The formula $e-1$ would give $1$, missing the full positive contribution of $G_1$.

## Remarks on the hypotheses and numbering

**Uniformizer testing requires inertia.** In the tame example $\phi A-A=0$ but $\phi\zeta-\zeta$ is a unit. Thus the uniformizer inequality on its own can hold at every level for an element outside $G_0$. A test on one generator over $\mathcal O_E$ uses the fact that the coefficients are fixed.

**The image in the residue field can be proper.** Extend the base of the wild example to $F=\mathbb Q_2(\omega)$ with $\omega^2+\omega+1=0$. This is the unramified quadratic extension, with $k_F=\mathbb F_4$ and uniformizer $2$. Over $F$ the same polynomial $X^2-2X+2$ remains Eisenstein. In $F(i)$, conjugation still has displacement $-\pi^2$, so the image of the quotient at $n=1$ consists of $0$ and $1$, the prime subfield of $\mathbb F_4$. [The unramified quadratic model](UNRAMIFIED_EXTENSIONS_AND_FROBENIUS_TEXTBOOK_EN.md#two-hand-calculations)

**Galoisness in the group formula.** The nonnormal subfield $M=\mathbb Q_5(A)$ has only the identity as a $K$-automorphism. Indeed another image of $A$ would generate a nontrivial cube root of unity by taking the ratio, forcing the unramified quadratic layer inside a totally ramified cubic. The derivative $3A^2$ still gives $d(M/K)=2$ by the monogenic formula, whereas counting the lower groups of its automorphism group would give zero. Galoisness supplies all the roots in the derivative product.

**How much can the wild layer contribute?** The quadratic control $M=\mathbb Q_2(B)$ with $B^2=2$ has the same $(e,f)=(2,1)$ as $\mathbb Q_2(i)$. Its nontrivial automorphism has displacement $-2B$ of value $3$, so $G_{-1}=G_0=G_1=G_2$ has order two, $G_n=\{1\}$ for $n\ge3$, and the break is $2$. The count gives $d=3$, agreeing with the derivative $2B$. Thus the index and residue degree alone can leave the different exponent undetermined. [Earlier different-ideal calculation](05-the-square-root-barrier-core-gm.md#53131-how-the-different-detects-ramification-and-residue-separability)

## The fixed Lean statements and their uses

The pinned A2 proof uses a single generator $x$ of $\mathcal O_L$ over $\mathcal O_K$. In `LowerIndex.lean:113–124`, polynomial divisibility gives the lower index from $x$. In `DifferentGalois.lean:26–48`, the derivative product on the Galois orbit and the inherited different formula give the automorphism sum. Lines 50–87 use a finite cutoff, erase the identity and exchange the order of the two finite counts. Lines 89–101 pass to the finitely supported sum. The proof above instead uses a uniformizer over the unramified layer, where the same upper valuation and every group of nonnegative index are preserved. The book proof of the additive injection expresses directly the composite of the archive's ramification-to-units quotient map and its graded-unit equivalence. [Pinned declaration map](../sources/SOURCES.md#lower-ramification-and-different-sources)

Two actual uses illustrate the role of the formulas. `ArtinConductor.lean:211–228` converts the finite lower indices to natural numbers and multiplies the different exponent by the residue degree for the discriminant value. In `InertiaEigenvalues/RamificationJumpSumAddTwoMulDifferentExponentLe.lean:37–80`, both different exponents are expanded into lower-group cardinalities, one over the original base and one over a fixed field. The fixed-field groups are intersections with the corresponding subgroup of $G$. This is subgroup restriction in lower numbering. [Pinned consumers](../sources/SOURCES.md#lower-ramification-and-different-sources)

The upper-numbering bridge in the archive uses real lower groups $G_{\lceil u\rceil}$ and the Herbrand change of parameter. With its function $\varphi$, the upper group at $\varphi(n)$ equals the lower group at integer $n$. The checked bridge in `InertiaEigenvalues` uses this conversion between a weighted lower sum and an upper index under total ramification. All breaks computed here are lower breaks. The upper-numbered $p$-power bounds use separate hypotheses and inputs from local reciprocity. [Pinned boundary of the reading](../sources/SOURCES.md#lower-ramification-and-different-sources)

[§11.4.3.5.5](11-upper-ramification-and-herbrand.md) develops the real change of parameter and proves Herbrand’s theorem for normal quotients.
