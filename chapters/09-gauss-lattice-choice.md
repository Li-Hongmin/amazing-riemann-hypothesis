# Why an admissible quadratic Gauss integral is independent of its lattices

A local Hessian in the curvature calculation of Chapter 9 gives a quadratic phase. To compute its Gauss integral, one chooses a compact open lattice on which to keep the phase and a second lattice of translations under which the resulting function is invariant. Refining the period lattice divides the volume of each cell and repeats its value. Enlarging the support changes the function itself. The new cells must cancel as complex numbers if the Hessian is to have a well-defined phase. The determinant modulus in the preceding companion gives the length of that complex number. Here we prove equality of the weighted complex values. [Chapter 9](09-heights-slopes-and-near-orthogonality.md) · [Quadratic Gauss sums, radicals and lattice quotients](09-quadratic-gauss-sums.md) · [Chapter plan](../notes/outline.md#ch09-gauss-choice)

## Two calculations with incomparable lattices

In both calculations let $O=\mathbb Z_p$, and take the character $\psi_p$ that sends $n/p^k+O$ to $\exp(2\pi i n/p^k)$. Use the product volume with $O^2$ of volume $1$. The lattices are modules over $O$ in $\mathbb Q_p^2$. They also fit the archive's coordinate-lattice convention by taking $K=\mathbb Q_p\times\mathbb Q_p$, $R=O\times O$, $m=1$, and the product character $\psi(a,b)=\psi_p(a)\psi_p(b)$. In that presentation the two diagonal entries of the matrix below form one scalar in $K$.

The supports in both examples are $A=p^{-1}O\times O$ and $B=O\times p^{-1}O$. Each has points outside the other. Their sum is $U=p^{-1}O\times p^{-1}O$. For an exponent $c$ and period $p^d O$ in one coordinate, representatives of $p^cO/p^dO$ are $p^c k$ for $0\le k<p^{d-c}$. In particular an outer coordinate has the form $a/p+r$ with $0\le a<p$ and $r$ running modulo $p^d$. The phase on a rectangular quotient is the product of the two coordinate phases.

**Over $\mathbb Q_3$.** Take $q(x,y)=x^2/3+y^2$ and write $\omega=\exp(2\pi i/3)$. The inverse quadratic form in the admissibility test is $3u^2/4+v^2/4$. The annihilator of $3^cO$ is $3^{-c}O$, since $\ker\psi_3=O$. Thus $A^\perp=3O\times O$ and $B^\perp=O\times 3O$ in the product pairing, and the inverse form takes values in $O$ on both. Choose periods $J_A=27O\times O$ and $J_B=3O\times3O$. These are incomparable and have volumes $1/27$ and $1/9$. For a term $c z^2$, the change under $z\mapsto z+t$ is $c(2zt+t^2)$. For $z\in3^{-1}O$, this is integral with $t\in9O$ when $c=1/3$ and with $t\in3O$ when $c=1$. For $z\in O$ the sufficient periods are $3O$ and $O$, respectively. Each chosen period lies inside its support, so the zero extensions are periodic too.

On $A/J_A$, the $y$ coordinate has one class. For $x=a/3+r$ with $r$ running modulo $27$, write $r=r_0+9b+3k$ with $r_0,b,k$ each in $\{0,1,2\}$. For fixed $a,r_0,b$, let $x_0=a/3+r_0+9b$. The three phases as $k$ varies are
$$
\psi_3(x_0^2/3)\,(1,\omega^{2a},\omega^{4a}).
$$
Indeed each step of size $3$ adds $2a/3$ modulo $O$ to $x^2/3$. The triples for $a=1,2$ sum to zero. For $a=0$, the phases at $r=0,1,2\bmod3$ are $1,\omega,\omega$ with nine copies of each. This gives raw sum $9(1+2\omega)$ and weighted sum $(1+2\omega)/3=i/\sqrt3$.

On $B/J_B$, the $x$ phases at $0,1,2$ are $1,\omega,\omega$. For $y=b/3+s$, $s=0,1,2$, the phases are $\psi_3(b^2/9)(1,\omega^{2b},\omega^{4b})$. The $b=1,2$ sums vanish and $b=0$ contributes $3$. The raw sum is $3(1+2\omega)$ and the weight $1/9$ gives $i/\sqrt3$ again. On the joint quotient by $J_0=27O\times3O$ the full $U$ sum is $27(1+2\omega)$ by the same triples, with weight $1/81$. Refining the two original periods repeats their terms by $3$ and $9$, respectively.

**Over $\mathbb Q_5$.** Take $q(x,y)=(x^2+2y^2)/5$, and write $\zeta=\exp(2\pi i/5)$. The inverse form is $5u^2/4+5v^2/8$, integral on $5O\times O$ and on $O\times5O$, the annihilators of $A$ and $B$. Choose $J_A=25O\times5O$ and $J_B=5O\times25O$. These are incomparable. For either coefficient $1/5$ or $2/5$, the change of phase argument is integral when $t\in25O$ on the outer coordinate and when $t\in5O$ on the inner coordinate.

On the $A$ quotient, write $x=a/5+r$ and $r\bmod25$. For each $r_0=0,\ldots,4$ the five phases at $x_0+5k$ with $x_0=a/5+r_0$ and $0\le k<5$ are $\psi_5(x_0^2/5)\zeta^{2ak}$. They sum to zero for $a\ne0$. For $a=0$ the phase list at the five residues of $r$ modulo $5$ is $(1,\zeta,\zeta^4,\zeta^4,\zeta)$, each entry appearing five times. The inner $y$ coordinate gives phases $(1,\zeta^2,\zeta^3,\zeta^3,\zeta^2)$. On the $B$ quotient the $x$ coordinate has the first list once. The outer $y$ coordinate gives progressions $\psi_5(2y_0^2/5)\zeta^{4bk}$ at $y_0=b/5+s_0$. Only $b=0$ contributes, giving five copies of the second list. Writing $E=1+2\zeta+2\zeta^4$ and $F=1+2\zeta^2+2\zeta^3$, both raw sums are $5EF$. Since $a_1=\zeta+\zeta^4$ and $b_1=\zeta^2+\zeta^3$ satisfy $a_1+b_1=a_1b_1=-1$, $EF=1-2-4=-5$. Both weights are $1/125$, so the value is $-1/5$. The joint period $25O\times25O$ repeats each of the two original arrays five times. In the quotient of $U$ by this period the progressions cancel whenever either outer digit is nonzero. The remaining sum is $25EF$, with weight $1/625$.

## The phase, the two lattices and the weight

Let $K$ be a Hausdorff commutative topological ring with $2$ invertible, let $R$ be a compact open reference subring, and let $\psi$ be a unitary additive character. A **lattice** here means a compact open additive subgroup of $K$. Write $V=K^m$, and fix a symmetric matrix $M$ with unit determinant. Put
$$
q_M(x)=\tfrac12 x^{\mathsf T}Mx,\qquad Q_M(x)=\psi(q_M(x)),\qquad
f_L(x)=\mathbf 1_{L^m}(x)Q_M(x).
$$
For a lattice $L$ define its annihilator $L^\perp=\{a\in K:\psi(al)=1\text{ for all }l\in L\}$. Assume biduality $(L^\perp)^\perp=L$ for the two support lattices entering the theorem. A2 obtains this equality from its local datum and natural-number unit hypotheses through the named supplier `orthogonal_lattice_properties`.

A support $L$ is **admissible** when $Q_{M^{-1}}(y)=1$ for every $y\in(L^\perp)^m$. A **period lattice** $\Lambda$ for $f_L$ satisfies $f_L(x+t)=f_L(x)$ for every $x\in V$ and $t\in\Lambda^m$, including $x$ outside the support. Write $v_R(H)=[H:H\cap R]/[R:H\cap R]$ for the relative volume of an additive lattice $H$, viewing $R$ here as an additive group. The indices are finite because compact groups modulo open subgroups are finite. For a section $s:V/\Lambda^m\to V$ of the quotient map, define
$$
I(L,\Lambda)=v_R(\Lambda)^m\sum_{u\in V/\Lambda^m} f_L(s(u)).
$$
The sum has finite support. The quotient is discrete and the image of $L^m$ is compact, hence finite. Changing $s(u)$ adds an element of $\Lambda^m$ and preserves $f_L$. This is the volume-weighted `intK` of the archive, whose section uses coordinatewise `Quotient.out`. On a local field with $R$ of volume one the formula gives the integral by summing over cosets of equal volume. [Definitions and quantifiers](../sources/gauss-lattice-choice-source-map.md#interfaces)

## Periods and common refinement

**Lemma (what a period implies).** For a period vector $t\in\Lambda^m$, one has $t\in L^m$, $Q_M(t)=1$, and $\psi(x^{\mathsf T}Mt)=1$ for every $x\in L^m$.

**Proof.** The phase at zero is $1$, so periodicity gives $f_L(t)=1$ and hence the first two conclusions. Symmetry and invertibility of $2$ give
$$
q_M(x+t)=q_M(x)+x^{\mathsf T}Mt+q_M(t).
$$
Evaluate $f_L(x+t)=f_L(x)$ with $x\in L^m$, apply the character law, and cancel $Q_M(x)$, which lies on the unit circle. This gives the third conclusion. For $m>0$, applying the first conclusion to vectors supported in one coordinate proves $\Lambda\subseteq L$. $\square$

**Lemma (refining a period).** If $\Lambda_0\subseteq\Lambda$ are lattices and $\Lambda$ is a period for $f_L$, then $I(L,\Lambda_0)=I(L,\Lambda)$.

**Proof.** The map $V/\Lambda_0^m\to V/\Lambda^m$ has $[\Lambda:\Lambda_0]^m$ points over each class. The lifted values at those points all agree with the coarse value by $\Lambda^m$-periodicity. Thus the fine sum repeats every term by $[\Lambda:\Lambda_0]^m$. Put $D=\Lambda_0\cap R$ and compute both volumes with $D$ in the denominators by multiplicativity of indices. This gives $v_R(\Lambda)=[\Lambda:\Lambda_0]v_R(\Lambda_0)$. Raising to $m$ gives exactly the reciprocal change needed in the weight. The finite-support property justifies grouping and summing the fibres. $\square$

Given two periodic pairs $(L,\Lambda)$ and $(L',\Lambda')$, set $\Lambda_0=\Lambda\cap\Lambda'$ and $U=L+L'$. The intersection is open, and compact since the original lattices are compact and closed. The sum is open as a union of translates of $L$, and compact as the image under addition of the compact product $L\times L'$. The common period $\Lambda_0$ is also a period for $f_U$. To see this, take $t\in\Lambda_0^m$. It belongs to both support subgroups and has $Q_M(t)=1$. Write $x=x_1+x_2\in U^m$ with $x_1\in L^m$ and $x_2\in (L')^m$. Each of $\psi(x_1^{\mathsf T}Mt)$ and $\psi(x_2^{\mathsf T}Mt)$ is $1$ by the first lemma, giving $\psi(x^{\mathsf T}Mt)=1$. Polarization gives equality on $U^m$. Outside $U^m$, membership is unchanged by addition of $t$, so both function values are zero. [Refinement and `Ind.inv_sup`](../sources/gauss-lattice-choice-source-map.md#refining-a-period)

## Cancellation upon enlarging the support

**Lemma (admissible shifts).** If $L$ is admissible and bidual, every $y\in(L^\perp)^m$ gives a shift $w=M^{-1}y\in L^m$ with $Q_M(w)=1$. For any additive subgroup $C$ containing $L$,
$$
f_C(x+w)=\psi(x^{\mathsf T}y)f_C(x)\qquad(x\in V).
$$

**Proof.** The inverse matrix is symmetric. Polarize $q_{M^{-1}}$ at $z,y\in(L^\perp)^m$. Admissibility makes the phases at $z$, $y$ and $z+y$ all equal to $1$, so $\psi(z^{\mathsf T}M^{-1}y)=1$. Testing $z$ supported in one coordinate with arbitrary entry in $L^\perp$ puts each coordinate of $w$ in $(L^\perp)^\perp=L$. Also $Mw=y$ and $w^{\mathsf T}Mw=y^{\mathsf T}M^{-1}y$, so $Q_M(w)=Q_{M^{-1}}(y)=1$. Within $C^m$, polarization gives the claimed equality. Outside $C^m$, adding $w$ keeps $x$ outside, so the equality holds there too. $\square$

**Lemma (enlarging a support at a fixed period).** Suppose $L\subseteq C$ are lattices, $L$ is admissible and bidual, and $\Lambda_0\subseteq L$ is a period for $f_L$ and $f_C$. Then $I(C,\Lambda_0)=I(L,\Lambda_0)$.

**Proof.** On $X=V/\Lambda_0^m$ let $g(u)=f_C(s(u))-f_L(s(u))$. Both functions have finite support after passage to $X$, so their difference does too. The natural map $\kappa:X\to V/L^m$ is well-defined by the containment of period in support. The zero fibre contributes zero pointwise because a lift $s(u)$ in that fibre is in $L^m$, where the two functions agree.

Fix a nonzero class $c$ in $V/L^m$, with a lift $b\in V$. Some $b_i\notin L$. By $(L^\perp)^\perp=L$, there is an $a\in L^\perp$ with $\eta=\psi(b_i a)\ne1$. Let $y$ have entry $a$ at coordinate $i$ and zeros elsewhere. The preceding lemma gives $w=M^{-1}y\in L^m$. Translation by the class of $w$ is a permutation $\sigma$ of $X$ with inverse translation by $-w$. It preserves $\kappa$.

The section can be arbitrary. Its two lifts in the next identity are of the same quotient class, so for each $u$ there is a $t(u)\in\Lambda_0^m$ such that
$$
s(\sigma u)=s(u)+w+t(u).
$$
Periodicity absorbs $t(u)$ for each of $f_C$ and $f_L$. Apply the shift identity to both at $s(u)$ and subtract. For $\kappa(u)=c$, one has $s(u)-b\in L^m$. Since $a$ annihilates $L$, $\psi(s(u)^{\mathsf T}y)=\psi(s(u)_i a)=\eta$. Therefore $g(\sigma u)=\eta g(u)$ on the chosen fibre. With $g_c$ equal to $g$ on that fibre and zero elsewhere, the same equality holds everywhere for $g_c$: the permutation preserves membership in the fibre. This proves
$$
\sum_{u\in X} g_c(u)=\sum_{u\in X}g_c(\sigma u)=\eta\sum_{u\in X}g_c(u).
$$
Because $\eta\ne1$, that fibre sums to zero. There are only finitely many fibres meeting the support of $g$. Their sums add to zero, proving equality of the unweighted sums. Multiplication by their common weight $v_R(\Lambda_0)^m$ proves the result. $\square$

**Theorem (independence of lattice choices).** For a fixed $K,R,\psi,m,M$ as above, suppose both support lattices $L,L'$ are admissible and bidual, with period lattices $\Lambda,\Lambda'$ for their respective zero-extended phases. Then
$$
I(L,\Lambda)=I(L',\Lambda').
$$

**Proof.** If $m=0$, the domain and each coordinate quotient contain just the empty vector. The support test is vacuous, the quadratic argument is zero, and the weight is a zeroth power. Both integrals are $1$. For $m>0$, the period lemma gives $\Lambda_0\subseteq L$ and $\Lambda_0\subseteq L'$. Refine both periods to $\Lambda_0$ and apply the enlargement lemma to $L\subseteq U$ and $L'\subseteq U$ in turn. The common value is
$$
I(L,\Lambda_0)=I(U,\Lambda_0)=I(L',\Lambda_0).
$$
The shift construction only needs admissibility on the smaller lattice in each comparison. The sum lattice needs compact openness and the common period. The proof allows both original supports and both original periods to be incomparable. $\square$ [Source map for `Ind.key` and `Ind.main`](../sources/gauss-lattice-choice-source-map.md#independence-production)

## Where the hypotheses enter

**Delete admissibility.** Over $\mathbb Q_3$ take $q(x)=x^2/3$, $L=3O$, $L'=O$ and the common period $3O$, for $O=\mathbb Z_3$. Both zero extensions are periodic. The two weighted sums are $1/3$ and $(1+2\omega)/3$. In the nonzero fibre represented by $1\bmod3O$, one can choose $y=1/3\in L^\perp$ with $\psi_3(y)=\omega$. But $w=M^{-1}y=1/2\notin L$ and $Q_M(w)=\psi_3(1/12)\ne1$. The shift used in the proof therefore fails both membership in $L$ and the unit-phase equation. In fact every separating $y$ for this fibre has valuation $-1$, so the same obstruction holds. With $C=O$ and $x=0$, the claimed shift identity would read $f_C(1/2)=f_C(0)$, or $\omega=1$. The larger support $O$ is admissible, since its inverse form is $3u^2/4$ on $O$.

**Delete periodicity.** Keep $q(x)=x^2/3$ and $L=O$, but take $\Lambda=O$. Its zero quotient class can be lifted to $0$ or to $1$. The values are $1$ and $\omega$ and the other classes give zero for every lift. Thus $f_L(s(u)+t)=f_L(s(u))$ fails at $s(u)=0,t=1$, and the representative sum with weight $1$ can take either value. The actual period $3O$ gives $i/\sqrt3$. The same failed equality prevents counting all refined values as repetitions of a coarse value.

## Reading the Hessian consumer

In `GaussIndep`, the ring, reference subring, character, dimension and symmetric matrix are fixed before all four lattices are quantified. Both pairs supply compact openness, admissibility and periodicity. The production theorem `A6x7.Ind.main` first handles the empty coordinate case, uses `integral_field_refinement` twice, and uses `Ind.key` twice at the common period. The equality it produces is in $\mathbb C$.

In `A6x7.Hess.main` the parameter $a$ fixes one matrix `hessM m a`. For that $a$, $P(a,p)$ says that the pair $p$ meets the four lattice conditions. The definition of $\gamma(a)$ chooses one such pair if one exists and divides its integral by a positive real factor $N(a)$. For an arbitrary valid pair $p$, lines 395–405 use its existence to unfold this branch, cancel the division by $N(a)$, then compare $p$ with the chosen pair via `hGI`. This proves the required identity for every valid pair at that $a$. If there is no valid pair, the definition sets $\gamma(a)=1$ and the universal identity has no instance at that parameter. The separate modulus hypothesis enters at lines 422–425 to extract $|\gamma(a)|=1$ in the existence branch. [Consumer and evidence limits](../sources/gauss-lattice-choice-source-map.md#the-hessian-consumer)

**Classical context and reading status.** The hand proof and examples are [Expository]. The finite analogue of the cancellation is Taylor's [Paper] Theorem 1.12. His finite sum collapses to the annihilating cosets by summing over a subgroup on which the quadratic phase is trivial. Here inverse-phase admissibility and biduality supply the translation that kills each extra fibre. The source map records [Lean, read] for the local proof bodies and [Lean] for the named biduality and determinant supplies. Fresh kernel replay and declaration-level reachability from `Main` remain [Open] for this reading. [Taylor, printed p. 5](https://arxiv.org/pdf/2208.06319#page=5) · [Sources](../sources/SOURCES.md#ch09-gauss-choice-sources) · [Contributions](../CONTRIBUTIONS.md#ch09-gauss-choice-contributions)
