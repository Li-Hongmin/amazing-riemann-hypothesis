# LLL lattice basis reduction

A covolume measures the whole lattice. Even a lattice of small covolume can be given by long, nearly parallel basis vectors. In the [P9 height discussion](09-heights-slopes-and-near-orthogonality.md#941-haar-volume-gram-determinants-and-orthogonal-projection-rounding-gram_det_le-norm_starprojection_le), orthogonal projection and covolume control the size of a lattice vector. LLL turns these same geometric quantities into a procedure. Given an integer basis, it changes the basis by reversible integer operations until its first vector comes within a dimension-dependent factor of the shortest nonzero vector.

**[Expository]** This is a lesson on the classical Lenstra–Lenstra–Lovász algorithm at parameter $3/4$. It gives an exact-arithmetic reduction procedure, a proof of termination, and two length guarantees.

## A planar example

Start with $b_1=(4,0)$ and $b_2=(7,2)$. Subtract twice the first vector from the second to get $(-1,2)$. Now place this shorter vector first. The lattice has stayed the same, but the squared length of its first vector has fallen from $16$ to $5$. A final subtraction of an integer multiple makes the second vector $(3,2)$. We will check every step, including why this last basis passes both reduction tests.

## Definitions

Let $d\ge 1$. Write $B=[b_1\ \cdots\ b_d]$ for a nonsingular integer matrix and let $L=B\mathbb Z^d\subset\mathbb R^d$ with its ordinary inner product and Euclidean norm. Write $\Delta=|\det B|$ for the covolume and $\lambda_1(L)$ for the length of the shortest nonzero vector. The minimum exists because the ball of radius $\|b_1\|$ meets $\mathbb Z^d$ in a finite set containing $b_1$.

For $1\le j<i\le d$, define the Gram–Schmidt data in order of increasing $i$ by
$$
b_i^*=b_i-\sum_{j<i}\mu_{ij}b_j^*,\qquad
\mu_{ij}=\frac{\langle b_i,b_j^*\rangle}{\langle b_j^*,b_j^*\rangle},\qquad
g_i=\|b_i^*\|^2 .
$$
In particular, $b_1^*=b_1$. For coefficient formulas put $\mu_{ii}=1$ and $\mu_{ij}=0$ for $i<j$.

**Lemma 1 (orthogonal prefixes).** Put $V_i=\operatorname{span}_{\mathbb R}(b_1,\ldots,b_i)$ and $V_0=\{0\}$. Then $b_i^*$ is the orthogonal projection of $b_i$ onto $V_{i-1}^{\perp}$, and $g_i>0$.

**Proof.** By induction the earlier $b_j^*$ are nonzero, orthogonal, and span $V_{i-1}$. Taking the inner product of the defining subtraction with any $b_j^*$ gives zero, since exactly the $j$th summand cancels the original inner product. The subtraction is in $V_{i-1}$, so the result is the claimed projection. If it vanished then $b_i$ would belong to $V_{i-1}$, against independence. The expansion of $b_i$ in terms of $b_i^*$ and the earlier vectors extends the equality of spans to the next prefix. This proves the induction, including the empty prefix.

A basis is **size-reduced** if $|\mu_{ij}|\le 1/2$ for every $j<i$. It satisfies the **Lovász condition** with $\delta=3/4$ if, for every $2\le k\le d$,
$$
g_k+\mu_{k,k-1}^2 g_{k-1}\ \ge\ \tfrac34 g_{k-1}.
$$
The left side is the squared length of the projection of $b_k$ onto $V_{k-2}^{\perp}$. The right side measures the projected $b_{k-1}$ in the same space, scaled by $3/4$. A basis is **LLL-reduced** when it meets both conditions.

## Integer operations and the potential

For $1\le i\le d$, let $B_i$ consist of the first $i$ columns of $B$, and set
$$
D_i=\det(B_i^{\mathsf T}B_i),\qquad D_0=1,\qquad
P(B)=\prod_{i=1}^{d-1}D_i .
$$
In dimension one the product is $1$. The full determinant $D_d=\Delta^2$ is fixed throughout the procedure.

**Lemma 2 (prefix determinants and change of basis).** Each $D_i=\prod_{j=1}^{i}g_j$ is a positive integer. The operations $b_i\leftarrow b_i-qb_j$ for $j<i$ and $q\in\mathbb Z$, and the swap of adjacent columns, preserve $L$ and real independence.

**Proof.** The first $i$ original vectors are the first $i$ orthogonal vectors multiplied on the right by a unit upper triangular matrix $T_i$, by their defining expansions. Thus $B_i^{\mathsf T}B_i=T_i^{\mathsf T}\operatorname{diag}(g_1,\ldots,g_i)T_i$. Taking determinants gives the product, which is positive by Lemma 1. The entries of $B_i^{\mathsf T}B_i$ are integers, so its determinant is an integer.

The subtraction is reversed by adding the same multiple back, and a swap is its own inverse. Their column matrices have determinant $1$ and $-1$, respectively. More generally, for an integer matrix $U$ of determinant $\pm1$, the adjugate formula gives an integer inverse, so $U\mathbb Z^d=\mathbb Z^d$. Right multiplication by $U$ preserves the lattice and invertibility. On any prefix for which the move acts by an internal matrix $U_i$, the Gram determinant is multiplied by $(\det U_i)^2=1$. In particular $D_d$ is unchanged.

**Lemma 3 (rounding).** A subtraction $b_i\leftarrow b_i-qb_j$ with $j<i$ leaves all the $b_\ell^*$ and all the $D_\ell$ unchanged. Only the coefficients of the modified vector can change, and its updated coefficients are $\mu'_{i\ell}=\mu_{i\ell}-q\mu_{j\ell}$ for $\ell<i$.

**Proof.** Every prefix has the same span before and after the move, since prefixes containing $b_i$ also contain $b_j$. The projection defining $b_i^*$ discards the subtracted multiple. Every other projection has the same vector and the same subspace as before. Taking inner products against the unchanged orthogonal vectors gives the update for $\mu'_{i\ell}$. The product formula in Lemma 2 gives the determinant invariance.

To size-reduce the entire basis, let $j$ run from $d-1$ down to $1$. For each $j$, visit all $i>j$ and, if $|\mu_{ij}|>1/2$, choose a nearest integer $q$ to the current $\mu_{ij}$ and make the subtraction. Either choice in a tie gives $|\mu_{ij}-q|\le 1/2$. Lemma 3 shows that this correction affects only coefficients with second index at most $j$, since $\mu_{j\ell}=0$ for $\ell>j$. Thus every bound already imposed at a larger $j$ survives, and at the same $j$ a correction to one vector does not affect the other vectors' coefficients.

**Lemma 4 (adjacent exchange).** Swap $b_{k-1}$ with $b_k$, with $2\le k\le d$. If $\mu=\mu_{k,k-1}$ before the exchange and $h=g_k+\mu^2g_{k-1}$, then
$$
D_i'=D_i\quad(i\ne k-1),\qquad
D_{k-1}'=D_{k-2}h=D_{k-1}\frac{h}{g_{k-1}},\qquad
P(B')=P(B)\frac{h}{g_{k-1}} .
$$
The new squared orthogonal lengths at positions $k-1,k$ are $h$ and $g_{k-1}g_k/h$. All other squared orthogonal lengths are unchanged.

**Proof.** Prefixes with $i<k-1$ have the same columns, and prefixes with $i\ge k$ only permute two columns. Lemma 2 pays for the latter Gram determinant. At position $k-1$ the new orthogonal vector is the projection of the old $b_k$ onto $V_{k-2}^{\perp}$. Its expansion is $b_k^*+\mu b_{k-1}^*$, whose squared norm by orthogonality is $h$. Multiplying by $D_{k-2}$ proves the formula at the sole affected prefix and hence for $P$. Finally $g_i=D_i/D_{i-1}$ by Lemma 2, so substitution gives all the new squared lengths.

## The reduction procedure terminates

**Theorem 5.** The following procedure returns an LLL-reduced basis of the input lattice.

1. Compute the Gram–Schmidt data. Run the size-reduction sweep of Lemma 3, using the current coefficients at each subtraction.
2. If every Lovász inequality holds, return the basis. Otherwise take the smallest $k$ whose inequality fails, exchange the two columns at $k-1,k$, and return to step 1.

**Proof.** Every subtraction or exchange is an integer basis change by Lemma 2. Each sweep uses at most $d(d-1)/2$ subtractions and ends with all coefficients size-reduced. In a failed Lovász test we have $h<\tfrac34 g_{k-1}$. Lemma 4 then gives $0<P(B')<\tfrac34 P(B)$, a decrease of more than one quarter of the current potential. This test includes equality on the passing side.

After any $s$ exchanges, $1\le P(B)\le(3/4)^s P(B_{\mathrm{in}})$, where $B_{\mathrm{in}}$ is the input matrix. Thus $s\le\log P(B_{\mathrm{in}})/\log(4/3)$, and there are at most $s+1$ sweeps. All calculations can be made exactly. The input coordinates are integers, all Gram–Schmidt coordinates are rational by the recursion with nonzero denominators, and the decisions use squared lengths and rational comparisons. In dimension one the sweep and the test are empty and the procedure returns immediately. On return both defining conditions hold.

## Short-vector and determinant bounds

**Theorem 6.** In an LLL-reduced basis,
$$
\|b_1\|\le 2^{(d-1)/2}\lambda_1(L),\qquad
\|b_1\|\le 2^{(d-1)/4}\Delta^{1/d}.
$$

**Proof.** The Lovász and size conditions give $g_k\ge(3/4-\mu_{k,k-1}^2)g_{k-1}\ge g_{k-1}/2$. Iterating gives $g_i\ge 2^{-(i-1)}g_1$. For any nonzero lattice vector $x=\sum_i z_i b_i$ with $z_i\in\mathbb Z$, let $t$ be its last nonzero coefficient index. Triangularity makes $z_t$ the coefficient of $b_t^*$ in the orthogonal expansion of $x$. Thus
$$
\|x\|^2\ge z_t^2g_t\ge g_t\ge 2^{-(t-1)}g_1\ge 2^{-(d-1)}\|b_1\|^2.
$$
Apply this to a shortest nonzero vector and take square roots.

For the determinant estimate use the same inequalities for all $i$ at once. Since $\sum_{i=1}^d(i-1)=d(d-1)/2$, Lemma 2 gives
$$
\Delta^2=\prod_{i=1}^d g_i\ge 2^{-d(d-1)/2}g_1^d.
$$
Take the $2d$th root and rearrange. In dimension one both estimates are equalities.

The first bound compares to the actual minimum, which depends on lattice shape. The second depends only on covolume and is obtained directly from the orthogonal lengths. To see the quantitative difference, let $v_d$ denote the volume of the unit ball. The published upper half of Minkowski’s second theorem gives $\lambda_1(L)^d\le\prod_i\lambda_i(L)\le 2^d\Delta/v_d$. Inserting that into the approximation bound gives $\|b_1\|\le 2^{(d-1)/2}(2^d/v_d)^{1/d}\Delta^{1/d}$. The direct estimate avoids paying both constants. [Minkowski’s second theorem on successive minima](09-minkowski-second-theorem.md)

## The complete planar calculation

For the opening example the determinant starts at $8$, so $D_2=64$ and $g_2=64/g_1$ at every step. Initially $b_1^*=(4,0)$ and $b_2^*=(0,2)$. The first rounding uses $q=2$ since $\mu_{21}=7/4$. After it $\mu_{21}=-1/4$ and the projected squared length for the test is $4+(1/16)16=5<12=(3/4)16$. The swap changes the potential by $5/16$.

After the swap, $b_1^*=(-1,2)$ and $\langle (4,0),(-1,2)\rangle=-4$, so now $\mu_{21}=-4/5$. Rounding with $q=-1$ gives $b_2=(3,2)$ and $\mu_{21}=1/5$. The orthogonal vector $b_2^*=(16/5,8/5)$ is the same before and after this last subtraction.

| Stage | Current ordered basis | $\mu_{21}$ | Orthogonal lengths $(\|b_1^*\|,\|b_2^*\|)$ | $(D_1,D_2)$ | $P$ |
|---|---|---:|---:|---:|---:|
| Input | $(4,0),(7,2)$ | $7/4$ | $(4,2)$ | $(16,64)$ | $16$ |
| Subtract $2b_1$ | $(4,0),(-1,2)$ | $-1/4$ | $(4,2)$ | $(16,64)$ | $16$ |
| Exchange | $(-1,2),(4,0)$ | $-4/5$ | $(\sqrt5,8/\sqrt5)$ | $(5,64)$ | $5$ |
| Add $b_1$ | $(-1,2),(3,2)$ | $1/5$ | $(\sqrt5,8/\sqrt5)$ | $(5,64)$ | $5$ |

The final test is $64/5+(1/25)5=13\ge15/4$, so the procedure stops. For comparison with the true minimum, write lattice vectors as $(4z+7w,2w)$ with $z,w\in\mathbb Z$. For $w=0$ the nonzero lengths are at least $4$. For $|w|\ge2$ the second coordinate alone has absolute value at least $4$. For $|w|=1$ the first coordinate is odd, so the squared length is at least $1+4=5$. The final first vector attains $\lambda_1(L)=\sqrt5$. Its determinant bound is $2^{1/4}\sqrt8$.

## Notes on sources and scope

The archived successive-minima argument constructs an integer basis adapted to a given flag and then uses it for the Minkowski volume estimate. Its short-frame consumer takes independent short vectors from the minima. In LLL the input is an integer basis and a swap can change a prefix span. The archive also has a separate, closer reduction development. It proves the Gram identity, integer prefix lower bound, size reduction and the same exchange factor, and uses the factor in an infimum argument. There its target `IsRed` imposes $g_k\ge g_{k-1}/2$, a consequence of the Lovász condition for a size-reduced basis. The diagonal integer basis with side lengths $5,4$ meets the weaker condition because $25\le 2\cdot16$. It fails Lovász because $\mu_{21}=0$ and $16<75/4$. The matrix consumers use the weaker guarantee. The full Lovász loop and its output and approximation theorems here are classical paper proofs [Expository]. [Declaration and consumer map](../sources/SOURCES.md#ch09-lll-sources)

For height problems the distinction between inputs matters. LLL starts with a basis and controls the Euclidean length of its first vector. Siegel’s lemma starts with linear equations and bounds the height of a nonzero solution. The neighboring bounded-basis and compactness results use a lower length bound and covolume control. The duality companion uses covolume and successive minima of two lattices, with coverage estimates for the original one. [Siegel’s lemma](09-siegel-lemma.md) · [Bounded bases and Mahler compactness](09-mahler-compactness.md) · [Duality and transference](09-euclidean-lattice-transference.md)

The classical reference is A. K. Lenstra, H. W. Lenstra, Jr., and L. Lovász, “Factoring Polynomials with Rational Coefficients,” *Mathematische Annalen* **261** (1982), 515–534. In the journal version, §1 equations (1.2)–(1.5) are on p. 516, Proposition (1.6) with determinant estimate (1.9) is on p. 517, and Proposition (1.11) is on p. 518. The original algorithm uses a moving index in (1.15)–(1.22) and Figure 1 on pp. 518–521. The potential argument (1.23)–(1.25) is on pp. 521–522. Proposition (1.26) starts on p. 522 and analyzes the original implementation and operand sizes. This lesson's exchange count is a termination bound. A bit-complexity claim would also require operand-height bounds and an arithmetic cost model. [DOI](https://doi.org/10.1007/BF01457454) · [Author-hosted journal scan](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1982f/art.pdf)
