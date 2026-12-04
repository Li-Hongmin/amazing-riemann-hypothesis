# Blaschke products and zero sets of bounded holomorphic functions

## Motivation

On each circle strictly inside the unit disk, Jensen’s formula assigns a zero at $a\ne0$ a logarithmic weight $\log(R/|a|)$ when $|a|<R$. A bound on the modulus of the function limits the total weight. As $R$ approaches $1$, each individual weight tends to $-\log|a|$, which is comparable near the unit circle to the distance $1-|a|$ from $a$ to that circle. How much total distance can the zero sequence carry? Conversely, can we realize every sequence that meets that restriction? [Disk Jensen formula](DISK_JENSEN_FORMULA_AND_ZERO_COUNT_TEXTBOOK_EN.md#the-disk-formula-and-the-inner-count)

For the converse, use the disk maps from the Poisson and Harnack companion. Each map supplies one zero and keeps the modulus at most one. A choice of phase makes the maps approach $1$ on every compact subdisk when their zeros approach the unit circle. The rate of that approach controls the infinite product. [Poisson and Harnack on a disk](DISK_POISSON_BOUNDARY_VALUES_AND_HARNACK_TEXTBOOK_EN.md#harnacks-inequality-expository)

## Two hand calculations [Expository]

**An admissible sequence with a double center zero.** For $n\ge1$ prescribe simple zeros at $a_n=1-(n+1)^{-2}$ and a double zero at $0$. The noncentral distances are summable, since
$$
\sum_{n=1}^{N}\frac{1}{(n+1)^2}
\le \sum_{n=1}^{N}\left(\frac1n-\frac1{n+1}\right)
=1-\frac1{N+1}.
$$
For these positive real zeros the normalized factors are $(a_n-z)/(1-a_n z)$. Their center values telescope:
$$
\prod_{n=1}^{N}a_n
=\prod_{n=1}^{N}\frac{n(n+2)}{(n+1)^2}
=\frac{N+2}{2(N+1)}
\longrightarrow \frac12.
$$
Thus after multiplying by $z^2$, the resulting limit in Theorem 2 has coefficient $1/2$ at $z^2$. In particular the center order is exactly two. Each $a_n$ is simple and there are no further zeros by the same theorem.

**A sequence tending to the same boundary point.** Prescribe simple zeros at $c_n=1-1/(n+1)$ for $n\ge1$. The distances $1-c_n=1/(n+1)$ have divergent sum. For example each block of denominators $2^j,\ldots,2^{j+1}-1$, for $j\ge1$, contributes at least $1/2$. The normalized center values now satisfy
$$
\prod_{n=1}^{N}c_n=\prod_{n=1}^{N}\frac{n}{n+1}=\frac1{N+1}.
$$
Theorem 1 rules out a nonzero bounded holomorphic function vanishing at all the $c_n$, even if further zeros are allowed. Both lists have finitely many entries in every compact subdisk. Their distances to the circle distinguish them.

## Definitions

Write $\mathbb D=\{z\in\mathbb C:|z|<1\}$ and $H^\infty(\mathbb D)$ for the holomorphic functions with $\sup_{z\in\mathbb D}|f(z)|<\infty$. A zero has **order** $k$ at $w$ if locally $f(z)=(z-w)^k u(z)$ with $u$ holomorphic and $u(w)\ne0$. At a nonzero value the order is zero. For a nonzero holomorphic function on $\mathbb D$, these finite orders come from its Taylor expansion and the identity theorem. A zero list records one occurrence for each unit of order. We record the center order by an integer $m\ge0$ and use a finite or countably infinite list $(a_n)$ in $\mathbb D\setminus\{0\}$ for the other zeros.

The **Blaschke condition** is $\sum_n(1-|a_n|)<\infty$. For $0<|a|<1$ define the normalized factor
$$
b_a(z)=\frac{|a|}{a}\frac{a-z}{1-\overline a z}.
$$
It has $b_a(0)=|a|$. For a zero at the center use the factor $z$. The normalized product for the data is $z^m\prod_n b_{a_n}(z)$, with the infinite product interpreted as the limit of its finite partial products. An empty product is $1$.

## Lemmas [Expository]

**Lemma 1 (one zero and a uniform bound).** For $0<|a|<1$ the factor $b_a$ is holomorphic on $\mathbb D$ and has only a simple zero at $a$. For $z\in\mathbb D$ we have $|b_a(z)|<1$. For $0<r<1$,
$$
\sup_{|z|\le r}|1-b_a(z)|\le\frac{1+r}{1-r}(1-|a|).
$$

**Proof.** The denominator is nonzero because $|\overline a z|<1$, so the order comes from the linear numerator. The disk-map identity used in the Poisson companion gives
$$
|1-\overline a z|^2-|a-z|^2=(1-|a|^2)(1-|z|^2)>0.
$$
The phase $|a|/a$ has modulus one, giving the strict modulus bound. Set $v=\overline a/|a|=|a|/a$. Then $b_a(z)=(|a|-vz)/(1-|a|vz)$, whence
$$
1-b_a(z)=(1-|a|)\frac{1+vz}{1-|a|vz}.
$$
On $|z|\le r$ the numerator in the quotient has modulus at most $1+r$ and the denominator has modulus at least $1-|a|r\ge1-r$. The phase choice gives both the positive center value and the factor $1-|a|$ in the error. $\square$

**Lemma 2 (finite product estimate).** For complex numbers $u_1,\ldots,u_q$ with $|u_j|\le1$,
$$
\left|\prod_{j=1}^{q}u_j-1\right|\le\sum_{j=1}^{q}|u_j-1|.
$$

**Proof.** For $P_j=\prod_{i=1}^{j}u_i$ and $P_0=1$, we have $P_j-P_{j-1}=P_{j-1}(u_j-1)$. Sum these differences and use $|P_{j-1}|\le1$. The empty list gives equality. $\square$

## The zero sequence theorem [Expository]

**Theorem 1 (necessity).** Suppose $f\in H^\infty(\mathbb D)$ is nonzero as a function and $|f|\le M$ on $\mathbb D$. Let $m$ be its center order and write $f=z^m g$ with $g(0)\ne0$. For the list of its noncentral zeros counted with multiplicity,
$$
\sum_n(1-|a_n|)\le \sum_n\log\frac1{|a_n|}
\le\log\frac{M}{|g(0)|}<\infty.
$$

**Proof.** The local factor at $0$ extends the quotient $f/z^m$ through $0$, with $g(0)=f^{(m)}(0)/m!$. Every closed subdisk of radius less than $1$ contains finitely many distinct zeros by compactness and the identity theorem. All their orders are finite. Exhausting the open disk by such subdisks makes the full list at most countable, including multiplicities. Its set of zero moduli is therefore at most countable.

Take any finite selection $I$ of noncentral occurrences. Choose radii $R_j\uparrow1$ greater than the moduli of every selected occurrence and avoiding all zero moduli. This is possible since each nonempty interval contains points outside a countable set. For each $j$, $f$ is holomorphic on a neighborhood of $|z|\le R_j$ and has no zero on $|z|=R_j$. Apply the already proved center-split Jensen identity there. Since every included zero weight is nonnegative and $M>0$,
$$
\sum_{n\in I}\log\frac{R_j}{|a_n|}
\le \sum_{|a_n|<R_j}\log\frac{R_j}{|a_n|}
=\frac1{2\pi}\int_0^{2\pi}\log|f(R_j e^{it})|\,dt-\log|g(0)|-m\log R_j
\le\log\frac{M}{|g(0)|}-m\log R_j .
$$
Pass to the limit in the selected finite sum and the last upper bound. This bounds every finite sum of the nonnegative weights $\log(1/|a_n|)$ by $\log(M/|g(0)|)$. Taking the supremum over finite selections proves the second inequality. For $0<t<1$, $-\log t=\int_t^1 ds/s\ge 1-t$. Comparing term by term gives the first inequality. The proof uses only circle means strictly inside $\mathbb D$. $\square$

**Theorem 2 (realization).** Let $m$ be any nonnegative integer. Let $(a_n)$ be a finite or countably infinite list of points of $\mathbb D\setminus\{0\}$ satisfying the Blaschke condition. The normalized product converges uniformly on every compact subdisk. Its limit $B$ is holomorphic on $\mathbb D$, is nonzero as a function and satisfies $|B|\le1$ there. Its order at $0$ is $m$, and the order at each other point is the number of times that point occurs in the list.

**Proof.** For an infinite list, put $Q_N=\prod_{n=1}^{N}b_{a_n}$ and $Q_0=1$. Each closed subdisk $|z|\le r<1$ contains finitely many entries, since each entry there contributes at least $1-r>0$ to the convergent sum. Fix $0<r<1$ and put $C_r=(1+r)/(1-r)$. For $L>N$ the two lemmas and $|Q_N|\le1$ give
$$
\sup_{|z|\le r}|Q_L(z)-Q_N(z)|
\le\sup_{|z|\le r}\left|\prod_{N<n\le L}b_{a_n}(z)-1\right|
\le C_r\sum_{n>N}(1-|a_n|).
$$
This tends to zero as $N$ increases. Completeness gives a uniform limit on the closed subdisk, and the limits agree on overlaps because they are limits of the same partial products. Every compact subset of $\mathbb D$ lies in one such subdisk. The locally uniform holomorphic limit theorem gives a holomorphic limit $Q$ on $\mathbb D$. Taking limits of the pointwise bounds gives $|Q|\le1$ and hence $|B|\le1$ for $B=z^m Q$. [Holomorphic limit theorem in Chapter 4](04-auxiliary-prime-pairs-and-host-fields.md#p13-derivative-limit)

To read the orders at any point $w\in\mathbb D$, take $r$ with $|w|<r<1$. Choose $N$ to contain every occurrence with $|a_n|\le r$ and to make $C_r\sum_{n>N}(1-|a_n|)<1/2$. The tail products $\prod_{N<n\le L}b_{a_n}$ converge uniformly on $|z|\le r$ by the same Cauchy estimate applied from the fixed cutoff $N$. Their limit $T$ is holomorphic on $|z|<r$. Moreover $|T(z)-1|\le C_r\sum_{n>N}(1-|a_n|)<1/2$ there, so $T$ is nowhere zero on that disk. Passing to the limit in the identity for finite products gives $B=z^m Q_N T$ there. At $w$, the factors of $Q_N$ vanishing at $w$ each contribute order one, all others are holomorphic units there, and $T(w)\ne0$. This gives exactly the claimed order off the center. At $0$, all factors of $Q_N$ are positive at the center, and $T(0)$ is a limit of positive real numbers within $1/2$ of $1$. Consequently $Q(0)>0$ and the order of $B$ at $0$ is exactly $m$. This finite center order also shows $B$ is nonzero as a function.

For a finite list use the finite product directly. Lemma 1 gives its modulus bound and each local order. With no noncentral entries, $B=z^m$. If also $m=0$, the product is the constant $1$. $\square$

## Remarks

**Why the plane theorem has different hypotheses.** The plane canonical-products theorem assumes local finiteness throughout $\mathbb C$ and permits a choice of Taylor corrections to make the product converge. For an infinite list of distinct points on the plane, their moduli escape to infinity. In a disk a list can accumulate at the unit circle while being locally finite in the disk. The second example shows that local finiteness there does not suffice for bounded realization. The unit-disk factors use a fixed rational form, and their distance from $1$ on an inner disk is controlled by the same radial deficits that Jensen’s formula bounds. [Plane canonical products](COMPLEX_PLANE_CANONICAL_PRODUCTS_TEXTBOOK_EN.md)

**Finite reflection and the source proofs.** The archive’s finite comparison in Chapter 17 matches the moduli of $z-a$ and $1-\overline a z$ on the circle. Their quotient, with the phase fixed at the center, is the factor used here. In P5, <code>Deduction.logDeriv_local</code> uses the order of a given function at one point to produce the punctured logarithmic derivative, which feeds <code>poleData_abstract</code>. Pinned Mathlib supplies finite disk decomposition for meromorphic functions, uniform product criteria under summable bounds and holomorphic passage to a locally uniform limit. Its radius-one canonical factor is reciprocal to the zero factor used here up to a constant of modulus one, away from the pole. The two disk zero sequence theorems above are classical [Expository] results about interior zeros. [Chapter 17 finite comparison](17-behrends-sphere-lemma-and-host-geometry.md#17412-producing-the-finite-local-zero-formula) · [Declaration and literature record](../sources/SOURCES.md#ch03-disk-blaschke-sources)
