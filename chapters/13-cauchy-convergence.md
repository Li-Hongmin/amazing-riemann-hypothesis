# From the formal Cauchy identity to an absolutely convergent character sum

## Motivation

An unramified local factor can be written as a product of six reciprocal linear factors. In the $\mathrm{GL}_3$ by $\mathrm{GL}_2$ calculation, its summands are products of Schur values, one for each pair of nonnegative integers. Chapter 9 gives the compact character interpretation of Schur values at unitary eigenvalues. The same polynomials occur in the nonarchimedean spherical calculation, where the variables are local parameters and the sum is used at $X=q^{-s}$. [The compact trace in Chapter 9](09-gt-weyl-character.md#from-the-model-to-the-actual-compact-type) · [Lean declaration map](../sources/cauchy-convergence-source-map.md)

The formal Cauchy identity identifies each homogeneous coefficient separately. Evaluating at a complex number requires control of the entire family of partition terms, including terms that cancel inside one degree. We will bound each partition term by its value with all letters replaced by $1$, multiplied by a geometric factor. The formal identity, evaluated on all-one alphabets one degree at a time, counts the total budget in that degree. [Formal Cauchy identity and Jacobi–Trudi](13-frobenius-characteristic.md#4-cauchys-identity-and-the-complete-and-elementary-bases)

## Examples to keep in mind

For the rank-one alphabets $(a)$ and $(b)$, the only contributing shapes are rows. A row of length $d$ has a unique filling in a one-letter alphabet, so its summand is $(abX)^d$. The disk $|abX|<1$ is the disk of convergence of the geometric series. Its rational function can have finite values outside that disk.

For $x=(1,1,1)$ and $y=(1,1)$, the degree-two shapes are $(2)$ and $(1,1)$. A weakly increasing row has $6$ fillings on three letters and $3$ on two. A strictly increasing column has $3$ and $1$. The degree-two coefficient is $6\cdot3+3\cdot1=21$, as in $(1-X)^{-6}$. With complex phases the individual Schur values can cancel. The two fillings of a one-box diagram on letters $(1,-1)$ already give zero. Counting both fillings gives the bound that survives all phase choices.

## Definitions

A partition $\lambda$ is a finite weakly decreasing sequence of positive integers, including the empty sequence. Its length $\ell(\lambda)$ counts its nonzero parts and its size $|\lambda|$ is the sum of those parts. Appending zero parts represents the same diagram. For an alphabet $z=(z_1,\ldots,z_r)$, let $\mathcal T_r(\lambda)$ be the fillings by labels $1,\ldots,r$ that weakly increase along rows and strictly increase down columns. Write $w_i(T)$ for the number of entries equal to $i$. We use the semistandard polynomial
$$
s_\lambda(z)=\sum_{T\in\mathcal T_r(\lambda)}\prod_{i=1}^r z_i^{w_i(T)},
\qquad D_r(\lambda)=s_\lambda(1^r)=\#\mathcal T_r(\lambda).
$$

All monomials have degree $|\lambda|$. A first column taller than $r$ forces $s_\lambda(z)=0$. The empty diagram contributes $1$, including for an empty alphabet. This weight expansion is the one used in the compact character companion. [Chapter 9 weighted basis](09-gt-weyl-character.md#finite-interlacing-and-the-weighted-basis) · [Published tableau convention](../sources/SOURCES.md#ch13-cauchy-convergence-sources)

For two alphabets of lengths $r$ and $s$, put $k=\min(r,s)$, $L=rs$, and
$$
F_\lambda(x,y;X)=s_\lambda(x)s_\lambda(y)X^{|\lambda|},
\qquad
P_{r,s}=\{\lambda:\ell(\lambda)\le k\}.
$$

An unordered sum of the $F_\lambda$ is a limit of sums over finite subsets of $P_{r,s}$ directed by inclusion. This is the meaning of `HasSum` here. Uniform absolute convergence on a parameter set follows when the sum of the suprema of the absolute values of the terms is finite. In that case the finite-subset tails are bounded by the same majorant, independently of the chosen parameters.

## Lemma 1. The budget in one degree

**[Expository]** If $L\ge1$, the total number of pairs of semistandard tableaux of common shape and size $d$, with the first tableau on $r$ labels and the second on $s$, is
$$
\sum_{\substack{\lambda\in P_{r,s}\\|\lambda|=d}}
D_r(\lambda)D_s(\lambda)=C_L(d),
\qquad C_L(d)=\binom{d+L-1}{L-1}.
$$

**Proof.** Use the already established formal Cauchy identity, inserting the formal variable $t$ by scaling the first alphabet by $t$. Homogeneity converts its left side to the size-graded sum. Each degree has only finitely many partitions, so we may set every letter in the remaining coefficient polynomials equal to $1$. The right side becomes the formal product of $L$ copies of $\sum_{h\ge0}t^h$. Its degree-$d$ coefficient counts $L$ nonnegative integers with sum $d$. Inserting $L-1$ separators among $d$ indistinguishable marks gives the binomial coefficient. This only evaluates a finite coefficient. [Formal Cauchy identity, Theorem 8](13-frobenius-characteristic.md#4-cauchys-identity-and-the-complete-and-elementary-bases)

## Theorem 2. Uniform absolute convergence and the product

**[Expository]** Let $R,S\ge0$, let $x,y$ be finite complex alphabets with $|x_i|\le R$ and $|y_j|\le S$, and suppose $|X|RS<1$. Then
$$
\sum_{\lambda\in P_{r,s}} F_\lambda(x,y;X)
=\prod_{i=1}^r\prod_{j=1}^s(1-x_i y_j X)^{-1}
$$
as an absolutely convergent unordered sum. For fixed bounds $R,S$, it converges uniformly absolutely for all such alphabets and all $|X|\le \rho$ with $u=\rho RS<1$. If $L\ge1$, for any $u<v<1$ and any integer $N\ge0$,
$$
\sum_{|\lambda|>N}
\sup_{\substack{|x_i|\le R,\ |y_j|\le S\\ |X|\le\rho}}
|F_\lambda(x,y;X)|
\le \sum_{d>N} C_L(d)u^d
\le \frac{(u/v)^{N+1}}{(1-v)^L}.
$$

**Proof.** If either alphabet is empty, only the empty shape survives and both sides are $1$. If either bound is zero, that alphabet consists entirely of zeros and positive-degree summands vanish. In the remaining cases, the monomial of a tableau of size $d$ has modulus at most $R^d$ for the first alphabet, and at most $S^d$ for the second. The triangle inequality therefore bounds the supremum for each shape by $D_r(\lambda)D_s(\lambda)u^d$. This estimate controls individual summands before grouping by degree. Sum these estimates using Lemma 1.

To sum the majorant, the finite product of $L$ real geometric series at $v$ gives $\sum_{d\ge0}C_L(d)v^d=(1-v)^{-L}$. One direct justification is to expand the products of partial geometric sums. The nonnegative terms increase to the sum over all $L$-tuples of nonnegative integers. Total-degree truncations and box truncations are cofinal among those tuples. For $d>N$, we have $u^d\le (u/v)^{N+1}v^d$. This proves the tail bound and, in particular, uniform absolute convergence.

The sum over shapes of size at most $N$ has a limit by completeness of $\mathbb C$ and the tail bound. Every finite set containing all those shapes differs from that degree truncation by terms of total modulus bounded by the same tail. The difference of the finite-set sum from the limiting degree sum is bounded by twice the tail, which proves the unordered limit.

To identify the limit, apply Theorem 8 of the formal companion degree by degree, now evaluating the coefficient polynomials at the given $x,y$. For degree $d$ the equality is
$$
\sum_{\substack{\lambda\in P_{r,s}\\|\lambda|=d}}
s_\lambda(x)s_\lambda(y)
=\sum_{\substack{h_{ij}\ge0\\ \sum_{i,j}h_{ij}=d}}
\prod_{i,j}(x_i y_j)^{h_{ij}}.
$$

Multiply this finite equation by $X^d$. On the right, the tuple indexed by $(h_{ij})$ has modulus at most $u^{\sum h_{ij}}$ on the same parameter set. Thus this family has the same summable majorant and degree tail. The finite sums over boxes $0\le h_{ij}\le M$ factor into finite geometric sums. Each tends to $(1-x_i y_jX)^{-1}$ in its slot because $|x_i y_jX|<1$. All denominators are nonzero. Boxes and degree truncations contain any fixed finite set eventually, so their limits agree. This proves the product and the asserted convergence. $\square$

**Radius.** For $R,S>0$ the supplied disk for these bounds is $|X|<1/(RS)$. If both alphabets are nonempty, taking their actual maximum moduli gives the largest disk obtained by choosing these bounds. When both maxima are positive this is also the radius of the degree-grouped Taylor series: there is a pair attaining their product, and its inverse gives a nearest pole. The numerator of the product is $1$, so no pole cancels. The uniform assertion for fixed bounds is sharp by taking every letter equal to its positive bound. A zero bound or an empty alphabet in the theorem gives the constant case.

## Corollary 3. The three-by-two character sum

Take $x\in\mathbb C^3$ and $y\in\mathbb C^2$ with all five moduli equal to $1$. A partition of length at most two is a pair $a\ge b\ge0$. There is a bijection
$$
(m,n)\longmapsto (a,b)=(m+n,n),
\qquad (a,b)\longmapsto (a-b,b).
$$
Indeed $a-b$ is nonnegative and either composite recovers its input. The size of the diagram is $a+b=m+2n$. The two-entry label $(m+n,n)$ stays unchanged for the two-letter alphabet. On the three-letter side it is represented by $(m+n,n,0)$, so only the three-letter label acquires a zero part. Consequently for $|X|<1$ we have
$$
\sum_{(m,n)\in\mathbb N^2}
s_{(m+n,n,0)}(x)s_{(m+n,n)}(y)X^{m+2n}
=\prod_{i=1}^{3}\prod_{j=1}^{2}(1-x_i y_jX)^{-1}.
$$

The sum remains uniformly absolutely convergent on every disk $|X|\le\rho<1$, uniformly over the five phases. The same proof works for moduli at most $1$. The archive's named unitary wrapper takes moduli equal to $1$ and selects the `HasSum` half of its general theorem. For unitary matrices with spectra $x$ and $y$, the factors in each summand are the compact polynomial characters with those highest weights. Their use at eigenvalues with multiplicity is legitimate because each weight sum is polynomial. For instance the identity matrices, with every eigenvalue repeated in its block, give the dimension example below. [Compact character interpretation](09-gt-weyl-character.md#from-the-model-to-the-actual-compact-type) · [Lean specialization](../sources/cauchy-convergence-source-map.md#three-by-two-specialization-and-consumers)

## Two hand calculations

For a two-row shape $(a,b)$, the inherited two-row Jacobi–Trudi formula is $s_{(a,b)}=h_a h_b-h_{a+1}h_{b-1}$ with $h_0=1$, $h_{-1}=0$, and $h_j$ the sum of weak row weights. On two letters each height-two column is forced to have entries $1,2$. The remaining $a-b$ top boxes form a weak row on those two letters. Thus $s_{(a,b)}(y)=(y_1 y_2)^b h_{a-b}(y)$. These two rules compute every shape in the following tables. [Jacobi–Trudi, Lemma 9](13-frobenius-characteristic.md#4-cauchys-identity-and-the-complete-and-elementary-bases)

### Identity spectra and dimensions

Use $x=(1,1,1)$ and $y=(1,1)$. By weak-row counting $h_j(x)=\binom{j+2}{2}$ for $j\ge0$, and the two-letter character at the identity has dimension $a-b+1$. The row values at $x$ through degree four are $1,3,6,10,15$. The two-row values are $3^2-6=3$ for $(1,1)$, $6\cdot3-10=8$ for $(2,1)$, $10\cdot3-15=15$ for $(3,1)$ and $6^2-10\cdot3=6$ for $(2,2)$.

| Degree | Shapes in order | Products of dimensions | Total |
|---|---|---|---|
| $0$ | $\varnothing$ | $1$ | $1$ |
| $1$ | $(1)$ | $3\cdot2$ | $6$ |
| $2$ | $(2),(1,1)$ | $6\cdot3,\ 3\cdot1$ | $21$ |
| $3$ | $(3),(2,1)$ | $10\cdot4,\ 8\cdot2$ | $56$ |
| $4$ | $(4),(3,1),(2,2)$ | $15\cdot5,\ 15\cdot3,\ 6\cdot1$ | $126$ |

The six factors are all $(1-X)^{-1}$. Independently their first five coefficients are $\binom{5}{5},\binom{6}{5},\binom{7}{5},\binom{8}{5},\binom{9}{5}$ by distributing the degree over the six factors.

### Nonreal phases

Use $x=(1,1,-1)$ and $y=(1,i)$ where $i^2=-1$. The complete row generating functions in a formal variable $t$ are
$$
\prod_j(1-x_jt)^{-1}=(1-t)^{-1}(1-t^2)^{-1},
\qquad
h_d(y)=\sum_{k=0}^d i^k.
$$

The row values are $1,1,2,2,3$ on $x$ and $1,1+i,i,0,1$ on $y$. The two-row values on $x$ for $(1,1),(2,1),(3,1),(2,2)$ are respectively $1-2=-1$, $2\cdot1-2=0$, $2\cdot1-3=-1$, and $2^2-2\cdot1=2$. On $y$ these shapes have values $i$, $i(1+i)$, $i^2=-1$, and $i^2=-1$, from the forced columns.

| Degree | Shapes in order | Products of values | Total |
|---|---|---|---|
| $0$ | $\varnothing$ | $1$ | $1$ |
| $1$ | $(1)$ | $1+i$ | $1+i$ |
| $2$ | $(2),(1,1)$ | $2i,\ -i$ | $i$ |
| $3$ | $(3),(2,1)$ | $0,\ 0$ | $0$ |
| $4$ | $(4),(3,1),(2,2)$ | $3,\ 1,\ -2$ | $2$ |

The six factors split into the three weights $(1,1,-1)$ and the three weights $(i,i,-i)$. If $H(X)=(1-X)^{-1}(1-X^2)^{-1}$, the product is $H(X)H(iX)$. From the coefficients $1,1,2,2,3$ of $H$, the convolution in degrees one through four is
$$
\begin{aligned}
&1+i,\\
&2+i-2=i,\\
&2+2i-2-2i=0,\\
&3+2i-4-2i+3=2.
\end{aligned}
$$

For both examples take $\rho=1/4$ and $v=1/2$. After retaining degrees up to $N$, the sum of the absolute values of all omitted partition terms is at most $64\,2^{-(N+1)}$ uniformly on the disk. At $N=4$ the sum of the majorant at $1/4$ gives the sharper bound $(4/3)^6-(1+6/4+21/16+56/64+126/256)=40961/93312$. The first example attains that latter bound at $X=1/4$. The same bounds apply to the errors in the two product expansions.

## Remarks on the hypotheses and the archive

**Boundary failure.** With all letters $1$ and $X=-1$ the six-factor rational function is $1/64$. Already the individual shape $(d)$ has modulus $\binom{d+2}{2}(d+1)$, which grows with $d$. For an unordered sum to converge, singleton terms along distinct indices must tend to zero: adjoining one new index to a sufficiently large finite set changes its sum by at most twice the Cauchy tolerance. Hence the character family fails to converge at this boundary point even though the product is finite.

**Failure when a modulus bound is dropped.** Take $x=(2,2,2)$, $y=(1,1)$ and $X=-3/4$. The product is $(1-2X)^{-6}=(2/5)^6$, but along the row shapes the norms are $\binom{d+2}{2}(d+1)(3/2)^d$. This example keeps $|X|<1$ while violating the correct condition with $R=2$ and $S=1$, namely $|X|<1/2$.

**The source range.** In A2, `PositivityTheory.RgJS.Cauchy` orders the ranks by $s\le r$, takes nonzero complex entries encoded as `ℂˣ`, requires $|x_i|\le A$, $|y_j|\le B$ and $|X|AB<1$, and returns summability of the norms together with `HasSum`. The displayed condition is $|X|AB<1$ even when a rank is zero and the corresponding pointwise bound is vacuous. In the producer, a sufficiently small $\delta>0$ replaces both bounds by $\max(A,\delta)$ and $\max(B,\delta)$ so that the strict product inequality still holds. The textbook proof also allows zero complex entries, using polynomial evaluation. [Lean, read] [Exact statement and assembly](../sources/cauchy-convergence-source-map.md#general-statement-and-assembly)

**How A2 pays for convergence.** Its majorant comes from expanding the Jacobi–Trudi determinant and bounding entries by polynomials in their indices times geometric factors. A finite matrix identity and convergence of complete homogeneous series give the product for distinct second-alphabet entries. The proof then opens a little room in the bound for that alphabet and perturbs each entry by a different exponential scale. The same summable determinant majorant controls the perturbed and limiting series, so dominated convergence restores coincident entries. The polynomial argument in this chapter obtains the common majorant from the nonnegative weight expansion and the previously proved coefficient identity. [Lean, read] [Determinant bounds and the limit at coincident entries](../sources/cauchy-convergence-source-map.md#estimates-finite-determinants-and-limits)

**Use at a local factor.** The archive's direct consumer uses $X=q^{-s}$ with $\operatorname{Re}s>0$ and $q$ the residue cardinality. Its three entries are $(z,1,z^{-1})$ with $|z|=1$. It uses the three-by-two theorem once at the given alphabets and once at their componentwise inverses. P16 supplies the literature-layer setting for the companion, and the Chapter 9 trace argument supplies the compact interpretation. The cited local proof reading records the exact consumer and verification scope. [Lean, read] [Source map](../sources/cauchy-convergence-source-map.md#three-by-two-specialization-and-consumers) · [Chapter 13](13-greens-theorem-and-the-literature-layer.md)
