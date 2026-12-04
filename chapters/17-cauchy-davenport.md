# Chapter 17 companion. Sumsets in a prime cyclic group

**[Expository]** This companion to P13 gives a complete classical proof of the Cauchy–Davenport theorem. The pinned Mathlib theorem has the same conclusion and uses e-transforms. Here we use the polynomial method and prove the coefficient identity by interpolation. [Sources and declaration map](../sources/SOURCES.md#ch17-cauchy-davenport-sources)

## Motivation

If one chooses an element of each of two sets of residues and adds them, how many different sums must appear? In a cyclic group of prime order, each additional choice in either set raises the guaranteed size by one until the lower bound reaches the group order. Chapter 17 asks a different question about the same kind of additive data. It seeks a large set whose triples avoid specified relations between their differences. A sumset counts distinct outcomes of a two-input operation. A relation-free condition controls which coincidences can occur between expressions involving specified elements. [Chapter 17 motivation and host conditions](17-behrends-sphere-lemma-and-host-geometry.md#171-motivation)

## Two sumsets modulo seven

Each entry adds the row label to the column label, with the result reduced modulo $7$. Collect distinct entries to read off the sumset.

Take $A=\{0,5,6\}$ and $B=\{0,1,2\}$.

| $a+b$ | $b=0$ | $b=1$ | $b=2$ |
|---|---:|---:|---:|
| $a=0$ | 0 | 1 | 2 |
| $a=5$ | 5 | 6 | 0 |
| $a=6$ | 6 | 0 | 1 |

Thus $A+B=\{0,1,2,5,6\}$ has size $5$, exactly $3+3-1$.

Now take $A=B=\{0,1,3\}$.

| $a+b$ | $b=0$ | $b=1$ | $b=3$ |
|---|---:|---:|---:|
| $a=0$ | 0 | 1 | 3 |
| $a=1$ | 1 | 2 | 4 |
| $a=3$ | 3 | 4 | 6 |

Here $A+B=\{0,1,2,3,4,6\}$ has size $6$, strictly above the same lower bound $5$.

## Definitions

For subsets $A,B$ of an abelian group $G$, their **sumset** is
$$
A+B=\{a+b : a\in A,\ b\in B\}.
$$
The sumset is empty if either input is empty. For a prime $p$, $\mathbb F_p=\mathbb Z/p\mathbb Z$ has $p$ elements, and its additive group is cyclic with generator $1$. Every nonzero residue has a multiplicative inverse, by Bézout's identity applied to a representative and $p$.

For a polynomial in two variables, the total-degree bound $d$ means that each monomial $X^iY^j$ with a nonzero coefficient has $i+j\le d$. We write $[X^iY^j]P$ for the corresponding coefficient.

## Lemma. The highest coefficient detected by a grid

Let $K$ be a field, and let $U,V\subseteq K$ have sizes $r+1$ and $s+1$, respectively, with $r,s\ge 0$. For a nonempty finite subset $S\subseteq K$ and $a\in S$, put
$$
D_S(a)=\prod_{a'\in S\setminus\{a\}}(a-a').
$$
All factors are nonzero, with the empty product equal to $1$. If $P\in K[X,Y]$ has total degree at most $r+s$, then
$$
[X^rY^s]P
=
\sum_{a\in U}\sum_{b\in V}
\frac{P(a,b)}{D_U(a)D_V(b)}.
$$
In particular, a polynomial of this degree that vanishes on the grid $U\times V$ has $[X^rY^s]P=0$.

**Proof.** For $S$ of size $t+1$, the univariate polynomial
$$
L_a(T)=\frac{\prod_{a'\in S\setminus\{a\}}(T-a')}{D_S(a)}
$$
takes value $1$ at $a$ and $0$ at every other point of $S$. For $0\le k\le t$, the difference between $T^k$ and $\sum_{a\in S}a^k L_a(T)$ has degree at most $t$ and vanishes at all $t+1$ nodes. It is zero. Indeed, each distinct root gives a linear factor by polynomial division, and after removing one such factor the quotient still vanishes at every other root. A nonzero polynomial of degree at most $t$ can therefore have at most $t$ distinct roots.

Taking the coefficient of $T^t$ in this interpolation identity gives
$$
\sum_{a\in S}\frac{a^k}{D_S(a)}
=
\begin{cases}
0 & (0\le k<t),\\
1 & (k=t).
\end{cases}
$$
At $k=0$ the power denotes the constant polynomial $1$, including at the node $0$.

Both sides of the grid identity are linear in $P$. For $X^iY^j$ the double sum factors into the weighted sum of $a^i$ over $U$ and that of $b^j$ over $V$. If $(i,j)=(r,s)$ both factors are $1$. Otherwise $i+j\le r+s$ implies $i<r$ or $j<s$, so the corresponding factor is zero. This covers exponents exceeding one of the two coordinate bounds, since then the other exponent must fall below its bound. The double sum therefore selects exactly the desired coefficient. $\square$

## Theorem. Cauchy–Davenport

Let $p$ be prime and let $A,B\subseteq\mathbb F_p$ be nonempty. Then
$$
|A+B|\ge\min\bigl(p,\ |A|+|B|-1\bigr).
$$

**Proof.** Write $m=|A|$ and $n=|B|$.

**When $m+n>p$.** Fix any $t\in\mathbb F_p$. The set $t-B=\{t-b:b\in B\}$ has $n$ elements because $b\mapsto t-b$ is injective. Counting the union inside the $p$ residues gives
$$
|A\cap(t-B)|=m+n-|A\cup(t-B)|\ge m+n-p>0.
$$
An element $a$ of the intersection satisfies $a=t-b$ for some $b\in B$, so $t=a+b$. Thus $A+B=\mathbb F_p$. This count also settles the first forced saturation point $m+n=p+1$.

**When $m+n-2<p$.** Set $r=m-1$, $s=n-1$ and $d=r+s=m+n-2$. If $d=0$, both sets are singletons and their sumset has size $1$. For $d>0$, suppose $|A+B|\le d$. Enlarge $A+B$ to a set $C\subseteq\mathbb F_p$ of exactly $d$ elements by taking $d-|A+B|$ distinct elements of its complement. There are $p-|A+B|$ available. Define
$$
P(X,Y)=\prod_{c\in C}(X+Y-c).
$$
For each $(a,b)\in A\times B$, the factor indexed by $c=a+b$ is zero. The grid identity therefore gives $[X^rY^s]P=0$.

On the other hand, picking the degree-one part of every factor gives the entire degree-$d$ part $(X+Y)^d$. Picking any constant part lowers the total degree. Consequently
$$
[X^rY^s]P=\binom{d}{r}=\frac{d!}{r!s!}\quad\text{in }\mathbb F_p.
$$
Since $0\le r,s\le d<p$, the residues of all factors of the three factorials are nonzero. Their quotient is nonzero, a contradiction. Hence $|A+B|\ge d+1=m+n-1$. At the overlap $m+n=p+1$, this independently gives $d+1=p$. $\square$

## Corollary. Iteration over a finite family

Let $A_1,\ldots,A_k$ be a finite list of subsets of $\mathbb F_p$, with repetitions allowed. The iterated sumset consists of the sums obtained by choosing one element from each set. With $k=0$ it is $\{0\}$, since the empty choice has sum zero. If some $A_i$ is empty, the iterated sumset is empty. In all other cases,
$$
|A_1+\cdots+A_k|\ge
\min\left(p,\ 1+\sum_{i=1}^k (|A_i|-1)\right).
$$
The order of the summands is immaterial, so the statement also applies to a finite multiset of subsets.

**Proof.** Put $S_0=\{0\}$ and $S_j=S_{j-1}+A_j$. When all the $A_i$ are nonempty, each $S_j$ is nonempty. Set $d_j=|A_j|-1\ge 0$ and $M_j=1+\sum_{i=1}^j d_i$. The base case is $|S_0|=\min(p,M_0)=1$. By the theorem,
$$
|S_j|\ge\min(p,|S_{j-1}|+d_j)\ge
\min(p,\min(p,M_{j-1})+d_j)=\min(p,M_j).
$$
For the last equality, if $M_{j-1}\ge p$ then both sides are $p$, and otherwise the inner minimum is $M_{j-1}$. At $M_j=p$ or higher the bound forces the whole field. Once any partial sumset is the whole field, adding a further nonempty set preserves it because a single translate of the whole field already covers it. An empty summand gives the empty set by definition even after saturation. $\square$

For example, six copies of $\{0,1\}$ in $\mathbb F_7$ give the residues $0,1,2,3,4,5,6$ by the number of $1$'s chosen. The sixth copy reaches the boundary exactly. A seventh copy leaves the whole field, while appending the empty set gives the empty sumset.

## Remarks

**The subgroup obstruction.** In $\mathbb Z/8\mathbb Z$ let $H=\{0,2,4,6\}$, the proper subgroup of even residues. Its sum table has rows
$$
(0,2,4,6),\quad (2,4,6,0),\quad
(4,6,0,2),\quad (6,0,2,4).
$$
Thus $H+H=H$, of size $4$, while the proposed bound with modulus $8$ would give $\min(8,4+4-1)=7$. In a general finite abelian group the stabilizer of a sumset $S=A+B$ is the subgroup of elements $h$ with $S+h=S$. The sumset is a union of whole cosets of its stabilizer, since for every $x\in S$ its entire stabilizer coset stays in $S$. Here the stabilizer is precisely $H$, and translations by its elements produce no growth. A general growth bound must account for this periodicity, the role of the stabilizer in Kneser's theorem. In prime cyclic order the only subgroups are $\{0\}$ and the whole group. For a nonempty sumset, the latter stabilizer occurs exactly at saturation. [Kneser’s theorem and proof in finite abelian groups](17-kneser.md)

**Classical attribution.** Augustin-Louis Cauchy published the result in 1813. Harold Davenport independently proved it in 1935 and credited Cauchy's priority in his 1947 historical note. The present product-polynomial argument follows the modern polynomial method as used by Noga Alon. The weighted interpolation identity is the two-variable instance of the coefficient formula treated by Uwe Schauz. [Bibliographic records](../sources/SOURCES.md#ch17-cauchy-davenport-sources)

**Return to Behrend's construction.** The P13 host needs a large set $T$ of integer representatives with the bounded-ratio property `NoRel T L`. For three distinct members $s_1,s_2,s_3$, that condition forbids $j(s_2-s_1)=i(s_3-s_1)$ when the two distinct integer coefficients have nonzero absolute values at most $L$. The host proof obtains this condition from the sphere construction and transports it to windows in $\mathbb Z/n\mathbb Z$ with the range constraint $4Ls<n$ for $s\in T$. Cauchy–Davenport supplies a background comparison about sumset cardinality in prime order. The actual host chain uses Behrend's sphere-size bound and the bounded-relation condition. [Existing sphere and relation-free construction](17-behrends-sphere-lemma-and-host-geometry.md#1731-mathlibs-behrend-box-sphere-and-base-b-map-mathlibcombinatoricsadditiveapthreebehrendlean--generalbfactsecondlastimportslean) · [Pinned host calls](../sources/SOURCES.md#ch17-cauchy-davenport-sources)
