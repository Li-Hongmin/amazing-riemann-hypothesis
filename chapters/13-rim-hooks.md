# Rim hooks and the Murnaghan–Nakayama rule

A permutation with a long cycle presents a choice. We can compute a trace in a Specht module, or we can remove a small part of its Young diagram and ask for a character of a smaller symmetric group. The Murnaghan–Nakayama rule makes the second method possible. The sign of a removal comes from the number of rows the removed cells occupy.

For example, start with two rows of length two. To evaluate the character of shape $(2,2)$ at a three-cycle in $S_4$, remove three cells and leave a one-cell Young diagram in the upper left. The three removed cells form an L spanning two rows. The rule assigns this deletion a minus sign, and the character of the remaining one-letter permutation is $1$. The answer is $-1$. We will see the minus sign arise from exchanging two columns of a determinant.

This is a finite-group companion to [Chapter 13](13-greens-theorem-and-the-literature-layer.md). We use the Hall pairing, the Schur image under Frobenius characteristic, and the Cauchy and Jacobi–Trudi identities from the [preceding Frobenius companion](13-frobenius-characteristic.md). The determinant proof below is a classical argument in modern notation [Expository]. Nakayama derives the equivalent hook recurrence by lowering a shifted exponent and straightening the coefficient [Paper]. Mendes describes the classical finite alternant approach and the Hall conversion on pp. 132–134 [Paper]. [Nakayama, Part I, §9, pp. 182–184](https://www.jstage.jst.go.jp/article/jjm1924/17/0/17_0_165/_pdf#page=18) · [Mendes, pp. 132–134](https://ajc.maths.uq.edu.au/pdf/73/ajc_v73_p132.pdf)

## 1. Border strips and their row intervals

A partition $\lambda=(\lambda_1,\lambda_2,\ldots)$ is a weakly decreasing sequence of nonnegative integers, eventually zero. Its size is $|\lambda|=\sum_i\lambda_i$ and its length $\ell(\lambda)$ counts the positive parts. Draw row $i$ from columns $1$ through $\lambda_i$, indexing rows downward. If $\mu_i\le\lambda_i$ for every $i$, write $\mu\subseteq\lambda$. The cells of $\lambda/\mu$ in row $i$ form the interval of integers
$$
I_i=[\mu_i+1,\lambda_i],
$$
empty when $\lambda_i=\mu_i$. A **border strip**, also called a **rim hook** or a **ribbon**, is a nonempty skew diagram connected by shared edges and containing no $2\times 2$ square. Its height $\operatorname{ht}(\lambda/\mu)$ is the number of occupied rows minus one. For example, $(3,1)/(1)$ has three cells, but the bottom cell has no shared edge with the top row of the skew shape. The connected diagram $(2,2)/\varnothing$ has four cells and contains a $2\times 2$ square. [Pfannerer, pp. 2–4](https://www.mat.univie.ac.at/~slc/wpapers/FPSAC2021/37Pfannerer.pdf#page=2)

**Lemma 1 (row test) [Expository].** A nonempty skew diagram is a border strip if and only if its occupied rows form an interval $k,\ldots,j$ and
$$
\lambda_{i+1}=\mu_i+1\qquad (k\le i<j).
$$
In this case its height is $j-k$.

**Proof.** A path between different rows crosses every intervening row boundary, so there can be no empty row in between. Each nonempty row is itself connected. Across the boundary between two consecutive occupied rows, vertical edges occur exactly in the intersection $I_i\cap I_{i+1}$. Since both partitions decrease weakly, this intersection consists of the integers from $\mu_i+1$ to $\lambda_{i+1}$. An empty intersection disconnects the shape across that boundary. An intersection of length at least two contains two consecutive columns, giving a $2\times2$ square there. An intersection of exactly one column supplies a vertical edge and precludes such a square at that boundary. These tests cover every possible square and every connection between rows. The height follows from the occupied interval. $\square$

## 2. A power sum shifts one exponent

Work first in $N\ge1$ variables $x=(x_1,\ldots,x_N)$. Pad a partition $\mu$ of length at most $N$ with zeros and set
$$
b_i(\mu)=\mu_i+N-i,\qquad
A_b(x)=\det(x_i^{b_j})_{1\le i,j\le N},\qquad
\Delta(x)=A_{(N-1,\ldots,0)}(x).
$$
The $b_i$ are sometimes called beta numbers. They are strictly decreasing and nonnegative. Conversely any strictly decreasing nonnegative list of length $N$ has $b_i\ge N-i$. Subtracting that staircase gives a nonnegative weakly decreasing list. The Schur polynomial is $s_\mu(x)=A_{b(\mu)}(x)/\Delta(x)$ and $p_r(x)=\sum_i x_i^r$.

**Lemma 2 (shift and sort) [Expository].** Fix an integer $r\ge1$. Replace one $b_j(\mu)$ by $b_j(\mu)+r$. If that integer is already present, the resulting alternant is zero. Otherwise sort the list into decreasing order and subtract the staircase. The resulting partitions are exactly the $\lambda$ with $\ell(\lambda)\le N$ such that $\lambda/\mu$ is an $r$-cell border strip. Each such $\lambda$ occurs once. The sign of the column permutation is $(-1)^{\operatorname{ht}(\lambda/\mu)}$.

**Proof.** A repeated exponent gives equal columns. With no collision let $k\le j$ be the new position of $b_j+r$. After moving column $j$ to position $k$, subtract the staircase from the sorted list. Outside rows $k,\ldots,j$ the parts are unchanged. At the insertion row and the shifted rows they are
$$
\lambda_k=\mu_j+r-(j-k),\qquad
\lambda_i=\mu_{i-1}+1\quad(k<i\le j).
$$
The new entry at position $k$ exceeds the old $b_k$ when $k<j$, by strict sorting. For $k=j$ the old entry increased by $r>0$. Thus $\lambda_k>\mu_k$. For $i>k$ in the displayed range, $\mu_{i-1}+1>\mu_i$. Consequently $\lambda\supseteq\mu$ with exactly rows $k,\ldots,j$ occupied in the difference. The size increases by $r$ because the sum of the exponents increases by $r$ and the staircase is fixed. The row equations satisfy Lemma 1, and moving the column through $j-k$ adjacent exchanges gives its stated sign.

Conversely, let $\lambda/\mu$ be an $r$-cell border strip in rows $k,\ldots,j$. Lemma 1 gives $b_i(\lambda)=b_{i-1}(\mu)$ for $k<i\le j$, and all entries outside these rows agree. The increase in the sum is $r$, so $b_k(\lambda)=b_j(\mu)+r$. Strict decrease forbids a collision. This recovers the precise exponent to shift because the bottom occupied row $j$ is determined by the strip. $\square$

**Theorem 3 (multiplication by a power sum) [Expository].** In the stable symmetric-function ring over $\mathbb Q$,
$$
p_r s_\mu=\sum_{\substack{\lambda\supseteq\mu\\
\lambda/\mu\text{ a border strip of size }r}}
(-1)^{\operatorname{ht}(\lambda/\mu)}s_\lambda .
$$
In $N$ variables the same identity holds, with $s_\lambda(x)=0$ if $\ell(\lambda)>N$.

**Proof.** For any exponent list $b$, the determinant expansion gives
$$
p_r A_b=\sum_{j=1}^N A_{b+r e_j},
$$
where $e_j$ is the $j$th unit vector. Indeed a monomial of the determinant assigns one distinct variable to each column. Multiplying it by $x_i^r$ adds $r$ to the exponent in the unique column assigned to $x_i$. As $i$ ranges over the variables, once for each determinant term, this pairs the products with precisely the terms on the right and preserves the original permutation sign. Apply Lemma 2 and cancel the nonzero polynomial $\Delta(x)$. This proves the finite formula if $\ell(\mu)\le N$. If $\ell(\mu)>N$, every containing partition also has length greater than $N$, so both sides are zero. At rank zero all terms have positive degree and are zero, with $s_\varnothing=1$. For the stable formula choose $N\ge|\mu|+r$, where all the partitions fit and specialization is injective in this degree by the preceding companion's Lemma 2. [Stable basis and specialization](13-frobenius-characteristic.md#1-cycles-centralizers-and-the-scalar-products) $\square$

To remove a strip of size $r$ from $\lambda$, reverse the move on $b(\lambda)$. For each $b_i$, test $c=b_i-r$. A negative target cannot occur in a rank-$N$ list. An occupied target repeats an exponent and gives zero. Otherwise sort, subtract the staircase, and use height equal to the number of old entries strictly between $c$ and $b_i$. The inverse in Lemma 2 proves that every legal removal occurs once. The rank may be increased without changing the answers, because the row definition of a legal removal is independent of padding.

## 3. From multiplication to characters

Let $\chi^\lambda$ denote the ordinary irreducible character of $S_{|\lambda|}$ labelled by $\lambda$. For a cycle list $\rho$ write $p_\rho=\prod_{i}p_{\rho_i}$ and let $z_\rho=\prod_{j\ge1}j^{m_j(\rho)}m_j(\rho)!$, where $m_j$ counts occurrences of $j$. The preceding companion proves that the Frobenius characteristic sends $\chi^\lambda$ to $s_\lambda$ and is an isometry. Over $\mathbb Q$ the symmetric Hall pairing has $\langle p_\rho,p_\eta\rangle=\delta_{\rho\eta}z_\rho$ for partitions $\rho,\eta$, and the $s_\lambda$ form an orthonormal basis. Thus the expansion $s_\lambda=\sum_\rho \chi^\lambda(\rho)p_\rho/z_\rho$ gives
$$
\chi^\lambda(\rho)=\langle s_\lambda,p_\rho\rangle,\qquad
p_\rho=\sum_{\lambda\vdash|\rho|}\chi^\lambda(\rho)s_\lambda .
$$
Here $|\rho|$ sums the cycle lengths. The power-sum product and character value depend only on the multiset of lengths. Cauchy's two expansions encode the same Hall pairing, and Lemma 9 of the preceding companion derives Jacobi–Trudi by taking a coefficient in that identity. We use that determinant in the numerical checks below. [Hall pairing, Schur image, Cauchy and Jacobi–Trudi](13-frobenius-characteristic.md)

**Theorem 4 (Murnaghan–Nakayama recurrence) [Expository].** For $r\ge1$ and a list $\rho$ of positive cycle lengths with $r+|\rho|=|\lambda|$,
$$
\chi^\lambda(r,\rho)=
\sum_{\substack{\mu\subseteq\lambda\\
\lambda/\mu\text{ a border strip of size }r}}
(-1)^{\operatorname{ht}(\lambda/\mu)}\chi^\mu(\rho).
$$

**Proof.** Expand $p_\rho$ in the Schur basis by the Hall calculation above and multiply by $p_r$. In each summand apply Theorem 3. By Schur orthogonality the coefficient at $s_\lambda$ on the resulting right side is the indicated sum, and on the left it is $\langle s_\lambda,p_r p_\rho\rangle=\chi^\lambda(r,\rho)$. Thus the $z_\rho$ denominators in the characteristic cancel in the pairing. There is no extra multiplicity for a repeated length, because one factor of the chosen length was selected from a product, with the remaining factors in a fixed list. $\square$

The recursion ends at the empty partition and empty cycle list, with value $1$ since $S_0$ has one element and $p_\varnothing=s_\varnothing=1$. A sum with no legal removal is zero. For a list that starts with an oversized cycle and no possible skew diagram, the same empty-sum convention gives zero in an algorithm, even though such a list is outside the stated degree for a character. With a genuine cycle type each successful step preserves degree matching. Iterating in a fixed order gives one term per chain of partitions, and the term has sign given by the sum of strip heights. The calculation is independent of the order of the cycle lengths because multiplication by the power sums commutes. [Pfannerer, p. 2](https://www.mat.univie.ac.at/~slc/wpapers/FPSAC2021/37Pfannerer.pdf#page=2)

## 4. Two calculations by hand

In the tables, a short string such as $221$ denotes $(2,2,1)$. In a drop column, $b_i\to c:\mu_h$ means drop the indicated entry to $c$, leaving $\mu$ and crossing $h$ entries. A dash means every subtraction gives a negative or occupied target. The order of the entries in each beta list is decreasing, with fixed rank $N=4$ or $5$ throughout each calculation.

### Four letters

The two classes have cycle types $(3,1)$ and $(4)$. In the first, each surviving one-cell partition has value $1$ at the identity of $S_1$. In the second, each surviving empty diagram has value $1$. To check the middle row, $5-3=2$ in the list $(5,4,1,0)$ crosses $4$. Sorting gives $(4,2,1,0)$ and subtracting $(3,2,1,0)$ leaves $(1)$. The other nonnegative target, $4-3=1$, collides. At length four, $5-4=1$ and $4-4=0$ both collide.

| $\lambda$ | $b(\lambda)$ | Drop $3$ | $\chi^\lambda(3,1)$ | Drop $4$ | $\chi^\lambda(4)$ |
| --- | --- | --- | ---: | --- | ---: |
| $4$ | $(7,2,1,0)$ | $7\to4:1_0$ | 1 | $7\to3:\varnothing_0$ | 1 |
| $31$ | $(6,3,1,0)$ | — | 0 | $6\to2:\varnothing_1$ | -1 |
| $22$ | $(5,4,1,0)$ | $5\to2:1_1$ | -1 | — | 0 |
| $211$ | $(5,3,2,0)$ | — | 0 | $5\to1:\varnothing_2$ | 1 |
| $1111$ | $(4,3,2,1)$ | $3\to0:1_2$ | 1 | $4\to0:\varnothing_3$ | -1 |

These two full columns agree with the independent permutation traces from the preceding companion. Trivial and sign give $(1,1)$ and $(1,-1)$. The standard character fixes one letter under a three-cycle and zero under a four-cycle, giving $(0,-1)$ after subtraction of the constant line. Its sign twist gives $(0,1)$. On the three unordered pairings of the four letters a three-cycle fixes none, while a four-cycle fixes the pairing of opposite vertices, giving $(-1,0)$ after subtracting the constant line. As a separate check from Jacobi–Trudi, $s_{22}=h_2^2-h_3h_1$ has coefficient $-1/3$ at $p_3p_1$ and $0$ at $p_4$. Multiplying by $z_{31}=3$ and $z_4=4$ gives the same values. [Degree four from actual permutation actions](13-frobenius-characteristic.md#5-complete-calculations-for-three-and-four-letters)

### Five letters

Use $(3,2)$ to force a second nontrivial removal, and $(4,1)$ to test the fixed-point specialization. The $S_2$ values at its transposition are $+1$ for $(2)$ and $-1$ for $(1,1)$. These also follow by removing a horizontal or vertical domino all the way to $\varnothing$. For instance, from $32$ at the three-cycle, $7\to4$ crosses $5$ and leaves $11$. The contribution is $(-1)(-1)=1$. At the four-cycle, $7\to3$ again crosses $5$ but leaves $1$, so the contribution is $-1$. For comparison, from $311$ the nonnegative targets for the three-cycle are $4,1,0$, all occupied. Its nonnegative targets for the four-cycle are $3,0$, also occupied.

| $\lambda$ | $b(\lambda)$ | Drop $3$ | $\chi^\lambda(3,2)$ | Drop $4$ | $\chi^\lambda(4,1)$ |
| --- | --- | --- | ---: | --- | ---: |
| $5$ | $(9,3,2,1,0)$ | $9\to6:2_0$ | 1 | $9\to5:1_0$ | 1 |
| $41$ | $(8,4,2,1,0)$ | $8\to5:11_0$ | -1 | — | 0 |
| $32$ | $(7,5,2,1,0)$ | $7\to4:11_1$ | 1 | $7\to3:1_1$ | -1 |
| $311$ | $(7,4,3,1,0)$ | — | 0 | — | 0 |
| $221$ | $(6,5,3,1,0)$ | $5\to2:2_1$ | -1 | $6\to2:1_2$ | 1 |
| $2111$ | $(6,4,3,2,0)$ | $4\to1:2_2$ | 1 | — | 0 |
| $11111$ | $(5,4,3,2,1)$ | $3\to0:11_2$ | -1 | $4\to0:1_3$ | -1 |

Removing the two-cycle first shows an actual cancellation in the $311$ row. The list $(7,4,3,1,0)$ permits $7\to5$, leaving $111$ at height zero, and $4\to2$, leaving $3$ at height one. The other targets are occupied or negative. The three-cycle has value $1$ in both of these $S_3$ characters, so the contributions sum to $1-1=0$.

To verify the values independently of the removals, use Jacobi–Trudi from Cauchy. For the first column set every power sum except $p_2,p_3$ to zero. The complete symmetric series is then $\exp(p_2t^2/2+p_3t^3/3)$, giving $h_1=0$ and
$$
h_2=p_2/2,\quad h_3=p_3/3,\quad h_4=p_2^2/8,\quad h_5=p_2p_3/6 .
$$
Thus $h_5$ and $h_2h_3$ both contribute $p_2p_3/6$. For the second column keep only $p_1,p_4$. Then $h_j=p_1^j/j!$ for $j\le3$, $h_4=p_1^4/24+p_4/4$, and $h_5=p_1^5/120+p_4p_1/4$. Only $h_5$ and $h_4h_1$ can supply $p_4p_1$ in these determinants. The following are the exact coefficient calculations. Terms removed by the specialization or unable to supply the indicated monomial have been omitted.

| $\lambda$ | Terms for $p_3p_2$ | Coefficient | Terms for $p_4p_1$ | Coefficient |
| --- | --- | ---: | --- | ---: |
| $5$ | $h_5$ | $1/6$ | $h_5$ | $1/4$ |
| $41$ | $-h_5$ | $-1/6$ | $h_4h_1-h_5$ | $0$ |
| $32$ | $h_3h_2$ | $1/6$ | $-h_4h_1$ | $-1/4$ |
| $311$ | $-h_3h_2+h_5$ | $0$ | $-h_4h_1+h_5$ | $0$ |
| $221$ | $-h_2h_3$ | $-1/6$ | $h_4h_1$ | $1/4$ |
| $2111$ | $2h_2h_3-h_5$ | $1/6$ | $h_4h_1-h_5$ | $0$ |
| $11111$ | $-2h_2h_3+h_5$ | $-1/6$ | $-2h_4h_1+h_5$ | $-1/4$ |

For example, for $221$ the first column of the Jacobi–Trudi matrix is $(h_2,h_1,0)$, and expansion gives $h_2^2h_1-h_2h_3-h_3h_1^2+h_4h_1$. For $2111$ expansion along the first row gives $h_2(h_1^3-2h_1h_2+h_3)-h_3(h_1^2-h_2)+h_4h_1-h_5$. For $11111$, expanding the first row gives the elementary recurrence $e_d=\sum_{j=1}^d(-1)^{j-1}h_j e_{d-j}$. Through $d=5$ this gives $e_5=h_1^5-4h_2h_1^3+3h_2^2h_1+3h_3h_1^2-2h_3h_2-2h_4h_1+h_5$. Multiplying the coefficients by $z_{32}=6$ and $z_{41}=4$ recovers all fourteen character values.

**What fails if a hypothesis is dropped?** If diagonal contact counted as connectivity, the two cells of $(2,1)/(1)$ would contribute an erroneous $-s_{21}$ to $p_2s_1$. With edge adjacency the correct expansion is $s_3-s_{111}$. If the square prohibition were dropped, the connected square $(2,2)/\varnothing$ would contribute $-s_{22}$ to $p_4$ even though $\chi^{22}(4)=0$. For the square, the two nonnegative targets in the first table collide. Finally, setting $N=1$ in $p_2=s_2-s_{11}$ only sees $s_2$ because the specialized $s_{11}$ vanishes. The ordinary sign character of $S_2$ still takes value $-1$ on its transposition. Recovering all characters from a small-rank polynomial would lose exactly such long labels.

## 5. A single cycle with fixed points and the archive

Write $f^\mu$ for the number of standard Young tableaux of shape $\mu$, that is, fillings by $1,\ldots,|\mu|$ strictly increasing across rows and down columns. Applying the recurrence for $r=1$ only removes a corner. Each chain of one-cell additions from the empty shape labels the successive cells by their addition times, and these times increase in rows and columns because each intermediate shape is a Young diagram. Conversely each such filling gives the chain of its initial segments. Together with the empty base case, this proves $\chi^\mu(1^m)=f^\mu$ for $|\mu|=m$. In particular
$$
\chi^\lambda(q,1^m)=
\sum_{\substack{\mu\vdash m,\ \mu\subseteq\lambda\\
\lambda/\mu\text{ a border strip of size }q}}
(-1)^{\operatorname{ht}(\lambda/\mu)} f^\mu,\qquad q\ge1.
$$
The Hall expansion for the cycle list $(q,1^m)$ now gives, for every rank $N$,
$$
p_q(x)p_1(x)^m =
\sum_{\substack{\lambda\vdash q+m\\ \ell(\lambda)\le N}}
 \chi^\lambda(q,1^m)s_\lambda(x).
$$

For example, in rank five the shape $32$ has the same three-cell deletion as in the table, leaving $11$ at height one. With two fixed points its residual character is now $f^{11}=1$, since there is one increasing filling of a column. Its coefficient in $p_3p_1^2$ is therefore $-1$. If the two remaining letters are a transposition instead, the same deletion gives $+1$, as in the table.

**Where the coefficient in A2 comes from [Expository].** Multiply the last equality by $\Delta(x)$ and extract $x^{b(\lambda)}=\prod_i x_i^{b_i(\lambda)}$ for $\ell(\lambda)\le N$. In an alternant with a strictly decreasing exponent list, only the identity term has decreasing exponents, and its coefficient is $1$. Therefore the extracted coefficient equals $\chi^\lambda(q,1^m)$. This also works for any positive cycle list if $p_qp_1^m$ is replaced by the corresponding product $p_\rho$. The finite specialization loses the labels that do not fit, while the coefficient for a fitting label is unchanged. In A2, `symmetricGroupCharacter` is defined by this polynomial coefficient. The comparison with the ordinary character uses the classical Frobenius companion. [Frobenius comparison](13-frobenius-characteristic.md#7-the-archive-comparison)

**The actual expansion [Lean, read].** A2 uses `r` for the number of variables, `q` for the distinguished cycle length and `m` for the exponent of the sum of variables. In `FrobeniusCharacterFormula.full` the cycle list is exactly `q :: List.replicate m 1`, with `1 ≤ q`. The proof expands the homogeneous alternating numerator in the basis indexed by strict exponents, identifies those exponents as a partition plus staircase, then cancels a nonzero Vandermonde. Its finite `schur` uses Jacobi–Trudi and the formal determinant comparison identifies the alternant. For $q=1$ the list is all ones. The consumer's `extraFactor` at $q=0$ is the unit. For $m>0$ that branch uses the case $q=1$ with $m-1$ additional ones, and for $m=0$ it uses the empty partition. A zero cycle length never enters the list.

**The Heights calls [Lean, read].** `extraFactor_expand` passes its Schur sum to `hasDD_block`. Then `hasDD_gmf` uses that result separately in each block after a multinomial expansion, with one length $q_\sigma$ and one count $m_\sigma$ per block. In this notation $r$ is the small-block rank, $a$ is the width of a rectangle $R=(a^r)$, and the direct consumers use the following choices.

| Consumer | Block carrying a positive extra exponent | Character data surviving restriction to the block $\tau$ |
| --- | --- | --- |
| `SameFactorFormula.proof` | The selected block $\tau$, with $q_\tau=k-1$ | The shifted shape $R+\nu=(a+\nu_i)_i$ and list $(k-1,1^{ra+1})$, with $\nu\vdash k$. Other blocks contribute rectangle identity values. |
| `OtherFactorFormula.proof` | A different block $\tau'$, with $q_{\tau'}=k-1$ | The $\tau'$ factor uses the rectangle and $(k-1,1^{ra-(k-1)})$. The $\tau$ factor uses $R+\nu$ at the identity with $ra+k$ ones. The other blocks use the rectangle at the identity. |
| `LinearTermValue.proof` | None, in the one-block case | The shifted shape $R+(1)$ at the identity, with $ra+1$ ones. |

Here $2\le k\le r+a$ in the first two rows, so $k-1\le ra$ for $r,a\ge1$. Their block assignments distinguish the occupied block from the block on which the output is restricted. The three proofs also consume the common all-ones calculation of the fibre degree. The block computation uses products in separate alphabets, so it never needs two nontrivial cycles in one alphabet. In particular the $(3,2)$ example of §4 exercises the general textbook rule beyond this Heights input. [Declaration-level formula dictionary](../sources/rim-hooks-source-map.md)

**A related coefficient proof [Lean, read].** A2 also has a general coefficient-shift identity `Comb.cf_mul_psum`, sorting lemmas, and an arbitrary-positive-list coefficient bound. The general identity uses a sum over single coordinate lowerings and retains signed coefficients. The proof of `CombStripSum` uses absolute values of the lowered all-ones coefficients and injects their word sets into a larger lattice-word set. The next bound applies this with a triangle inequality for arbitrary positive lists. This reaches the bound, while the passage from a signed shift to an exact geometric border strip is the textbook argument in §§1–3 [Expository]. A fixed archive theorem giving that full signed geometric rule and its character interpretation is [Open] in this reading. Declaration-level Main reachability and kernel replay are also [Open]. [Source map and reading boundaries](../sources/rim-hooks-source-map.md)
