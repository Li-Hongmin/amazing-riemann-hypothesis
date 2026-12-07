# Littlewood–Richardson tableaux and Schur multiplicities

**Chapter 13 companion for P16 and P18.** Restrict the Specht module of shape $(3,2,1)$ to the two blocks of three letters in $S_6$. The pair of Specht modules labelled $(2,1)$ occurs twice. The [skew Schur companion](13-skew-schur.md) computes this multiplicity as a Schur coefficient. Here we explain what the two copies count and prove the counting rule for arbitrary partitions. The proof uses a sign-reversing involution on a finite sum. [Outline](../notes/outline.md#lr-tableaux-companion) · [Source map](../sources/lr-tableaux-source-map.md)

## 1. Two copies in three cells

Take away the upper-left diagram of $(2,1)$ from $(3,2,1)$. The remaining cells are at $(1,3),(2,2),(3,1)$. Give them two $1$'s and one $2$. All three arrangements satisfy the row and column inequalities, since the cells share neither rows nor columns. Read from the top cell to the bottom one. The words $112$ and $121$ pass the test that every prefix contains at least as many $1$'s as $2$'s. The word $211$ fails at its first letter. This is the extra test that turns all semistandard fillings into a multiplicity count.

## 2. Shapes, content and the reading word

A partition $\lambda$ is a weakly decreasing sequence of nonnegative integers with finitely many positive terms. Write $\ell(\lambda)$ for the number of positive parts and $|\lambda|$ for their sum. For $\mu\subseteq\lambda$, meaning $\mu_r\le\lambda_r$ for all $r$, the skew diagram $\lambda/\mu$ consists of cells $(r,c)$ with $\mu_r<c\le\lambda_r$. Rows are numbered downwards and columns rightwards from the upper left. A **semistandard skew tableau** is a filling by positive integers that are weakly increasing along each row from left to right and strictly increasing down each column. Each row and each column of a skew diagram is an interval of cells when it is nonempty.

The **content** of a tableau $T$ is the vector $\alpha(T)$ with $\alpha_i(T)$ equal to its number of entries $i$. Its word $w(T)$ reads the rows **top to bottom**, and reads each row **right to left**. For a prefix of length $t$, let $b_i(t)$ count its letters $i$. The word is a **lattice word** if $b_i(t)\ge b_{i+1}(t)$ for every $i\ge1$ and every $t$ from $0$ through the full length. A **Littlewood–Richardson tableau** is a semistandard skew tableau with a lattice word. The length-zero word satisfies the test, and the full prefix makes the content a partition. [Van Leeuwen, Proposition 1.4.3, preprint p. 6](https://arxiv.org/pdf/math/9908099#page=6)

Write $c_{\mu\nu}^{\lambda}=[s_\lambda](s_\mu s_\nu)$ in the stable ring of symmetric functions. The existing Hall adjunction identifies it with $[s_\nu]s_{\lambda/\mu}$. We use the skew filling formula in $N$ variables, $s_{\lambda/\mu}(x_1,\ldots,x_N)=\sum_T x^{\alpha(T)}$, where the sum uses entries in $\{1,\ldots,N\}$ and $x^\alpha=\prod_{i=1}^N x_i^{\alpha_i}$. We also use the straight bialternant identity from the Frobenius companion. [Skew Schur, Theorems 2 and 3 and the filling interpretation](13-skew-schur.md) · [Frobenius characteristic, Theorem 7](13-frobenius-characteristic.md#3-the-schur-image-on-the-same-tensor-power)

**Theorem (Littlewood–Richardson rule).** For partitions $\lambda,\mu,\nu$, the coefficient $c_{\mu\nu}^{\lambda}$ equals the number of Littlewood–Richardson tableaux of shape $\lambda/\mu$ and content $\nu$, with the count taken as zero when $\mu\not\subseteq\lambda$. This is the classical theorem [Paper]. The proof below is a textbook derivation [Expository]. [Van Leeuwen, Theorem 1.4.4, preprint p. 6](https://arxiv.org/pdf/math/9908099#page=6)

## 3. A reversible change of adjacent letters

Fix adjacent letters $a=i$ and $b=i+1$. Ignore the other letters in the reading word. Scan from the beginning, pushing the position of each $a$ onto a stack. At a $b$, pop the most recent available $a$ and match it with that $b$. If the stack is empty, mark the $b$ as unmatched. The $a$'s remaining on the stack at the end are unmatched too. This uses one pass through a finite word. Among the unmatched positions, in word order, there are first $p$ letters $b$ and then $q$ letters $a$. A surviving $a$ would have prevented a later $b$ from being unmatched.

**Lemma 1 (the two changes).** When $p>0$, change the **last unmatched $b$ in the word** to $a$. When $q>0$, change the **first unmatched $a$ in the word** to $b$. Each change preserves the skew shape and semistandardness. They are inverse moves on tableaux. The first changes $(p,q)$ to $(p-1,q+1)$ and the second changes it to $(p+1,q-1)$. Every matched pair and every position of the unmatched list stays the same.

**Proof.** A matched pair encloses only matched positions. While the opening $a$ is on the stack, a $b$ cannot remain unmatched. Every $a$ pushed above that opening $a$ must already have been popped when the pair closes. Thus all letters inside the pair match within it. The matched letters between consecutive unmatched positions, and before the first or after the last, form balanced blocks. In each such block the projected word has equally many $a$'s and $b$'s and no prefix has more $b$'s than $a$'s. It therefore matches internally regardless of the stack at entry, and leaves that stack as it found it. Replacing an unmatched boundary letter by the other letter keeps the unmatched word in the order $b^p a^q$ with the indicated new counts. The same balanced blocks still match internally, so the modified position is exactly the boundary position used by the inverse. This proves the claims about matching.

For the column condition, the cells carrying $a,b$ themselves form a skew diagram. In fact, the cells of $T$ with entries at most any fixed integer, adjoined to $\mu$, form a partition inside $\lambda$. The row inequalities give initial segments and the column inequalities give the cell above whenever it belongs to $\lambda/\mu$. If the upper cell belongs to $\mu$, it is already included. Taking the difference between the partitions at thresholds $b$ and $a-1$ gives the two-letter diagram. Its columns have at most two cells by strict increase.

Whenever two adjacent rows overlap in this diagram, the **leftmost** $m$ cells of the upper row sit over the **rightmost** $m$ cells of the lower row, where $m$ is the size of the overlap. This follows because both left and right endpoints are weakly decreasing down the rows. The upper entries there are all $a$, and the lower entries are all $b$. In the projected reading word, these entries form a consecutive block $a^m b^m$ across the row break. The stack matches it entirely, so no changed cell lies in a column with both letters. In a column with only one of the two letters, every entry above it is at most $a-1$ and every entry below it is at least $b+1$. Either change preserves strict increase.

For the row condition, lowering $b$ to $a$ could violate weak increase only if the immediate left neighbour were $b$. In the projected word that neighbour would be a $b$ immediately after the selected unmatched $b$. The stack is empty at the selected position and would still be empty at its neighbour, so the neighbour would also be unmatched. This contradicts the choice of the last unmatched $b$. Raising $a$ to $b$ could violate weak increase only if the immediate right neighbour were $a$, immediately before the selected unmatched $a$ in word order. That earlier $a$ would be directly underneath the selected $a$ on the stack and could never be popped while the selected $a$ survives. This contradicts the choice of the first unmatched $a$. All affected inequalities have now been checked. $\square$

The changes in Lemma 1 are the two-letter coplactic operations in this reading order. The stack description and the row-break check will let us use them without a general theory of crystals or a change of reading word. [Van Leeuwen, Definition 3.1.1 and Proposition 3.2.1, preprint pp. 15–16](https://arxiv.org/pdf/math/9908099#page=15)

## 4. Proof by cancellation at the first equality

Take any $N\ge1$ with $N\ge\ell(\nu)$. Set $\delta=(N-1,N-2,\ldots,0)$, and for a nonnegative integer vector $\gamma$ of length $N$ put
$$
A_\gamma=\det(x_i^{\gamma_j})_{1\le i,j\le N}
=\sum_{\pi\in S_N}\operatorname{sgn}(\pi)x^{\pi\gamma}.
$$
Here $(\pi\gamma)_j=\gamma_{\pi^{-1}(j)}$. The straight bialternant identity is $A_\delta s_\eta=A_{\delta+\eta}$ when $\ell(\eta)\le N$. Since the skew filling polynomial is symmetric, for each fixed $\pi$ its weighted sum is invariant under permuting the variables by $\pi$. Expanding $A_\delta$ and using that invariance gives
$$
A_\delta s_{\lambda/\mu}
=\sum_{T}\sum_{\pi\in S_N}\operatorname{sgn}(\pi)x^{\pi(\delta+\alpha(T))}.
$$
A term here consists of the tableau and the permutation. For fixed $\pi$ the two expansions use exactly the same skew filling polynomial, since $\sum_T x^{\alpha(T)}=\sum_T x^{\pi\alpha(T)}$. We will pair terms of opposite sign at the very same monomial.

**Lemma 2 (the sign-reversing involution).** The terms whose tableaux fail the prefix test have a fixed-point-free involution preserving the monomial and reversing the sign.

**Proof.** Use the integer path $\delta+(b_1(t),\ldots,b_N(t))$, with $b_j(t)$ the prefix counts of $w(T)$. It starts strictly decreasing. Because each step increments a single coordinate by one, the first departure from strictly decreasing coordinates is an equality of adjacent coordinates. There is exactly one such equality at this first step. If the letter just read is $i+1$, the only gap that can decrease is the gap between $i$ and $i+1$. Conversely the path stays strictly decreasing if and only if the word is lattice, since the initial adjacent gaps are all one.

Write $a=i$, $b=i+1$ for the failing pair, and let $P$ be the prefix ending exactly at the equality. Before its final letter, the projected prefix on $a,b$ has stayed balanced or in excess of $a$ at every step, and the counts are equal just before that last $b$. Thus just before the final $b$ the stack is empty, and this $b$ is the **first unmatched $b$ of the entire word** for this pair. Call it the marked position. The scan begins the suffix after $P$ with empty stack, so scanning that suffix, or reading the remainder of the full matching, gives the same pairs and unmatched positions there.

Let the full unmatched sequence have $p$ letters $b$ and $q$ letters $a$. Keep the prefix $P$, including the mark, fixed. Interchange the unmatched counts in the suffix after $P$. The required full counts are $(p',q')=(q+1,p-1)$. If $p>p'$, repeatedly change the last unmatched $b$ to $a$ until the first count is $p'$. If $p<p'$, repeatedly change the first unmatched $a$ to $b$ until the first count is $p'$. The second move is available as long as needed because the sum $p+q$ is fixed and $p'\le p+q$. The first move always leaves at least one unmatched $b$, since $p'\ge1$. Consequently no move touches the mark or anything before it, and the algorithm terminates after $|p-p'|$ changes. Lemma 1 gives semistandardness after each move, and the new tableau, $T'$, has the same shape and number of cells. Its prefix $P$ is identical, so the first failing time and the index $i$ are recovered by the same test on $T'$. The suffix matching keeps the same paired and unmatched positions, and interchanging the two suffix counts again recovers $T$ cell for cell.

Each matched pair contributes one of each letter. The content outside $a,b$ is unchanged, and the total count of $a,b$ is conserved. At the cut the $i$th and $(i+1)$st coordinates of $\delta$ plus the prefix counts are equal. Interchanging the suffix counts of $a,b$ therefore interchanges the two *final* coordinates of $\delta+\alpha(T)$, including the staircase contribution. If $s_i=(i\;\;i+1)$, we obtain $\delta+\alpha(T')=s_i(\delta+\alpha(T))$. Send the term $(T,\pi)$ to $(T',\pi s_i)$. The exponent vector is preserved, and multiplication by $s_i$ reverses the sign. The map is its own inverse. Even when the two suffix counts are equal and $T'=T$, the permutations differ, so each term belongs to a pair of distinct terms. $\square$

**Proof of the theorem.** After cancellation,
$$
A_\delta s_{\lambda/\mu}
=\sum_{T:\,w(T)\text{ lattice}} A_{\delta+\alpha(T)}.
$$
Each surviving tableau contributes its original content, which is a partition by the full-prefix test. To extract the chosen coefficient take the monomial $x^{\delta+\nu}$. The exponent vector $\delta+\nu$ is strictly decreasing, so among all permutations of $\delta+\eta$ for partitions $\eta$ of length at most $N$, it occurs exactly for $\eta=\nu$ and the identity permutation. Thus on the right it counts precisely the surviving tableaux of content $\nu$. On the left, multiply the inherited stable skew Schur expansion by $A_\delta$ and specialize to $N$ variables. The straight Schur functions of length greater than $N$ vanish, and the same strictly decreasing exponent test extracts $[s_\nu]s_{\lambda/\mu}=c_{\mu\nu}^{\lambda}$. Every tableau of content $\nu$ already uses only letters at most $\ell(\nu)$, so the count is independent of the allowed rank. When $N=1$ there are no adjacent pairs and every word on the one-letter alphabet is lattice. The empty shape contributes its one empty tableau at empty content, and sizes that disagree give zero by homogeneity. If containment fails, the skew function is zero by the existing determinant theorem and there is no tableau. $\square$

The sign cancellation works directly on a symmetric filling polynomial. Stembridge gives a concise proof by cutting between columns and using Bender–Knuth involutions. Here the cut occurs in our fixed row word, and Lemma 1 provides the reversible moves at that cut. [Stembridge, pp. 2–3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v9i1n5/pdf#page=2)

## 5. Two hand calculations and controls

**The separated shape $(3,2,1)/(2,1)$.** For content $(2,1)$, write each tableau as the three entries in top-to-bottom order, located at $(1,3),(2,2),(3,1)$. The two legitimate fillings are $(1,1,2)$ and $(1,2,1)$. For $112$ the successive pairs of counts $(b_1,b_2)$ are $(1,0),(2,0),(2,1)$. For $121$ they are $(1,0),(1,1),(2,1)$. The remaining filling $(2,1,1)$ begins with $(0,1)$ and fails. At content $(3)$ only $111$ occurs, and it passes. At content $(1,1,1)$ the only possible lattice word is $123$, which is allowed since there are no row or column comparisons. This accounts for all partition contents of size three.

Independently, the skew determinant is upper triangular with diagonal $h_1,h_1,h_1$. The straight determinants give $s_{(3)}=h_3$, $s_{(2,1)}=h_2h_1-h_3$, and $s_{(1,1,1)}=h_1^3-2h_2h_1+h_3$. Therefore
$$
s_{(3,2,1)/(2,1)}=h_1^3=s_{(3)}+2s_{(2,1)}+s_{(1,1,1)}.
$$
The middle coefficient is two by a computation that uses no word test. [Skew Schur, first calculation and its separate trace computation](13-skew-schur.md#4-two-hand-calculations)

**The connected shape $(3,2)/(1)$.** Let the upper row be $A,B$ in columns $2,3$ and the lower row $C,D$ in columns $1,2$. The inequalities are $A\le B$, $C\le D$ and $A<D$. We record the rows left to right as $(A,B)/(C,D)$, and the word is $BADC$.

- Content $(4)$ gives no semistandard tableau, because $A<D$.
- Content $(3,1)$ forces $(1,1)/(1,2)$. The word $1121$ passes, with successive count differences $b_1-b_2=1,2,1,2$.
- Content $(2,2)$ forces $A=1,D=2$. The two choices for $B,C$ give $(1,1)/(2,2)$ with word $1122$ and $(1,2)/(1,2)$ with word $2121$. The former gives differences $1,2,1,0$ and passes. The latter begins at $-1$ and fails.
- Content $(2,1,1)$ forces $A=1$, since $A>1$ would require three entries above $1$ in $A,B,D$. If $D=2$, the only possibility is $(1,3)/(1,2)$, with word $3121$. If $D=3$, the two possibilities are $(1,1)/(2,3)$ and $(1,2)/(1,3)$, with words $1132$ and $2131$. The first and third words fail at their first letter. In $1132$ the prefix $113$ has a $3$ and no $2$.
- Content $(1,1,1,1)$ has five candidates. With $A=1$ they are $(1,2)/(3,4)$, $(1,3)/(2,4)$ and $(1,4)/(2,3)$. With $A=2$ they are $(2,3)/(1,4)$ and $(2,4)/(1,3)$. Larger $A$ leaves fewer than two letters for $B,D$ above it. In all five candidates the first letter $B$ exceeds $1$, so the test fails.

Independently, the skew determinant and the two straight determinants give
$$
\begin{aligned}
s_{(3,2)/(1)}&=\det\begin{pmatrix}h_2&h_4\\1&h_2\end{pmatrix}=h_2^2-h_4,\\
s_{(3,1)}&=h_3h_1-h_4,\qquad s_{(2,2)}=h_2^2-h_3h_1 .
\end{aligned}
$$
Hence the expansion is $s_{(3,1)}+s_{(2,2)}$, with coefficient one at each of the two accepted contents and zero at the other three.

The two-variable cancellation can be seen on $(1,2)/(1,2)$. Its projected word is $2121$, the first $2$ is marked, the middle $12$ is matched and the final $1$ is unmatched. The unmatched suffix counts are one $1$ and zero $2$'s. Interchanging them gives $2122$, the word of $(1,2)/(2,2)$. The staircase-shifted contents are $(3,2)$ and $(2,3)$. The identity term for the former and the transposition term for the latter contribute $+x_1^3x_2^2$ and $-x_1^3x_2^2$, exactly as in Lemma 2. The reverse move lowers the last unmatched $2$ and returns $2121$.

**Reading-direction control.** Read each row of $(3,2)/(1)$ from left to right, still taking the top row first and still testing every prefix for $b_i\ge b_{i+1}$. At content $(2,2)$ the words become $1122$ and $1212$. Both pass, giving a false count of two against the determinant coefficient one. Reversing the whole original word would also require translating the condition from prefixes to suffixes. **Deleting the prefix hypothesis** and checking only final counts likewise accepts both content-$(2,2)$ tableaux in the original direction, despite the first letter of $2121$.

## 6. Multiplicities, truncation and the archive

For $\mu\vdash a$, $\nu\vdash b$ and $\lambda\vdash a+b$, every tableau counted by the theorem contributes one unit to the multiplicity of $S^\lambda$ in $\operatorname{Ind}_{S_a\times S_b}^{S_{a+b}}(S^\mu\boxtimes S^\nu)$. The same count is the multiplicity of $S^\mu\boxtimes S^\nu$ in the restriction of $S^\lambda$. These are equalities of dimensions and counts. The proof constructs tableaux and pairs of signed terms. It provides no distinguished basis of a space of intertwiners. [Skew Schur, Theorem 4](13-skew-schur.md#3-the-coefficient-is-an-induction-multiplicity)

Under finite-variable specialization the Schur labels in the skew expansion with $\ell(\nu)>N$ disappear. If $\ell(\nu)\le N$, the same tableaux count the surviving coefficient and their letters fit the alphabet automatically. The outer shape of a skew diagram may have more rows than the alphabet. For instance, $(3,2,1)/(2,1)$ in two variables keeps $s_{(3)}+2s_{(2,1)}$, even though its outer straight Schur polynomial specializes to zero. In one variable only $s_{(3)}$ survives there, while the connected shape $(3,2)/(1)$ vanishes because of its two-cell column. With zero variables a finite skew polynomial evaluates to $1$ for an empty diagram and $0$ in positive degree. The stable multiplicities belong to the stable expansion throughout. [Frobenius characteristic, exact truncation](13-frobenius-characteristic.md#3-the-schur-image-on-the-same-tensor-power) · [Schur–Weyl, partition length](13-schur-weyl-duality.md#partitions-on-the-same-tensor-power)

**Pinned archive [Lean, read].** The A2 integer polynomial `GlobalTheory.JSW.schur` is the straight Jacobi–Trudi determinant at a fixed rank. Its Pieri producer `GlobalTheory.JSW.esymm_mul_schur` multiplies by a single elementary symmetric polynomial. The alternant argument raises selected exponents by one and discards nonpartition updates when they give equal columns in the determinant. `GlobalTheory.pieri_recursion_unique` compares fixed-rank complex families with a common recursion, vanishing off antitone vectors, and equal values at zero. The Shintani body consumes both wrappers to compare normalized Whittaker values with Schur evaluations. These lines provide the elementary single-factor case and its recursion application. [Exact declarations and calls](../sources/lr-tableaux-source-map.md#a2-fixed-rank-supply)

In the Heights remainders, `symmetricGroupCharacter` takes a Vandermonde coefficient of a power-sum product, and its Frobenius producer expands $p_qp_1^m$ in the straight Schur polynomials. The nearby lattice-word definitions feed standard-tableau counting through the row indices of successive labels. Here the word is made of entries of a skew semistandard filling. The source map records both input types and the separate trace pairing used for finite groups. [Heights and finite characters](../sources/lr-tableaux-source-map.md#a2-heights-and-finite-characters)

The previous skew companion supplied the classical coefficient and multiplicity, and cited the general rule as further reading. The theorem above supplies that missing classroom proof. A general formal Littlewood–Richardson tableau rule remains [Open] within the pinned archive reading. Fresh kernel replay, declaration-level reachability from Main, and independent mathematical review of this companion are recorded separately. [Verification record](../sources/lr-tableaux-source-map.md#reading-and-verification)
