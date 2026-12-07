# Standard tableaux, lattice words and the Frobenius dimension formula

The height remainders in Chapter 9 involve two finite inputs. A coefficient calculation tells us which shapes can contribute. A counting estimate controls their size. We will compute the standard-tableau count for a general partition, specialize it to hooks, and derive the finite bound used in the same-factor and other-factor arguments. The rim-hook companion has already identified the identity-cycle value with chains of corner removals. How can we compute that value without listing the chains? [Fixed points and corner removals](13-rim-hooks.md#5-a-single-cycle-with-fixed-points-and-the-archive)

Consider this filling of a diagram with three cells in the first row and two in the second.

~~~text
1  2  4
3  5
~~~

Read the row numbers of the labels $1,2,3,4,5$ in that order. The result is $11212$. After the first three letters the row counts are $(2,1)$. The top row stays at least as long as the bottom row at every stage. A word such as $12211$ has the same final counts, but after its third letter the second row would stick out beyond the first. This is the constraint the alternating polynomial will enforce.

## 1. The word records the whole tableau

Fix a number of row slots $m\ge0$. Write a partition as $\lambda=(\lambda_1,\ldots,\lambda_m)$ with $\lambda_1\ge\cdots\ge\lambda_m\ge0$, and put $n=|\lambda|=\sum_i\lambda_i$. Its diagram has the cells $(i,j)$ with $1\le i\le m$ and $1\le j\le\lambda_i$. A **standard tableau** is a bijection from these cells to $\{1,\ldots,n\}$ which increases strictly from left to right and down each column. Write $f^\lambda$ for the number of these tableaux. On a partition diagram this condition is equivalent to monotonicity for the coordinatewise cell order. If $(i,j)\le(i',j')$, move right in row $i$ to column $j'$ and then down to row $i'$. Every intermediate cell exists because the lower row contains column $j'$.

For a word $w=w_1\cdots w_N$ on $\{1,\ldots,m\}$, set $c_i(t)=\#\{s\le t:w_s=i\}$ for $0\le t\le N$. Call $w$ a **lattice word of content $\lambda$** when $c_1(t)\ge\cdots\ge c_m(t)$ for every prefix, including $t=0$ and $t=N$, and $c_i(N)=\lambda_i$ for every $i$. Its length is necessarily $n$. The alphabet describes row choices, read in order of increasing labels.

**Lemma 1 (tableaux and words) [Expository].** The map sending a tableau to the row of each successive label is a bijection onto the lattice words of its content.

**Proof.** For a tableau, entries at most $t$ occupy an initial segment of each row. Each such cell in row $i+1$ has a smaller entry in the same column of row $i$. This injects those cells into the initial segment of row $i$, so the prefix inequalities hold. Using all entries gives the content. For the inverse, at step $s$ put label $s$ in row $w_s$, in column $1+c_{w_s}(s-1)=c_{w_s}(s)$. This fills each row in increasing order and uses exactly its prescribed cells. If the new cell is in row $i>1$, the prefix inequality at $s$ says that $c_{i-1}(s)\ge c_i(s)$. Step $s$ did not change row $i-1$, so the cell immediately above is already present and has a smaller label. Reading back the row numbers recovers the word. Starting with a tableau and restoring the $j$-th occurrence of row $i$ to column $j$ recovers every label, by row increase. The constructions also pair the unique empty filling with the empty word. $\square$

For a partition $\lambda$ in $m$ row slots, let $W_N(\lambda)$ count the length-$N$ lattice words of its content. A row $i$ is removable if $\lambda_i>0$ and lowering it by one leaves a partition, equivalently if $\lambda_i>\lambda_{i+1}$ with $\lambda_{m+1}=0$. For $N>0$, deleting the last letter $i$ gives a lattice word of content $\lambda-e_i$ in one of these rows, where $e_i$ is the $i$-th unit vector. Conversely appending $i$ to any such word keeps the old prefixes and gives the legal last prefix $\lambda$. Hence
$$
W_N(\lambda)=\sum_{i\text{ removable}} W_{N-1}(\lambda-e_i).
$$
The zero-length count is one at $\lambda=0$ and zero elsewhere. This is the word form of the corner recurrence used for fixed points. It also applies when $N\ne|\lambda|$, in which case the count is zero.

## 2. Alternation enforces the boundary

In $m$ variables over $\mathbb Q$ put
$$
\delta_i=m-i,\qquad \Delta(x)=\prod_{i<j}(x_i-x_j)=\det(x_i^{\delta_j})_{i,j=1}^m,\qquad
p_1(x)=\sum_i x_i .
$$
For the determinant with degrees $0,1,\ldots,m-1$, equating two row variables makes the determinant zero. Thus every $x_j-x_i$ for $i<j$ divides it. The distinct linear factors have total degree equal to that of the determinant. The coefficient of $x_1^0x_2^1\cdots x_m^{m-1}$ is one in both the determinant and the product. Reversing the columns changes the sign by $(-1)^{m(m-1)/2}$, giving the displayed orientation. For $m=0$ the determinant and product are both one.

Let $[x^v]A$ denote the coefficient at $x^v=\prod_i x_i^{v_i}$, with value zero if some $v_i<0$. Put $A_N=\Delta(x)p_1(x)^N$, with zeroth power one even in zero variables. This polynomial changes sign upon exchanging two variables. If $v_i=v_j$ for $i\ne j$, the transposition fixes the monomial and negates its coefficient. Over $\mathbb Q$ that coefficient is zero.

**Lemma 2 (the staircase coefficient) [Expository].** For any partition in $m$ slots and any $N\ge0$,
$$
[x^{\lambda+\delta}]A_N=W_N(\lambda).
$$

**Proof.** For $N=0$, the determinant gives the staircase up to permutation. The vector $\lambda+\delta$ is strictly decreasing, so a match requires $\lambda=0$ and the identity permutation, of sign $+1$. For $m=0$ this includes the empty permutation.

For $N>0$, set $b=\lambda+\delta$. Multiplication of $A_{N-1}$ by $p_1$ makes its coefficient at $b$ the sum of the coefficients at $b-e_i$ in $A_{N-1}$. For a removable row, $b-e_i=(\lambda-e_i)+\delta$, and induction applies. For a nonremovable $i<m$, one has $\lambda_i=\lambda_{i+1}$, including the case of two zero rows. Hence $b_i-1=b_{i+1}$, and the alternating coefficient is zero. For a nonremovable last row $i=m$, $b_m=\lambda_m=0$, and the predecessor has negative exponent. This leaves exactly the recurrence for $W_N(\lambda)$. At rank zero and positive $N$ both recurrences have empty sums. $\square$

The staircase turns weak row inequalities into strict exponent inequalities. The illegal backward step at equal adjacent row lengths hits a pair of equal exponents, where alternation cancels the coefficient. At the last row the boundary comes from the support of a polynomial.

## 3. Evaluate the alternating coefficient

For integers $d$ define $u(d)=1/d!$ for $d\ge0$ and $u(d)=0$ for $d<0$. The convention assigns a value to the reciprocal expression. For $b_i\ge0$ put $b_i^{\underline{s}}=\prod_{h=0}^{s-1}(b_i-h)$ for $s\ge0$, with the empty product at $s=0$. Then $b_i!\,u(b_i-s)=b_i^{\underline{s}}$. For $s>b_i$ the falling product includes a zero factor. For $s\le b_i$ the identity follows by cancelling the factorial.

**Theorem 3 (Frobenius dimension formula) [Expository].** For a partition $\lambda$ of $n$ in $m$ row slots, put $b_i=\lambda_i+m-i$. Then
$$
f^\lambda=n!\det\bigl(u(b_i-\delta_j)\bigr)_{i,j=1}^m
        =n!\frac{\prod_{i<j}(b_i-b_j)}{\prod_i b_i!}.
$$
This is the dimension of the ordinary complex Specht module $S^\lambda$ of $S_n$, by the identity-value dictionary in Chapter 13. [Fixed points and standard tableaux](13-rim-hooks.md#5-a-single-cycle-with-fixed-points-and-the-archive) · [Frobenius characteristic and the Specht label](13-frobenius-characteristic.md#3-the-schur-image-on-the-same-tensor-power)

**Proof.** Lemmas 1 and 2 give $f^\lambda=[x^b]\Delta(x)p_1(x)^n$. In the determinant term for $\sigma\in S_m$, the exponent in variable $x_i$ is $\delta_{\sigma(i)}$. The residual exponents $d_i=b_i-\delta_{\sigma(i)}$ sum to $n$, since permuting $\delta$ preserves its sum. If all $d_i\ge0$, choosing the positions of each variable in the $n$ factors of $p_1$ gives coefficient $n!\prod_i u(d_i)$. If some $d_i<0$, the term contributes zero, also given by this product. Summing these contributions with their signs gives the reciprocal-factorial determinant.

Extract $1/b_i!$ from each row. The resulting matrix has entries $b_i^{\underline{\delta_j}}$. The polynomial $z^{\underline{s}}$ is monic of degree $s$. In descending degree order the columns are related to the monomial columns by a triangular matrix with diagonal entries one, so the determinant is unchanged. The monomial determinant at $b$ gives the displayed product. This computation includes $m=0$ and $n=0$. It also evaluates the coefficient for any nonnegative $b$ of total degree $\sum_i\delta_i+n$ regardless of whether $b-\delta$ is a partition. The dimension interpretation uses the inherited equality $f^\lambda=\chi^\lambda(1^n)$ and the trace of the identity on $S^\lambda$. $\square$

**Empty shape and extra row slots.** When $\lambda=0$, for each fixed $i$ the distances $b_i-b_j=j-i$ for $j>i$ multiply to $(m-i)!$, the corresponding denominator. This gives one, also at rank zero by empty products and $0!=1$. Padding a partition by one zero row gives $(b_1+1,\ldots,b_m+1,0)$. Old differences persist. The new differences contribute $\prod_i(b_i+1)$, exactly the change in the denominator. Iteration proves invariance under any number of zero rows.

**Two dimensions attached to a partition.** The standard count uses each label once and is independent of the padded rank. The compact model in §9.4.22 counts semistandard tableaux. Their entries come from a fixed alphabet, rows are weakly increasing, and columns strictly increasing. For the polynomial $U(m)$ representation of highest weight $\lambda$, the dimension is $s_\lambda(1,\ldots,1)=\prod_{i<j}(b_i-b_j)/(j-i)$. For $(3,2)$ this gives $2$ at $U(2)$ and $15$ at $U(3)$, while the standard count is $5$. These dimensions belong to the two factors indexed by the same partition on the common tensor power in Schur–Weyl duality. [The polynomial model behind compact Weyl dimensions](09-heights-slopes-and-near-orthogonality.md#9422-the-polynomial-model-behind-compact-weyl-dimensions) · [The common tensor power](13-frobenius-characteristic.md#3-the-schur-image-on-the-same-tensor-power)

## 4. Two full calculations and a failed premise

**Shape $(3,2)$.** The word starts with $1$. If the second letter is $1$, a third $1$ forces $11122$. A third letter $2$ leaves a $1$ and a $2$, in either order, giving $11212$ and $11221$. If the second letter is $2$, the third is forced to be $1$. The final two letters are a $1$ and a $2$ in either order, giving $12112$ and $12121$. The entire list is
$$
11122,\quad 11212,\quad 11221,\quad 12112,\quad 12121 .
$$
Each satisfies the inequalities by these choices. With $m=2$, $\delta=(1,0)$ and $b=(4,2)$. The positive monomial of $\Delta=x_1-x_2$ gives $5!/(3!2!)=10$. The negative monomial gives $-5!/(4!1!)=-5$. The total is $5$. The product gives $120(4-2)/(24\cdot2)=5$. With an extra zero row, $b=(5,3,0)$ gives $120(2\cdot5\cdot3)/(120\cdot6)=5$.

**Shape $(3,1,1)$.** The only $3$ follows the only $2$, and a $1$ precedes the $2$. After the first $1$, choose any two of the four remaining positions for $2,3$ in that order. This suffices: whenever row two has one box, row one already has at least one, and the sole box of row three can only be added after row two has one. The complete list is
$$
11123,\quad 11213,\quad 11231,\quad 12113,\quad 12131,\quad 12311 .
$$
Here $m=3$, $\delta=(2,1,0)$ and $b=(5,2,1)$. The assigned exponent triples of the determinant and their signed multinomial contributions are $(2,1,0):20$, $(2,0,1):-10$, $(1,2,0):-5$, $(1,0,2):0$, $(0,2,1):1$, and $(0,1,2):0$. In each zero term the third residual exponent is $-1$. The sum is $20-10-5+1=6$. The product gives $120(5-2)(5-1)(2-1)/(120\cdot2\cdot1)=6$.

**Delete weak decrease of the row lengths.** Take left-justified row lengths $(1,3)$ and keep the coordinatewise cell order. The cells form the chain $(1,1)<(2,1)<(2,2)<(2,3)$, so there is one monotone bijective filling. Its word $1222$ fails at the third letter, and the final prefix condition rules out every word of that content. The shifted exponents are $(2,3)$, so the formal factorial–Vandermonde expression is $4!(2-3)/(2!3!)=-2$. Equivalently the alternating coefficient is $\binom41-\binom42=4-6=-2$. The bijection and count interpretation both require the partition hypothesis. The algebraic determinant evaluation still applies to these exponents, which have the required total degree.

## 5. From the hook count to the remainder sum

**Corollary 4 (hooks) [Expository].** For $k\ge1$ and $0\le r<k$, $(k-r,1^r)$ has $\binom{k-1}{r}$ standard tableaux.

**Proof.** Take $m=r+1$. The shifted vector is $(k,r,r-1,\ldots,1)$, and its first factorial cancels $k!$. For $r\ge1$, the tail Vandermonde equals that of $(r-1,\ldots,0)$ by translation. By the empty-shape calculation it is $\prod_{j=0}^{r-1}j!$. Dividing by the tail factorials $\prod_{j=1}^{r}j!$ leaves $1/r!$. The differences with the first entry contribute $\prod_{j=1}^r(k-j)$, giving $\binom{k-1}{r}$. At $r=0$ the tail is empty and gives one. At $r=k-1$ the formula gives one for a single column. Padding preserves the count. $\square$

The filling gives the same count. Label $1$ is at the corner. Choose the $r$ labels below it from $2,\ldots,k$ and place them in increasing order. Put the complementary labels across the first row, also in increasing order. Every required comparison lies along the first row or column.

For the finite sum, use $m$ for the row rank, $a\ge0$ for the width of the rectangle $R=(a^m)$, and $k\ge1$ for the size of a partition $\nu$ in $m$ slots. The relevant shape is $R+\nu=(a+\nu_i)_{i=1}^m$.

**Lemma 5 (rectangle shift) [Expository].**
$$
f^{R+\nu}\le \binom{ma+k}{k} f^R f^\nu.
$$

**Proof.** In the shapes $0,R,\nu,R+\nu$ the shifted coordinates are $d_i$, $a+d_i$, $\nu_i+d_i$, and $a+\nu_i+d_i$, where $d_i=m-i$. Translating all coordinates by $a$ preserves their differences, and $\Delta(d)=\prod_i d_i!$. Substitute Theorem 3 and $\binom{ma+k}{k}(ma)!k!=(ma+k)!$. Cancelling the positive factor $(ma+k)!\Delta(\nu+d)$ and clearing denominators reduces the claim to
$$
\prod_i (a+d_i)!(\nu_i+d_i)!\ \le\ \prod_i d_i!(a+\nu_i+d_i)! .
$$
For each $i$, the ratio $(\nu_i+d_i)!/d_i!$ is the product of $d_i+j$ for $1\le j\le\nu_i$. The ratio $(a+\nu_i+d_i)!/(a+d_i)!$ is the product of $a+d_i+j$ over the same range. Each factor increases weakly, with the empty product when $\nu_i=0$. Multiplying the resulting inequalities proves the claim. $\square$

**Theorem 6 (the finite hook sum) [Expository].** Let $b(\nu)$ be rational numbers indexed by partitions of $k$ in $m$ slots and suppose $|b(\nu)|\le f^{R+\nu}$ on that set. Then
$$
\sum_{\substack{\nu\vdash k,\ \ell(\nu)\le m\\ \nu_i\le1\ \text{for }i>1}}
 |b(\nu)|
 \le \binom{ma+k}{k}\,2^{k-1} f^R .
$$

**Proof.** Every indicated shape has a positive first row followed by $r$ ones and then zeros. It is the padded hook $(k-r,1^r)$ for a unique $0\le r<\min(m,k)$. Conversely each such $r$ gives an indicated shape. By the pointwise assumption, Lemma 5 and Corollary 4, the sum is bounded by $\binom{ma+k}{k}f^R$ times the truncated binomial sum over those $r$. Adding the remaining nonnegative terms counts all subsets of a $(k-1)$-element set, giving $2^{k-1}$. For $m=0$ and $k\ge1$ the sum over shapes is empty. $\square$

Take $m=2,a=1,k=3$ and $b(\nu)=f^{R+\nu}$. The two hooks $(3,0),(2,1)$ lead to $(4,1),(3,2)$ with respective counts $5!(5-1)/(5!1!)=4$ and $5$. Their sum is $9$. The rectangle $(1,1)$ has one standard filling. The truncated bound is $\binom53(1+2)=30$, and the uniform bound used in the archive is $\binom53\,2^2=40$. The third hook of size three needs three rows and is excluded at rank two.

## 6. Reading the height remainder in A2

**[Lean, read]** A2 numbers rows, columns and labels from zero. Its staircase is $m-1-i$, and `cellOfWord` records the row and the number of previous occurrences of that row. `CombWordOfTableau` proves the prefix condition and the recovery of the cell. `CombTableauOfWord` inverts the injection from positions to cells using equal cardinalities. `CombTableEqWords.proof` counts the two sides by an equivalence in `ImportsAlt.lean`. `CombCfAtStair` inducts on the word length and invokes `CombCfUpdateZero` at the boundary. `CombCfMonomialPsumOne` proves the multinomial count by induction using factorial updates. `CombCfVandermondePsumOne` inserts this count into the alternating sum and uses the determinant of descending factorials proved in `CombDetDescFactorial`. `FrobeniusDimensionFormula.full` combines the equivalence and both coefficient identities.

The formula feeds two inputs to `HookSumBound.full`. `HookTableauCount` evaluates minimal-rank hooks and identifies the padded hooks by equality of cell sets in its alternate model. `LemmaC` rewrites the rectangle bound from `HeightKernels/AltFrob` in terms of standard tableaux. Then `HookSumBound.proof` applies the pointwise bound, passes to the image of allowed leg lengths and bounds the truncated binomial sum. The letter `r` in Lean denotes the rank $m$ of Theorem 6, and the leg length is `l`.

In the same-factor branch, $b(\nu)$ is the coefficient model of the character of shape $R+\nu$ on $(k-1,1^{ma+1})$. The separate `CharacterBound` supplies its pointwise inequality. In the other-factor branch, $b(\nu)=f^{R+\nu}$ itself supplies the inequality. Both branches divide the finite bound by $k$ in the coefficient estimate. The hook support and $1/k$ come from the existing Schur coefficient argument in the rim-hook companion. The larger remainder and height results retain their inherited status. [Rim-hook coefficients and their consumers](13-rim-hooks.md#5-a-single-cycle-with-fixed-points-and-the-archive) · [Declaration and consumer map](../sources/standard-tableaux-source-map.md)

**Classical sources [Paper].** In his 1900 paper, Frobenius evaluates the identity coefficient in §3, printed p. 522, equations (5)–(6), including the zero convention for a negative factorial argument. His exponents are in increasing order, paired with the product of $x_j-x_i$ for $i<j$. Reversing their order matches the convention here. Etingof et al. give the Frobenius character coefficient in Theorem 5.15.1, printed p. 118, and evaluate its identity specialization by the falling-factorial determinant in §5.17, printed p. 121, equation (5.17.1). Their hook-length product follows on p. 122. The proof here derives the coefficient from prefix cancellation in every rank containing the partition. [Frobenius, p. 522](https://faculty.fordham.edu/dswinarski/snchar/Frobenius1900.pdf#page=8) · [Etingof et al., p. 121](https://math.mit.edu/~etingof/reprbook.pdf#page=129) · [Source ledger](../sources/SOURCES.md#ch09-standard-tableaux-sources) · [Chapter 9 outline](../notes/outline.md#ch09-standard-tableaux)
