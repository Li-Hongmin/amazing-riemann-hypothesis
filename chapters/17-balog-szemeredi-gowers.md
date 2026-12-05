# Chapter 17 companion. The Balog–Szemerédi–Gowers theorem

**[Expository]** We prove that a finite set in an abelian group with large additive energy has a large subset with a small difference set. The constants are explicit: $C=27\cdot 2^{45}$ and $c=18$. Balog and Szemerédi proved the qualitative theorem, and Gowers gave the first polynomial bounds. The proof below follows the graph argument of Sudakov, Szemerédi and Vu in Zhao's presentation, with every threshold fixed in advance. Neither the pinned Mathlib nor the A2 archive contains a proof of this theorem, so the whole page is a classical textbook proof. [Classical sources and pinned declarations](../sources/SOURCES.md#ch17-bsg-sources)

## Motivation

The two preceding companions start from a small sumset. Plünnecke–Ruzsa bounds iterated sums and differences when $|A+B|\le K|A|$, and the small-tripling companion turns a bound on $|3A|$ into a covering statement. [Plünnecke–Ruzsa via Petridis](17-plunnecke-ruzsa.md) · [Small tripling](17-small-tripling-and-approximate-subgroups.md)

Additive energy measures structure in a different way. It counts coincidences $a_1+a_2=a_3+a_4$ instead of counting distinct sums. A small sumset forces many coincidences, because $|A|^2$ ordered pairs fall into few sums. The converse fails for the whole set. A structured half can carry almost all of the energy while an unstructured half makes $A-A$ very large. The Balog–Szemerédi–Gowers theorem (BSG) says that the structured part can always be found as a subset, at a cost polynomial in $K$.

BSG is a standard tool in additive combinatorics, and Gowers used it in his proof of Szemerédi's theorem for four-term progressions. In this book it is background for the finite-additive companions around Behrend's construction. P13 does not use it.

## Notation and first facts

Let $G$ be a finite abelian group written additively. For finite $X,Y\subseteq G$ put $X+Y=\{x+y:x\in X,\ y\in Y\}$, $-X=\{-x:x\in X\}$ and $X-Y=X+(-Y)$. For a finite $A\subseteq G$ the **additive energy** is
$$
E(A)=\#\{(a_1,a_2,a_3,a_4)\in A^4:\ a_1+a_2=a_3+a_4\}.
$$
The **difference count** of $x\in G$ is
$$
r(x)=\#\{(a,b)\in A^2:\ a-b=x\}.
$$

**Lemma 1.** Let $A$ be nonempty with $n=|A|$.

1. $\sum_{x\in G}r(x)=n^2$, $r(x)\le n$, $r(-x)=r(x)$ and $r(0)=n$.
2. $E(A)=\sum_{x\in G}r(x)^2$.
3. $2n^2-n\le E(A)\le n^3$. In particular, if $E(A)\ge n^3/K$ for a real $K>0$, then $K\ge1$.

**Proof.** (1) Each ordered pair has exactly one difference. For fixed $x$, a pair with $a-b=x$ is determined by $b$, so $r(x)\le n$. The swap $(a,b)\mapsto(b,a)$ matches representations of $x$ and of $-x$. The pairs with difference $0$ are the $n$ pairs $(a,a)$.

(2) In an abelian group, $a_1+a_2=a_3+a_4$ holds exactly when $a_1-a_3=a_4-a_2$. Thus
$$
(a_1,a_2,a_3,a_4)\longmapsto\bigl((a_1,a_3),(a_4,a_2)\bigr)
$$
is a bijection from energy quadruples onto pairs of ordered pairs with equal difference. For each $x$ there are $r(x)^2$ such pairs of pairs with common difference $x$.

(3) Given $a_1,a_2,a_3$, at most one $a_4$ solves the equation, so $E(A)\le n^3$. The quadruples $(a,b,a,b)$ and $(a,b,b,a)$ are solutions, and the two families share exactly the $n$ quadruples with $a=b$. Hence $E(A)\ge 2n^2-n$. Finally $n^3/K\le E(A)\le n^3$ gives $K\ge1$. $\square$

## Three worked examples

**Example 1 (a subgroup and an interval).** In $\mathbb Z/12\mathbb Z$ take $H=\{0,4,8\}$. Every $x\in H$ has $r(x)=3$, and $r(x)=0$ otherwise. Thus $E(H)=3\cdot 3^2=27=|H|^3$ and the hypothesis holds with $K=1$. The subset $A'=H$ has $|H-H|=3=|H|$. The same holds for every finite subgroup.

Now take the interval $I_m=\{0,1,\ldots,m-1\}$ in $\mathbb Z/N\mathbb Z$ with $N\ge 2m-1$. The integers $-(m-1),\ldots,m-1$ have distinct residues, and the integer $x$ in this range has $r(x)=m-|x|$. Therefore
$$
E(I_m)=m^2+2\sum_{k=1}^{m-1}k^2=\frac{2m^3+m}{3}\ \ge\ \frac{|I_m|^3}{3/2}.
$$
The hypothesis holds with $K=3/2$, and $A'=I_m$ has $|I_m-I_m|=2m-1<2|I_m|$. For $m=4$ the energy is $16+2(9+4+1)=44$.

**Example 2 (structure plus far noise).** Work in $\mathbb Z/10^6\mathbb Z$ with
$$
I=\{0,1,2,3\},\qquad R=\{100,\ 1000,\ 10000,\ 100000\},\qquad A=I\cup R,\qquad n=8.
$$
*Energy.* Give each element of $A$ a noise part: itself if it lies in $R$, and $0$ if it lies in $I$. Write each element as its noise part plus an interval part in $\{0,1,2,3\}$. Every integer sum of two elements is below $10^6$, so a congruence $a_1+a_2\equiv a_3+a_4$ is an equality of integers. On each side, the sum of the two noise parts is $0$, an element of $R$, or a sum of two elements of $R$. Distinct values of these sums differ by at least $100$, and the sum of the two interval parts lies in $[0,6]$. So the two noise-part sums are equal. The decimal digits of such a sum show which elements of $R$ were used, so the multisets of noise parts agree on the two sides. The interval parts then have equal sums too. This leaves three kinds of solutions.

- All four entries lie in $I$. These give $E(I)=44$ solutions.
- All four entries lie in $R$. The multiset condition forces $\{a_1,a_2\}=\{a_3,a_4\}$, giving $2\cdot 4^2-4=28$ solutions.
- Each side has one entry of $R$ and one of $I$. The entries of $R$ agree, and then the entries of $I$ agree. There are $4$ choices of $r\in R$, $4$ choices of $i\in I$, $2$ orders on the left and $2$ orders on the right, giving $64$ solutions.

Thus $E(A)=44+28+64=136$, and the hypothesis holds with $K=8^3/136=64/17$.

*Popular differences.* The threshold used below is $n/(2K)=17/16$, so a difference is popular exactly when $r(x)\ge2$. Here $r(0)=8$, $r(\pm1)=3$, $r(\pm2)=2$ and $r(\pm3)=1$. Every other difference has one representation, since it involves a noise element and the powers of ten are spread out. So the set of popular differences is $\{0,\pm1,\pm2\}$. The pairs $(x,y)\in A^2$ with popular difference number $8+6+4=18$, which exceeds $n^2/(2K)=17/2$.

*The whole set has large doubling.* The difference set $A-A$ consists of the $7$ elements of $I-I$, the $12$ nonzero differences of distinct elements of $R$, and the $32$ elements $\pm(r-i)$ with $r\in R$ and $i\in I$. These are $51$ distinct residues, so $|A-A|/|A|=51/8$. The subset $A'=I$ keeps half of $A$ and has $|A'-A'|=7<2|A'|$.

*The family.* Replace $I$ by $I_m$ and $R$ by $R_m=\{10^{j+2}:0\le j<m\}$ in $\mathbb Z/10^{m+3}\mathbb Z$. Every solution inside $I_m$ is a solution inside $A$, so $E(A)\ge E(I_m)\ge 2m^3/3\ge|A|^3/12$, because $|A|\le|I_m|+|R_m|=2m$; equality $|A|=2m$ fails from $m=101$ on, when $100\in I_m\cap R_m$ (for $m=101$, $|A|=201$). Thus $K=12$ works for every $m$. On the other hand, distinct elements of $R_m$ have distinct differences, so $|A-A|\ge m(m-1)+1$ and $|A-A|/|A|\ge(m^2-m+1)/(2m)$, which is unbounded. Large energy therefore does not give small doubling for the original set. A conclusion of BSG type must pass to a subset.

**Example 3 (a low-energy control).** In $\mathbb Z/31\mathbb Z$ take the Sidon set $S=\{1,2,4,8\}$. All pairwise sums are integers at most $16<31$, and a sum of two powers of two determines the two powers. So only the trivial solutions occur and $E(S)=2\cdot 4^2-4=28$. The hypothesis holds with $K=64/28=16/7$. The popular threshold is $n/(2K)=7/8<1$, so every element of $S-S$ is popular. The $12$ differences of distinct elements are distinct integers in $[-7,7]$, so $|S-S|=13$.

For a Sidon set of size $n$ we have $E=2n^2-n$. The smallest admissible $K$ is $n^2/(2n-1)>n/2$. The guarantee $|A'|>n/(12K)$ of the theorem below is then less than one element, and a single point satisfies the conclusion. BSG gives no information about sets of low energy, and the polynomial dependence on $K$ is the content of the theorem.

## Popular differences

From now on fix a nonempty $A\subseteq G$ with $n=|A|$ and a real $K>0$ with $E(A)\ge n^3/K$. By Lemma 1, $K\ge1$. Put
$$
\delta=\frac1{2K},\qquad P=\Bigl\{x\in G:\ r(x)\ge\frac{n}{2K}\Bigr\}.
$$

**Lemma 2.** The popular set satisfies $0\in P$, $P=-P$, and
$$
\sum_{x\in P}r(x)\ \ge\ \frac{n^2}{2K}=\delta n^2,\qquad |P|\le 2Kn.
$$

**Proof.** We have $r(0)=n\ge n/(2K)$ and $r(-x)=r(x)$ by Lemma 1. For $x\notin P$ we have $r(x)^2\le r(x)\,n/(2K)$, so
$$
\sum_{x\notin P}r(x)^2\le\frac{n}{2K}\sum_{x\in G}r(x)=\frac{n^3}{2K}.
$$
Lemma 1(2) gives $\sum_{x\in P}r(x)^2\ge n^3/K-n^3/(2K)=n^3/(2K)$. Since $r(x)\le n$, we get $\sum_{x\in P}r(x)\ge\frac1n\sum_{x\in P}r(x)^2\ge n^2/(2K)$. Finally each $x\in P$ contributes at least $n/(2K)$ to $\sum_x r(x)=n^2$, so $|P|\,n/(2K)\le n^2$. $\square$

**The difference graph.** Take two copies of $A$, the left vertices and the right vertices. A left vertex $x$ and a right vertex $y$ are joined when $x-y\in P$. For a left vertex $x$ and a right vertex $y$ write
$$
N(x)=\{y\in A:\ x-y\in P\},\qquad M(y)=\{x\in A:\ x-y\in P\}.
$$
For left sets $U$ and right sets $V$, let $e(U,V)$ be the number of pairs $(x,y)\in U\times V$ with $x-y\in P$. The total number of edges is $e(A,A)=\sum_{p\in P}r(p)\ge\delta n^2$ by Lemma 2. The **codegree** of two left vertices is $c(x,x')=|N(x)\cap N(x')|$. A **three-step walk** from a left vertex $a$ to a right vertex $b$ is a quadruple $(a,y',x',b)$ with $y'$ a right vertex, $x'$ a left vertex, and
$$
a-y'\in P,\qquad x'-y'\in P,\qquad x'-b\in P.
$$
Vertices may repeat, so $x'=a$ or $y'=b$ is allowed.

## Many walks between two large sets

Fix the parameters
$$
\eta=\frac{\delta}{32},\qquad \lambda=\frac{\delta^3}{256}.
$$
An ordered pair $(x,x')$ of left vertices is **thin** if $c(x,x')<\lambda n$.

**Lemma 3 (three-step walks).** There are nonempty $A_1,B_1\subseteq A$ with
$$
|A_1|>\frac{\delta n}{6}=\frac{n}{12K},\qquad |B_1|\ge\frac{\delta n}{4}=\frac{n}{8K},
$$
such that for every $a\in A_1$ and every $b\in B_1$ there are at least $\delta^5n^2/12288$ three-step walks from $a$ to $b$.

**Proof.** *Step 1: remove low left degrees.* Let $X_1=\{x\in A:\ |N(x)|\ge\delta n/2\}$. Each left vertex outside $X_1$ has fewer than $\delta n/2$ neighbours, so these vertices carry at most $n\cdot\delta n/2$ edges. Hence
$$
e(X_1,A)\ \ge\ \delta n^2-\frac{\delta n^2}{2}=\frac{\delta n^2}{2}.
$$

*Step 2: choose one right vertex.* For each right vertex $y$ put $S_y=M(y)\cap X_1$. Let $t_y$ be the number of thin ordered pairs in $S_y\times S_y$. A left vertex $x$ lies in $S_y$ exactly when $x\in X_1$ and $y\in N(x)$. Three sums over the $n$ right vertices follow.

- Counting edges from $X_1$ gives $\sum_y|S_y|=e(X_1,A)\ge\delta n^2/2$.
- By Cauchy–Schwarz over the $n$ right vertices, $\sum_y|S_y|^2\ge\frac1n\bigl(\sum_y|S_y|\bigr)^2\ge\delta^2n^3/4$.
- A pair $(x,x')\in X_1^2$ lies in $S_y\times S_y$ exactly when $y\in N(x)\cap N(x')$. Hence $\sum_y t_y=\sum c(x,x')$, where the sum is over thin pairs in $X_1^2$. Each term is below $\lambda n$, and there are at most $n^2$ terms, so $\sum_y t_y\le\lambda n^3$.

Since $\lambda/\eta=\delta^2/8$, these give
$$
\sum_{y}\Bigl(|S_y|^2-\frac{t_y}{\eta}\Bigr)\ \ge\ \frac{\delta^2n^3}{4}-\frac{\lambda n^3}{\eta}=\frac{\delta^2n^3}{8}.
$$
Choose a right vertex $y_0$ for which the summand is at least the average $\delta^2n^2/8$. Write $S=S_{y_0}$ and $t=t_{y_0}$. Then
$$
|S|^2\ge\frac{\delta^2n^2}{8}>\frac{\delta^2n^2}{9},\qquad t\le\eta|S|^2 .
$$
So $|S|>\delta n/3$, and $S$ is nonempty.

*Step 3: remove vertices in many thin pairs.* For $x\in S$ let $\beta(x)$ be the number of $x'\in S$ such that $(x,x')$ is thin. Then $\sum_{x\in S}\beta(x)=t\le\eta|S|^2$. Put
$$
A_1=\{x\in S:\ \beta(x)\le 2\eta|S|\}.
$$
Suppose $|S\setminus A_1|\ge|S|/2$. Then $S\setminus A_1$ is nonempty and each of its elements has $\beta(x)>2\eta|S|$, so $\sum_{x\in S}\beta(x)>(|S|/2)(2\eta|S|)=\eta|S|^2$. This contradicts the bound on $t$. Hence
$$
|A_1|>\frac{|S|}{2}>\frac{\delta n}{6},\qquad |S|<2|A_1|.
$$

*Step 4: remove low right degrees into $A_1$.* Put
$$
B_1=\Bigl\{y\in A:\ |M(y)\cap A_1|\ge\frac{\delta|A_1|}{4}\Bigr\}.
$$
Since $A_1\subseteq X_1$, every $x\in A_1$ has at least $\delta n/2$ neighbours, and $e(A_1,A)\ge\delta n|A_1|/2$. Each right vertex outside $B_1$ has fewer than $\delta|A_1|/4$ neighbours in $A_1$, so $e(A_1,A\setminus B_1)\le n\,\delta|A_1|/4$. Therefore $e(A_1,B_1)\ge\delta n|A_1|/4$. Each right vertex has at most $|A_1|$ neighbours in $A_1$, so $|B_1|\,|A_1|\ge\delta n|A_1|/4$. Dividing by $|A_1|>0$ gives $|B_1|\ge\delta n/4>0$.

*Step 5: count walks.* Fix $a\in A_1$ and $b\in B_1$, and let $T=M(b)\cap A_1$. Then $|T|\ge\delta|A_1|/4$. At most $\beta(a)$ elements $x'\in T$ make $(a,x')$ thin, and
$$
\beta(a)\le2\eta|S|<4\eta|A_1|=\frac{\delta|A_1|}{8}.
$$
So at least $\delta|A_1|/8$ elements $x'\in T$ satisfy $c(a,x')\ge\lambda n$. For each such $x'$ and each $y'\in N(a)\cap N(x')$, the quadruple $(a,y',x',b)$ is a three-step walk. The conditions $a-y'\in P$ and $x'-y'\in P$ come from $y'\in N(a)\cap N(x')$, and $x'-b\in P$ comes from $x'\in M(b)$. Different pairs $(x',y')$ give different walks. Hence the number of walks is at least
$$
\frac{\delta|A_1|}{8}\cdot\lambda n\ >\ \frac{\delta}{8}\cdot\frac{\delta n}{6}\cdot\frac{\delta^3n}{256}=\frac{\delta^5n^2}{12288}.
$$
This holds for every $a\in A_1$ and every $b\in B_1$. $\square$

## Counting differences through popular triples

**Lemma 4.** With $A_1,B_1$ from Lemma 3,
$$
|A_1-B_1|\ \le\ \frac{12288\,|P|^3}{\delta^5n^2}\ \le\ 3\cdot2^{20}K^8\,n .
$$

**Proof.** Let $W=\delta^5n^2/12288$. For each $d\in A_1-B_1$ choose **one** pair $(a,b)\in A_1\times B_1$ with $a-b=d$. Consider the fibre
$$
F_d=\{(p_1,p_2,p_3)\in P^3:\ p_1-p_2+p_3=d\}.
$$
A three-step walk $(a,y',x',b)$ gives the triple
$$
p_1=a-y',\qquad p_2=x'-y',\qquad p_3=x'-b,
$$
which lies in $P^3$ and satisfies $p_1-p_2+p_3=a-b=d$. Since $a$ is fixed, the walk can be recovered from its triple by $y'=a-p_1$ and $x'=y'+p_2$. Thus distinct walks from $a$ to $b$ give distinct triples, and Lemma 3 gives $|F_d|\ge W$.

Two walks may share their middle vertices with walks for other endpoint pairs, and two endpoint pairs with the same difference may produce the same triple. Choosing one endpoint pair per difference avoids both kinds of double counting. Fibres for different values of $d$ are disjoint, because the value of $p_1-p_2+p_3$ determines $d$. Hence
$$
|A_1-B_1|\cdot W\le\sum_{d\in A_1-B_1}|F_d|\le|P|^3\le(2Kn)^3 .
$$
With $\delta^{-5}=32K^5$ this gives
$$
|A_1-B_1|\le\frac{8K^3n^3\cdot12288\cdot32K^5}{n^2}=3145728\,K^8n=3\cdot2^{20}K^8n. \qquad\square
$$

## The theorem

**Theorem (Balog–Szemerédi–Gowers, explicit form).** Let $G$ be a finite abelian group, let $A\subseteq G$ be nonempty, and let $K>0$ be real with $E(A)\ge|A|^3/K$. Then $K\ge1$, and there is $A'\subseteq A$ with
$$
|A'|\ \ge\ \frac{|A|}{12K}\ \ge\ \frac{|A|}{C K^{c}},\qquad |A'-A'|\ \le\ C K^{c}\,|A'|,
$$
where
$$
C=27\cdot2^{45}=949\,978\,046\,398\,464,\qquad c=18 .
$$

**Proof.** Lemma 1 gives $K\ge1$. Take $A'=A_1$ and the companion set $B_1$ from Lemma 3. We use Ruzsa's triangle inequality from the Plünnecke–Ruzsa companion, $|V-W|\,|U|\le|U+V|\,|U+W|$ for finite $U,V,W$, with
$$
U=-B_1,\qquad V=W=A_1 .
$$
Here $U+V=U+W=A_1-B_1$ and $|U|=|B_1|$, so
$$
|A_1-A_1|\,|B_1|\le|A_1-B_1|^2 .
$$
[Triangle inequality](17-plunnecke-ruzsa.md#ruzsas-triangle-inequality-and-the-difference-bound)

By Lemma 4 and $|B_1|\ge n/(8K)$,
$$
|A_1-A_1|\le\frac{(3\cdot2^{20}K^8n)^2}{n/(8K)}=9\cdot2^{43}K^{17}n .
$$
By Lemma 3, $n<12K|A_1|$, hence
$$
|A_1-A_1|<9\cdot2^{43}\cdot12\,K^{18}|A_1|=27\cdot2^{45}K^{18}|A_1| .
$$
Lemma 3 also gives $|A_1|>n/(12K)$. Since $C\ge12$ and $K\ge1$, we have $n/(12K)\ge n/(CK^{18})$. $\square$

The triangle inequality is the only input taken from an earlier page. The energy hypothesis is not converted into a doubling bound for $A$ itself, and Example 2 shows that no such bound exists.

## The constant ledger

| Quantity | Bound | Where |
|---|---|---|
| Edge density | $\delta=1/(2K)$, $e(A,A)\ge\delta n^2$ | Lemma 2 |
| Popular differences | $\lvert P\rvert\le2Kn$ | Lemma 2 |
| Left vertices of large degree | $\lvert N(x)\rvert\ge\delta n/2$ on $X_1$, and $e(X_1,A)\ge\delta n^2/2$ | Step 1 |
| Neighbourhood of $y_0$ | $\lvert S\rvert>\delta n/3$, thin pairs $t\le\eta\lvert S\rvert^2$ with $\eta=\delta/32$ | Step 2 |
| Codegree threshold | $\lambda n$ with $\lambda=\delta^3/256$ | Step 2 |
| First set | $\lvert A_1\rvert>\lvert S\rvert/2>\delta n/6=n/(12K)$ | Step 3 |
| Second set | $\lvert B_1\rvert\ge\delta n/4=n/(8K)$ | Step 4 |
| Walks per pair | $\ge\delta^5n^2/12288=n^2/(393216\,K^5)$ | Step 5 |
| Mixed difference set | $\lvert A_1-B_1\rvert\le3\cdot2^{20}K^8n$ | Lemma 4 |
| Final difference set | $\lvert A_1-A_1\rvert\le9\cdot2^{43}K^{17}n<27\cdot2^{45}K^{18}\lvert A_1\rvert$ | Theorem |

## Remarks

**The construction on Example 2.** There $\delta=17/128$ and $\lambda n=8(17/128)^3/256<10^{-4}$, so a pair is thin only when its codegree is $0$. Every vertex has a neighbour, so $X_1=A$. A noise vertex $y$ has $S_y=\{y\}$, while $S_0=\{0,1,2\}$, $S_1=S_2=I$ and $S_3=\{1,2,3\}$. Two left vertices of $I$ always have the common neighbour $1$ or $2$, so $I$ contains no thin pair. The largest summand in Step 2 is $16$, attained at $y_0=1$ and at $y_0=2$, and both give $S=I$. Step 3 keeps all of $S$, so $A_1=I$. In Step 4 the threshold is $\delta|A_1|/4=17/128$, so $B_1$ consists of the right vertices with a neighbour in $I$, namely $B_1=I$. Then $|A_1-B_1|=7$ and the triangle inequality reads $7\cdot4\le7^2$. The exact script in the run directory checks this computation and all numbers in the three examples. [Computation log](../sources/SOURCES.md#ch17-bsg-sources)

**The easy converse.** Small doubling implies large energy. Let $\rho(s)$ be the number of pairs $(a,b)\in A^2$ with $a+b=s$. Then $n^2=\sum_{s\in A+A}\rho(s)$, and Cauchy–Schwarz gives
$$
n^4\le|A+A|\sum_s\rho(s)^2=|A+A|\,E(A).
$$
So $|A+A|\le K|A|$ implies $E(A)\ge|A|^3/K$. The pinned Mathlib proves exactly this inequality as `Finset.le_card_add_mul_addEnergy` [Lean, read]. BSG is the converse for a large subset.

**Sums instead of differences.** Zhao states BSG with $|A'+A'|$. Our conclusion gives the sum form through the Plünnecke–Ruzsa corollary of the earlier companion. Apply it with $A'$ in place of $A$, $B=-A'$ and ratio $L=CK^{18}$, so that $|A'+B|=|A'-A'|\le L|A'|$. Then $|0B-2B|=|A'+A'|\le L^2|A'|$. The sum form therefore holds with constant $C^2$ and exponent $36$. [Plünnecke–Ruzsa corollary](17-plunnecke-ruzsa.md#ruzsas-triangle-inequality-and-the-difference-bound)

**Constants in the literature.** Balog and Szemerédi used the regularity lemma, which gives tower-type dependence. Gowers' Proposition 12 gives, for energy at least $c_0m^3$, a subset of size at least $c_0^{12}m/2^{19}$ whose difference set has at most $2^{38}m/c_0^{24}$ elements. His proof writes each difference of the subset in many ways as a signed sum of eight elements of $A$ and avoids the triangle inequality. With $c_0=1/K$ the exponents are $12$ and $24$. The exponents above are smaller, but we made no attempt to optimize them.

**This is not small tripling.** The small-tripling companion assumes $|3A|\le K|A|$ for a symmetric set and keeps the whole set. BSG assumes only a count of coincidences and must discard elements, as Example 2 shows. Neither statement implies the other without further input.

**Return to Behrend and P13.** This page is classical background. The P13 host witness comes from a Behrend sphere and its integer encoding. `hostThickExists` chooses the sphere with `Behrend.exists_large_sphere` and supplies the bounded-ratio exclusion `NoRel` through `noRel_image` [Lean, read]. Energy and `NoRel` measure different things. The interval $\{0,1,2,3\}$ of Example 2 has large energy and contains $0,1,2$, which violates `NoRel` at $L=2$ with $i=2$, $j=1$, since $1\cdot(2-0)=2\cdot(1-0)$. A search of the A2 sources found no use of additive energy, of Ruzsa's inequalities or of BSG. This page proves no new statement about the Riemann Hypothesis. [Host geometry](17-behrends-sphere-lemma-and-host-geometry.md) · [Pinned call sites](../sources/SOURCES.md#ch17-bsg-sources)
