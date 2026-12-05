# The discrete Loomis–Whitney inequality by entropy

**[Expository]** The [Brunn–Minkowski companion](./09-brunn-minkowski.md) compares the volume of a convex body with the volumes of its slices. The present companion asks the parallel question for a finite set of grid points. How many points can a finite set $E$ in a product $X_1\times\dots\times X_d$ have, if we only know how many points its coordinate projections have? The answer is the discrete Loomis–Whitney inequality. The proof below runs entirely through the Shannon entropy of a uniformly chosen point of $E$, and every step, including the conditioning inequality that carries the argument, is proved in full. Nothing here is formalized in the archive; the chapter is classical background to the finite-dimensional geometry of Chapter 9.

## Motivation

Loomis and Whitney proved in 1949 that a measurable body $K\subseteq\mathbb R^d$ satisfies $V_d(K)^{d-1}\le\prod_{i=1}^d V_{d-1}(\pi_iK)$, where $\pi_i$ deletes the $i$th coordinate. For $d=3$ this says that a body whose three shadows have area at most one has volume at most one. The unit cube shows that the constant cannot be improved. Replace Lebesgue measure by counting measure and the body by a finite set $E$ of grid points. Each projection $\pi_i(E)$ is again a finite set, and the inequality becomes
$$
|E|^{d-1}\ \le\ \prod_{i=1}^{d}|\pi_i(E)| .
$$
The exponent $d-1$ is forced by scaling. If every coordinate set is doubled, a box $E$ grows by $2^d$, its left side by $2^{d(d-1)}$, and each of the $d$ projections by $2^{d-1}$, so the right side also grows by $2^{d(d-1)}$. The proof we give is the entropy proof. A uniformly random point of $E$ has entropy $\log|E|$, its projections have entropy at most the logarithm of their support sizes, and a general inequality for joint entropies, due to Han and to Shearer, compares the $d$-coordinate entropy with the sum of the $(d-1)$-coordinate entropies. The purpose of writing the entropy proof in full is that each lemma is a finite sum identity or a single application of $\log v\le v-1$.

## Three calculations to keep in mind

Throughout, $\log$ is the natural logarithm, $[n]=\{0,1,\dots,n-1\}$, and $\pi_i$ deletes the $i$th coordinate.

**A box.** Let $E=[2]\times[3]\times[4]$, so $|E|=24$. Deleting the first coordinate gives $\pi_1(E)=[3]\times[4]$ with $12$ points, and similarly $|\pi_2(E)|=8$ and $|\pi_3(E)|=6$. The inequality reads $24^2=576\le 12\cdot8\cdot6=576$. This is an equality. In general, for $E=[n_1]\times\dots\times[n_d]$ the projection $\pi_i(E)$ is the product of the other $d-1$ factors, so
$$
\prod_{i=1}^d|\pi_i(E)|=\prod_{i=1}^d\prod_{j\ne i}n_j=\Bigl(\prod_{j=1}^d n_j\Bigr)^{d-1}=|E|^{d-1},
$$
because each $n_j$ appears in exactly $d-1$ of the inner products. Boxes attain equality in every dimension.

**The diagonal in three dimensions.** Let $E=\{(i,i,i):i\in[n]\}$ with $n\ge2$. Then $|E|=n$ and each projection is the diagonal $\{(i,i)\}$ of $[n]^2$, so $|\pi_i(E)|=n$. The inequality reads $n^2\le n^3$, strict by a factor $n$. In entropy terms, a uniform point $X$ of $E$ has $H(X)=\log n$, and so does each projection $X_{-i}$, since the projections are injective on $E$. The sum $\sum_iH(X_{-i})=3\log n$ exceeds $(d-1)H(X)=2\log n$ by exactly $\log n$.

**The even-parity four-point set.** Let $E=\{(a,b,c)\in\{0,1\}^3:a+b+c\equiv0\pmod 2\}$, that is
$$
E=\{(0,0,0),(0,1,1),(1,0,1),(1,1,0)\}.
$$
Deleting any coordinate leaves the two others, which range over all of $\{0,1\}^2$, so $|\pi_i(E)|=4$ for every $i$. The inequality reads $4^2=16\le 4^3=64$. The gap is a factor $4$, or $2\log2$ in the logarithmic form. Here $H(X)=\log4$ and each $H(X_{-i})=\log4$, since each projection is a bijection from $E$ onto $\{0,1\}^2$. The slack $\sum_iH(X_{-i})-2H(X)=6\log2-4\log2=2\log2$ is accounted for in the proof below by the three conditional entropies $H(X_i\mid X_{-i})$, each of which is $0$, since each fiber of $\pi_i$ on $E$ is a single point.

**Two dimensions.** For $d=2$ the inequality is $|E|\le|\pi_1(E)|\,|\pi_2(E)|$. Deleting the first coordinate records the second, so $E\subseteq\pi_2(E)\times\pi_1(E)$ and the bound is immediate, with equality exactly when $E$ is a product set. The L-shaped set $\{(0,0),(0,1),(1,0)\}$ has $3<2\cdot2$ and the diagonal of $[4]^2$ has $4<16$.

**No factor can be dropped.** For $d=3$, the product of only two projections does not bound $|E|^2$. The cube $E=\{0,1\}^3$ has $|E|^2=64$ while $|\pi_1(E)|\,|\pi_2(E)|=16$. More generally $E=\{0,1\}^2\times[n]$ has $|E|^2=16n^2$ against $|\pi_1(E)|\,|\pi_2(E)|=(2n)^2=4n^2$. All three projections are needed.

## Definitions

**Sets and projections.** Fix $d\ge2$ and finite sets $X_1,\dots,X_d$. Let $E\subseteq X_1\times\dots\times X_d$ be finite. For $i\in\{1,\dots,d\}$ the map $\pi_i$ sends $(x_1,\dots,x_d)$ to the $(d-1)$-tuple obtained by deleting $x_i$, and $\pi_i(E)$ is the image of $E$. For a subset $A\subseteq\{1,\dots,d\}$ write $x_A=(x_j)_{j\in A}$, and $x_{-i}=x_{\{1,\dots,d\}\setminus\{i\}}=\pi_i(x)$.

**Entropy of a finite distribution.** Let $S$ be a finite set and $p$ a probability vector on $S$, that is $p(s)\ge0$ and $\sum_sp(s)=1$. Its support is $\operatorname{supp}p=\{s:p(s)>0\}$. With the convention $0\log0=0$, the Shannon entropy is
$$
H(p)=-\sum_{s\in S}p(s)\log p(s)=\sum_{s\in\operatorname{supp}p}p(s)\log\frac1{p(s)} .
$$
The convention is the continuous extension of $u\log u$ from $u>0$, because $u\log u\to0$ as $u\downarrow0$. Every term of the second sum is strictly positive when $p(s)<1$ and zero when $p(s)=1$, so $H(p)\ge0$, with $H(p)=0$ exactly when $p$ is concentrated at one point.

**Random variables.** Let $(\Omega,\mathbb P)$ be a finite probability space and let $X,Y,Z$ be random variables with values in finite sets. Write $P(x)=\mathbb P(X=x)$, $P(x,y)=\mathbb P(X=x,Y=y)$ and so on. The entropy of $X$ is $H(X)=H(P_X)$, the entropy of its law, and the joint entropy $H(X,Y)$ is the entropy of the law of the pair $(X,Y)$. Since the law of a pair is a probability vector on the finite product of the value sets, no new definition is needed. In particular $H(X)$ depends only on the law of $X$, and if $f$ is injective on the set of values of positive probability then $H(f(X))=H(X)$, since $f$ merely relabels the support.

**Conditional entropy.** Define
$$
H(X\mid Y)=H(X,Y)-H(Y).
$$
This is the definition we use in all computations. The next lemma shows that it equals the average over $y$ of the entropy of the conditional law of $X$ given $Y=y$, so it is nonnegative.

**The uniform point of $E$.** When $E\ne\varnothing$, let $X=(X_1,\dots,X_d)$ be uniformly distributed on $E$, so $P(x)=1/|E|$ for $x\in E$ and $0$ otherwise. Then $X_{-i}=\pi_i(X)$ is a random variable with values in $\pi_i(E)$, and every point of $\pi_i(E)$ has positive probability, since it is the image of some point of $E$.

## Lemmas on finite entropy

**Lemma 1 (conditional entropy as an average).** For every $y$ with $P(y)>0$ let $p_y(x)=P(x,y)/P(y)$ be the conditional law of $X$ given $Y=y$. Then
$$
H(X\mid Y)=\sum_{y:P(y)>0}P(y)\,H(p_y)=-\sum_{(x,y):P(x,y)>0}P(x,y)\log\frac{P(x,y)}{P(y)} .
$$
In particular $H(X\mid Y)\ge0$, with equality exactly when $X$ is a function of $Y$ on the support, that is, when every $y$ with $P(y)>0$ has a single $x$ with $P(x,y)>0$.

*Proof.* If $P(x,y)>0$ then $P(y)\ge P(x,y)>0$, so $\log P(x,y)=\log P(y)+\log\bigl(P(x,y)/P(y)\bigr)$ for every pair in the support of the joint law. Multiply by $-P(x,y)$ and sum over the support. The left side is $H(X,Y)$. The first term on the right is $-\sum_y\log P(y)\sum_{x:P(x,y)>0}P(x,y)=-\sum_{y:P(y)>0}P(y)\log P(y)=H(Y)$, since summing $P(x,y)$ over $x$ gives $P(y)$, and the pairs with $P(x,y)>0$ for a fixed $y$ are exactly those contributing to that sum. The second term is the double sum displayed in the lemma. Regrouping it by $y$ and factoring $P(y)$ gives $\sum_yP(y)\sum_xp_y(x)\log(1/p_y(x))=\sum_yP(y)H(p_y)$. Each $H(p_y)\ge0$ with equality exactly when $p_y$ is a point mass, which gives the equality statement. $\square$

**Lemma 2 (chain rule).** For random variables $X_1,\dots,X_m$ with finite value sets,
$$
H(X_1,\dots,X_m)=\sum_{j=1}^mH(X_j\mid X_1,\dots,X_{j-1}),
$$
where for $j=1$ the conditioning is on the empty tuple and the term means $H(X_1)$.

*Proof.* By definition $H(X_j\mid X_1,\dots,X_{j-1})=H(X_1,\dots,X_j)-H(X_1,\dots,X_{j-1})$ for $j\ge2$, and the $j=1$ term is $H(X_1)$. The sum telescopes to $H(X_1,\dots,X_m)$. $\square$

The next lemma is the only analytic input. Everything after it is bookkeeping.

**Lemma 3 (the logarithm below its tangent).** For every real $v>0$, $\log v\le v-1$, with equality exactly when $v=1$.

*Proof.* For $v\ge1$, $\log v=\int_1^v\frac{dt}{t}\le\int_1^v dt=v-1$, because $1/t\le1$ on $[1,v]$. For $0<v<1$, $\log v=-\int_v^1\frac{dt}{t}\le-\int_v^1dt=v-1$, because $1/t\ge1$ on $[v,1]$. If $v\ne1$ the integrand differs from $1$ on an interval of positive length, so the inequality is strict. $\square$

The pinned Mathlib proves the same inequality as `Real.log_le_sub_one_of_pos` from $1+u\le e^u$ at $u=\log v$, and proves strict concavity of the logarithm as `Real.strictConcaveOn_log_Ioi` through the slope comparison $(\log z-\log y)/(z-y)<1/y$. We read both bodies at the archive pin; they supply this lemma but no entropy statement. [Pinned bodies and their actual archive consumers](../sources/SOURCES.md#ch09-discrete-loomis-whitney-sources)

**Lemma 4 (log-sum inequality).** Let $p$ and $q$ be probability vectors on a finite set $S$ with $\operatorname{supp}p\subseteq\operatorname{supp}q$. Then
$$
\sum_{s\in\operatorname{supp}p}p(s)\log\frac{p(s)}{q(s)}\ \ge\ 0,
$$
with equality exactly when $p=q$.

*Proof.* Apply Lemma 3 with $v=q(s)/p(s)>0$ for each $s\in\operatorname{supp}p$:
$$
\sum_{s\in\operatorname{supp}p}p(s)\log\frac{q(s)}{p(s)}\ \le\ \sum_{s\in\operatorname{supp}p}p(s)\Bigl(\frac{q(s)}{p(s)}-1\Bigr)=\sum_{s\in\operatorname{supp}p}q(s)-1\ \le\ 0 .
$$
The last step uses $\sum_{s\in\operatorname{supp}p}q(s)\le\sum_{s\in S}q(s)=1$. Multiplying by $-1$ gives the inequality. For equality, both steps must be equalities. The first forces $q(s)=p(s)$ for all $s\in\operatorname{supp}p$ by the equality case of Lemma 3. The second forces $q$ to have no mass outside $\operatorname{supp}p$. Together, $p=q$. $\square$

**Lemma 5 (conditioning does not increase entropy).** For random variables $X,Y,Z$ with finite value sets,
$$
H(X\mid Y,Z)\ \le\ H(X\mid Y).
$$
Taking $Y$ constant gives $H(X\mid Z)\le H(X)$, and then the definition gives subadditivity $H(X,Z)\le H(X)+H(Z)$.

*Proof.* Let $T$ be the set of triples $(x,y,z)$ with $P(y)>0$, and define two probability vectors on $T$ by
$$
p(x,y,z)=P(x,y,z),\qquad q(x,y,z)=\frac{P(x,y)\,P(y,z)}{P(y)} .
$$
The vector $p$ sums to $1$ because every triple of positive probability has $P(y)>0$. The vector $q$ is nonnegative and sums to $1$: for fixed $y$, summing $P(x,y)$ over $x$ gives $P(y)$ and summing $P(y,z)$ over $z$ gives $P(y)$, so $\sum_{x,z}q(x,y,z)=P(y)^2/P(y)=P(y)$, and summing over $y$ gives $1$. If $p(x,y,z)>0$ then $P(x,y)\ge P(x,y,z)>0$ and $P(y,z)>0$, so $q(x,y,z)>0$. Thus $\operatorname{supp}p\subseteq\operatorname{supp}q$ and Lemma 4 applies:
$$
0\ \le\ \sum_{(x,y,z):P(x,y,z)>0}P(x,y,z)\log\frac{P(x,y,z)\,P(y)}{P(x,y)\,P(y,z)} .
$$
Expand the logarithm into four terms and sum each against the weights $P(x,y,z)$ over the support. Summing $P(x,y,z)$ over the variables not appearing in a factor produces the marginal of that factor, exactly as in the proof of Lemma 1. The four sums are
$$
\sum P(x,y,z)\log P(x,y,z)=-H(X,Y,Z),\quad
\sum P(x,y,z)\log P(y)=-H(Y),
$$
$$
\sum P(x,y,z)\log P(x,y)=-H(X,Y),\quad
\sum P(x,y,z)\log P(y,z)=-H(Y,Z).
$$
Hence
$$
0\le -H(X,Y,Z)-H(Y)+H(X,Y)+H(Y,Z)=\bigl(H(X,Y)-H(Y)\bigr)-\bigl(H(X,Y,Z)-H(Y,Z)\bigr),
$$
and by the definition of conditional entropy the right side is $H(X\mid Y)-H(X\mid Y,Z)$. For constant $Y$ all terms involving $Y$ alone vanish and $H(X,Y)=H(X)$, $H(Y,Z)=H(Z)$, which gives the two stated consequences. $\square$

The equality case of Lemma 4 shows that $H(X\mid Y,Z)=H(X\mid Y)$ exactly when $P(x,y,z)P(y)=P(x,y)P(y,z)$ on the support, that is, when $X$ and $Z$ are conditionally independent given $Y$. We do not need this refinement below.

**Lemma 6 (support bound).** If $p$ is a probability vector on a finite set $S$ with $m=|\operatorname{supp}p|$ positive coordinates, then $H(p)\le\log m$, with equality exactly when $p$ is uniform on its support. Consequently, a random variable $X$ with values in a finite set $S$ satisfies $H(X)\le\log|S|$.

*Proof.* Let $q$ be the uniform vector on $\operatorname{supp}p$, so $q(s)=1/m$ there and $0$ elsewhere, and $\operatorname{supp}p\subseteq\operatorname{supp}q$. Lemma 4 gives
$$
0\le\sum_{s\in\operatorname{supp}p}p(s)\log\bigl(m\,p(s)\bigr)=\log m\sum_{s\in\operatorname{supp}p}p(s)+\sum_{s\in\operatorname{supp}p}p(s)\log p(s)=\log m-H(p),
$$
with equality exactly when $p=q$. For the consequence, the support of the law of $X$ has at most $|S|$ points and $\log$ is increasing. $\square$

For the uniform vector itself, $H(p)=\sum_{s}\frac1m\log m=\log m$, so the bound is attained. The [Fourier uncertainty companion](./FINITE_FOURIER_SHANNON_ENTROPY_TEXTBOOK_EN.md#recovering-the-support-product-expository) proves the same support bound by Jensen's inequality for the concave logarithm, and the [Sanov companion](./12-sanov-finite-alphabet-method-of-types.md#definitions-and-statement) proves the same Gibbs inequality on its way to the rate function.

## The entropy inequality of Han and Shearer

**Theorem 1 (uniform Shearer inequality).** Let $X=(X_1,\dots,X_d)$ be a random vector with finite value sets, $d\ge2$, and let $X_{-i}$ denote the $(d-1)$-tuple with the $i$th coordinate deleted. Then
$$
(d-1)\,H(X_1,\dots,X_d)\ \le\ \sum_{i=1}^dH(X_{-i}) .
$$

*Proof.* Fix $i$. List the coordinates of $X_{-i}$ in increasing order of their index $j\ne i$ and apply the chain rule, Lemma 2, in that order:
$$
H(X_{-i})=\sum_{j\ne i}H\bigl(X_j\ \big|\ X_k,\ k<j,\ k\ne i\bigr).
$$
Compare the $j$th term with $H(X_j\mid X_1,\dots,X_{j-1})$, the $j$th term of the chain rule for the full vector. If $j<i$, the two conditioning tuples are identical, since no index $k<j$ equals $i$. If $j>i$, the full conditioning tuple is the tuple $(X_k)_{k<j,k\ne i}$ together with the extra variable $X_i$. Lemma 5 with $Y=(X_k)_{k<j,k\ne i}$ and $Z=X_i$ gives
$$
H(X_j\mid X_1,\dots,X_{j-1})\ \le\ H\bigl(X_j\ \big|\ X_k,\ k<j,\ k\ne i\bigr).
$$
So in both cases the $j$th term of $H(X_{-i})$ is at least $H(X_j\mid X_1,\dots,X_{j-1})$, and
$$
H(X_{-i})\ \ge\ \sum_{j\ne i}H(X_j\mid X_1,\dots,X_{j-1}).
$$
Now sum over $i$. Each index $j$ is different from exactly $d-1$ of the indices $i$, so the term $H(X_j\mid X_1,\dots,X_{j-1})$ appears $d-1$ times:
$$
\sum_{i=1}^dH(X_{-i})\ \ge\ (d-1)\sum_{j=1}^dH(X_j\mid X_1,\dots,X_{j-1})=(d-1)H(X_1,\dots,X_d),
$$
the last equality being the chain rule for the full vector. $\square$

For $d=3$ the proof reads as follows. The chain rule gives $H(X_1,X_2)=H(X_1)+H(X_2\mid X_1)$, $H(X_1,X_3)=H(X_1)+H(X_3\mid X_1)$ and $H(X_2,X_3)=H(X_2)+H(X_3\mid X_2)$. Lemma 5 gives $H(X_2)\ge H(X_2\mid X_1)$, $H(X_3\mid X_1)\ge H(X_3\mid X_1,X_2)$ and $H(X_3\mid X_2)\ge H(X_3\mid X_1,X_2)$. Adding, the three pair entropies sum to at least $2H(X_1)+2H(X_2\mid X_1)+2H(X_3\mid X_1,X_2)=2H(X_1,X_2,X_3)$.

In the even-parity example all three conditional entropies of the form $H(X_j\mid X_{-j})$ vanish, and the slack $2\log2$ in Theorem 1 comes from $H(X_2)-H(X_2\mid X_1)=0$, $H(X_3\mid X_1)-H(X_3\mid X_1,X_2)=\log2-0$ and $H(X_3\mid X_2)-H(X_3\mid X_1,X_2)=\log2-0$. Indeed $X_1,X_2$ are independent fair bits and $X_3$ is determined by them, while $X_3$ given $X_1$ alone is still a fair bit.

## The discrete Loomis–Whitney inequality

**Theorem 2 (discrete Loomis–Whitney).** Let $d\ge2$ and let $E\subseteq X_1\times\dots\times X_d$ be a finite set. Then
$$
|E|^{d-1}\ \le\ \prod_{i=1}^d|\pi_i(E)| .
$$

*Proof.* If $E=\varnothing$, then every $\pi_i(E)$ is empty, both sides are $0$, and the inequality holds; here $d\ge2$ is used so that $0^{d-1}=0$. If $|E|=1$, each projection is a single point and both sides are $1$.

Let $|E|\ge2$ and let $X=(X_1,\dots,X_d)$ be uniformly distributed on $E$. Its law assigns $1/|E|$ to each point of $E$, so by the computation after Lemma 6,
$$
H(X)=\sum_{x\in E}\frac1{|E|}\log|E|=\log|E| .
$$
The projection $X_{-i}=\pi_i(X)$ takes values in the finite set $\pi_i(E)$, so Lemma 6 gives $H(X_{-i})\le\log|\pi_i(E)|$. Theorem 1 then gives
$$
(d-1)\log|E|=(d-1)H(X)\le\sum_{i=1}^dH(X_{-i})\le\sum_{i=1}^d\log|\pi_i(E)|=\log\prod_{i=1}^d|\pi_i(E)| .
$$
Exponentiate; the exponential is increasing. $\square$

**The case $d=2$.** For $d=2$ the inequality $|E|\le|\pi_1(E)|\,|\pi_2(E)|$ has the direct proof $E\subseteq\pi_2(E)\times\pi_1(E)$ given earlier. In the entropy proof, Theorem 1 reduces to subadditivity $H(X_1,X_2)\le H(X_1)+H(X_2)$, and the two support bounds give $\log|E|\le\log|\pi_2(E)|+\log|\pi_1(E)|$, where $X_1$ takes values in $\pi_2(E)$ and $X_2$ in $\pi_1(E)$. Equality holds exactly when $E$ is a product set: if $E=A\times B$ the two sides are both $|A||B|$, and if equality holds then $E$ exhausts $\pi_2(E)\times\pi_1(E)$.

**Equality for boxes.** For $E=[n_1]\times\dots\times[n_d]$ the calculation in the examples gives equality directly. The entropy proof is also tight at every step: the coordinates of a uniform point of a box are independent and each $X_j$ is uniform on $[n_j]$, so every conditioning in Lemma 5 is an equality by the independence remark after that lemma, and each projection $X_{-i}$ is uniform on the box $\pi_i(E)$, so Lemma 6 is an equality as well. For the box $[2]\times[3]\times[4]$, the fiber of $\pi_1$ above every point of $[3]\times[4]$ has exactly two points, so $H(X_1\mid X_{-1})=\log2=H(X_1)$.

**Strict gaps.** For the three-dimensional diagonal the left side is $n^2$ and the right side is $n^3$. In the proof, each $H(X_{-i})=\log n$ equals $\log|\pi_i(E)|$, so Lemma 6 is tight, and all the slack sits in Theorem 1: $2\log n$ against $3\log n$. For the even-parity set the left side is $16$ and the right side $64$, again with Lemma 6 tight and Theorem 1 contributing the slack $2\log2$ computed above.

**Sharpness and what is not claimed.** Boxes show that the inequality cannot be improved by any constant factor and that the exponent $d-1$ cannot be raised. The cube $\{0,1\}^3$ shows that no projection can be omitted from the product. We do not classify all sets with equality in Theorem 2, and we do not treat the weighted or non-uniform versions of Shearer's inequality, where each coordinate lies in at least $k$ of a family of index sets.

## Notes

**The continuous theorem and the Hölder route.** Loomis and Whitney stated their inequality for measurable sets with the $(d-1)$-dimensional measures of the projections. The discrete version follows from their argument applied to unions of unit cubes centered at the grid points, and the continuous version follows from the discrete one by approximation; we do not carry out either passage here. Zhao's text proves a three-variable generalized Hölder inequality, $\int f(x,y)g(x,z)h(y,z)\le\lVert f\rVert_2\lVert g\rVert_2\lVert h\rVert_2$, and derives the projection inequality $|K|^2\le|\pi_{xy}K|\,|\pi_{xz}K|\,|\pi_{yz}K|$ from it, attributing it to Loomis and Whitney and pointing to Shearer's inequality as the entropy generalization. The present chapter takes the entropy route instead, because its lemmas are finite sums.

**Han and Shearer.** Theorem 1 is the case $k=d-1$ of Shearer's inequality: if every index $j\in\{1,\dots,d\}$ lies in at least $k$ of the sets $A_1,\dots,A_s$, then $k\,H(X_1,\dots,X_d)\le\sum_jH(X_{A_j})$. Here the sets are the $d$ complements of singletons, each index lying in exactly $d-1$ of them. The same proof works in general after choosing one linear order of the coordinates and applying Lemma 5 to drop the missing indices from each conditioning tuple. Han's 1978 paper on entropy inequalities for sub-tuples is the earlier reference, cited here through its bibliographic record only. Zhao attributes the general form to the 1986 paper of Chung, Graham, Frankl and Shearer.

**Why the conditioning lemma carries the proof.** The chain rule and the support bound are identities and a single application of Lemma 4. The one inequality that is not a rearrangement is Lemma 5, which is Lemma 4 applied to the joint law against the law $P(x,y)P(y,z)/P(y)$ with the same $Y$-marginal. Writing this comparison vector out explicitly is what makes the proof self-contained; the alternative is the concavity of $u\mapsto-u\log u$ and Jensen's inequality, which the pinned Mathlib provides as `Real.strictConcaveOn_negMulLog` and `ConcaveOn.le_map_sum`.

**Chapter 9 interface and attribution.** The traced P9 proof bodies, the slope inequality in `HarderNarasimhanProofs/SlopeIneq.lean`, the mean slope comparison in `SlopeIneqMean.lean`, and the chain height bounds in `DivisionHeightBoundStatement.lean`, use saturation, degree comparisons and placewise operator norms. None of them counts grid points by projections, and the archive contains no entropy definition and no Loomis–Whitney or Shearer statement; the only match for the word is an unrelated `EntropyBound` proposition in the size-window module. The archive does consume the pinned real inequalities that stand behind Lemma 3 and Lemma 6: Jensen for the concave logarithm in a heights-kernel mean bound, weighted AM–GM in a small-saturating-vector bound, and the finite Hölder inequality with exponent two in an Arakelov upper bound. Those calls are recorded in the source map as the actual Lean supply; the entropy argument itself is classical and carries no formal dependency. This companion does not change the reading level of Chapter 9 or any input status recorded in the proof map. [Pinned declarations and actual consumers](../sources/SOURCES.md#ch09-discrete-loomis-whitney-sources)

Loomis and Whitney published the inequality in 1949; Han's entropy inequalities appeared in 1978; the lemma named after Shearer appeared in the 1986 paper of Chung, Graham, Frankl and Shearer; Zhao's text records both the Hölder and the entropy routes and states the general form as Theorem 5.5.17. [Loomis–Whitney, 1949](https://doi.org/10.1090/S0002-9904-1949-09320-5) · [Chung–Graham–Frankl–Shearer, 1986](https://doi.org/10.1016/0097-3165(86)90019-1) · [Han, 1978](https://doi.org/10.1016/S0019-9958(78)90275-9) · [Zhao, Graph Theory and Additive Combinatorics](https://yufeizhao.com/gtacbook/gtacbook.pdf#page=215) · [Claim-by-claim source map](../sources/SOURCES.md#ch09-discrete-loomis-whitney-sources)

**Reading route.** Allow 15 minutes for the three calculations, 30 minutes for Lemmas 1–6, and 20 minutes for the two theorems. As a check, redo the even-parity bookkeeping with the coordinate order $3,1,2$ in place of $1,2,3$ and verify that the slack $2\log2$ is unchanged, then verify that for the cube $\{0,1\}^3$ the two-projection product $16$ is smaller than $|E|^2=64$. The exact integer checks for every example above are reproduced by the run script recorded in the source map.
