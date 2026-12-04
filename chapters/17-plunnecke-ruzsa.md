# Chapter 17 companion. Plünnecke–Ruzsa via Petridis

**[Expository]** We prove the fixed-subset growth and iterated difference bounds for finite abelian groups. Plünnecke established the growth bound, Ruzsa extended it to differences, and Petridis gave the translate-by-translate proof used here. Mathlib has the core proofs at the book's fixed pin. [Classical sources and pinned declarations](../sources/SOURCES.md#ch17-plunnecke-ruzsa-sources)

## Motivation

Cauchy–Davenport gives a lower bound for a single sumset in prime order. Kneser gives a lower bound in terms of the subgroup of translations preserving the sumset. A different question arises when one addition is known to be cheap. If $|A+B|$ is at most $K|A|$, how large can repeated sums of $B$ and differences between them become? The useful starting set is a subset of $A$ that has the smallest one-step growth ratio. The proof explains why its one-step bound survives every finite union of translates. [Cauchy–Davenport](17-cauchy-davenport.md) · [Kneser](17-kneser.md)

## Two calculations by hand

**Periodic equality modulo $8$.** Take $H=\{0,2,4,6\}$ and $A=B=X=H$. Adding an even residue permutes these four entries, so $A+B=H$ and $K=1$. For every positive $m$, the set $mB$ of sums of $m$ entries is $H$. Closure gives inclusion in $H$, and any $h\in H$ occurs as $h+0+\cdots+0$. The zero-fold sumset is $\{0\}$. Thus $X+mB=H$ for every $m\ge0$. Also $mB-nB=H$ whenever $m+n>0$, since $-H=H$ and $H-H=H$. In particular $2B-3B=\{0,2,4,6\}$ and both bounds are equalities. At $(m,n)=(0,0)$ the difference set has one element.

**Strict bounds modulo $11$.** Take $A=\{0,1,2\}$ and $B=\{0,1\}$. The two translates of $A$ give $A+B=\{0,1,2,3\}$, so $K=4/3$. Every nonempty $Z\subseteq A$ gains at least one element on adding $B$, since $1+\max Z$ belongs to $Z+B$ and lies outside $Z$. Consequently $|Z+B|/|Z|\ge 1+1/|Z|\ge 4/3$, with equality for $X=A$. Now
$$
2B=\{0,1,2\},\qquad X+2B=\{0,1,2\}\cup\{1,2,3\}\cup\{2,3,4\}=\{0,1,2,3,4\}.
$$
For $2B-B$ the two rows are $\{0,1,2\}$ and $\{10,0,1\}$. Their union is $\{0,1,2,10\}$. The growth bound is strict since $5<(4/3)^2\cdot 3=16/3$. The difference bound is strict since $4<(4/3)^3\cdot 3=64/9$.

## Definitions and the minimizing subset

Let $G$ be a finite abelian group in additive notation. For subsets $S,T\subseteq G$, put
$$
S+T=\{s+t:s\in S,\ t\in T\},\qquad S-T=\{s-t:s\in S,\ t\in T\}.
$$
For an integer $m\ge0$, define $0B=\{0\}$ and $(m+1)B=mB+B$. The summands may repeat, and each resulting group element is counted once. Translation by any $c\in G$ is a bijection, with inverse translation by $-c$. A sum with an empty factor is empty.

Fix nonempty $A,B\subseteq G$ and a real $K$ satisfying $|A+B|\le K|A|$. Choose $X$ attaining
$$
K_0=\min_{\varnothing\ne Z\subseteq A}\frac{|Z+B|}{|Z|}=\frac{|X+B|}{|X|}.
$$
The collection being minimized over is finite and contains $A$, so $K_0\le |A+B|/|A|\le K$. For any $b\in B$, the translate $Z+b$ is contained in $Z+B$ and has size $|Z|$, so $K_0\ge1$. We have $|D+B|\ge K_0|D|$ for every $D\subseteq X$, by minimality for nonempty $D$ and by $0=0$ for empty $D$.

## Petridis' lemma

**Lemma.** The same $X$ satisfies $|X+B+C|\le K_0|X+C|$ for every finite $C\subseteq G$.

**Proof.** For $C=\varnothing$ both cardinalities are zero. Otherwise enumerate $C=\{c_1,\ldots,c_r\}$, set $S_0=\varnothing$ and write $S_i=S_{i-1}\cup(X+c_i)$. Pull back the overlap of the new translate and the old union by setting
$$
D_i=\{x\in X:x+c_i\in S_{i-1}\},\qquad E_i=X\setminus D_i.
$$
Then $S_i\setminus S_{i-1}=E_i+c_i$, so $|X+C|=\sum_{i=1}^r |E_i|$.

Now let $T_i=S_i+B$. The points in $D_i+c_i$ were already in $S_{i-1}$, so $D_i+B+c_i\subseteq T_{i-1}$. Hence
$$
T_i\setminus T_{i-1}\subseteq (X+B+c_i)\setminus(D_i+B+c_i).
$$
There can be additional overlaps among the sums. Since $D_i+B\subseteq X+B$, translation and minimality give
$$
|T_i\setminus T_{i-1}|
\le |X+B|-|D_i+B|
\le K_0|X|-K_0|D_i|
=K_0|E_i|.
$$
In this subtraction it is the **lower** bound for the expanded overlap that gives the upper bound for new points. Summing the increments from $T_0=\varnothing$ to $T_r=X+B+C$ proves the lemma. The argument includes a translate with $E_i=\varnothing$, which contributes no new points on either side. $\square$

In the modulo $11$ example, take $C=\{0,1\}$ in that order. At the second translate, $D_2=\{0,1\}$ and $E_2=\{2\}$. The expanded overlap $D_2+B+1=\{1,2,3\}$ is contained in the first expanded translate $X+B=\{0,1,2,3\}$. The only new point is $4$, in agreement with $|X+B|-|D_2+B|=4-3=1$.

## One subset for every sumset

**Theorem (Plünnecke, in Petridis' form).** Under the assumptions above there exists a nonempty $X\subseteq A$ such that for all integers $m\ge0$,
$$
|X+mB|\le K_0^m|X|\le K^m|X|.
$$

**Proof.** Choose $X$ once, as above. For $m=0$ we have $X+0B=X$. For each $j\ge0$ use the lemma with $C=jB$. Associativity and commutativity give
$$
|X+(j+1)B|\le K_0|X+jB|.
$$
Induction now gives the result. $\square$

## Ruzsa's triangle inequality and the difference bound

**Lemma (Ruzsa).** For finite $U,V,W\subseteq G$,
$$
|V-W|\,|U|\le |U+V|\,|U+W|.
$$

**Proof.** For each $d\in V-W$ choose one representation $d=v_d-w_d$ with $v_d\in V$ and $w_d\in W$. Use the map
$$
(d,u)\longmapsto (u+v_d,u+w_d)
$$
from $(V-W)\times U$ into $(U+V)\times(U+W)$. From an image pair $(p,q)$, recover $d=p-q$ by cancellation, then recover $u=p-v_d$ using the chosen representative for that $d$. This is an injection, including the case of an empty domain. Counting its domain and codomain proves the inequality. $\square$

**Corollary (Plünnecke–Ruzsa).** For all integers $m,n\ge0$,
$$
|mB-nB|\le K_0^{m+n}|X|\le K^{m+n}|A|.
$$

**Proof.** Apply the triangle inequality with $U=X$, $V=mB$ and $W=nB$. Both factors on the right use exactly the $X$ chosen by minimization. Thus
$$
|mB-nB|\,|X|\le |X+mB|\,|X+nB|\le K_0^{m+n}|X|^2.
$$
Divide by $|X|>0$, then use $|X|\le|A|$ and $1\le K_0\le K$. If $n=0$ the difference set is $mB$, and if $m=0$ it is $-nB$. If both vanish it is $\{0\}$ and the claimed inequality is $1\le |A|$. $\square$

## Remarks

**The original set can expand faster, and the minimizing witness matters.** Work modulo $21$. Let $H=\{0,3,6,9,12,15,18\}$, $B=\{0,3,9\}$ and $A=H\cup(1+H)\cup\{2\}$. The first two cosets are invariant under $B$. The singleton contributes $2+B=\{2,5,11\}$, giving $|A+B|=14+3=17$ and $K=17/15$. The three rows of $2B$ are $\{0,3,9\}$, $\{3,6,12\}$ and $\{9,12,18\}$, giving $2+2B=\{2,5,8,11,14,20\}$. Thus $|A+2B|=20$, which exceeds $K|A+B|=K^2|A|=289/15$. The choice $A$ meets the one-step hypothesis but fails already at the second step.

Here $K_0=1$, and both $H$ and $H\cup(1+H)$ are minimizers. At level one, choose $X_1=H$. At level two, choose $X_2=H\cup(1+H)$. Each has expansion ratio $1$ at every level relative to its own size, but $|X_2+2B|=14>K|X_1+B|=119/15$. The two valid fixed-witness estimates cannot be chained across that switch. For the same reason, the injection uses one middle set on both sides of the pair.

**Expansion ratio one.** If $K_0=1$, then $X+B=X+b$ for every $b\in B$, since each translate is contained in $X+B$ and has the same size. Fix $b_0\in B$. The differences $b-b_0$ preserve $X$, so every sum of $m$ elements of $B$ translates $X$ to $X+mb_0$, where $mb_0$ is the sum of $m$ copies of one group element. Thus all growth inequalities with $K_0$ are equalities, including at $m=0$. Periods and collisions are allowed throughout the proof. Cancellation in the triangle injection takes place in the group, including when the elements are residues.

**The covering lemma answers another question.** Ruzsa's covering lemma gives $F\subseteq B$ with $|F|\le K$ and $B\subseteq F+(A-A)$. Indeed, choose a maximal family of pairwise disjoint translates $f+A$ with $f\in B$. Their union lies in $A+B$, so $|F||A|\le |A+B|$. Every $b+A$ meets one of these translates by maximality and nonemptiness of $A$, giving $b=f+a'-a$ for some $a,a'\in A$. This covers $B$ by few translates of a difference set. The proof of the iterated difference bound above uses the triangle inequality. [Covering source](../sources/SOURCES.md#ch17-plunnecke-ruzsa-sources)

**Return to Behrend and P13.** The hypothesis of small growth gives upper bounds on the number of distinct sums and differences. Behrend's construction produces a large set avoiding nontrivial three-term arithmetic progressions. The host variant asks for the stronger bounded-ratio exclusion `NoRel` on integer representatives together with a range constraint. For example, the periodic equality case above has expansion ratio one and contains the progression $0,2,4$. In the pinned host construction, `hostThickExists` obtains its witness from the large sphere and the encoding, and `thickFrame2` passes its range and relation properties to the host construction. [Chapter 17 motivation and host geometry](17-behrends-sphere-lemma-and-host-geometry.md#1712-why-greedysidon-sets-fail-polynomially-while-behrend-spheres-win--and-the-two-behrend-threads) · [Pinned host calls](../sources/SOURCES.md#ch17-plunnecke-ruzsa-sources)
