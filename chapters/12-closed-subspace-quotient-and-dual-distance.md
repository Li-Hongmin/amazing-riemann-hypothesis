# Closed subspaces, quotient norms, and dual distance

**Chapter 12 companion to Hahn–Banach and Schwarz scalarization**

## Motivation

A norming functional measures a specified vector by one scalar evaluation. If vectors that differ by an element of a subspace $M$ represent the same data, a scalar measurement of those data must vanish on $M$. The relevant length is the smallest length one can approach among representatives of the same coset. This section proves that one scalar measurement achieves exactly that length. The ambient space $E$ is normed over $\mathbb K=\mathbb R$ or $\mathbb C$. Completeness enters the proof of completeness of the quotient. [Real and complex Hahn–Banach extension](12-real-complex-hahn-banach.md#one-functional-for-a-specified-vector)

## Two worked examples

**The diagonal in the maximum norm.** On $\mathbb K^2$ use $\|(a,b)\|_\infty=\max(|a|,|b|)$ and take $M=\{(t,t):t\in\mathbb K\}$. For the coordinate vectors the sum of the squared norms of their sum and difference is $2$, while twice the sum of their squared norms is $4$. Thus this norm fails the parallelogram identity. For every $t$,
$$
|a-b|\le |a-t|+|b-t|\le 2\max(|a-t|,|b-t|).
$$
At $t=(a+b)/2$ both distances equal $|a-b|/2$. Thus the quotient distance is $|a-b|/2$. The functional $F(u,v)=(u-v)/2$ vanishes on $M$, has norm at most one by the bound at $t=0$, and has norm one by testing $(1,-1)$. For $a\ne b$, set $\gamma=\overline{a-b}/|a-b|$, using ordinary real conjugation in the real case. Then $\gamma F(a,b)=|a-b|/2$. At $(3,-1)$ the midpoint representative is $(2,-2)$, the distance is $2$, and $F(3,-1)=2$. Every annihilating functional is a scalar multiple of $F$, since its coefficients sum to zero. Thus $[x]\mapsto F(x)$ identifies this quotient line isometrically with $\mathbb K$, and the annihilator unit ball consists exactly of $\lambda F$ with $|\lambda|\le1$.

**The null sequences in the bounded sequences.** Let $E=\ell^\infty(\mathbb N;\mathbb K)$ with the supremum norm, and let $c_0$ consist of sequences tending to zero. This is linear and closed. If $y$ is a supremum-norm limit of null sequences, approximate it to within $\epsilon/2$ by one such sequence, then take its tail bounded by $\epsilon/2$. The tail of $y$ is bounded by $\epsilon$. For a bounded sequence $y$ put $r=\limsup_{n\to\infty}|y_n|$. For any $m\in c_0$, the bound $|y_n|\le\|y-m\|_\infty+|m_n|$ gives $r\le\|y-m\|_\infty$. Taking $m=(y_1,\dots,y_N,0,\dots)$ gives $\|y-m\|_\infty=\sup_{n>N}|y_n|$, which decreases to $r$. Consequently $\|y+c_0\|=r$.

For a particular computation let $\omega=1$ over $\mathbb R$ and $\omega=i$ over $\mathbb C$. Set $x_1=5$, $x_{2n}=2\omega$ and $x_{2n+1}=-1$ for $n\ge1$. Removing $(5,0,0,\dots)$ gives norm $2$, and every null sequence leaves tail distance at least $2$. For an explicit formula for a witnessing functional, fix a free ultrafilter $\mathcal U$ on the positive integers and put
$$
L(y)=\overline\omega\lim_{n\to\mathcal U}y_{2n}.
$$
Such an ultrafilter is obtained by extending the cofinite filter by Zorn's lemma. For a bounded scalar sequence, the closures of its values on the sets in $\mathcal U$ have the finite intersection property in a compact scalar disk. A point in their intersection has the preimage of every neighborhood in $\mathcal U$. Indeed if a preimage were absent, its complement would belong to $\mathcal U$ and the values on the complement would stay in a closed set missing the point. Two distinct candidate limits would give disjoint neighborhoods with preimages in the filter, so the limit is unique. Intersections of the sets where two sequences are within prescribed tolerances of their limits prove additivity, and the same limit property gives scalar homogeneity. The limit agrees with an ordinary limit whenever it exists and has modulus at most the supremum of the sequence. Thus $L|_{c_0}=0$ and $\|L\|\le1$. The constant sequence $\omega$ gives norm one, and $L(x)=2$. Any choice of $\mathcal U$ gives that same value at this $x$.

## Definitions and the quotient norm

For a linear subspace $M\subseteq E$, two vectors are equivalent when their difference belongs to $M$. Write $Q=E/M$, $[x]=x+M$ and $q(x)=[x]$. Addition and scalar multiplication on representatives are well-defined because all changes in the representatives lie in $M$ and remain in $M$ under the two operations. The map $q$ is linear, surjective and has kernel $M$. Define
$$
d(x,M)=\inf_{m\in M}\|x-m\|,\qquad
p([x])=\inf_{u\in E,\ q(u)=[x]}\|u\|.
$$
The fibre of $[x]$ is exactly $\{x-m:m\in M\}$. Hence $p([x])=d(x,M)$. Each infimum is over a nonempty set bounded below by zero, with $p([x])\le\|x\|$.

**Lemma (norm and approximate lifting).** For any $a\in Q$ and $\epsilon>0$, there is a representative $u$ with $q(u)=a$ and $\|u\|<p(a)+\epsilon$. The function $p$ is a seminorm, and it is a norm exactly when $M$ is closed.

**Proof.** The representative exists by the defining property of the infimum. For $a,b\in Q$, choose representatives with norms below $p(a)+\epsilon/2$ and $p(b)+\epsilon/2$. Their sum represents $a+b$ and has norm below $p(a)+p(b)+\epsilon$. Letting $\epsilon$ decrease to zero proves the triangle inequality. For $\alpha\ne0$ the map $u\mapsto\alpha u$ is a bijection of the fibre of $a$ onto that of $\alpha a$, with inverse scaling by $1/\alpha$. Thus $p(\alpha a)=|\alpha|p(a)$. The case $\alpha=0$ uses the zero representative. Finally $p([x])=0$ exactly when every ball about $x$ meets $M$, which means $x\in\overline M$. The zero coset consists of the points of $M$, so definiteness is equivalent to $M=\overline M$. $\square$

Suppose henceforth that $M$ is closed until we discuss the boundary case. Write $\|a\|_Q=p(a)$. Then $q$ is contractive. Moreover $q(B_E(x,r))=B_Q(q(x),r)$ for every $r>0$. One inclusion is the contraction inequality. If $\|b-q(x)\|_Q<r$, apply approximate lifting to $b-q(x)$ with $\epsilon=r-\|b-q(x)\|_Q$ to get $u$ with $\|u\|<r$ and $q(x+u)=b$. This proves the reverse inclusion. The norm topology is the quotient topology because $q$ is continuous, open and surjective. If $Q\ne\{0\}$, a unit vector $a$ in $Q$ has representatives of norm below $1+\epsilon$ for every $\epsilon>0$, so $\|q\|\ge 1/(1+\epsilon)$. Hence $\|q\|=1$. If $Q=\{0\}$ then $q=0$ and its operator norm is zero.

**Lemma (completeness).** If $E$ is complete then $Q$ is complete.

**Proof.** Let $(a_j)_{j\ge1}$ be Cauchy in $Q$. Choose strictly increasing indices $j_n$ such that $\|a_j-a_k\|_Q<2^{-n}$ for all $j,k\ge j_n$. For each $n\ge1$ choose $v_n\in E$ representing $a_{j_{n+1}}-a_{j_n}$ with
$$
\|v_n\|<\|a_{j_{n+1}}-a_{j_n}\|_Q+2^{-n}<2^{1-n}.
$$
Choose any $u_1$ representing $a_{j_1}$ and set $u_{n+1}=u_n+v_n$. Induction gives $q(u_n)=a_{j_n}$ for this one sequence. For $k>n$,
$$
\|u_k-u_n\|\le\sum_{s=n}^{k-1}\|v_s\|\le 2^{2-n}.
$$
Thus $u_n$ converges in $E$ to some $u$. Continuity gives $a_{j_n}\to q(u)$. Given $\epsilon>0$, take a Cauchy tail with pairwise distances below $\epsilon/2$ and a member of the subsequence in that tail within $\epsilon/2$ of $q(u)$. The triangle inequality places the whole tail within $\epsilon$ of $q(u)$. This proves convergence of the original sequence. $\square$

## The dual of the quotient

Write $E'$ for the bounded scalar-linear functionals on $E$. The operator norm $\|L\|=\sup_{\|u\|\le1}|L(u)|$ is the least $C\ge0$ with $|L(u)|\le C\|u\|$ for all $u$, by scaling nonzero vectors to unit length. The **annihilator** is
$$
M^\perp=\{L\in E':L(m)=0\text{ for every }m\in M\}.
$$
This is an intersection of kernels of the continuous evaluations $L\mapsto L(m)$, since $|L(m)|\le\|L\|\|m\|$. It is a closed linear subspace of $E'$.

**Theorem (isometric descent). [Lean, read]** Pullback $T:Q'\to M^\perp$, $T(\ell)=\ell\circ q$, is a linear isometric bijection. Its inverse sends $L\in M^\perp$ to $\ell_L([x])=L(x)$.

**Proof.** Pullback is linear, vanishes on $M$ and has norm at most $\|\ell\|$ by contractivity of $q$. Fix $L\in M^\perp$. If $q(u)=q(v)$ then $u-v\in M$ and $L(u)=L(v)$, so $\ell_L$ is well-defined. The operations on representatives prove linearity. For every representative $u$ of $a\in Q$,
$$
|\ell_L(a)|=|L(u)|\le\|L\|\|u\|.
$$
Taking the infimum over this same fibre gives $|\ell_L(a)|\le\|L\|\|a\|_Q$, including $\|L\|=0$. This proves boundedness and $\|\ell_L\|\le\|L\|$. Since $\ell_L\circ q=L$, pullback gives the reverse inequality. For a given $\ell\in Q'$ its pullback descends to $\ell$ on every coset by surjectivity. Thus the maps are inverse and both preserve the norm. $\square$

**The fixed archive's norm comparison.** In A2, `GlobalTheory.dualQuotientEquivAnnihilator` precomposes with `U.mkQL` and descends with `U.liftQL`. It works on the seminormed quotient for every submodule $U$. Its polarity predicate is exactly vanishing on $U$. In the reverse inequality let $C=\|\ell\circ q\|$. Given $a\in Q$ and $\epsilon>0$, it chooses $u$ in the fibre of $a$ with $\|u\|<\|a\|_Q+\epsilon/(C+1)$. This yields $|\ell(a)|\le C\|a\|_Q+\epsilon$ because $C/(C+1)\le1$. The proof above takes the same bound directly over the fibre. The archive's two evaluation lemmas identify both directions on an original representative. [Fixed declaration and evaluation rules](../sources/SOURCES.md#ch12-quotient-dual-distance-sources)

## Separation and the distance formula

**Theorem (attainment by one functional).** For every $x\in E$,
$$
d(x,M)=\max_{L\in M^\perp,\ \|L\|\le1}|L(x)|.
$$
If $x\notin M$, there is one $L$ with $\|L\|=1$, $L|_M=0$ and $L(x)=d(x,M)>0$, with the positive real value viewed in $\mathbb K$.

**Proof.** Every admissible $L$ gives $|L(x)|=|L(x-m)|\le\|x-m\|$ for all $m\in M$, hence $|L(x)|\le d(x,M)$. If $Q=\{0\}$ then $M=E$ and the only admissible functional is zero. The distance and the maximum are both zero. If $Q\ne\{0\}$ and $x\in M$, every admissible functional has value zero at $x$, and the zero functional realizes the maximum. A norm-one functional also exists in that case by norming any nonzero coset and pulling back. If $x\notin M$, then $a=q(x)$ has positive norm. Apply the preceding chapter companion's pointwise norming theorem to $Q$ and $a$. It supplies a single $\ell\in Q'$ with $\|\ell\|=1$ and $\ell(a)=\|a\|_Q$. Pullback by $q$ preserves the norm and the value on this coset, so $L=\ell\circ q$ gives equality with the asserted sign. $\square$ [Pointwise norming theorem](12-real-complex-hahn-banach.md#one-functional-for-a-specified-vector)

In particular $M=\bigcap_{L\in M^\perp}\ker L$. For $x\notin M$, the same functional separates $x$ from $M$ by the hyperplane $\{y:\operatorname{Re}L(y)=d(x,M)/2\}$ in the underlying real space. In the complex case $\ker L$ itself is a closed complex hyperplane containing $M$ and excluding $x$.

**Reading on.** The bounded annihilator in the distance formula is weak-star compact. The companion proves that compactness and explains what it gives after the Hahn–Banach argument above has identified the distance and produced the signed witness. [Weak-star compactness of dual balls](12-weak-star-dual-ball-compactness.md#boundaries-and-reading-notes)

The other use of separation is to recover a given compact convex set from its extreme points. [Compact convex faces and extreme-point generation](12-compact-convex-faces-and-extreme-point-generation.md) proves this via successive maximizing faces and a final separation from the closed convex hull.

## Remarks on the hypotheses and the original scalarization

**If $M$ is nonclosed.** The quotient seminorm has kernel $\overline M/M$. The distance to $M$ equals the distance to $\overline M$: one inequality follows from inclusion and the other by approximating each point of $\overline M$ by points of $M$ and using continuity of the norm. The annihilators agree by continuity. Therefore the same maximum formula holds, and strict separation holds precisely for $x\notin\overline M$. For example, take $M=c_{00}$, the finitely supported sequences in $\ell^\infty$, and $x_n=1/n$. Truncation gives errors $1/(N+1)\to0$, while $x$ has infinite support. Every bounded $L$ that vanishes on $c_{00}$ vanishes on $x$, and the nonzero coset $[x]$ has zero seminorm. In this example $\overline{c_{00}}=c_0$ by truncation and closedness of $c_0$.

**A closed subspace can have an unattained distance.** In $\ell^1(\mathbb N;\mathbb K)$ put $F(y)=\sum_{n\ge1}(1-2^{-n})y_n$ and $M=\ker F$. The norm is one, by the upper bound for the series and its values tending to one on the unit vectors $e_n$. For every $y\ne0$,
$$
|F(y)|\le\|y\|_1-\sum_{n\ge1}2^{-n}|y_n|<\|y\|_1.
$$
Take $x=2e_1$ so that $F(x)=1$. The same coset consists of the vectors satisfying $F(y)=1$. It contains $e_n/(1-2^{-n})$ with norms tending to one. Every vector in it has norm strictly greater than one. Thus the distance is one and $F$ attains the dual maximum, while each representative has length strictly above the infimum. In a Hilbert space the earlier projection theorem gives an actual nearest point for every closed subspace. [Chapter 2, orthogonal projection and conditional expectation](02-functional-equations-and-primitive-characters.md#hilbert-projection-and-l2-conditional-expectation)

**An original use of approximate lifting.** In A2's `LineQuotientDeterminant.proof` the given complex line $S$ is spanned by $e\ne0$. For the given $f$, the proof already constructs a residual $h=f-ce$ orthogonal to $e$, with $c=\langle e,f\rangle/\langle e,e\rangle$ in the archive's convention. It needs $\|[f]\|=\|h\|$ for the two-column Gram determinant. Here $[h]=[f]$, so the quotient map gives $\|[f]\|\le\|h\|$. In the other direction the code lifts this same coset with budget $\|[f]\|+\epsilon$. Every such lift has the form $h+de$ and has norm at least $\|h\|$ by the residual's orthogonality. Letting $\epsilon$ decrease to zero identifies the quotient norm in the original result $\sqrt{\operatorname{Re}\det\operatorname{Gram}(e,f)}=\|e\|\|[f]\|$. [Original statement and call](../sources/SOURCES.md#ch12-quotient-dual-distance-sources)

**Returning to Schwarz.** For the original centered difference $a=f(z)-f(c)$ the subspace is $M=\{0\}$, so the quotient measurement recovers $\|a\|$. For $a\ne0$, hold the chosen complex-linear $L$ fixed on the whole affine-line disk in $t\mapsto L(f(c+t(z-c)))$. The norm-one bound controls the entire disk and the small-order condition, and $L(a)=\|a\|$ recovers the original vector estimate at $t=1$. When $a=0$, the estimate is immediate. With a closed $M$ and a map whose data are cosets, the same selection takes place at $q(a)$ and the scalar function is constant under addition of vectors in $M$ to the target values. The original A2 Schwarz and derivative calls use the ordinary target norm. [Higher-order Schwarz estimates](12-higher-order-banach-schwarz-estimates.md#the-scalar-quotient-and-the-full-ball-estimate)

**Sources and reading status.** Melrose's *Functional Analysis*, MIT 18.102, Spring 2020, Chapter 1 §5, printed pp. 19–20, states the norm and completeness result. Brezis gives the real annihilator and closure identity in §1.3, Proposition 1.9, printed p. 9. [Lean, read] applies to the cited fixed quotient and continuous-map production bodies at the ranges in the source register. The summable lifting argument and attained distance formula are the book's classical proofs assembled from those interfaces and the preceding norming theorem. The annihilator isometry follows the existing A2 statement. [Melrose](https://math.mit.edu/~rbm/18.102Sp20/Chapter1.pdf#page=19) · [Brezis](https://www.math.toronto.edu/almut/Brezis.pdf#page=24) · [Fixed declarations, credits and evidence](../sources/SOURCES.md#ch12-quotient-dual-distance-sources)
