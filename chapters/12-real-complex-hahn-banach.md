# Real and complex Hahn–Banach extension

**§12.4.4 · A norming functional for Schwarz scalarization**

## Motivation

In the Schwarz estimate, fix the evaluation point $z$ and form the target vector $a=f(z)-f(c)$. We need one continuous complex-linear functional $L$ with $L(a)=\|a\|$ and $\|L\|\le1$. The equality recovers the vector norm at $z$. The bound controls the same scalar function throughout the disk. On the line through $a$ the functional is easy to write down. Hahn–Banach extends it to all values of $f$ with the same bound. [Higher-order Schwarz estimates](12-higher-order-banach-schwarz-estimates.md#the-scalar-quotient-and-the-full-ball-estimate)

## Two worked examples

**Euclidean norm on $\mathbb C^2$.** Put $v=(1+i,2)$, so $\|v\|_2=\sqrt{6}$. On $\mathbb C v$ prescribe $\lambda v\mapsto\lambda\sqrt{6}$. On the ambient space take
$$
L(z_1,z_2)=\frac{(1-i)z_1+2z_2}{\sqrt{6}}.
$$
Writing $B=(1-i)z_1+2z_2$, expansion gives
$$
6(|z_1|^2+|z_2|^2)-|B|^2=|2z_1-(1+i)z_2|^2.
$$
Thus $|L(z)|\le\|z\|_2$. Substitution gives $L(v)=(2+4)/\sqrt{6}=\sqrt{6}$ and $L(v/\sqrt{6})=1$, so the norm is exactly one. For $z_j=x_j+i y_j$ the real part is $u(z)=(x_1+y_1+2x_2)/\sqrt{6}$. Since $u(iz)=(-y_1+x_1-2y_2)/\sqrt{6}$, the formula $u(z)-iu(iz)$ recovers this same $L$. For example, at $z=(i,1)$ it gives $u(z)=3/\sqrt{6}$ and $u(iz)=-1/\sqrt{6}$, hence $L(z)=(3+i)/\sqrt{6}$ with squared modulus $10/6\le2=\|z\|_2^2$. For the vector $v=(3,4)$ in the earlier Schwarz example, the Euclidean formula gives $(3z_1+4z_2)/5$. [Vector monomial example](12-higher-order-banach-schwarz-estimates.md#two-worked-examples)

**Many extensions in the $\ell^1$ norm.** Use $\|(z_1,z_2)\|_1=|z_1|+|z_2|$ and prescribe $L_0(z_1,0)=z_1$. First consider the real plane in $\mathbb C^2$. Extending $(x,0)\mapsto x$ from the first real axis with norm at most one requires the value $b$ at $(0,1)$ to satisfy
$$
x-(|x|+1)\le b\le |x|+1-x\qquad(x\in\mathbb R).
$$
These bounds come from the tests at $(x,-1)$ and $(x,1)$, and homogeneity gives all tests at nonzero second coordinate by rescaling to one of those cases. For $x\ge0$ the bounds are $-1$ and $1$. For $x<0$ their interval contains $[-1,1]$. Hence the real extension interval is exactly $[-1,1]$.

On the complex space every complex-linear extension has the form $L_b(z_1,z_2)=z_1+bz_2$ with $b\in\mathbb C$. The triangle inequality gives $|L_b(z)|\le\max(1,|b|)\|z\|_1$. Testing $(1,0)$ and $(0,1)$ gives the two reverse bounds, so $\|L_b\|=\max(1,|b|)$. The full set of norm-preserving extensions is $|b|\le1$. For $b=i$, the real part is $u(z)=x_1-y_2$ with $u(iz)=-y_1-x_2$. Recovery gives $z_1+iz_2$. At $(0,1)$ this extension takes value $i$ while the extension for $b=0$ takes value zero. Both have norm one and both take value one at $(1,0)$.

## Definitions

A real-valued function $p$ on a real vector space $E$ is **sublinear** if $p(x+y)\le p(x)+p(y)$ and $p(tx)=tp(x)$ for all $x,y\in E$ and $t\ge0$. In particular $p(0)=0$. A seminorm $q$ on a real or complex vector space satisfies the triangle inequality and $q(\alpha x)=|\alpha|q(x)$ for all scalars, and takes nonnegative real values. A norm has the additional property that $q(x)=0$ implies $x=0$.

For a scalar linear functional $F$ bounded by some $Cq$ with $C\ge0$, put $\|F\|=\sup_{q(x)\le1}|F(x)|$. This is the least nonnegative $C$ with $|F(x)|\le Cq(x)$ for all $x$. Scaling by $1/q(x)$ proves the assertion on $q(x)>0$. If $q(x)=0$ every real multiple of $x$ is in the unit ball, and boundedness forces $F(x)=0$. A pointwise bound gives continuity by applying it to $x-y$. Conversely, continuity at zero gives some $\delta>0$ such that $q(x)<\delta$ implies $|F(x)|<1$. On $q(x)>0$, applying this to $\delta x/(2q(x))$ gives $|F(x)|\le 2q(x)/\delta$. On $q(x)=0$ continuity bounds all scalar multiples and again forces $F(x)=0$.

## Real extension under sublinear domination

**Lemma (one new direction).** Let $M\subset E$ be a real linear subspace and let $f:M\to\mathbb R$ be linear with $f\le p$ on $M$. Fix $y\in E\setminus M$. The possible values at $y$ of a dominated linear extension to $M+\mathbb R y$ form the nonempty interval
$$
\left[\sup_{u\in M}\big(f(u)-p(u-y)\big),\
      \inf_{w\in M}\big(p(w+y)-f(w)\big)\right].
$$

**Proof.** The decomposition $x+ty$ is unique, since a nonzero real multiple of $y$ in $M$ would put $y$ in $M$. An extension with value $b$ at $y$ must be $F(x+ty)=f(x)+tb$, a linear formula. Domination at $u-y$ and $w+y$ gives the lower and upper constraints on $b$. Each lower bound is at most each upper bound because
$$
f(u)+f(w)=f(u+w)\le p(u+w)\le p(u-y)+p(w+y).
$$
Both sets of bounds contain their entries at zero. The upper entry at zero bounds the lower set above, and the lower entry at zero bounds the upper set below. Their supremum and infimum are finite real numbers in the indicated order. Choose any $b$ in the interval. If $t>0$, use the upper constraint with $w=x/t$ and multiply by $t$. If $t<0$, put $s=-t>0$, use the lower constraint with $u=x/s$, and multiply by $s$. In each case positive homogeneity gives $f(x)+tb\le p(x+ty)$. At $t=0$ the original domination applies. $\square$

**Theorem (real Hahn–Banach). [Lean, read]** Under the same hypotheses on $E,M,p,f$, there exists a real-linear $F:E\to\mathbb R$ with $F|_M=f$ and $F\le p$ on $E$.

**Proof.** Order pairs $(N,g)$, where $M\subseteq N\subseteq E$ is a subspace and $g$ is a dominated linear extension of $f$, by inclusion of domains and agreement on the smaller domain. The pair $(M,f)$ belongs to the order and bounds the empty chain. For a nonempty chain take the union of the domains and give each point its value in a member containing it. Values agree by comparability. Any two vectors in the union lie together in one domain, proving that the union is a subspace and the function is linear. Pointwise domination holds in the member containing the point. This defines an upper bound. Zorn's lemma gives a maximal pair. If its domain omitted some $y\in E$, the preceding lemma would extend it strictly. Its domain is therefore $E$. $\square$

With $p=Cq$ for a real seminorm $q$ and $C\ge0$, apply domination to $x$ and $-x$ to obtain $|F(x)|\le Cq(x)$. If $C=\|f\|$, this gives $\|F\|\le\|f\|$, and restriction gives $\|f\|\le\|F\|$. The proof includes $C=0$. The completeness used in choosing $b$ is the least-upper-bound property of $\mathbb R$. The vector spaces may be incomplete and the subspace may be nonclosed. [Pinned real extension](../sources/SOURCES.md#ch12-hahn-banach-sources)

## Complex recovery and exact preservation of the norm

**Lemma (recovery from a real part).** Let $E$ be a complex vector space with complex seminorm $q$, also viewed as a real vector space. For every real-linear $u:E\to\mathbb R$ the formula
$$
L_u(x)=u(x)-iu(ix)
$$
is the unique complex-linear functional with real part $u$. For each $C\ge0$, the bounds $|u(x)|\le Cq(x)$ and $|L_u(x)|\le Cq(x)$ on $E$ are equivalent. The two operator norms are therefore equal for bounded $u$.

**Proof.** The formula is real-linear and
$$
L_u(ix)=u(ix)+iu(x)=iL_u(x).
$$
Additivity and real homogeneity now give homogeneity under every scalar $a+ib$. Conversely, for complex-linear $L$ one has $\operatorname{Re}L(ix)=-\operatorname{Im}L(x)$, which determines $L$ from its real part. If $L_u(x)\ne0$, take $\alpha=\overline{L_u(x)}/|L_u(x)|$. Then
$$
|L_u(x)|=\operatorname{Re}L_u(\alpha x)=u(\alpha x)\le Cq(\alpha x)=Cq(x).
$$
The bound also holds at $L_u(x)=0$. The reverse bound follows from $|\operatorname{Re}L_u(x)|\le|L_u(x)|$. Taking least bounds gives equality. $\square$

**Theorem (complex Hahn–Banach). [Lean, read]** Let $M$ be a complex linear subspace of a complex seminormed space $E$, and let $f:M\to\mathbb C$ be a bounded complex-linear functional. There exists a bounded complex-linear $F:E\to\mathbb C$ with $F|_M=f$ and $\|F\|=\|f\|$.

**Proof.** Set $C=\|f\|$ and apply the real theorem to $\operatorname{Re}f$ on the underlying real subspace, with $p=Cq$. Its extension $u$ satisfies $|u|\le Cq$. Recover $F=L_u$. For $x\in M$ both $x$ and $ix$ lie in $M$, so the recovery formula gives $F(x)=f(x)$ by complex linearity of $f$. The recovery lemma gives the upper bound on $\|F\|$, and restricting to $M$ gives the reverse bound. $\square$

**How the fixed proof produces the extension.** The pinned `exists_extension_norm_eq` obtains a continuous extension dominated by $p=\|f\|q$ and compares the two operator norms. Its direct producer extends the real part and uses `Module.Dual.extendRCLike`. The code uses the unnormalized scalar $\overline{L_u(x)}$ for the bound after recovery. Indeed
$$
u(\overline{L_u(x)}x)=|L_u(x)|^2
\le Cq(\overline{L_u(x)}x)=C|L_u(x)|q(x).
$$
Division at positive modulus gives the bound above.

The pinned real producer `exists_extension_of_le_sublinear` applies `riesz_extension` to the cone $\{(x,t):p(x)\le t\}$ in $E\times\mathbb R$. The partial map on $M\times\mathbb R$ is $(x,t)\mapsto t-f(x)$ and is nonnegative on the cone. To move any $(x,t)$ into the cone, add $(0,p(x)-t)$ from the partial domain. If the resulting full real functional is $A$ and is nonnegative on the cone, then $A(0,t)=t$, $F(x)=-A(x,0)$ extends $f$, and $0\le A(x,p(x))=p(x)-F(x)$ gives domination.

In `RieszExtension.step`, the new direction $(y,0)$ has value $-b$. Nonnegativity on $(w,t)+(y,0)$ requires $b\le t-f(w)$ for $t\ge p(w+y)$. Nonnegativity on $-(-u,t)-(y,0)$ requires $b\ge t+f(u)$ for $t\le-p(u-y)$. Take $t=p(w+y)$ and $t=-p(u-y)$ in the two respective tests to get the constraints of the real extension interval. For an arbitrary pointed cone the two families of tests are compatible because the sum of a positive and a negative translate lies in the old domain and the cone. They are nonempty by the translation hypothesis. The cone proof takes the union of compatible partial maps via `LinearPMap.sSup` and uses Zorn's lemma. [Pinned declarations and authors](../sources/SOURCES.md#ch12-hahn-banach-sources)

## One functional for a specified vector

**Corollary. [Lean, read]** Over $\mathbb R$ or $\mathbb C$, for each $a\in E$ with $q(a)>0$ there exists one bounded scalar-linear $L$ on $E$ with
$$
\|L\|=1,\qquad L(a)=q(a).
$$
The value on the right is the nonnegative real number embedded in the scalar field. For every $a$, including $q(a)=0$, there is an $L$ with $\|L\|\le1$ and $L(a)=q(a)$.

**Proof.** If $q(a)>0$ then $a\ne0$. On the scalar line through $a$ set $L_0(\alpha a)=\alpha q(a)$. This defines a linear map with $|L_0(\alpha a)|=q(\alpha a)$. Testing $a/q(a)$ shows that its norm is one. The appropriate extension theorem keeps both the norm and the value at $a$ in the same functional. When $q(a)=0$, take $L=0$. Every bounded functional vanishes on the seminorm kernel $K=\{x:q(x)=0\}$. This is a linear subspace and $|q(x+k)-q(x)|\le q(k)=0$, so $E/K$ has the norm $q$ of any representative. Bounded functionals descend with the same operator norm since the unit ball maps onto the quotient unit ball. A norm-one functional at a kernel vector exists whenever some $b$ has $q(b)>0$, by applying the positive case to $b$. If $q$ vanishes everywhere all bounded functionals are zero. In particular on a nontrivial normed space one can choose a norm-one functional even at the zero vector. $\square$

To norm a vector modulo a closed subspace, apply this corollary in the quotient and descend along the annihilator isometry. The quotient construction and the exact distance formula are proved in [Closed subspaces, quotient norms, and dual distance](12-closed-subspace-quotient-and-dual-distance.md).

## Returning to the original consumers

**Complex Schwarz evaluation.** In `Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO`, take the original $a=f(z)-f(c)$ for the fixed $z\in B(c,R_1)$. If $a=0$ its estimate is immediate. Otherwise take the complex $L$ above and hold it fixed in $H(t)=L(f(c+t(z-c)))$. The original scalar disk has radius $R_1/\|z-c\|$ and $t=1$ gives the specified evaluation. The same $L$ preserves complex differentiability, transmits the centered target bound $R_2$ and the centered little-o through its norm-one bound, and gives $H(1)-H(0)=\|a\|$. Insert that equality into the existing scalar estimate. In the A2 first derivative call the prior centered allowance is $R_2=2M$. In the quadratic call the map is $g(w)=f(w)-Df(c)(w-c)$. The vector selected for $L$ is then $g(z)-g(c)$ with source index $n=1$, $R_1=r$ and $R_2=4M$. These are the original $\|Df(c)\|\le2M/r$ and $\|g(z)-g(c)\|\le4M(\|z-c\|/r)^2$ consumers. [Schwarz and SCV estimates](12-higher-order-banach-schwarz-estimates.md#the-two-scv-estimates-and-their-consumers)

**Real orbit remainder.** In Chapter 9 hold the original $X,v,t_0,t,N$ fixed and let $R$ be the difference of the orbit value $\sigma(e^{tX})v$ and the vector Taylor sum at $t_0$ through degree $N$. The call `exists_dual_vector'' ℝ R` supplies a real $\varphi$ on the underlying real space of $H$, with $\|\varphi\|\le1$ and $\varphi(R)=\|R\|$. The original proof splits off $t=t_0$ first. The norm-at-most-one version also covers $R=0$ when the times differ. Hold $\varphi$ fixed in $s\mapsto\varphi(\sigma(e^{sX})v)$. Its real Taylor remainder on the interval with endpoints $t_0,t$ is $\varphi(R)$, since the original Taylor coefficients are real. The existing scalar estimate with derivative bound $a_{N+1}$ on that interval gives $\|R\|\le a_{N+1}|t-t_0|^{N+1}/(N+1)!$. [Chapter 9, Lemma 2](09-heights-slopes-and-near-orthogonality.md#948-analytic-orbits-and-conditional-schur-formal-degree)

**Conditional expectation uniqueness.** In Chapter 2 the separable closed real subspace containing the representative of the difference is denoted by $V$. At each member $v_k$ of its chosen dense sequence of unit vectors, use the real theorem on the ambient value space $E$ to choose $\lambda_k$ with $\lambda_k(v_k)=1$ and $\|\lambda_k\|=1$. For a unit vector of $V$ within $1/2$ of $v_k$, the same functional has value at least $1/2$. This is the separating family used by the existing scalar integral tests. In the pinned general uniqueness lemma `ae_eq_zero_of_forall_dual_of_isSeparable` the corresponding choice is `exists_dual_vector''` on the countable set whose closure contains the separable range. The pinned finite-measure restriction theorem takes the scalar field to be $\mathbb R$. [Chapter 2, proof of uniqueness](02-functional-equations-and-primitive-characters.md#l1-conditional-expectation)

## Remarks on hypotheses and sources

**Dropping subadditivity.** On $\mathbb R$ let $p(x)=-|x|$ and prescribe $f(0)=0$ on the zero subspace. Positive homogeneity and domination on the subspace hold. A full dominated linear extension would have $F(1)\le-1$ and $F(-1)\le-1$, contrary to $F(1)+F(-1)=0$. Accordingly the one-direction interval has lower endpoint $1$ and upper endpoint $-1$.

**Dropping compatibility with multiplication by $i$.** On $\mathbb C$ with its usual norm, $T(z)=\overline z$ is real-linear with norm one and $T(1)=1$. On the line disk of the holomorphic map $f(t)=t$ it gives $T(f(t))=\overline t$. At zero its difference quotients along $h\in\mathbb R\setminus\{0\}$ and along $ih$ are $1$ and $-1$. Thus complex differentiability fails. The imaginary component $v$ in a real-linear $u+iv$ must satisfy $v(x)=-u(ix)$ for complex linearity. In particular the real-linear prescription $f(z)=\overline z$ on the complex subspace $\mathbb C\times\{0\}$ of Euclidean $\mathbb C^2$ has norm one, but a complex-linear extension would have to send $(i,0)$ both to $i$ and to $-i$. Even with a compatible prescription on a merely real subspace, arbitrary extension of its real part can lose data. On the real axis in $\mathbb C$ take $f(t)=it$. It has a complex-linear extension $z\mapsto iz$, but its real part is zero, and choosing the real extension $u=0$ recovers $L_u=0$ with $L_u(1)\ne f(1)$. A complex subspace supplies the values at $ix$ that make reconstruction automatic.

**Quantifier order.** The corollary chooses $L$ after $a$. In Euclidean $\mathbb C^2$ every complex-linear functional is $L(z)=A z_1+B z_2$. If both coefficients are zero it kills $(1,0)$. Otherwise it kills the nonzero vector $(B,-A)$. Thus no single $L$ gives even $|L(a)|=\|a\|_2$ for every $a$. The pointwise statement gives $q(a)=\sup_{\|L\|\le1}|L(a)|$ for the seminorms above, with attainment separately for each $a$.

**Provenance. [Paper]** Haïm Brezis gives the real sublinear theorem, the one-direction inequalities and the norm-preserving corollary in `1.1, pp. 1–3 of *Functional Analysis, Sobolev Spaces and Partial Differential Equations*. Richard B. Melrose gives real-part recovery, the phase bound and the chain-union argument in `12, pp. 32–35 of his MIT notes *Functional Analysis*. The pinned source credits Yury Kudryashov and Heather Macbeth for the normed-space wrappers, Yongxi Lin for the seminorm producer, Yury Kudryashov and Frédéric Dupuis for the cone proof, and Ruben Van de Velde for the recovery files. [Brezis, printed pp. 1–3](https://www.math.toronto.edu/almut/Brezis.pdf#page=16) · [Melrose, printed pp. 32–35](https://math.mit.edu/~rbm/18.102Sp20/Chapter1.pdf#page=32) · [Fixed sources and reading boundary](../sources/SOURCES.md#ch12-hahn-banach-sources)

[Lean, read] records author-level local proof-body reading. The proofs and worked examples are the book's exposition. [Open] records local kernel replay, reachability from compiled `Main`, independent mathematical review of this section, and peer review. [Status record](../sources/SOURCES.md#ch12-hahn-banach-sources)
