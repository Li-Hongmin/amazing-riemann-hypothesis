# Minkowski’s second theorem on successive minima

The shortest nonzero vector in a lattice records one direction. A Hermitian lattice can have several short vectors on the same line while every vector outside that line is long. To obtain the independent frame used in [Chapter 1 §1.2.2.16](01-statement-and-fidelity.md#12216-short-vectors-genus-covolume-and-the-finiteness-of-the-class-set), we need the first radius at which each new dimension appears. Minkowski’s second theorem bounds the product of these radii through the volume of the body and the volume of one lattice cell.

## Three planar calculations

In the first two examples the lattice is $\mathbb Z^2$, of covolume one. The two radii are the dilation factors needed for one and two independent vectors.

- **Rectangle.** For $K=[-2,2]\times[-1,1]$ the gauge of $(m,n)$ is $\max(|m|/2,|n|)$. The first minimum is $1/2$, at $(1,0)$. A second direction needs $|n|\ge 1$, and $(0,1)$ gives the second minimum $1$. The area is $8$, so the product with the area is $4$, the upper constant.
- **Diamond.** For $K=\{(x,y):|x|/2+|y|\le 1\}$ the gauge is $|m|/2+|n|$. The same two vectors and the same coordinate bounds give minima $1/2$ and $1$. Its diagonals have lengths $4$ and $2$, so its area is $4$ and the product with the area is $2$, the lower constant.
- **Oblique lattice.** Take $K$ to be the Euclidean unit disk and $\Lambda=\mathbb Z(1,0)+\mathbb Z(1/2,1)$. The generator determinant is $1$. A lattice vector has squared length $(m+n/2)^2+n^2$. For $n=0$ the first positive length is $1$. For $|n|=1$ the first term is at least $1/4$ and attains it, and for $|n|\ge 2$ the squared length is at least $4$. Thus the minima are $1$ and $\sqrt5/2$, realized by the displayed generators. The area times the product is $\pi\sqrt5/2$, strictly between $2$ and $4$ (for instance, use $3<\pi<22/7$).

## Definitions and theorem

**Volume convention.** For an invertible linear map $T$, the volume multiplier is $|\det T|$. Coordinate swaps preserve product measure. Scaling one coordinate by $a\ne 0$ multiplies its section lengths by $|a|$, and adding a multiple of one coordinate to another translates the sections in the changed coordinate. Fubini therefore gives the volume factors for these elementary maps. Row elimination expresses $T$ as a product of such maps, and their factors multiply to $|\det T|$. In particular, dilating all $d$ coordinates by $t>0$ multiplies volume by $t^d$.

A full lattice $\Lambda$ in $\mathbb R^d$ is $B\mathbb Z^d$ for an invertible real matrix $B$. We write $\operatorname{covol}\Lambda$ for the Lebesgue volume of $B[0,1)^d$. The integer translates of the half-open cube partition $\mathbb R^d$, so this is a fundamental cell. The linear change-of-variables formula gives $\operatorname{covol}\Lambda=|\det B|$. A change of integer basis is an integer matrix with an integer inverse. Its determinant is therefore $\pm1$, and the cell volume is independent of the basis.

Let $K$ be compact, convex, symmetric about the origin ($K=-K$), with nonempty interior in $\mathbb R^d$. The origin lies in the interior: if the ball of radius $r>0$ about $a$ lies in $K$, its reflected ball about $-a$ does too, and the midpoint of $a+h$ and $-a+h$ gives every $h$ of length less than $r$. For $t\ge 0$ put
$$
W(t)=\operatorname{span}_{\mathbb R}(\Lambda\cap tK).
$$
For $1\le i\le d$, the $i$th successive minimum is
$$
\lambda_i=\inf\{t\ge 0:\dim W(t)\ge i\}.
$$

**Minkowski’s second theorem.** The successive minima are positive, finite and attained, and
$$
\frac{2^d}{d!}\operatorname{covol}\Lambda
\le \operatorname{vol}(K)\prod_{i=1}^d\lambda_i
\le 2^d\operatorname{covol}\Lambda.
$$
In dimension zero the lattice and the body both equal $\{0\}$, the Lebesgue mass of this point and the covolume are one, and the empty product, empty determinant and $0!$ are one. Both inequalities are equalities. We use the same zero-dimensional measure in the coordinate arguments below.

The source follows the upper bound through attained minima, a lattice basis adapted to their real spans, and successive coordinate reductions. The lower bound follows from the volume of a cross-polytope inside $K$.

## Attainment and the flag of short directions

**Lemma 1 [Lean, read] (gauge and attainment).** The gauge $p(x)=\inf\{t\ge 0:x\in tK\}$ is finite. For all $t\ge 0$, $x\in tK$ if and only if $p(x)\le t$. The minimum radii satisfy $0<\lambda_1\le\cdots\le\lambda_d<\infty$, and $\dim W(\lambda_i)\ge i$.

**Proof.** Choose $0<r\le R$ with $rB_2^d\subset K\subset RB_2^d$, where $B_2^d$ is the closed Euclidean unit ball. Then $\|x\|/R\le p(x)\le\|x\|/r$. The dilates are nested by convexity and $0\in K$. If $x\ne0$, take radii in the defining set tending to $p(x)>0$. Dividing $x$ by those radii and using closedness shows $x/p(x)\in K$. If $x=0$, membership holds for every radius including zero. Substituting into the infimum gives $p(ax)=a p(x)$ for $a>0$ and the identity also holds for $a=0$.

A bounded set meets $\Lambda$ in finitely many points, because $B^{-1}$ takes it to a bounded set meeting $\mathbb Z^d$ in finitely many points. Pick $T>0$ large enough that $TK$ contains the columns of $B$. Only the finitely many gauge values of points of $\Lambda\cap TK$ can change $W(t)$ on $[0,T]$. More explicitly, if $\lambda_i<T$, take $m$ to be the least of $T$ and the gauge values in that finite set which exceed $\lambda_i$. Choose a qualifying $t<m$ by the infimum property. Every lattice point of $tK$ has gauge at most $\lambda_i$, so $W(\lambda_i)$ qualifies. For $\lambda_i=T$, $T$ itself qualifies. Positivity follows since $W(0)=\{0\}$, and monotonicity follows because the defining sets of radii shrink as $i$ increases. $\square$

**Radial approximation [Expository].** For $0\le s<1$, $sK\subset K^\circ$. Indeed, for $x\in K$, the ball of radius $(1-s)r$ about $sx$ lies in $s x+(1-s)rB_2^d\subset K$. Conversely, for $x\in K^\circ$ with $x\ne0$, some $(1+\varepsilon)x$ belongs to $K$, so $p(x)\le(1+\varepsilon)^{-1}<1$. The same strict inequality holds for $0$. This proves $K^\circ=\{p<1\}$ and $K^\circ=\bigcup_{m\ge2}(1-1/m)K$. The latter sets increase. Continuity from below and scalar change of variables give
$$
\operatorname{vol}(K^\circ)
=\lim_{m\to\infty}(1-1/m)^d\operatorname{vol}(K)
=\operatorname{vol}(K).
$$
As $K$ is closed, its boundary is $K\setminus K^\circ$ and has volume zero. Each $x\in K$ is also a limit of points $(1-1/m)x\in K^\circ$. Thus the upper proof can work with strict interior thresholds even when lattice points realize equal minima on the boundary. The interior is open, symmetric and convex. For the last assertion, convex combinations of interior points have a ball about them inside $K$, as seen by translating both points by the same sufficiently small vector before taking the combination.

**Lemma 2 [Lean, read] (independent vectors and strict thresholds).** There exist real-linearly independent $v_1,\ldots,v_d$ with $v_i\in\Lambda\cap\lambda_i K$. Write $V_j=\operatorname{span}_{\mathbb R}(v_1,\ldots,v_j)$ and $V_0=\{0\}$. Then
$$
\Lambda\cap\lambda_i K^\circ\subset V_{i-1}\qquad(1\le i\le d).
$$

**Proof.** At step $i$, choose $v_i$ outside the span of the preceding vectors. Such a vector exists in $\Lambda\cap\lambda_i K$ by attainment and the dimension of that preceding span. For the strict assertion let $u\in\Lambda\cap\lambda_i K^\circ$ and $a=p(u)<\lambda_i$. Put $k=\dim W(a)$, so $k<i$. For each $1\le h\le k$, the radius $a$ qualifies for $\lambda_h$, and hence $v_h\in W(a)$. These $k$ vectors span $W(a)$ by independence. As $u\in W(a)$, it belongs to $V_k\subset V_{i-1}$. This argument includes ties among the $\lambda_i$. $\square$

**Lemma 3 [Lean, read] (adapted integer basis).** There is an integer basis $b_1,\ldots,b_d$ of $\Lambda$ with $\operatorname{span}_{\mathbb R}(b_1,\ldots,b_j)=V_j$ for every $j$.

**Proof.** Write $a_j(x)$ for the $j$th coordinate of $x$ in the real basis $(v_1,\ldots,v_d)$, and $\Gamma=\sum_j\mathbb Z v_j$. The corresponding half-open parallelepiped contains a unique representative of each coset of $\Gamma$ in $\Lambda$, by subtracting coordinate floors. Its intersection with $\Lambda$ has finite cardinality $q\ge 1$. For $x\in\Lambda$, two of $0,x,\ldots,qx$ represent the same coset, so some $kx$ with $1\le k\le q$ belongs to $\Gamma$. Consequently $N=q!$ satisfies $N a_j(x)\in\mathbb Z$ for every $x\in\Lambda$.

For each $j$, choose $b_j\in \Lambda\cap V_j$ with $m_j=N a_j(b_j)$ the least positive value of $N a_j$ on that group. The vector $v_j$ supplies a positive candidate. Divide $N a_j(x)$ by $m_j$ for $x\in\Lambda\cap V_j$, with integer quotient and remainder in $[0,m_j)$. Subtracting that quotient times $b_j$ leaves a member of the same group with rescaled coordinate equal to the remainder. By minimality the remainder is zero. The difference therefore belongs to $\Lambda\cap V_{j-1}$. Induction gives $\Lambda\cap V_j=\sum_{i=1}^j\mathbb Z b_i$. The coordinate matrix of the $b_j$ in the $v_j$ basis is triangular with diagonal $m_j/N>0$. The first $j$ columns are independent in $V_j$ and span it, and at $j=d$ they generate $\Lambda$ over $\mathbb Z$. $\square$

For example, the two diagonal vectors $(1,1),(1,-1)$ both realize minima of the square $[-1,1]^2$ in $\mathbb Z^2$. Their determinant has absolute value two. The basis in Lemma 3 is free to change the vectors while preserving the flag.

## The lower bound

**Cross-polytope inclusion and determinant comparison [Lean, read].** Put $w_i=v_i/\lambda_i$. Each $\pm w_i$ lies in $K$. If $\sum_i|a_i|\le1$, then $\sum_i a_i w_i$ is a convex combination of signed $w_i$ and $0$, with weights $|a_i|$ and the unused weight at $0$. Thus the image under $[w_1\ \cdots\ w_d]$ of $\{a:\sum_i|a_i|\le1\}$ lies in $K$. For any lattice basis matrix $B$, we have $[v_1\ \cdots\ v_d]=BM$ for an integer matrix $M$. Independence gives $\det M\ne0$, so $|\det[v_1\ \cdots\ v_d]|=|\det B|\,|\det M|\ge\operatorname{covol}\Lambda$.

**Volume and assembly [Expository].** In the nonnegative orthant the unit cross-polytope is the simplex $\{a_i\ge0,\ \sum_i a_i\le1\}$. If its dimension-$j$ volume is $s_j$, then $s_0=1$, and slicing at last coordinate $t$ yields
$$
s_j=\int_0^1 (1-t)^{j-1}s_{j-1}\,dt=s_{j-1}/j.
$$
The orthants have equal simplex volumes by reflection and overlap only in coordinate hyperplanes, which have measure zero by product measure. The volume is therefore $2^d/d!$. Linear change of variables for the columns $w_i$ multiplies this volume by $|\det[v_1\ \cdots\ v_d]|/\prod_i\lambda_i$. The inclusion and determinant comparison give
$$
\operatorname{vol}(K)\prod_i\lambda_i
\ge \frac{2^d}{d!}|\det[v_1\ \cdots\ v_d]|
\ge \frac{2^d}{d!}\operatorname{covol}\Lambda.
$$

## The upper bound

Use the basis $b_i$ of Lemma 3 and its matrix $B$. In its coordinates the lattice is $\mathbb Z^d$ and $B^{-1}V_j=\mathbb R^j\times\{0\}^{d-j}$. Let
$$
C=B^{-1}\bigl(\tfrac12 K^\circ\bigr).
$$
This set is open, bounded, convex and symmetric. We first prove the measure inequalities that apply to $C$.

For $0\le j\le d$, set
$$
Q_j=[0,1)^j,\qquad
L_j=\mathbb Z^j\times\{0\}^{d-j},\qquad
G_j(A)=\operatorname{vol}\bigl((Q_j\times\mathbb R^{d-j})\cap(A+L_j)\bigr)
$$
for open $A\subset\mathbb R^d$. The union of translates of $A$ is open and the strip is Borel. This is the volume after reducing the first $j$ coordinates modulo integers. In particular, $G_0(A)=\operatorname{vol}(A)$ and $G_d(A)\le1$.

**Lemma 4 [Lean, read] (one more coordinate).** Suppose $0\le j<d$ and $A$ is open. If any $a,a'\in A$ with $a-a'\in\mathbb Z^d$ have equal $(j+1)$st coordinates, then $G_j(A)\le G_{j+1}(A)$.

**Proof.** Partition the reduced set $S=(Q_j\times\mathbb R^{d-j})\cap(A+L_j)$ by the integer $m$ for which $x_{j+1}\in[m,m+1)$. Call these measurable layers $P_m$. Translate $P_m$ by $-m e_{j+1}$. The resulting sets lie in $(Q_{j+1}\times\mathbb R^{d-j-1})\cap(A+L_{j+1})$. If two translated layers meet at $y$, write
$$
y+m e_{j+1}=a+k,\qquad y+m' e_{j+1}=a'+k',
\qquad k,k'\in L_j,\quad a,a'\in A.
$$
Then $a-a'$ has integer coordinates, so $a_{j+1}=a'_{j+1}$. The two $L_j$ vectors have coordinate $j+1$ equal to zero, so $m=m'$. Translation preserves volume. Countable additivity on the disjoint layers and their translates proves the inequality. $\square$

**Lemma 5 [Lean, read] (scaling by sections).** For open convex $D\subset\mathbb R^d$ and $s\ge1$,
$$
G_j(sD)\ge s^{d-j}G_j(D)\qquad(0\le j\le d).
$$

**Proof.** For an open set $U\subset\mathbb R^j$ let $\tau(U)=\operatorname{vol}_j(Q_j\cap(U+\mathbb Z^j))$. It is monotone under inclusion and invariant under arbitrary real translations. To see invariance, put $P=U+\mathbb Z^j$. Translating $U$ by $c$ changes the integrating cube for $1_P$ from $Q_j$ to $Q_j-c$. Partition this shifted cube by intersections with $Q_j+k$ for $k\in\mathbb Z^j$, and translate each piece back by $-k$. The translated pieces partition $Q_j$ because the translates of $Q_j-c$ also tile the space. Periodicity of $1_P$ and translation invariance give the same integral.

Write $D_y=\{u\in\mathbb R^j:(u,y)\in D\}$ for $y\in\mathbb R^{d-j}$. These sections are open, and the $y$-section of the reduced set defining $G_j(D)$ is $Q_j\cap(D_y+\mathbb Z^j)$. Tonelli’s theorem gives $G_j(D)=\int\tau(D_y)\,dy$. If $D_y\ne\varnothing$, fix any $w\in D_y$. For $u\in D_y$,
$$
(u+(s-1)w,sy)
=s\left(\frac1s(u,y)+\left(1-\frac1s\right)(w,y)\right)\in sD.
$$
Thus a translate of $D_y$ lies in $(sD)_{sy}$ and $\tau((sD)_{sy})\ge\tau(D_y)$. The same inequality holds for an empty $D_y$ by nonnegativity. Changing variables in the last $d-j$ coordinates now gives
$$
G_j(sD)=s^{d-j}\int\tau((sD)_{sy})\,dy
\ge s^{d-j}\int\tau(D_y)\,dy.
$$
The factor counts only the real coordinates which have yet to be reduced. Both the translation argument and Tonelli include $j=0$ and $j=d$ under the zero-dimensional convention. $\square$

**Separation at each radius [Lean, read].** Fix $1\le i\le d$ and let $x,y\in \lambda_i C$ differ by an integer vector. Write $x=B^{-1}(\lambda_i a/2)$ and $y=B^{-1}(\lambda_i a'/2)$ with $a,a'\in K^\circ$. Symmetry and convexity place $(a-a')/2$ in $K^\circ$. Therefore $B(x-y)\in\Lambda\cap\lambda_i K^\circ\subset V_{i-1}$ by Lemma 2. So $x$ and $y$ agree in all coordinates from $i$ onwards. This supplies exactly the separation required in Lemma 4 for $j=i-1$.

**Induction and volume normalization [Lean, read].** Let $P_i=\prod_{h=1}^d\min(\lambda_h,\lambda_i)$. At the first step $P_1=\lambda_1^d$, so $P_1\operatorname{vol}(C)=G_0(\lambda_1 C)$. Suppose $P_i\operatorname{vol}(C)\le G_{i-1}(\lambda_i C)$ and $i<d$. The separation gives $G_{i-1}(\lambda_i C)\le G_i(\lambda_i C)$. The first $i$ factors of $P_i$ stay fixed when passing to $P_{i+1}$, and the other $d-i$ factors each gain $\lambda_{i+1}/\lambda_i$. Applying Lemma 5 with $j=i$ gives
$$
P_{i+1}\operatorname{vol}(C)
\le (\lambda_{i+1}/\lambda_i)^{d-i}G_i(\lambda_i C)
\le G_i(\lambda_{i+1}C).
$$
At $i=d$, one last application of Lemma 4 gives
$$
\operatorname{vol}(C)\prod_i\lambda_i\le G_d(\lambda_d C)\le 1.
$$
The basis chart multiplies volume by $|\det B^{-1}|=1/\operatorname{covol}\Lambda$. The half dilation multiplies it by $2^{-d}$. With the boundary equality proved above, $\operatorname{vol}(C)=2^{-d}\operatorname{vol}(K)/\operatorname{covol}\Lambda$. Substitution gives the upper bound. $\square$

## Hypotheses and the short-frame application

**Dropping symmetry [Expository].** Even keeping $0$ strictly inside, either bound can fail. In dimension one the interval $[-1,3]$ with lattice $\mathbb Z$ has length $4$ and first minimum $1/3$, below the required product $2$. For failure of the upper bound, take the triangle in $\mathbb R^2$ with vertices $(-1/10,0),(9/10,10),(9/10,-10)$ and lattice $\mathbb Z^2$. It contains $0$ in its interior and has area $10$. Its half-height at horizontal coordinate $x$ is $10(x+1/10)$, so its vertical section at $x=0$ is $[-1,1]$. In a dilate of factor $t<10/9$, any lattice point has $x=0$ by the range of $x$ in the dilate. Hence $\lambda_1=1$, and $(1,0)$ enters at $10/9$ alongside the vertical direction, giving $\lambda_2=10/9$. The area times the product is $100/9>4$. Symmetry about a point other than the origin can be used by translating the body to its center before defining its dilates.

**Dropping ambient interior [Expository].** The segment $[-1,1]\times\{0\}$ in $\mathbb R^2$ is symmetric and convex. Its first minimum for $\mathbb Z^2$ is $1$ and its second qualifying set is empty. With an extended-real convention this second minimum is $+\infty$, while the area is zero, so the product in the theorem has no finite value. There is no canonical value obtained by approximating the segment from outside. For $0<\varepsilon<1$, the rectangles $[-1,1]\times[-\varepsilon,\varepsilon]$ and the diamonds $|x|+|y|/\varepsilon\le1$ both decrease to this segment as $\varepsilon\downarrow0$ and have minima $1,1/\varepsilon$. Their area products are $4$ and $2$, respectively.

**The archived consumer [Lean, read].** In real dimension $d\ge1$, put $K=B_2^d$ and $\kappa_d=\operatorname{vol}(B_2^d)>0$. If every nonzero vector of $\Lambda$ has norm at least $c>0$ and $\operatorname{covol}\Lambda\le C_0$, Lemma 2 gives independent lattice vectors with $c\le\|v_i\|\le\lambda_i$. For each $j$, removing its factor from the product gives
$$
\kappa_d\lambda_j c^{d-1}
\le\kappa_d\prod_i\lambda_i
\le 2^d C_0.
$$
Thus the frame vectors all have length at most $2^d C_0/(\kappa_d c^{d-1})$. The rank-zero frame is empty. This is the estimate in `shortVectors`, which calls `existsSuccessiveMinimaVectors` and `minkowskiIIUpper` on the closed Euclidean ball. The class-set assembly applies it with the common trace realization and the uniform norm and covolume inputs established in [Chapter 1 §1.2.2.16](01-statement-and-fidelity.md#12216-short-vectors-genus-covolume-and-the-finiteness-of-the-class-set). That proof uses the independent frame and separately controls its integer span inside the original lattice.

The partial-box proof uses convexity of a section to translate it into a dilated section. The [Brunn–Minkowski companion](09-brunn-minkowski.md) develops volume concavity for a different purpose. Here the actual archive consumer is the short-vector and class-set branch. The [P9 slope and height interfaces](../notes/proof-map.md#chapter-9-minkowskis-second-theorem) keep their existing scope.

## Reading the archive

The upper proof follows the bodies of `existsSuccessiveMinimaVectors`, `existsAdaptedBasis`, `partialBoxVolumeMonotoneStep`, `partialBoxVolumeScaling`, `minkCore_of` and `minkowskiIIUpper_of`. The archive uses Haar measure, including its convex-frontier lemma. The Euclidean radial proof above pays the frontier step separately. In the lower direction the archive has a proposition `MinkowskiIILower` and the bodies of `LowerVolumeBound.cross_mem` and `LowerVolumeBound.covol_le`. The cross-polytope volume and final lower inequality are supplied here. For the fixed versions, individual declarations and classical references, see the [source register](../sources/SOURCES.md#ch09-successive-minima-sources).
