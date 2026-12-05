# Euclidean lattice duality and successive-minima transference

**Motivation.** Suppose a lattice has few short vectors in some directions. What can an integer-valued linear measurement of that lattice tell us about those directions? For a rectangular grid with horizontal spacing $2$ and vertical spacing $5$, the coordinate measurements that count grid steps have coefficient vectors $(1/2,0)$ and $(0,1/5)$. The largest original spacing goes with the smallest dual length. A tilted grid still has integer-valued measurements, but its directions can interact. The dimension count below identifies which minima pair even when neither grid is rectangular.

This companion to [Chapter 9](./09-heights-slopes-and-near-orthogonality.md) uses the upper product bound from [Minkowski’s second theorem](./09-minkowski-second-theorem.md).

## The two lattices and their scales

Work in $\mathbb R^d$ with the usual dot product and norm, where $d\ge 1$. A full-rank lattice is $\Lambda=A\mathbb Z^d$ for an invertible real $d\times d$ matrix $A$. The columns $a_1,\ldots,a_d$ of $A$ form an integer basis, meaning that each lattice vector has unique integer coordinates in them. Write
$$
\Lambda^*=\{y\in\mathbb R^d : x\cdot y\in\mathbb Z\text{ for every }x\in\Lambda\}.
$$
The covolume $\operatorname{covol}(\Lambda)$ is the Lebesgue volume of the fundamental cell $A[0,1)^d$. To see the tiling, split each coordinate of $A^{-1}x$ uniquely into an integer and a remainder in $[0,1)$. Change of variables gives $\operatorname{covol}(\Lambda)=|\det A|$. A second integer basis has transition matrix with integer entries and integer inverse, so its determinant has absolute value $1$ and the volume agrees.

Let $B_d$ be the closed Euclidean unit ball and $v_d=\operatorname{vol}(B_d)$. For a full-rank lattice $L$ and $1\le i\le d$, define
$$
\lambda_i(L)=\inf\{r\ge 0 : \dim\operatorname{span}_{\mathbb R}(L\cap rB_d)\ge i\}.
$$
Equivalently the ball must contain $i$ real-linearly independent lattice vectors. Write $\operatorname{dist}(x,L)=\inf_{u\in L}\|x-u\|$ and $\mu(L)=\sup_{x\in\mathbb R^d}\operatorname{dist}(x,L)$. Each distance is attained. Indeed, if $L=M\mathbb Z^d$, a bounded set of points $Mz$ has bounded inverse images $z$ and therefore contains finitely many lattice points. For the distance from $x$ it suffices to search the closed ball about $x$ of radius $\|x\|$, which contains $0$. Thus $\mu(L)$ is the least radius of closed balls about the lattice points that cover the space once we establish finiteness below.

## Dual basis and covolume

**Proposition [Expository].** With $A^{-T}=(A^T)^{-1}$,
$$
\Lambda^*=A^{-T}\mathbb Z^d,\qquad
(\Lambda^*)^*=\Lambda,\qquad
\operatorname{covol}(\Lambda)\operatorname{covol}(\Lambda^*)=1.
$$

**Proof.** Testing $y$ against $a_j=Ae_j$ shows that its dual coordinates $(A^T y)_j$ are integers. Conversely, if $A^T y$ is integral, then $(Az)\cdot y=z\cdot(A^Ty)$ is integral for every $z\in\mathbb Z^d$. In particular the columns of $A^{-T}$ pair with those of $A$ by the Kronecker delta. The dual is full rank, and applying the formula to it yields $(A^{-T})^{-T}\mathbb Z^d=A\mathbb Z^d$. Finally $|\det A^{-T}|=1/|\det A|$, so the two positive volumes multiply to one. $\square$

## Attainment and a simultaneous short frame

**Lemma [Expository].** For every full-rank $L$ and every $1\le i\le d$ the infimum defining $\lambda_i(L)$ is attained. The minima are positive and nondecreasing. There is a real-linearly independent list $u_1,\ldots,u_d$ in $L$ with $\|u_i\|\le\lambda_i(L)$ at each index.

**Proof.** Take $R$ to be the largest length of an integer basis vector of $L$. The ranks required in all the definitions occur by radius $R$. Inside $RB_d$ there are finitely many lattice points, so within $[0,R]$ the span can gain vectors only at the finitely many lengths of those points. The first qualifying length for each rank realizes its infimum. Radius zero contains only zero, so none of the $d$ qualifying lengths is zero. A radius qualifying for $i+1$ qualifies for $i$, which proves monotonicity.

Inductively, after choosing $u_1,\ldots,u_{i-1}$, their span has dimension $i-1$. The ball at $\lambda_i(L)$ contains lattice points spanning at least $i$ dimensions, so one of those points lies outside the previous span. Take that point as $u_i$. This also works with the zero span at $i=1$. The list is a basis over $\mathbb R$, and its integer span is a full-rank sublattice of $L$. $\square$

## Transference of successive minima

**Theorem [Expository].** Set $C_d=4^d/v_d^2$. For every full-rank Euclidean lattice $\Lambda$ and every integer $i$ with $1\le i\le d$,
$$
1\le \lambda_i(\Lambda)\lambda_{d+1-i}(\Lambda^*)\le C_d.
$$

**Proof of the lower bound.** Fix such an $i$ and put $j=d+1-i$, so $1\le j\le d$. Choose $i$ independent vectors $x_1,\ldots,x_i$ in the primal ball of radius $\lambda_i(\Lambda)$ and $j$ independent vectors $y_1,\ldots,y_j$ in the dual ball of radius $\lambda_j(\Lambda^*)$. Let $U$ and $V$ be their real spans. Then $\dim U^\perp=d-i=j-1$. If all $x_a\cdot y_b$ vanished, bilinearity would give $V\subseteq U^\perp$, impossible since $\dim V=j$. Thus an original pair has nonzero dot product. It is an integer, so Cauchy–Schwarz gives
$$
1\le |x_a\cdot y_b|\le \|x_a\|\|y_b\|\le\lambda_i(\Lambda)\lambda_j(\Lambda^*).
$$
The argument applies at both endpoints and at repeated minima.

**Proof of the upper bound.** The closed unit ball is compact, centrally symmetric, convex and has the origin in its interior. The upper half of Minkowski’s second theorem therefore gives, for each $L=\Lambda,\Lambda^*$,
$$
v_d\prod_{k=1}^d\lambda_k(L)\le 2^d\operatorname{covol}(L).
$$
The dual is full rank by the proposition, so both uses have the same ambient dimension and ball volume. Multiply the two inequalities, use the covolume identity, divide by $v_d^2>0$, and reverse the order of the dual factors. With $p_k=\lambda_k(\Lambda)\lambda_{d+1-k}(\Lambda^*)$ this is $\prod_{k=1}^d p_k\le C_d$. For any chosen $i$, every other factor is at least $1$, hence
$$
p_i\le p_i\prod_{k\ne i}p_k\le C_d.
$$
For $d=1$ the product over the other indices equals $1$. This proves the bound for all $i$. $\square$

## Covering by rounding in a sublattice

**Theorem [Expository].** The covering radius satisfies
$$
\mu(\Lambda)\le \frac12\sum_{i=1}^d\lambda_i(\Lambda),\qquad
\mu(\Lambda)\lambda_1(\Lambda^*)\le \frac{d C_d}{2}.
$$

**Proof.** Let $u_1,\ldots,u_d$ be the short frame from the lemma and let $L_0=\sum_i\mathbb Zu_i\subseteq\Lambda$. Given $x\in\mathbb R^d$, write it in the real basis as $x=\sum_i t_i u_i$ and take $m_i=\lfloor t_i+1/2\rfloor$. Since $|t_i-m_i|\le1/2$, the point $x_0=\sum_i m_i u_i\in L_0$ satisfies
$$
\operatorname{dist}(x,\Lambda)\le \operatorname{dist}(x,L_0)
\le\|x-x_0\|\le\sum_i |t_i-m_i|\|u_i\|\le\frac12\sum_i\lambda_i(\Lambda).
$$
Take the supremum over $x$. Since each $\lambda_i(\Lambda)\le\lambda_d(\Lambda)$, multiplying by the positive $\lambda_1(\Lambda^*)$ and using the pair at $i=d$ yields the second inequality. $\square$

The sublattice step is needed even for frames at the exact minima. In dimension $5$ take $h=(1/2,1/2,1/2,1/2,1/2)$ and $L=\mathbb Z^5+\mathbb Zh$. This is a full-rank lattice with basis $e_1,\ldots,e_4,h$, since $e_5=2h-e_1-e_2-e_3-e_4$. Every point in the coset $h+\mathbb Z^5$ has norm at least $\sqrt5/2>1$, and the shortest nonzero points of $\mathbb Z^5$ have norm $1$. Thus all five minima are $1$, but the unit coordinate vectors generate only the index-two subgroup $\mathbb Z^5$.

## Three hand calculations

**Orthogonal calculation.** For $L=\operatorname{diag}(s_1,\ldots,s_d)\mathbb Z^d$ with $0<s_1\le\cdots\le s_d$, a point of length strictly less than $s_i$ has all coordinates from $i$ onward zero. The first $i$ axis vectors provide witnesses at radius $s_i$, so $\lambda_i(L)=s_i$ even when some spacings tie. The dual has sorted spacings $1/s_d,\ldots,1/s_1$. Each paired product equals $1$. Rounding independently on the orthogonal axes gives squared distance at most $\sum_i s_i^2/4$. At the half-diagonal $(s_1/2,\ldots,s_d/2)$ every coordinate error has absolute value at least $s_i/2$, giving equality.

### The rectangle with sides $2$ and $5$

For $\Lambda=2\mathbb Z\times5\mathbb Z$ the dual is $(1/2)\mathbb Z\times(1/5)\mathbb Z$. The covolumes are $10$ and $1/10$, and the sorted minima are $(2,5)$ and $(1/5,1/2)$. The center $(1,5/2)$ realizes
$$
\mu(\Lambda)=\frac{\sqrt{29}}2\le\frac72,\qquad
\mu(\Lambda)\lambda_1(\Lambda^*)=\frac{\sqrt{29}}{10}<1\le C_2 .
$$
Here $C_2=16/\pi^2$ since $v_2=\pi$.

### The rational shear with columns $(2,0)$ and $(1,3)$

Put $a=(2,0)$ and $b=(1,3)$. The lattice points are $(2m+n,3n)$ with $m,n\in\mathbb Z$. Its dual points are $(p/2,q/3-p/6)$ with $p,q\in\mathbb Z$, since
$$
A=\begin{pmatrix}2&1\\0&3\end{pmatrix},\qquad
A^{-T}=\begin{pmatrix}1/2&0\\-1/6&1/3\end{pmatrix}.
$$
The two column matrices pair by the identity, and their covolumes are $6$ and $1/6$.

For $n=0$ the shortest nonzero primal points have length $2$. For $|n|=1$ the first coordinate is odd, so the shortest length there is $\sqrt{10}$, attained by $b$ when $n=1$. For $|n|\ge2$, the second coordinate alone has length at least $6$. Hence the primal minima are $(2,\sqrt{10})$. In the dual, $p=0$ gives shortest nonzero length $1/3$. If $|p|=1$, the vertical coordinate has absolute value at least $1/6$, making the minimum in these columns $\sqrt{10}/6$, realized by $(1/2,-1/6)$. For $|p|\ge2$, the horizontal coordinate already has absolute value at least $1$. The dual minima are $(1/3,\sqrt{10}/6)$, so both paired products are $\sqrt{10}/3$. This is less than $C_2$, since the regular hexagon circumscribed about the unit disk has area $2\sqrt3>\pi$, giving $C_2>4/3>\sqrt{10}/3$.

The triangle with vertices $0,a,b$ has circumcenter $c=(1,4/3)$ and circumradius $5/3$, as direct subtraction from each vertex shows. The cell with vertices $0,a,b,a+b$ is the union of this triangle and its image under $x\mapsto a+b-x$. Each triangle lies within distance $5/3$ of its vertices in the following sense. If $x=\sum_k t_k v_k$ is a convex combination of its three vertices and $o$ is the corresponding circumcenter, then expansion of squares gives
$$
\sum_k t_k\|x-v_k\|^2=(5/3)^2-\|x-o\|^2\le(5/3)^2.
$$
Some vertex is within $5/3$ of $x$, and the translated cells cover the plane. In the row $n=0$, the closest points to $c$ are $(0,0)$ and $(2,0)$ at distance $5/3$. In the row $n=1$, $(1,3)$ is at vertical distance $5/3$. In every other row the vertical distance alone is greater than $5/3$. Thus
$$
\mu(\Lambda)=\frac53\le\frac{2+\sqrt{10}}{2},\qquad
\mu(\Lambda)\lambda_1(\Lambda^*)=\frac59<C_2 .
$$

### The three-dimensional diagonal grid

For $\Lambda=\operatorname{diag}(1,2,4)\mathbb Z^3$, the dual matrix is $\operatorname{diag}(1,1/2,1/4)$. The covolumes are $8$ and $1/8$. The orthogonal calculation gives primal minima $(1,2,4)$, dual minima $(1/4,1/2,1)$ and all three products equal to $1$. Slicing the unit ball by its height gives $v_3=\int_{-1}^1\pi(1-t^2)\,dt=4\pi/3$, so $C_3=36/\pi^2$. At $(1/2,1,2)$ the exact covering radius is realized, and
$$
\mu(\Lambda)=\frac{\sqrt{21}}2\le\frac72,\qquad
\mu(\Lambda)\lambda_1(\Lambda^*)=\frac{\sqrt{21}}8<1\le\frac{3C_3}{2}.
$$

## What a short dual vector says about holes

For $0\ne y\in\Lambda^*$ the lattice lies in the hyperplanes $x\cdot y=m$ for $m\in\mathbb Z$. The planes are spaced $1/\|y\|$ apart. The point $x=y/(2\|y\|^2)$ lies halfway between two consecutive planes and, for every lattice point $u$, satisfies
$$
\|x-u\|\ge\frac{|(x-u)\cdot y|}{\|y\|}\ge\frac1{2\|y\|}.
$$
Choosing a shortest dual vector gives $1/2\le\mu(\Lambda)\lambda_1(\Lambda^*)\le d C_d/2$. A short dual vector witnesses a wide gap between integral layers. Conversely, if there is an empty open ball of radius $R>0$, then $R\le\mu(\Lambda)$ and the upper bound forces a nonzero dual vector of length at most $d C_d/(2R)$. The two statements distinguish the size of a gap in one normal direction from the covering problem over all directions.

## References and scope

These are full classical proofs [Expository]. The constant $C_d$ is the one from the two Minkowski volume estimates. For comparison, the survey records Banaszczyk’s Euclidean upper bound $d$ on printed p. 45, as well as Jarník’s symmetric covering inequality on printed p. 39. The latter has factor $1/2$ here because the difference body of the unit ball is $2B_d$. [Aliev and Henk, arXiv v3, §2 p. 39](https://arxiv.org/pdf/2304.00120v3#page=5) · [§4 p. 45](https://arxiv.org/pdf/2304.00120v3#page=11)

The archive has real-inner-product dual basis, bidual and reciprocal-covolume bodies [Lean, read]. Its separate Gaussian transference proves the dimension constants $d$ and $d/2$. The source register follows actual uses in the generator-power and covering branches. The textbook’s two-product proof is classical background for the lattice geometry around P9. [Declarations and consumers](../sources/SOURCES.md#ch09-euclidean-transference-sources)

The Euclidean dual tests the real dot product against $\mathbb Z$. An arithmetic trace dual tests $\operatorname{Tr}_{K/F}(xy)$ against a specified base ring. A Hermitian dual uses a sesquilinear form and integrality in its coefficient ring. A comparison after realification requires a pairing identity with the relevant embedding, conjugation and scaling. See the arithmetic and Hermitian examples for their own conventions. [Trace-dual lattices](./17-behrends-sphere-lemma-and-host-geometry.md#174182-integral-trace-duals-and-the-different) · [Hermitian Gram lattice](./07-integral-gram-self-dual-lattice.md)
