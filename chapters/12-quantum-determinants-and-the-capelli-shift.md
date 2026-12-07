# Quantum determinants and the Capelli shift

The determinant of a commuting matrix packages the elementary symmetric functions. For a matrix of enveloping-algebra generators, exchanging two factors adds a Lie bracket. A diagonal correction can compensate for that bracket and make the ordered determinant central. The same correction appears in the scalar on a highest-weight line.

This is representation background for Chapter 12 (P14) and Chapter 13 (P16). It uses the [PBW basis](09-ordered-monomials-and-pbw.md), the [Verma construction](12-verma-modules-and-highest-weights.md), and the [Harish–Chandra isomorphism and central character](12-harish-chandra-projection-and-central-characters.md). [Placement in the outline](../notes/outline.md#ch12-quantum-determinants)

## The two-factor word

In $\mathfrak{gl}_2$ write $H_i=E_{ii}$, $e=E_{01}$, $f=E_{10}$ and $h=H_0-H_1$. The two column-ordered terms are $Q(u)=(H_0+u)(H_1+u-1)-fe$. Here and below a scalar added to an algebra element denotes that scalar times the unit. On an upper highest-weight vector the rightmost $e$ kills the second term. Reversing the factors gives $ef=fe+h$ and contributes an extra $-h$. We will compute all four commutators and see what happens when the shift is removed.

## Ordered minors

Let $A$ be a unital associative complex algebra and $E_{ij}\in A$ for $0\le i,j<n$. The matrix-unit relation is

$[E_{ij},E_{kl}]=\delta_{jk}E_{il}-\delta_{li}E_{kj},\qquad [X,Y]=XY-YX.$

The main example is $A=U(\mathfrak{gl}_n(\mathbb C))$, with $E_{ij}$ the images of the matrix units. Put $T_x(p,c)=E_{pc}+x\delta_{pc}1$. For lists $a,b$ of $t$ row and column labels define
$M_E(a,b;u)=\sum_{\sigma\in S_t}\operatorname{sgn}(\sigma)W_\sigma(a,b;u)$, where the ordered word is

$W_\sigma(a,b;u)=T_u(a_{\sigma(0)},b_0)T_{u-1}(a_{\sigma(1)},b_1)\cdots T_{u-t+1}(a_{\sigma(t-1)},b_{t-1}).$

Here $S_t$ permutes the positions $0,\ldots,t-1$, with $(\sigma\tau)(k)=\sigma(\tau(k))$. Repeated labels are allowed. The shift $u-k$ belongs to slot $k$ even when its column label changes. The quantum determinant $Q_E(u)=M_E(\mathrm{id},\mathrm{id};u)$ uses the full lists. When suppressing $E$ we write $Q(u)$ for $Q_E(u)$. In an endomorphism algebra $XY$ acts by $X(Yv)$, so the slot with largest index acts first. The empty list has one permutation and its word is $1$.

The archive uses <code>Tm</code>, <code>qminor</code>, <code>qdet</code>, and <code>List.ofFn</code> followed by <code>List.prod</code> for the word. With one-based labels the slot $i$ has parameter $u+1-i$. At $u=n-1$ this gives the diagonal shift $n-i$. [Fixed declarations](../sources/quantum-determinants-source-map.md#definitions) · [Molev, §4.1, p. 36](https://arxiv.org/pdf/math/0211288v1#page=38)

**Historical convention.** Capelli's 1887 equation (3) lists ascending shifts $0,1,\ldots,n-1$ and says to apply the column factors from right to left. His polar operators are $D_{pq}=\sum_r q_r\partial_{p_r}$, so their indices are transposed relative to the matrix-unit action $E_{pq}=\sum_r p_r\partial_{q_r}$. On the linear coordinate functions $D_{pq}$ sends $p_r$ to $q_r$, whereas $E_{pq}$ sends $q_r$ to $p_r$. The archive's modern normalization matches the ordered formula in Molev §4.1. [Capelli, pp. 331–332](https://gdz.p.sub.uni-goettingen.de/iiif/image/gdz:PPN235181684_0029:00000351/full/1600,/0/default.jpg) · [Molev, p. 36](https://arxiv.org/pdf/math/0211288v1#page=38)

## Why the ordered minor alternates

**Row lemma.** For a permutation $\tau$ of the row slots, $M_E(a\circ\tau,b;u)=\operatorname{sgn}(\tau)M_E(a,b;u)$.

**Proof.** The word indexed by $\sigma$ on the left is the original word indexed by $\pi=\tau\sigma$. The factors stay in their slots. Since $\operatorname{sgn}(\sigma)=\operatorname{sgn}(\tau)\operatorname{sgn}(\pi)$, the bijection $\sigma\mapsto\pi$ proves the identity for arbitrary entries.

**Two-slot lemma.** Assume the matrix-unit relation and $x-y=1$. For any row labels $p,q$ and column labels $c,d$,

$\begin{aligned}B={}&T_x(p,c)T_y(q,d)-T_x(q,c)T_y(p,d)\\ &+T_x(p,d)T_y(q,c)-T_x(q,d)T_y(p,c)=0.\end{aligned}$

**Proof.** The scalar-scalar terms have sum
$xy(\delta_{pc}\delta_{qd}-\delta_{qc}\delta_{pd}+\delta_{pd}\delta_{qc}-\delta_{qd}\delta_{pc})1=0$.
Put $L=\delta_{pc}E_{qd}-\delta_{qc}E_{pd}+\delta_{pd}E_{qc}-\delta_{qd}E_{pc}$. The terms linear in $x$ give $xL$. The terms linear in $y$ give
$y(\delta_{qd}E_{pc}-\delta_{pd}E_{qc}+\delta_{qc}E_{pd}-\delta_{pc}E_{qd})=-yL$.
The remaining terms are

$[E_{pc},E_{qd}]+[E_{pd},E_{qc}]=\delta_{cq}E_{pd}-\delta_{dp}E_{qc}+\delta_{dq}E_{pc}-\delta_{cp}E_{qd}=-L.$

Thus $B=(x-y-1)L$. The unit decrement exactly cancels the two brackets.

**Column lemma.** Under the matrix-unit relation, $M_E(a,b\circ\tau;u)=\operatorname{sgn}(\tau)M_E(a,b;u)$.

**Proof.** First let $s$ exchange consecutive positions $i,i+1$ and put $b'=b\circ s$. Fix $\sigma$. The four words with indices and column lists $(\sigma,b),(\sigma s,b),(\sigma,b'),(\sigma s,b')$ share a prefix $P$ before the two positions and a suffix $R$ after them. With $p=a_{\sigma(i)}$, $q=a_{\sigma(i+1)}$, $c=b_i$ and $d=b_{i+1}$, the four terms with signs $+,-,+,-$ give $PBR$, with $x=u-i$ and $y=u-i-1$. It is zero. All prefix and suffix factors have kept their original sides.

Multiply by $\operatorname{sgn}(\sigma)$ and sum. In the second and fourth sums the bijection $\pi=\sigma s$ changes $\operatorname{sgn}(\sigma)$ into $-\operatorname{sgn}(\pi)$. The result is $2M_E(a,b;u)+2M_E(a,b';u)=0$. Divide by $2$ over $\mathbb C$. Moving each label into place by adjacent exchanges writes any $\tau$ as a product of such exchanges, so iteration gives its sign.

**Corollary.** A repeated row label makes the minor zero. A repeated column label has the same consequence under the matrix-unit relation. In each case the transposition of the two positions fixes the list and reverses the sign. Division by $2$ gives zero. [Fixed declarations](../sources/quantum-determinants-source-map.md#alternation)

**Last-column expansion.** If the minor has slots $0,\ldots,m$, let $a^{\widehat{j}}$ delete row slot $j$ and let $b^{\widehat{m}}$ delete the last column slot, keeping the other labels in order. Then

$M_E(a,b;u)=\sum_{j=0}^{m}(-1)^{m-j}M_E(a^{\widehat{j}},b^{\widehat{m}};u)\,T_{u-m}(a_j,b_m).$

To see this, group the permutations by $j=\sigma(m)$. Each group comes from an arbitrary permutation of the remaining row slots followed by the order-preserving embedding into the list with $j$ omitted. The final value $j$ adds one inversion with each of the $m-j$ larger values. The first $m$ factors are the smaller minor with exactly its old shifts. The final factor is held on the right. This expansion uses no matrix-unit relation and also works for repeated labels. In the archive's comatrix application the new column list deletes a column $i$ and appends another label $l$. If $l=i$, column alternation restores the original order with sign $(-1)^{m-i}$. If $l\ne i$, the repeated column gives zero. This is the origin of the paired signs $(-1)^{i+j}$ in the comatrix sum. [Fixed declarations](../sources/quantum-determinants-source-map.md#alternation)

## Commuting with every generator

**Theorem.** Under the matrix-unit relation, $[E_{cd},Q_E(u)]=0$ for every $c,d,u$. In the enveloping algebra $Q_E(u)$ is central.

**Proof.** Scalar shifts commute with $E_{cd}$. In the output of the bracket we can use the same shift, since both added terms are $x\delta_{dp}\delta_{qc}1$. Hence

$[E_{cd},T_x(p,q)]=\delta_{dp}T_x(c,q)-\delta_{qc}T_x(p,d).$

The rule $[X,YZ]=[X,Y]Z+Y[X,Z]$ follows by adding and subtracting $YXZ$. Induction on length gives the sum of all single-slot replacements by the bracket, leaving other factors in place. In a word of $Q_E(u)$ the positive term occurs only at $k=\sigma^{-1}(d)$. It changes $T_{u-k}(d,k)$ to $T_{u-k}(c,k)$. The negative term occurs only at $k=c$ and changes $T_{u-c}(\sigma(c),c)$ to $T_{u-c}(\sigma(c),d)$. Collecting these replacements with their original permutation signs gives, with brackets on the lists denoting single-position updates,

$[E_{cd},Q_E(u)]=M_E(\mathrm{id}[d\mapsto c],\mathrm{id};u)-M_E(\mathrm{id},\mathrm{id}[c\mapsto d];u).$

If $c=d$, the updates leave both lists unchanged and the minors cancel. If $c\ne d$, the first minor has row label $c$ twice, and the second has column label $d$ twice. Each vanishes by the corollary. The product rule extends commutation to the algebra generated by the entries and scalars, which in the universal case is the whole enveloping algebra. [Fixed declarations](../sources/quantum-determinants-source-map.md#generator-commutators)

## Highest weight and transport

**Theorem.** Suppose the entries are complex-linear endomorphisms, $E_{kk}v=\lambda_k v$, and $E_{ij}v=0$ for $i<j$. Then

$Q_E(u)v=\left(\prod_{k=0}^{n-1}(u-k+\lambda_k)\right)v.$

**Proof.** The identity word acts by the product of the diagonal scalars. In any other word let $j$ be the largest moved slot. All slots to its right are fixed, so their product sends $v$ to a scalar multiple of $v$. If $\sigma(j)>j$, then $\sigma(j)$ is fixed and has two preimages. Thus $\sigma(j)<j$. The factor at $j$ is precisely the raising operator $E_{\sigma(j),j}$, which kills the scalar multiple. The remaining factors send zero to zero. The proof uses only the indicated action on $v$ and complex linearity. The archive's <code>QDetHW</code> includes the matrix-unit relation and its producer introduces that hypothesis without using it. When centrality also holds, the same scalar acts on the cyclic module generated by $v$, since $Q_E(u)(av)=aQ_E(u)v$.

**Transport.** For a unital complex algebra homomorphism $\phi:A\to B$, the scalar term maps to $x\delta_{pc}1_B$. Each shifted entry therefore maps to the corresponding shifted entry of $\phi E=(\phi(E_{ij}))$. Applying additivity, preservation of the sign and multiplicativity in the given order yields $\phi(M_E(a,b;u))=M_{\phi E}(a,b;u)$ and $\phi(Q_E(u))=Q_{\phi E}(u)$. Applying $\phi$ to the defining bracket also transports the matrix-unit relation. In a representation of $U$ the universal element consequently acts by this very formula. Commutation holds with the images of the generators. [Fixed declarations](../sources/quantum-determinants-source-map.md#highest-weight-and-transport)

## Why the determinants generate the center

Take the universal entries and write $P$ for unshifted PBW projection. For every $\lambda\in\mathbb C^n$, the Verma module has a nonzero upper highest-weight generator $1+J_\lambda$. The [central-character companion](12-harish-chandra-projection-and-central-characters.md#which-weight-goes-into-the-character) computes the scalar of a central element by evaluating its PBW projection at $\lambda$. Transport the determinant to this representation, use the product formula and cancel the nonzero vector. Equality at every complex tuple gives

$(P Q_E(u))(X)=\prod_{k=0}^{n-1}(u-k+X_k).$

Let $b_n=(n-1)/2$ in $\mathbb C$ and $\rho_k=b_n-k$. The established Harish–Chandra isomorphism is $\gamma(z)(X)=(Pz)(X-\rho)$ onto the symmetric polynomials. Consequently $\gamma(Q_E(u))(X)=\prod_k(u-b_n+X_k)$. With the centered parameter $w=u-b_n$ this becomes

$\gamma(Q_E(w+b_n))(X)=\prod_k(w+X_k)=\sum_{j=0}^n w^{n-j}e_j(X).$

The raw weight is $\lambda$. Its uncentered shifted coordinates are $\lambda_k-k$. The centered coordinates are $\lambda_k+\rho_k$, with the common offset transferred to the parameter $w$. The archive also uses <code>lsh</code> in its characteristic-identity notation. Its coordinates are $\lambda_k+n-1-k$, whose partner in the determinant formula is the parameter $u-(n-1)$.

**Corollary.** The family of evaluations $Q_E(u)$ generates the center as a complex algebra. If $n>0$, any $n$ distinct parameter values suffice.

**Proof.** Subtract the known leading term $w^n$ from the displayed expression. Evaluation at $n$ distinct values gives a linear system for $e_1,\ldots,e_n$. Its scalar kernel is zero because a polynomial of degree at most $n-1$ with $n$ distinct roots vanishes. The inverse coefficient matrix recovers the $e_j$ by complex linear combinations of the evaluations and constants. The elementary symmetric polynomials generate the symmetric algebra, so the established isomorphism transports generation to the center. In particular the coefficients in $w$ are the central lifts of these elementary polynomials. The archive uses all evaluations and linear separation to recover the coefficients. The interpolation gives the finite choice above. [Fixed declarations](../sources/quantum-determinants-source-map.md#projection-and-center-generation)

For $n=0$ the determinant and empty scalar product are $1$, the commutation assertion is vacuous, and the center is $\mathbb C$. For $n=1$ the expression is $H_0+u$, with $\rho_0=0$, and any evaluation generates $\mathbb C[H_0]$. For $n\ge1$ the coefficient of $w^{n-1}$ in $Q_E(w+b_n)$ is $\sum_k H_k$. A nonidentity word contains at least two off-diagonal factors and contributes at most degree $n-2$, while the scalar shifts of the identity word sum to zero. This coefficient is the scalar Lie-algebra direction, distinct from the enveloping unit, and acts by $\sum_k\lambda_k$. The name <code>capelli r</code> in the preceding companion refers to $\operatorname{tr}((E_{ij})^r)$, the family with power-sum leading terms.

## Calculation 1. Both words and all four commutators in rank two

Set $A_0=H_0+u$ and $A_1=H_1+u-1$. The diagonal commutators with $A_0A_1$ are zero, and $[H_0,fe]=-fe+fe=0$, $[H_1,fe]=fe-fe=0$. Use $A_0 e=e(A_0+1)$ and $A_0 f=f(A_0-1)$ to obtain

$\begin{aligned}[e,A_0A_1]&=-eA_1+A_0e=e(h+2)=he, & [e,fe]&=he,\\ [f,A_0A_1]&=fA_1-A_0f=-fh, & [f,fe]&=-fh.\end{aligned}$

This proves all four commutators vanish directly. Take $V=\det\otimes\mathbb C^2$ and $v_0=d\otimes b_0$, $v_1=d\otimes b_1$ for standard basis vectors $b_0,b_1$ and nonzero $d$ in the determinant line. The derived determinant action adds $1$ to each diagonal eigenvalue, since the derivative of the determinant at the identity is trace. Thus $v_0$ is upper highest of weight $(2,1)$. The signed words on $v_0$ give $(u+2)uv_0$ and zero. On $v_1$ they give $(u+1)^2v_1$ and $-v_1$, since $ev_1=v_0$ and $fv_0=v_1$. At $u=2$ the signed contributions are $(8,0)$ on $v_0$ and $(9,-1)$ on $v_1$.

**Deleting the shift.** Replace $A_1$ by $H_1+u$. The result is $Q_E(u)+A_0$, and its commutator with $e$ in the order $[e,Q_E(u)+A_0]$ is $-e$. At $u=2$ the eigenvalues on $v_0,v_1$ are $12,11$.

**Reversing the factors.** Keep the slot parameters and write the products backwards. Then $A_1A_0-ef=Q_E(u)-h$, whose commutator in the order $[e,Q_E(u)-h]$ is $2e$. At $u=2$ its eigenvalues on $v_0,v_1$ are $7,9$.

**Deleting the matrix-unit relation.** Take scalar entries in $A=\mathbb C$ with $E_{00}=1$ and all others zero. Here $[E_{01},E_{10}]=0\ne E_{00}-E_{11}$. With $a=b=(0,1)$, $u=2$, the two words give $3\cdot1-0=3$. With $b=(1,0)$, they give $0-2\cdot2=-4$. Their sum is $-1$, so column alternation fails even for commuting entries.

## Calculation 2. All six words on a highest weight in rank three

Let $V=\det\otimes\mathbb C^3\otimes\bigwedge^2\mathbb C^3$ and $v=d\otimes b_0\otimes(b_0\wedge b_1)$. The derived action on a tensor is the sum of the factor actions. On a wedge, $E_{ij}$ acts by applying the matrix unit to each wedge factor in turn. Each upper generator kills $b_0$. On the wedge $E_{01}$ gives $b_0\wedge b_0=0$, and $E_{02},E_{12}$ kill both factors. The diagonal weights from the three tensor factors are $(1,1,1)$, $(1,0,0)$ and $(1,1,0)$, so the weight is $(3,2,1)$.

Write $D_k=H_k+u-k$. A three-digit label records $\sigma(0)\sigma(1)\sigma(2)$.

| Permutation | Signed word | Evaluation on $v$ |
|---|---|---|
| $012$ | $D_0D_1D_2$ | The successive scalars are $u-1,u+1,u+3$, giving $(u+3)(u+1)(u-1)v$. |
| $021$ | $-D_0E_{21}E_{12}$ | $E_{12}$ kills $v$. |
| $102$ | $-E_{10}E_{01}D_2$ | $D_2v=(u-1)v$ and $E_{01}$ kills it. |
| $120$ | $E_{10}E_{21}E_{02}$ | $E_{02}$ kills $v$. |
| $201$ | $E_{20}E_{01}E_{12}$ | $E_{12}$ kills $v$. |
| $210$ | $-E_{20}D_1E_{02}$ | $E_{02}$ kills $v$. |

The sum acts by $u^3+3u^2-u-3$. At $u=2$ this is $15$. In centered variables $\rho=(1,0,-1)$, so $X=\lambda+\rho=(4,2,0)$ and $w=1$. At this tuple $e_1=6$, $e_2=8$ and $e_3=0$, giving $1+6+8=15$.

## Where the archive uses the identities

The Verma quotient in <code>HarishChandraProjQuantumDetEqProd</code> carries left multiplication. Its proof uses <code>map_qdet</code> for this representation and cancels the class of $1$. The generation result in <code>CenterEnvelopingGLLeAdjoinQuantumDet</code> checks membership in the center on the universal generators, computes the centered image and applies injectivity of the established Harish–Chandra homomorphism.

<code>FormalDegreeRatio/IOCentral</code> represents shifted differential operators by endomorphisms on a module of restricted smooth functions. The differential words use <code>foldr</code>, so the rightmost entry acts first in both descriptions. The proof applies <code>qDetCentral</code> and <code>qDetHW</code> on this module, then evaluates at the original group point. Its highest-weight conclusion gives the raw and centered parameters.

In <code>CapelliHighestWeightConjugated</code> the change of coordinates uses $g\mapsto PgQ$, with $QP=PQ=1$ and $H=P^{\mathrm H}J_\varepsilon P$. The generator for $(a,b)$ is represented by the linear combination with coefficients $P_{ca}Q_{bd}$ on entries $(c,d)$. The proof transports the shifted operators and their right-folded words, checks the highest-weight conditions on the transported function and evaluates back using $Q(PgQ)P=g$. The scalar retains the raw factors $u-k+\nu_k$.

The general arguments above are classical hand proofs. The [declaration map](../sources/quantum-determinants-source-map.md) records the locally read Lean bodies, imported supplies and evidence scope.
