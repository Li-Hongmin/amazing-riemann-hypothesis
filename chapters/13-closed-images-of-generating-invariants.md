# Closed images of generating invariants

> **Status.** [Lean, read] covers the closed-image proof, its statement wrapper, and its local tensor-orbit call in A2. The chapter gives a hand proof and worked examples over $\mathbb C$. [Source register](../sources/SOURCES.md#ch13-closed-invariant-image-sources)

## Motivation

The [affine matrix points companion](13-affine-matrix-points-from-maximal-ideals.md) proves the coordinate dictionary used when a proper fiber ideal is enlarged to a maximal ideal and all generator values are evaluated at one matrix.

The [Hilbert finiteness companion](13-hilbert-finiteness-of-invariants.md) gives a finite generating list for the matrix invariants once a Reynolds operator is supplied. The [stable-complement companion](09-reynolds-from-complements.md) explains where the operator comes from in ClassFin. The next question in the [Chapter 13 literature and invariants layer](13-greens-theorem-and-the-literature-layer.md#closed-images-of-generating-invariants) is which tuples of invariant values actually occur.

Every polynomial relation among the generators holds at an image point. To show these equations suffice we must recover one matrix realizing the prescribed coordinates simultaneously. The determinant supplies one more equation for the image of $\mathrm{SL}$. In ClassFin the resulting image is the orbit of a rational tensor tuple under a right action.

## Worked examples

Write $Y=\begin{pmatrix}a&b\\ c&d\end{pmatrix}$.

### The trivial action on two-by-two matrices

For $\Gamma=\{I_2\}$ every polynomial is invariant and the identity is a Reynolds operator. The entries generate the ring. For $\Phi(Y)=(a,b,c,d)$, substitution merely renames four independent variables, so the only relation is the zero polynomial. In coordinates $(u,v,w,x)$ the determinant expression is $Q=ux-vw$. If $Q=1$, putting those entries in a matrix realizes the tuple with determinant one.

With $(u,v,w)=(2,3,1)$ the equation is $2x-3=1$, so $x=2$. The tuple $(2,3,1,2)$ comes from $\begin{pmatrix}2&3\\1&2\end{pmatrix}$. The tuple $(2,3,1,3)$ satisfies every relation among the generators and has $Q=3$, so its unique matrix lies outside $\mathrm{SL}_2$.

### A diagonal torus and four paired coordinates

Take $\Gamma=\{\operatorname{diag}(s,s^{-1}):s\in\mathbb C^\times\}$. The top row scales by $s$ and the bottom row by $s^{-1}$. The monomial $a^i b^j c^k d^\ell$ scales by $s^{i+j-k-\ell}$. Comparing coefficients for all $s$ shows that an invariant has only weight-zero monomials. In each such monomial, pair the top-row factors with the bottom-row factors to obtain the four generators
$$
(u,v,w,x)=(ac,ad,bc,bd).
$$
Keeping the weight-zero terms gives a complex-linear Reynolds operator. It fixes invariants, and multiplying by a weight-zero polynomial preserves each weight, giving invariant-linearity. For a given polynomial take a positive integer $N$ larger than all absolute weights in it. Averaging over the $N$th roots of unity gives precisely the weight-zero part. This average lies in each translation-stable subspace containing the polynomial.

Multiplication gives the relation $ux-vw=0$. To see that it generates all relations, replace $ux$ by $vw$ until each monomial $u^p v^q w^r x^s$ has $\min(p,s)=0$. Its entry exponents are
$$
(i,j,k,\ell)=(p+q,r+s,p+r,q+s).
$$
The difference $i-\ell=p-s$ determines $p,s$ since their minimum is zero. Then $q=i-p$ and $r=k-p$. Distinct reduced monomials have distinct images, so a reduced linear combination in the kernel has all coefficients zero.

Here $Q=v-w$. The $\mathrm{SL}_2$ image is the surface
$$
ux-vw=0,\qquad v-w=1.
$$
If $v\ne0$, take $a=1$, $d=v$, $c=u$ and $b=x/v$. Then $bc=ux/v=w$ and $ad-bc=1$. If $v=0$, then $w=-1$ and $ux=0$. Take $b=1$, $c=w$, $a=u/w$ and $d=x$. Then $ad=ux/w=0$ and $ad-bc=1$. Thus $(2,3,2,3)$ lifts to $\begin{pmatrix}1&1\\2&3\end{pmatrix}$ by the first rule, and $(0,0,-1,2)$ lifts to $\begin{pmatrix}0&1\\-1&2\end{pmatrix}$ by the second.

## Definitions

Let $I,K$ be finite index sets. Write $A=\mathbb C[X_{ij}:i,j\in I]$ for the polynomial ring of a generic square matrix. For a set $\Gamma$ of complex matrices let $B$ consist of those $f\in A$ with $f(gY)=f(Y)$ for every $g\in\Gamma$ and **every** complex matrix $Y$. This is a complex subalgebra since constants, sums and products satisfy the same equality.

The original Reynolds witness is a complex-linear map $R:A\to A$ with four properties.

1. $R(f)\in B$ for every $f\in A$.
2. $R(b)=b$ for $b\in B$.
3. $R(bf)=bR(f)$ for $b\in B$ and $f\in A$.
4. $R$ preserves each complex vector subspace of $A$ stable under all the substitutions $f(Y)\mapsto f(gY)$ for $g\in\Gamma$.

The archive calls these fields `inv`, `fix`, `mul`, and `stable`. The proof uses the first three and linearity.

Let $(\Phi_i)_{i\in K}$ generate $B$ as a complex algebra and belong to $B$. Put $S=\mathbb C[Z_i:i\in K]$ and let $\theta:S\to A$ be substitution of $\Phi_i$ for $Z_i$. Its image is $B$. Write $J=\ker\theta$ and $\Phi(Y)=(\Phi_i(Y))_{i\in K}$. In the archive `evC` evaluates matrix entries and `aeval Φ` is $\theta$. The identity
$$
\theta(P)(Y)=P(\Phi(Y))
$$
holds because both sides are algebra maps in $P$ agreeing on constants and variables. The archive verifies this by polynomial induction.

## The fiber lemma

**Lemma.** Under the invariance, generation and Reynolds assumptions, if $P(z)=0$ for all $P\in J$, there is a complex matrix $Y$ with $\Phi(Y)=z$.

**Proof.** Form the ideal $I_z=(\Phi_i-z_i:i\in K)$ in $A$. If it is the whole ring, write $1=\sum_i(\Phi_i-z_i)a_i$ with $a_i\in A$. Each $\Phi_i-z_i$ belongs to $B$. Applying $R$, fixing $1$ and taking invariant factors outside $R$, gives
$$
1=R(1)=\sum_i(\Phi_i-z_i)R(a_i).
$$
Each $R(a_i)$ belongs to $B$, so generation gives $P_i\in S$ with $\theta(P_i)=R(a_i)$. Therefore
$$
H(Z)=\sum_i(Z_i-z_i)P_i(Z)-1
$$
has $\theta(H)=0$. The relation hypothesis gives $H(z)=0$, whereas substitution gives $H(z)=-1$. This contradiction proves $I_z$ proper.

Choose a maximal ideal $\mathfrak m$ containing $I_z$. The weak Nullstellensatz makes $A/\mathfrak m$ a finite extension of $\mathbb C$, hence equal to $\mathbb C$ as a complex algebra. The images of the entries $X_{ij}$ form one matrix $Y$. The quotient map is evaluation at $Y$, since the maps agree on entries and constants. Each $\Phi_i-z_i$ vanishes at this same $Y$. Conversely, any tuple $\Phi(Y)$ satisfies the relations by the substitution identity. [Weak Nullstellensatz, Stacks Project Theorem 10.34.1(1)](https://stacks.math.columbia.edu/tag/00FV)

## The determinant-one image theorem

**Theorem.** Write $\mathrm{SL}_I(\mathbb C)$ for the matrices indexed by $I$ with determinant one. Keep the assumptions of the fiber lemma and suppose $\det g=1$ for every $g\in\Gamma$. There is $Q\in S$ with $\theta(Q)=\det(X_{ij})$ and
$$
\Phi(\mathrm{SL}_I(\mathbb C))=\{z\in\mathbb C^K:P(z)=0\ \text{for all }P\in J,\ Q(z)=1\}.
$$
This set is closed in the usual complex topology.

**Proof.** For $D=\det(X_{ij})$, entrywise evaluation gives $D(Y)=\det Y$ by the determinant expansion. Thus $D(gY)=\det g\,\det Y=D(Y)$. By generation $D=\theta(Q)$ for some $Q\in S$. The substitution identity gives $Q(\Phi(Y))=\det Y$ on all matrices. Two choices of $Q$ differ by an element of $J$ and give the same equation at all relation points.

If $z=\Phi(Y)$ with $\det Y=1$, every $P\in J$ vanishes at $z$ and $Q(z)=1$. Conversely, if $z$ satisfies the equations, use the fiber lemma to find $Y$ with $\Phi(Y)=z$. For this very matrix $\det Y=Q(\Phi(Y))=Q(z)=1$.

The right side is cut out by the polynomials in $J$ together with $Q-1$, so it is Zariski closed. Each of these scalar polynomials is continuous in the usual topology and has a closed zero set. Their intersection is closed in that topology. This use of continuity is on the equations in the **target**. [A2 declaration map](../sources/SOURCES.md#ch13-closed-invariant-image-sources)

## Notes and hypothesis checks

### A polynomial image can omit a limit

The map $(x,y)\mapsto(x,xy)$ has image $\{(u,v):u\ne0\}\cup\{(0,0)\}$. For $u\ne0$ take $(x,y)=(u,v/u)$. At $u=0$ only $v=0$ occurs. The tuples $(1/n,1)$ converge to the missing point $(0,1)$.

Even on $\mathrm{SL}_2$ with trivial $\Gamma$ and $R=\mathrm{id}$, take the shortened list $(a,ab,D)$ for $D=ad-bc$. This still records the determinant, with $Q$ the third coordinate. There is no nonzero relation: for $u\ne0$ take $a=u$, $b=v/u$, $c=0$ and $d=w/u$ to realize $(u,v,w)$. A polynomial vanishing at all such tuples is identically zero, by applying the univariate root bound first in $u$ and then in the other variables. On $\mathrm{SL}_2$ the tuple $(0,1,1)$ is missing, though it is a limit of $(1/n,1,1)$. At this proposed tuple the fiber ideal contains $a$ and $ab-1$, so
$$
1=b\,a-(ab-1).
$$
Reynolds leaves the coefficient $b$ unchanged. This coefficient cannot be a polynomial in $(a,ab,D)$: the matrices $\begin{pmatrix}0&1\\-1&0\end{pmatrix}$ and $\begin{pmatrix}0&2\\-1/2&0\end{pmatrix}$ share those three values and have different $b$. The coefficient-lifting step fails without generation.

### Why a linear projection is insufficient

For the diagonal torus let $L$ keep the weight-zero part and add the coefficient of $a$ as a constant. It is complex-linear, takes invariant values, and fixes all invariants. It sends $a$ to $1$ and $(ac)a$ to $0$, whereas $(ac)L(a)=ac$. At the tuple $(u,v,w,x)=(0,1,0,0)$ the fiber generators include $ac$ and $bc$. In the identity
$$
(ac)b+(bc)(-a)=0,
$$
projecting the entire sum by $L$ gives zero. Replacing just the coefficients by their projections gives $-bc$. This is the step that requires `mul`. The line spanned by $a$ is stable under the torus and $L(a)=1$ leaves that line. The true weight-zero operator satisfies both original clauses.

### From invariant coordinates to the tensor orbit

[Lean, read] In `ExistsTensorStabiliserClosedSLOrbit.lean` the original assumptions are `IsQGroup Γ` and `SS Γ`. The body obtains $R$ from `exists_leftTranslation_reynoldsOperator`. From `exists_rational_invariant_tensor'` it obtains a rational tuple $t$, the identity $t\cdot g=t$ for $g\in\Gamma$, and pointwise generation of invariant values. This tensor supply consumes the finite generating list and evaluates homogeneous invariants through rational fixed rows.

For the tensor block of degree $d_j$ and a column tuple $b\in I^{d_j}$, `exists_ratPoly_eval_eq_tensorPowerSumRightAction` gives the rational polynomial with complexification
$$
\Phi_{j,b}(X)=\sum_{a\in I^{d_j}}t_{j,a}\prod_{\nu=1}^{d_j}X_{a_\nu,b_\nu}.
$$
These polynomials evaluate to the coordinates of $t\cdot Y$. The law $t\cdot(gY)=(t\cdot g)\cdot Y$ comes from `matrixKroneckerPower_tensorAction_algebra`, so $t\cdot g=t$ gives left invariance. Pointwise generation says that for every invariant $f$ some $P$ satisfies $f(Y)=P(t\cdot Y)$ on all matrices. By the coordinate and substitution identities this is equality of evaluations of $f$ and $\theta(P)$ at every entry assignment. Polynomial extensionality over $\mathbb C$ gives $f=\theta(P)$ in $A$.

At lines 33–53 the consumer passes the original Reynolds witness, $\det g=1$, invariance and generation to `GlobalTheory.T.isClosed_image_SL_under_generating_invariants`. Lines 54–59 identify `orb` with this image by coordinate evaluation. The stabilizer has a separate proof branch. For $Y\in\mathrm{SL}$ outside $\Gamma$, `exists_leftInvariantPoly_separating_coset` distinguishes $I$ and $Y$ by an invariant. Generation and $t\cdot I=t$ then exclude $t\cdot Y=t$. Chapter 9's `cf_of_ss` uses the stabilizer and closed orbit together with its own adelic supplies. [Chapter 9 ClassFin context](09-heights-slopes-and-near-orthogonality.md#reynolds-operators-and-invariant-polynomials) · [Declarations and named Open inputs](../sources/SOURCES.md#ch13-closed-invariant-image-sources)

### Classical comparison

Brion's Theorem 1.24(ii) proves surjectivity onto the affine invariant quotient of a reductive group action. Its proof extends a maximal ideal of the invariant ring to the ambient ring and uses Reynolds to see that the extension is proper. Part (iv) gives closed images for stable closed subvarieties. Here the supplied Reynolds map suffices for the relation-point proof, and the determinant in the generated algebra gives the explicit extra equation for the determinant-one slice. [Brion, *Introduction to actions of algebraic groups*, Theorem 1.24](https://www.numdam.org/book-part/CCIRM_2010__1_1_1_0/)
