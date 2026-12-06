# The Cayley transform and unitary charts

An isometry of a positive Hermitian space preserves its Gram form. The matrix equation for this is quadratic, whereas the infinitesimal equation is linear. The Cayley transform gives exact coordinates near the identity by passing between these two equations where a specified determinant is a unit. The calculation works for nonsingular Hermitian forms over rings with involution. [Chapter 12 and the Hermitian-form setting](12-galois-representations-and-local-langlands.md#cayley-coordinates-for-form-preserving-matrices)

## Two calculations

**A real plane rotation [Expository].** Take $G=I_2$ and the identity involution. Set $J=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$, so $J^{\mathsf T}=-J$ and $J^2=-I$. For real $t$, put $S=-tJ$. Then $S$ is skew-symmetric and $(I-tJ)(I+tJ)=(1+t^2)I$. The inverse of $I+S$ is $(I+tJ)/(1+t^2)$. Applying the transform gives
$$
g=(I+tJ)\frac{I+tJ}{1+t^2}
  =\frac{(1-t^2)I+2tJ}{1+t^2}
  =aI+bJ,\qquad a=\frac{1-t^2}{1+t^2},\quad b=\frac{2t}{1+t^2}.
$$
Since $(1-t^2)^2+4t^2=(1+t^2)^2$, we have $a^2+b^2=1$, $g^{\mathsf T}g=(aI-bJ)(aI+bJ)=I$, and $\det g=1$. For rational $t$ the entries are rational. For instance, $t=1/2$ gives $(a,b)=(3/5,4/5)$.

Conversely, start with a rotation $g=aI+bJ$ with $a^2+b^2=1$ and $a\ne-1$. Then $(1+a)^2+b^2=2(1+a)$, so $(I+g)^{-1}=((1+a)I-bJ)/(2(1+a))$. Multiplying by $I-g$ on the left gives
$$
\frac{((1-a)I-bJ)((1+a)I-bJ)}{2(1+a)}
 =\frac{(1-a^2-b^2)I-2bJ}{2(1+a)}
 =-\frac{b}{1+a}J.
$$
Here $t=b/(1+a)$ gives $1+t^2=2/(1+a)$ and $1-t^2=2a/(1+a)$, which recover both rotation entries in the first formula. In the numerical case $t=(4/5)/(8/5)=1/2$. The omitted rotation is $-I_2$.

**The unit circle [Expository].** Take $R=\mathbb C$, $G=1$, and $\sigma(z)=\overline z$. The linear equation is $s+\overline s=0$. For $s=it$ with $t\in\mathbb R$, $(1+it)^{-1}=(1-it)/(1+t^2)$, so
$$
z=\frac{1-it}{1+it}=\frac{1-t^2-2it}{1+t^2},
\qquad z\overline z=\frac{(1-it)(1+it)}{(1+it)(1-it)}=1.
$$
Also $1+z=2/(1+it)$ and $1-z=2it/(1+it)$, giving $(1-z)(1+z)^{-1}=it$. Conversely, write $z=a+ib$ with $a^2+b^2=1$ and $z\ne-1$. The product $(1+a+ib)(1+a-ib)=2(1+a)$ gives
$$
\frac{1-a-ib}{1+a+ib}
=\frac{1-a^2-b^2-2ib}{2(1+a)}
=-\frac{ib}{1+a}.
$$
Thus $t=-b/(1+a)$, and the first formula recovers $z$ using $1+t^2=2/(1+a)$ and $1-t^2=2a/(1+a)$. For example, $z=(3-4i)/5$ gives $s=i/2$. The point $z=-1$ satisfies the unitary equation and has zero denominator.

## Definitions and the two principal opens

Let $R$ be a commutative ring with identity, let $\sigma$ be a ring automorphism with $\sigma^2=\mathrm{id}$, and apply $\sigma$ to matrices and columns entry by entry. Let $G$ be an invertible $n$ by $n$ matrix with $\sigma(G)^{\mathsf T}=G$. The convention is $H(x,y)=x^{\mathsf T}G\sigma(y)$ on columns of length $n$, linear in the first variable. Indeed, $\sigma(H(y,x))=x^{\mathsf T}\sigma(G)^{\mathsf T}\sigma(y)=H(x,y)$. Expanding $H(gx,gy)$ and testing on the standard basis gives the isometry equation $g^{\mathsf T}G\sigma(g)=G$. Taking determinants and cancelling $\det G$ gives $\det(g)\sigma(\det(g))=1$, so $g$ is invertible. The skew-Hermitian equation is $S^{\mathsf T}G+G\sigma(S)=0$. Substituting $I+\varepsilon S$ into the isometry equation over the dual numbers with $\sigma(\varepsilon)=\varepsilon$ and $\varepsilon^2=0$ gives this equation as the coefficient of $\varepsilon$.

Write $D$ for the matrices $X$ with $\det(I+X)\in R^\times$. Intersect $D$ with the isometry locus to obtain $U_G^+$ and with the skew-Hermitian locus to obtain $\mathfrak u_G^+$. These are the principal opens for the indicated determinant. The same definitions and formulas work in any commutative $R$-algebra with involution extending $\sigma$. In real coordinates for complex matrices, for instance, the single real polynomial $\det(I+X)\overline{\det(I+X)}$ cuts out the complement. For a ring example, over $\mathbb Z[1/2]$ the skew matrix $2J$ has $\det(I+2J)=5$, a nonzero nonunit, so it is outside the chart.

**Lemma (matrix inverses and cancellation).** A square matrix $P$ over $R$ is invertible exactly when $\det P$ is a unit. Its inverse is $(\det P)^{-1}\operatorname{adj}(P)$. Transpose and entrywise map carry inverses to inverses:
$$
(P^{\mathsf T})^{-1}=(P^{-1})^{\mathsf T},\qquad
\sigma(P)^{-1}=\sigma(P^{-1}).
$$
In particular, $P^{\mathsf T}Y\sigma(P)=0$ implies $Y=0$.

*Proof.* A two-sided inverse implies the determinant is a unit by multiplicativity, and the two adjugate identities prove sufficiency. Transposing $PP^{-1}=P^{-1}P=I$ reverses the two orders. Applying $\sigma$ preserves both orders because it preserves sums and products of entries. This proves the inverse formulas by uniqueness. Multiply the zero identity on the left by $(P^{-1})^{\mathsf T}$ and on the right by $\sigma(P^{-1})$. $\square$

## The chart and its inverse

**Theorem [Lean, read].** If $2\in R^\times$, the rule $c(X)=(I-X)(I+X)^{-1}$ maps $D$ to $D$ and $c^2=\mathrm{id}$ on $D$. It restricts to inverse maps between $U_G^+$ and $\mathfrak u_G^+$.

*Proof.* Let $X\in D$, write $P=I+X$, $Q=I-X$, and set $Y=QP^{-1}$. We have $YP=Q$, so $P^{\mathsf T}Y^{\mathsf T}=Q^{\mathsf T}$ and $\sigma(Y)\sigma(P)=\sigma(Q)$. The same order gives
$$
I+Y=(P+Q)P^{-1}=2P^{-1},\qquad
I-Y=(P-Q)P^{-1}=2XP^{-1}.
$$
The matrix $2^{-1}P$ is the inverse of $I+Y$ on both sides, so $Y\in D$. In particular, $I+c(g)=2(I+g)^{-1}$. The second application of $c$ is $(2XP^{-1})(2^{-1}P)=X(P^{-1}P)=X$. The scalar commutes with each factor. This denominator computation applies both to $X=g$ and to $X=S$.

**From isometry to skew.** For $X=g$ and $Y=c(g)$, multiply the proposed skew equation on the left by $P^{\mathsf T}$ and on the right by $\sigma(P)$. The two summands become $Q^{\mathsf T}G\sigma(P)$ and $P^{\mathsf T}G\sigma(Q)$. Their sum expands to
$$
\begin{aligned}
 &(G+G\sigma(g)-g^{\mathsf T}G-g^{\mathsf T}G\sigma(g))\\
 &\qquad +(G-G\sigma(g)+g^{\mathsf T}G-g^{\mathsf T}G\sigma(g))
 =2(G-g^{\mathsf T}G\sigma(g)).
\end{aligned}
$$
This vanishes by the isometry equation. Cancel the left and right units by the lemma to obtain $Y^{\mathsf T}G+G\sigma(Y)=0$.

**From skew to isometry.** For $X=S$ and $Y=c(S)$, multiply $Y^{\mathsf T}G\sigma(Y)-G$ on the left by $P^{\mathsf T}$ and on the right by $\sigma(P)$. The result is $Q^{\mathsf T}G\sigma(Q)-P^{\mathsf T}G\sigma(P)$. Expanding in this order gives
$$
\begin{aligned}
 &(G-G\sigma(S)-S^{\mathsf T}G+S^{\mathsf T}G\sigma(S))\\
 &\qquad -(G+G\sigma(S)+S^{\mathsf T}G+S^{\mathsf T}G\sigma(S))
 =-2(S^{\mathsf T}G+G\sigma(S)).
\end{aligned}
$$
This vanishes by the skew equation. The same two cancellations prove the isometry equation. The involution on $D$ now gives both inverse identities on the two loci. The adjugate formula expresses each coordinate of the maps as a polynomial divided by the chosen unit determinant. $\square$

## Extracting the skew-Hermitian part

**Lemma (the fourth clause of the archived theorem) [Lean, read].** For an arbitrary matrix $A$ set $B=(G\sigma(A)G^{-1})^{\mathsf T}$ and $K(A)=A-B$. Then $K(A)^{\mathsf T}G+G\sigma(K(A))=0$. Where $2$ is a unit, $\Pi(A)=2^{-1}K(A)$ is an additive projection onto the skew-Hermitian matrices, linear over $R^\sigma=\{r\in R:\sigma(r)=r\}$.

*Proof.* Since $\sigma(G)^{\mathsf T}=G$, the lemma on inverses gives $\sigma(G^{-1})^{\mathsf T}=G^{-1}$. In the original order,
$$
B^{\mathsf T}=G\sigma(A)G^{-1},\qquad
\sigma(B)=\sigma(G^{-1})^{\mathsf T}A^{\mathsf T}\sigma(G)^{\mathsf T}
         =G^{-1}A^{\mathsf T}G.
$$
Consequently $B^{\mathsf T}G=G\sigma(A)$ and $G\sigma(B)=A^{\mathsf T}G$. Substituting into the skew defect of $A-B$ gives $(A^{\mathsf T}G-G\sigma(A))+(G\sigma(A)-A^{\mathsf T}G)=0$. The difference identity uses the invertibility of $G$ and the Hermitian and involution hypotheses.

If $S$ is skew, $G\sigma(S)=-S^{\mathsf T}G$ gives $(G\sigma(S)G^{-1})^{\mathsf T}=-S$. Hence $K(S)=2S$ and $K(K(A))=2K(A)$. The involution fixes $2$ and, when it exists, its inverse. Multiplication by $2^{-1}$ preserves the skew equation and makes $\Pi(S)=S$. This proves that the image is exactly the skew space and $\Pi^2=\Pi$. Additivity and $R^\sigma$-linearity follow from the formula. For complex conjugation the projection is real-linear. $\square$

## Boundaries and the archived use

**Deleting the unit hypothesis.** Let $R=\mathbb F_4=\mathbb F_2[\omega]/(\omega^2+\omega+1)$, $\sigma(x)=x^2$, $n=1$, and $G=1$. The element $g=\omega$ satisfies $g\sigma(g)=\omega^3=1$ and $1+g=\omega^2\in R^\times$. In characteristic two, $1-g=1+g$, so $c(g)=1$. This output is skew since $1+\sigma(1)=0$, but $1+c(g)=0$ and the second transform is undefined. The distinct point $\omega^2$ in the source open also maps to $1$. The skew space is $\mathbb F_2$ and $K$ vanishes on it, so the raw difference fails to fix its nonzero skew element.

**The missing isometry.** Over any nonzero ring in the theorem and in positive rank, $-I$ preserves $G$ and $I+(-I)=0$. For an integral application the determinant has to be a unit in the relevant integral ring. For instance, over $\mathbb Q_5$ the skew matrix $2J$ has $I+2J$ invertible. Its inverse has denominator $5$ and the Cayley image has diagonal entries $-3/5$ and off-diagonal entries $\pm 4/5$, outside $\mathbb Z_5$.

**The interface in A2.** The proof body is `GlobalTheory.CayleyInv.cayley_transform`, forwarded by `GlobalTheory.T.cayleyTransform_unitary_skew_involutive`. The field definition `IsHermForm` also requires the involution to be nontrivial and records a nonzero determinant over a field. The chart theorem allows the identity involution and asks for a unit determinant over the ring. [Pinned archive and declaration locations](../sources/SOURCES.md#ch12-cayley-chart-sources)

In the direct consumer `GlobalTheory.UnRep.WeakApprox.core`, the two applications are over the receiving ring and the ground field. The first starts with $k=\iota(\lambda)(eh+(1-e)I)$, where $h$ is the inverse of the given adelic $g$, $e$ is a nonzero fixed idempotent and $\lambda$ has norm one. The condition $\det(I+k)\in R^\times$ is an input to the call, which gives a skew $S$ and the round trip back to $k$. The second application supplies skewness of the unnormalized difference for a ground-field approximant and produces an isometry after the new denominator is shown to be a unit. In between, the consumer approximates the difference at $2^{-1}S$ and uses clearing of denominators into the stabilizer subring, a congruence approximation for the skew difference, and the inverse supply for $I+eNX$. The full weak approximation theorem uses a quadratic extension of number fields, a full finitely generated lattice, and positive integers specifying the places and congruence modulus. The scaling, lattice approximation and integral inverse supplies are named inputs [Open] at this chapter's reading boundary. [Consumer calls and hypotheses](../sources/SOURCES.md#ch12-cayley-chart-sources)

The [Chapter 7 Newton calculation](07-unitary-newton-gram-defect.md) sits in a separate local lifting argument. Its surrounding family step calls `cayley_transform_integral_unitary_congruent_one` with the original `IsUnramInv` data, odd residue parameter, an integral form $J$ and inverse, an integral skew test $C$, and uniformizer depth $k\geq 1$. It uses the conclusion $g-I\equiv\varpi^k J^{-1}C\pmod{\varpi^{k+1}}$ on the same integral vector family. The residual pairing, completeness and family supplies retain their own scope [Open]. [Chapter 7 lifting source map](../sources/SOURCES.md#ch07-weighted-integral-witt-sources)

**Classical source [Paper].** Arthur Cayley's 1846 paper gives rational orthogonal coordinate transformations from a skew system. Lemire, Popov and Reichstein write the modern matrix formula and its inverse in §1.1 of *Cayley Groups*. The proofs above follow the A2 algebraic identities for the stated commutative-ring convention. [Original pages and version details](../sources/SOURCES.md#ch12-cayley-chart-sources)
