# Normal bases over infinite fields

**[Expository]** This Chapter 10 companion proves the normal basis theorem for finite Galois extensions of infinite fields. It follows the determinant construction in the pinned Mathlib library and supplies the basis used by the local lattice in Chapter 11. [Finite-field companion](05-finite-field-normal-bases.md) · [Local Herbrand quotient](11-the-window-bound-vwin.md#11439-the-herbrand-quotient-of-a-finite-local-extension) · [Declaration map](../sources/SOURCES.md#ch10-normal-bases-over-infinite-fields-sources)

## Motivation

Let $L/K$ be finite Galois with group $G$. An arbitrary $K$-basis gives a different matrix for each automorphism. A basis indexed by $G$ in which $\tau$ sends the vector at $\sigma$ to the vector at $\tau\sigma$ makes the action explicit. Over a local field the same basis can be scaled into the ring of integers, giving the stable lattice used in Chapter 11.

The problem is to find a single $\theta\in L$ at which all automorphisms give independent vectors. Independence of the automorphisms as functions controls a relation that holds at every input. At a single input there may be a relation whose coefficients depend on that input. A determinant will supply one input at which all such relations are trivial.

## A biquadratic example

Take $a=\sqrt{2}$ and $b=\sqrt{3}$. If $b=u+va$ for rational $u,v$, squaring forces $uv=0$. Neither $3$ nor $3/2$ is a rational square, so $E=\mathbb Q(a,b)$ has basis $(1,a,b,ab)$. It is the splitting field of $(T^2-2)(T^2-3)$. Let $s$ change the sign of $a$ and let $t$ change the sign of $b$. In the group order $(1,s,t,st)$ the conjugates of $\theta=1+a+b+ab$ are
$$
1+a+b+ab,\quad 1-a+b-ab,\quad 1+a-b-ab,\quad 1-a-b+ab.
$$
Their coordinate columns in the original basis form
$$
H=\begin{pmatrix}1&1&1&1\\1&-1&1&-1\\1&1&-1&-1\\1&-1&-1&1\end{pmatrix}.
$$
Subtract the first column from each other column. Expansion on the first row leaves the minor
$$
\begin{pmatrix}-2&0&-2\\0&-2&-2\\-2&-2&0\end{pmatrix},
$$
whose determinant is $8+8=16$. Thus the conjugates are a basis. In the original basis the generator actions are $D_s=\operatorname{diag}(1,-1,1,-1)$ and $D_t=\operatorname{diag}(1,1,-1,-1)$. In the orbit basis they are
$$
P_s=\begin{pmatrix}0&1&0&0\\1&0&0&0\\0&0&0&1\\0&0&1&0\end{pmatrix},
\qquad
P_t=\begin{pmatrix}0&0&1&0\\0&0&0&1\\1&0&0&0\\0&1&0&0\end{pmatrix}.
$$
The columns give $D_sH=HP_s$ and $D_tH=HP_t$. In each basis the identity acts by $I_4$ and $st$ acts by the product of the generator matrices.

For comparison, the conjugates of $a+b$ are $a+b,-a+b,a-b,-a-b$. They are distinct by independence of $a,b$. They sum to zero and their span has dimension two, since sums and differences recover $a,b$. The element $a+b$ even generates the field, since $b-a=1/(a+b)$ and the sum and difference recover $a,b$ inside $\mathbb Q(a+b)$. [Conrad, Example 3.3, printed p. 2](https://kconrad.math.uconn.edu/blurbs/galoistheory/linearchar.pdf#page=2)

## Normal elements and the group action

A **normal element** $\theta\in L$ has the property that the family $(\sigma(\theta))_{\sigma\in G}$ is a $K$-basis. We write $\sigma\tau$ for composition with $\tau$ applied first. In $K[G]$, the basis element $[\sigma]$ satisfies $[\sigma][\tau]=[\sigma\tau]$. The natural left action on $L$ sends $x$ to $\tau(x)$ under $[\tau]$, extended $K$-linearly. The left regular action on $K[G]$ sends $[\sigma]$ to $[\tau\sigma]$ under $[\tau]$. On coefficient functions it sends $(a_\sigma)_\sigma$ to $(a_{\tau^{-1}\sigma})_\sigma$.

Fix a basis $e_1,\ldots,e_n$ of $L$ over $K$. The embedding matrix $B=(\sigma(e_i))_{\sigma\in G,\,1\le i\le n}$ has columns in $L^G$. The first step is to produce the column vector supported at the group identity by an $L$-linear combination of these columns.

## Artin independence and the identity specialization

**Lemma 1 (Artin independence).** Distinct field homomorphisms from a field to a common field are linearly independent over the target field as functions.

**Proof.** If some nonzero linear relation holds at every input, choose one $\sum_{j=1}^m c_j\sigma_j(x)=0$ with the fewest nonzero coefficients, all $c_j\ne0$. The case $m=1$ fails at $x=1$. For $m>1$, choose $y$ with $\sigma_1(y)\ne\sigma_m(y)$. Evaluate the relation at $yx$ and subtract $\sigma_m(y)$ times the relation at $x$. Multiplicativity gives
$$
\sum_{j=1}^{m-1}c_j\bigl(\sigma_j(y)-\sigma_m(y)\bigr)\sigma_j(x)=0
\qquad\text{for every }x.
$$
The first coefficient is nonzero. This contradicts minimality. $\square$

**Lemma 2 (spanning by embedding columns).** There is a tuple $c=(c_i)_i\in L^n$ such that
$$
\sum_{i=1}^n c_i\,\sigma(e_i)=
\begin{cases}1 & \sigma=1,\\0 & \sigma\ne1.\end{cases}
$$

**Proof.** If the columns span a proper subspace of $L^G$, there is a nonzero functional vanishing on it. Extend a basis of the subspace to a basis of $L^G$ and use an extra coordinate functional. In the original coordinates the functional has the form $v\mapsto\sum_\sigma d_\sigma v_\sigma$, with some $d_\sigma\ne0$. Vanishing on the columns gives $\sum_\sigma d_\sigma\sigma(e_i)=0$ for each $i$. Expanding any $x\in L$ in the $K$-basis and using $K$-linearity gives $\sum_\sigma d_\sigma\sigma(x)=0$ for every $x$. Lemma 1 rules this out. The columns therefore span $L^G$, including the vector supported at $1$ with value $1$. $\square$

Introduce independent variables $X_1,\ldots,X_n$ and form
$$
Y_\gamma(X)=\sum_{i=1}^n\gamma(e_i)X_i,\qquad
M(X)_{\sigma,\tau}=Y_{\sigma^{-1}\tau}(X),\qquad
D(X)=\det M(X)\in L[X_1,\ldots,X_n].
$$
Inverting both indices of the left convolution matrix $(Y_{\sigma\tau^{-1}})_{\sigma,\tau}$ gives $M(X)$. Simultaneous row and column permutation preserves the determinant. This identifies $D$ as the specialization of the group determinant with group variables $Y_\gamma$. Lemma 2 gives $M(c)=I$, since $\sigma^{-1}\tau=1$ exactly when $\sigma=\tau$. Evaluation commutes with the sums and products in a determinant, so $D(c)=1$. This proves formal nonvanishing. For that purpose the $c_i$ can lie anywhere in $L$. To recover actual conjugates by evaluating the $Y_\gamma$, we need coordinates fixed by $G$. [Chapter 13 convention for the group determinant](13-group-determinant.md#definitions-and-the-left-regular-convention)

## Specialization on an infinite grid

**Lemma 3.** If $K\subseteq L$ is an infinite subfield and $P\in L[X_1,\ldots,X_n]$ is nonzero, there is $b\in K^n$ with $P(b)\ne0$.

**Proof.** Induct on $n$. For $n=0$ the polynomial is a nonzero constant. For $n>0$, write $P=\sum_{j=0}^d P_j(X_1,\ldots,X_{n-1})X_n^j$ with $P_d\ne0$. By induction choose the first $n-1$ coordinates in $K$ so that $P_d$ stays nonzero. The specialized polynomial in $X_n$ over $L$ has degree $d$ and at most $d$ roots by the factor theorem. Choose $b_n$ outside this finite set in $K$. $\square$

The coefficients may lie in $L$ while the specializing point lies in $K^n$. Over $K=\mathbb F_q$, the nonzero polynomial $X^q-X$ vanishes on every base-field point, even when considered over $L$. The finite-field proof instead uses Frobenius and a vector with its full annihilator, including when the characteristic divides the extension degree. The same companion constructs the trace-dual normal basis. [Finite-field normal basis theorem and trace dual](05-finite-field-normal-bases.md#finite-field-normal-basis-theorem-expository)

## The normal basis theorem

**Theorem.** If $L/K$ is finite Galois with $K$ infinite, there is a $\theta\in L$ such that $(\tau(\theta))_{\tau\in G}$ is a $K$-basis. For any such element the map
$$
\Phi_\theta:K[G]\longrightarrow L,\qquad
\sum_\tau a_\tau[\tau]\longmapsto\sum_\tau a_\tau\tau(\theta)
$$
is an isomorphism of left $K[G]$-modules.

**Proof.** By Lemma 3 choose $b\in K^n$ with $D(b)\ne0$ and let $\theta=\sum_i b_i e_i$. As the automorphisms fix $K$, we have $M(b)_{\sigma,\tau}=(\sigma^{-1}\tau)(\theta)$. Given a relation $\sum_\tau a_\tau\tau(\theta)=0$ with $a_\tau\in K$, apply $\sigma^{-1}$ for every $\sigma\in G$ to get
$$
\sum_\tau a_\tau(\sigma^{-1}\tau)(\theta)=0
\qquad(\sigma\in G).
$$
Thus $M(b)a=0$ over $L$, and invertibility implies every $a_\tau=0$. The finite Galois degree formula gives $|G|=n$, so the family spans. To recall the count, choose a primitive element by the primitive element theorem. Its minimal polynomial has degree $n$, is separable and splits in $L$. Each root gives one embedding into $L$, whose image has full degree and equals $L$.

The basis gives bijectivity of $\Phi_\theta$. For $\sigma,\tau\in G$ we have
$$
\Phi_\theta([\sigma][\tau])=(\sigma\tau)(\theta)=\sigma\bigl(\Phi_\theta([\tau])\bigr).
$$
Extending by $K$-linearity gives the module isomorphism $L\simeq K[G]$ with the left regular action. $\square$

The independence argument also applies to the automorphisms of any finite extension of an infinite field. For a finite Galois extension the degree formula supplies the spanning step. The proof works in positive characteristic even when the characteristic divides $|G|$, since it uses no division by the group order. The isomorphism concerns the action on the underlying vector space. [Conrad, Theorem 2.1, Lemma 3.4 and Theorem 3.6, printed pp. 1–4](https://kconrad.math.uconn.edu/blurbs/galoistheory/linearchar.pdf#page=3)

## A nonabelian calculation in degree six

Let $a=\sqrt[3]{2}$ be real and $z$ a primitive cube root of unity. The polynomial $T^3-2$ is Eisenstein at $2$, and $z\notin\mathbb Q(a)\subseteq\mathbb R$. Its splitting field $L=\mathbb Q(a,z)$ has degree six, with basis $\mathcal E=(1,z,a,za,a^2,za^2)$. Since $a$ has degree three over $\mathbb Q(z)$, sending $a$ to $za$ gives the automorphism $r$ fixing $z$. Complex conjugation $s$ fixes $a$ and sends $z$ to $z^2$. On these generators one checks $r^3=s^2=1$ and $srs=r^{-1}$. The six distinct maps $r^js^e$ with $0\le j<3$ and $0\le e<2$ exhaust the group. Their action on the three roots identifies the group with $S_3$.

Use the order $(1,r,r^2,s,rs,r^2s)$. For $\eta=1+z+a+za^2$ the conjugates are
$$
\begin{array}{c|l}
1 & 1+z+a+za^2\\
r & 1+z+za+a^2\\
r^2 & 1+z+z^2a+z^2a^2\\
s & 1+z^2+a+z^2a^2\\
rs & 1+z^2+za+za^2\\
r^2s & 1+z^2+z^2a+a^2
\end{array}
$$
Indeed $r^js^e$ sends $za^2$ to $z^{(-1)^e+2j}a^2$. Reducing $z^2=-1-z$ gives the matrix from orbit coordinates to $\mathcal E$ coordinates,
$$
C=\begin{pmatrix}
1&1&1&0&0&0\\
1&1&1&-1&-1&-1\\
1&0&-1&1&0&-1\\
0&1&-1&0&1&-1\\
0&1&-1&-1&0&1\\
1&0&-1&-1&1&0
\end{pmatrix}.
$$
Subtract column $1$ from columns $2,3$, and column $4$ from columns $5,6$. Move column $4$ into second position by two swaps. The upper-left block is $\begin{pmatrix}1&0\\1&-1\end{pmatrix}$ and the upper-right block is zero. In the lower-right block add row $1$ to rows $2,3$, subtract row $1$ from row $4$, then subtract row $2$ from row $3$. The result is
$$
\begin{pmatrix}
-1&-2&-1&-2\\
1&-1&1&-1\\
1&-1&1&2\\
-1&-2&2&1
\end{pmatrix}
\longrightarrow
\begin{pmatrix}
-1&-2&-1&-2\\
0&-3&0&-3\\
0&0&0&3\\
0&0&3&3
\end{pmatrix}.
$$
The determinant of this block is $(-1)(-3)(-9)=-27$. The upper-left block has determinant $-1$, giving $\det C=27$.

In $\mathcal E$, the actions of $r,s$ are $D_r=\operatorname{diag}(I_2,U,U^2)$ and $D_s=\operatorname{diag}(V,V,V)$, where
$$
U=\begin{pmatrix}0&-1\\1&-1\end{pmatrix},\quad
U^2=\begin{pmatrix}-1&1\\-1&0\end{pmatrix},\quad
V=\begin{pmatrix}1&-1\\0&-1\end{pmatrix}.
$$
Here $U$ multiplies by $z$ and $V$ conjugates on the ordered pair $(1,z)$. In the orbit basis the respective matrices are
$$
P_r=\begin{pmatrix}
0&0&1&0&0&0\\1&0&0&0&0&0\\0&1&0&0&0&0\\
0&0&0&0&0&1\\0&0&0&1&0&0\\0&0&0&0&1&0
\end{pmatrix},
\qquad
P_s=\begin{pmatrix}
0&0&0&1&0&0\\0&0&0&0&0&1\\0&0&0&0&1&0\\
1&0&0&0&0&0\\0&0&1&0&0&0\\0&1&0&0&0&0
\end{pmatrix}.
$$
Left multiplication by $r$ increments $j$ in $r^js^e$. Left multiplication by $s$ sends $(j,e)$ to $(-j,1-e)$ with $j$ modulo $3$. Hence $D_r C=CP_r$ and $D_s C=CP_s$ by matching columns. The six action matrices are $D_r^jD_s^e$ and $P_r^jP_s^e$ respectively. In particular $P_sP_r=P_r^{-1}P_s$ checks the order of composition.

The row sums of $C$ show that the conjugates of $\eta$ sum to $3$. The six conjugates of $\eta-\tfrac12$ remain distinct and sum to zero. In their orbit matrix only the first row changes, by subtracting $\tfrac12$ from each entry. The other five rows remain independent and the column sum is zero, so its rank is exactly five.

## The input to the local normal-basis lattice

**[Lean, read]** In **Mathlib/FieldTheory/Galois/NormalBasis.lean:61–105**, **exists_linearIndependent_algEquiv_apply_of_infinite** transports independence of algebra homomorphisms to their values on a basis. It uses the span of the flipped family to reach the identity-supported vector, then evaluates the determinant at the resulting extension-field coordinates. **MvPolynomial.funext_set** supplies a nonzero evaluation with base-field coordinates. The last step applies the inverse automorphisms to a relation and kills the resulting matrix kernel. **exists_linearIndependent_algEquiv_apply** (107–112) dispatches on the base field. **IsGalois.normalBasis** (120–123) uses the automorphism count to make a basis. **IsGalois.normalBasis_apply** (127–128) identifies each basis vector with the indicated conjugate of the vector at $1$. [Declaration map and reading boundary](../sources/SOURCES.md#ch10-normal-bases-over-infinite-fields-sources)

For a finite Galois extension of nonarchimedean local fields let $\mathcal O_K,\mathcal O_L$ denote their valuation rings and let $\pi$ be a uniformizer of $\mathcal O_K$. The powers of $\pi$ are distinct, so $K$ is infinite even with a finite residue field. **GroundTheory.LocalField.exists_normalBasis_integer** chooses $\theta_0$ as the library basis vector at $1$. In additive notation $\operatorname{ord}_L(\pi)>0$. For each $\sigma$ a sufficiently large $m$ gives
$$
\operatorname{ord}_L(\pi^m\sigma(\theta_0))
=m\operatorname{ord}_L(\pi)+\operatorname{ord}_L(\sigma(\theta_0))\ge0.
$$
The zero element is integral automatically. The source uses the multiplicative valuation and takes one maximum $N$ over the finitely many thresholds. The scalar $\pi^N$ is in $K^\times$, so $\theta=\pi^N\theta_0$ has independent conjugates, all in $\mathcal O_L$. These are the two outputs at **src/GroundTheory/LocalFields/NormalLattice.lean:374–392**.

Their $\mathcal O_K$-span $A_0=\sum_\sigma\mathcal O_K\,\sigma(\theta)\subseteq\mathcal O_L$ is free on the orbit and spans $L$ over $K$. The same permutation action holds on $A_j=\pi^j A_0$, with $\tau$ moving the coefficient at $\sigma$ to the position $\tau\sigma$. The lattice here is the span of the scaled orbit. Equality with $\mathcal O_L$ would be an additional assertion.

At **src/GroundTheory/LocalFields/CompleteTrivialLocal.lean:138–142**, **NormalLatticeData.nonempty** first chooses $\pi$, then consumes $\theta$ with independence and integrality. It separately obtains an exponent $r$ with $\pi^r(\sigma(\theta)\tau(\theta))\in A_0$ for every pair by clearing the finitely many product coordinates in the $K$-basis. This is the remaining datum of the constructor. The deep-unit filtration, subsequent norm and augmentation lifts, and local Herbrand quotient are proved in the published Chapter 11 section. [Normal-basis lattice and deep units](11-the-window-bound-vwin.md#11439-the-herbrand-quotient-of-a-finite-local-extension)
