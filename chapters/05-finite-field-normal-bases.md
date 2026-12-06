# Finite-field normal bases and their trace duals

## Motivation

A power basis is built by multiplying by a field generator. In $(1,g,\ldots,g^{n-1})$, the shift through the first $n-1$ vectors is multiplication by $g$, and the last column is governed by the minimal polynomial of $g$ as a field element. The field trace is the matrix trace of multiplication by a given element, as in the preceding readings. Its description as a sum of embeddings suggests a different basis, built by repeatedly applying Frobenius to one vector. In that basis Frobenius itself acts by a cyclic shift, and the field trace can be read from the sum of the coordinates. [Trace pairings](05-the-square-root-barrier-core-gm.md#5317-trace-pairings-and-the-additive-input-to-gauss-sums) · [Trace as a Frobenius sum](05-the-square-root-barrier-core-gm.md#5318-why-the-finite-field-trace-is-a-frobenius-sum) · [Primitive elements and power bases](05-the-square-root-barrier-core-gm.md#5319-primitive-elements-and-power-bases-for-separable-extensions)

Fix $q=p^f$ with $p$ prime and $f\ge 1$, and let $E=\mathbb F_{q^n}$ over $F=\mathbb F_q$ with $n\ge 1$. Put $\sigma(x)=x^q$ and $\operatorname{Tr}=\operatorname{Tr}_{E/F}$. We view $F$ inside $E$. Iterating the characteristic-$p$ Frobenius gives additivity of $\sigma$, and $c^q=c$ for $c\in F$ gives $F$-linearity. It also preserves multiplication, and $\sigma^n=I$ since $x^{q^n}=x$ on $E$. The earlier trace results give $\operatorname{Tr}(x)=\sum_{i=0}^{n-1}\sigma^i x$ and nondegeneracy of $B(x,y)=\operatorname{Tr}(xy)$. Finite-field extensions are separable, as $X^{q^n}-X$ has derivative $-1$ and vanishes on $E$. [Chapter 5](05-the-square-root-barrier-core-gm.md#5318-why-the-finite-field-trace-is-a-frobenius-sum)

## Two calculations [Expository]

Use column coordinates. For an ordered basis $P$ let $C_\gamma$ have columns $\gamma,\sigma\gamma,\ldots,\sigma^{n-1}\gamma$ in $P$. The determinant of $C_\gamma$ tests whether these columns form a basis. The square matrix of $\sigma$ in $P$ acts on all of $E$.

### The quadratic extension of the two-element field

Write $E=\mathbb F_2[u]/(u^2+u+1)$, using $u$ also for the residue class. The polynomial has no root at $0$ or $1$. In $P=(1,u)$, squaring sends $1$ to $1$ and $u$ to $1+u$. Squaring again sends $1+u$ to $u$. The matrices are

$$
[\sigma]_P=\begin{pmatrix}1&1\\0&1\end{pmatrix},
\qquad
C_u=\begin{pmatrix}0&1\\1&1\end{pmatrix},
\qquad
\det[\sigma]_P=\det C_u=1.
$$

Thus $N=(u,u^2)$ is a basis and

$$
[\sigma]_N=\begin{pmatrix}0&1\\1&0\end{pmatrix},
\qquad \det[\sigma]_N=1.
$$

In this field $\operatorname{Tr}(1)=0$ and $\operatorname{Tr}(u)=\operatorname{Tr}(u^2)=u+u^2=1$. The diagonal products in $N$ are $u^2$ and $u^4=u$. The off-diagonal product is $u^3=u(u+1)=1$. Therefore the trace Gram matrix $(\operatorname{Tr}(N_iN_j))_{i,j}$ is $I_2$, with determinant $1$, and $N$ is its own trace-dual basis. For instance, $1=u+u^2$ has both dual coordinates equal to $1$ and field trace $1+1=0$.

Here $\sigma-I$ sends $u$ to $1$ and $1$ to $0$. Consequently $(\sigma-I)^2=0$ with $\sigma-I\ne 0$. The minimal polynomial is $(T-1)^2$. This normal basis exhibits a cyclic shift in a case where Frobenius is not diagonalizable even after extending scalars.

### The cubic extension of the two-element field

Write $E=\mathbb F_2[a]/(a^3+a+1)$. The cubic has no root at $0$ or $1$, hence is irreducible. Reduce powers using $a^3=a+1$:

$$
a^4=a^2+a,\qquad a^5=a^2+a+1,\qquad a^6=a^2+1,\qquad a^7=1.
$$

Since $a\ne 0,1$ and $E^\times$ has prime order $7$, $a$ generates the multiplicative group. In the power basis $P=(1,a,a^2)$, the images under squaring are $1,a^2,a^2+a$. Take $b=a+1$. Its orbit is $(b,b^2,b^4)=(1+a,1+a^2,1+a+a^2)$. The matrices are

$$
[\sigma]_P=\begin{pmatrix}1&0&0\\0&0&1\\0&1&1\end{pmatrix},
\qquad
C_a=\begin{pmatrix}0&0&0\\1&0&1\\0&1&1\end{pmatrix},
\qquad
C_b=\begin{pmatrix}1&1&1\\1&0&1\\0&1&1\end{pmatrix}.
$$

The determinants are $1,0,1$, respectively. In $C_a$ the third column is the sum of the first two. In $C_b$, adding the first column to the second and third replaces those columns by $(0,1,1)^{\mathsf T}$ and $(0,0,1)^{\mathsf T}$, giving determinant $1$. Hence $a$ has three distinct conjugates and fails the basis test, while $N=(b,b^2,b^4)$ passes. In $N$, the last column wraps around because $b^8=b$:

$$
[\sigma]_N=\begin{pmatrix}0&0&1\\1&0&0\\0&1&0\end{pmatrix},
\qquad \det[\sigma]_N=1.
$$

The orbit sum gives $\operatorname{Tr}(a)=a+a^2+(a^2+a)=0$, $\operatorname{Tr}(a^2)=0$ by cyclic reindexing, and $\operatorname{Tr}(1)=1$. Thus $\operatorname{Tr}(s+ta+wa^2)=s$ for $s,t,w\in\mathbb F_2$, and each member of $N$ has trace $1$. The three diagonal products in the Gram matrix are $b^2,b^4,b$. For the off-diagonal products use $b=a^3$ and exponents modulo $7$:

$$
b b^2=a^2,\qquad b b^4=a,\qquad b^2 b^4=a^4.
$$

All three products have trace zero, so the Gram matrix is $I_3$ with determinant $1$. This basis is also its own trace dual. For example, $a=b^2+b^4$, and its pairings against $(b,b^2,b^4)$ give $(0,1,1)$, whose entries sum to zero.

## Definitions

A *normal element* $\alpha$ for $E/F$ is one for which $(\alpha,\sigma\alpha,\ldots,\sigma^{n-1}\alpha)$ is an $F$-basis. The superscripts on $\sigma$ count compositions. A multiplicatively primitive element generates $E^\times$. A field generator, also called a primitive element of the extension, generates $E$ as a field over $F$.

If $A$ is a linear endomorphism of a positive-dimensional finite-dimensional vector space $V$ over a field $K$, let $K[T]$ act on $V$ by $h\cdot v=h(A)v$. The *minimal polynomial* $m_A$ is the monic generator of the ideal of polynomials killing all of $V$. This ideal is nonzero by finite dimensionality of $\operatorname{End}_K(V)$, and Euclidean division gives its unique monic generator. A *cyclic vector* is a vector $v$ with $K[T]v=V$. The monic generator of the polynomials killing just $v$ is denoted $m_v$. This ideal contains $(m_A)$, so $m_v$ divides $m_A$.

## Lemma 1. The minimal polynomial of Frobenius [Expository]

The minimal polynomial of $\sigma$ in $\operatorname{End}_F(E)$ is $T^n-1$.

**Proof.** The identity $\sigma^n=I$ supplies an annihilator. Suppose $P(T)=\sum_{i=0}^d c_iT^i$ with $c_d\ne0$ and $d<n$ were another annihilator. Evaluating at each $x\in E$ would give

$$
0=P(\sigma)x=L_P(x),\qquad L_P(X)=\sum_{i=0}^d c_i X^{q^i}.
$$

The exponents $q^i$ are strictly increasing, so this $q$-linearized polynomial is nonzero and has ordinary degree $q^d$. It can have at most $q^d$ distinct roots in a field. Indeed each distinct root contributes a distinct monic linear factor, and their product divides the polynomial. Having all $q^n$ elements of $E$ as roots contradicts $q^d<q^n$. Thus the minimal degree is $n$. The monic annihilator $T^n-1$ of that degree is the minimal polynomial. $\square$

## Lemma 2. Full minimal degree gives a cyclic vector [Expository]

For an endomorphism $A$ of a $d$-dimensional vector space $V$ over any field $K$, with $d\ge1$, there is a vector $v$ with $m_v=m_A$. If $\deg m_A=d$, the list $(v,Av,\ldots,A^{d-1}v)$ is a basis. The separable case already suffices for the residue-field step in Chapter 12. Here we keep the full powers of the irreducible factors. [Chapter 12’s separable case](12-galois-representations-and-local-langlands.md#from-residue-field-cyclic-vectors-to-one-integral-intertwiner)

**Proof.** Write $m=m_A=\prod_{i=1}^r f_i^{e_i}$ with distinct monic irreducibles $f_i$ and $e_i\ge1$. For each $i$, the smaller-degree polynomial $m/f_i$ does not annihilate $V$. Choose $x_i$ with $(m/f_i)(A)x_i\ne0$. Set $M_i=m/f_i^{e_i}$ and $w_i=M_i(A)x_i$. Then

$$
f_i(A)^{e_i}w_i=0,\qquad
f_i(A)^{e_i-1}w_i=(m/f_i)(A)x_i\ne0.
$$

The monic annihilator of $w_i$ divides $f_i^{e_i}$ and cannot divide $f_i^{e_i-1}$. It must be $f_i^{e_i}$.

Put $v=\sum_i w_i$. If $h(A)v=0$, apply $M_i(A)$. Each $w_j$ with $j\ne i$ is killed by $M_i(A)$ since $f_j^{e_j}$ divides $M_i$. What remains is $M_i(A)h(A)w_i=0$. Since $M_i$ and $f_i^{e_i}$ are coprime, Bézout gives $U_iM_i+V_if_i^{e_i}=1$ in $K[T]$. Evaluating on $h(A)w_i$ gives $h(A)w_i=0$. Therefore every $f_i^{e_i}$ divides $h$, so their product $m$ divides $h$. Conversely $m(A)v=0$, proving $m_v=m$.

If $\deg m=d$, a dependence on $v,Av,\ldots,A^{d-1}v$ would give a nonzero polynomial of degree below $d$ killing $v$. Thus these $d$ vectors are independent and form a basis. $\square$

## Finite-field normal basis theorem [Expository]

The [infinite-base companion](10-normal-bases-over-infinite-fields.md) gives the determinant proof used for infinite fields and its application to the local normal-basis lattice.

For every $q$ and $n$ as above, there is an $\alpha\in E$ for which $(\alpha,\sigma\alpha,\ldots,\sigma^{n-1}\alpha)$ is an $F$-basis.

**Proof.** Lemma 1 gives $\deg m_\sigma=n=\dim_F E$. Lemma 2 applied to $A=\sigma$ gives the required $\alpha$. The same proof works when $p\mid n$. In fact, if $n=p^s m$ with $p\nmid m$, then $T^n-1=(T^m-1)^{p^s}$. Lemma 1 forces the whole polynomial, and Lemma 2 retains the exponent $p^s$ of each irreducible factor of $T^m-1$. $\square$ [Lidl and Niederreiter, 2nd ed., Lemma 2.34 and Theorem 2.35, p. 60](https://api.pageplace.de/preview/DT0400.9780511832468_A23680063/preview-9780511832468_A23680063.pdf#page=76) · [Milne, v5.10, Theorem 5.18 and cyclic proof, pp. 68–70](https://www.jmilne.org/math/CourseNotes/FT.pdf#page=68)

**Regular cyclic representation.** For this $\alpha$, the map

$$
F[T]/(T^n-1)\longrightarrow E,\qquad [h]\longmapsto h(\sigma)\alpha
$$

is an $F[T]$-module isomorphism. The kernel before passing to the quotient is exactly $(T^n-1)$ by Lemma 2, and the classes $1,T,\ldots,T^{n-1}$ map onto the displayed basis. Identifying the quotient with the group algebra of a cyclic group of order $n$ sends its generator to $[T]$. Multiplication by $[T]$ shifts the standard group basis, wrapping the last vector to the first. This is the left regular representation transported to $E$. The map preserves the module action. For $n>1$ an algebra isomorphism with this source is impossible, since $[T-1]$ and $[1+T+\cdots+T^{n-1}]$ are nonzero and have product zero. [Conrad, *Linear Independence of Characters*, Theorem 3.7, pp. 4–5](https://kconrad.math.uconn.edu/blurbs/galoistheory/linearchar.pdf#page=4)

## The trace dual of a normal basis [Expository]

Fix an ordered normal basis $e_i=\sigma^i\alpha$, with indices modulo $n$. There is a unique $\beta\in E$ satisfying

$$
\operatorname{Tr}\bigl((\sigma^i\alpha)(\sigma^j\beta)\bigr)=\delta_{ij}
\qquad (0\le i,j<n).
$$

In particular, the trace-dual basis is itself the normal basis generated by $\beta$ in this order.

**Proof.** The map $E\to\operatorname{Hom}_F(E,F)$ sending $y$ to $B(-,y)$ is injective by the published nondegeneracy of $B$ and is surjective since both dimensions are $n$. The coordinate functionals of the basis $(e_i)$ therefore have unique preimages $d_j$. They form a basis, and $B(e_i,d_j)=\delta_{ij}$ characterizes them. The trace sum is invariant under $\sigma$ by cyclic reindexing. Multiplicativity of $\sigma$ now gives $B(\sigma x,\sigma y)=B(x,y)$. Thus

$$
B(e_i,\sigma d_j)=B(\sigma^{-1}e_i,d_j)
=B(e_{i-1},d_j)=\delta_{i-1,j}=\delta_{i,j+1}.
$$

By uniqueness for the coordinate functionals, $\sigma d_j=d_{j+1}$. Set $\beta=d_0$. Then $d_j=\sigma^j\beta$, and the $j=0$ equations already determine $\beta$ uniquely for the given $\alpha$. $\square$ [Lidl and Niederreiter, 2nd ed., Definition 2.30 and the adjoining proof, p. 58](https://api.pageplace.de/preview/DT0400.9780511832468_A23680063/preview-9780511832468_A23680063.pdf#page=74) · [Jungnickel, Theorems 5.1.3 and 5.1.9, p. 102](https://jackgiffin.com/main/pdfs/Handbook-of-Finite-Fields-Gary-L-Mullen.pdf#page=139)

For $x=\sum_i c_i e_i$, the coordinate formula is $c_j=\operatorname{Tr}(x\sigma^j\beta)$. Also $\operatorname{Tr}(x)=\operatorname{Tr}(\alpha)\sum_i c_i$, by invariance of the field trace. Since $\operatorname{Tr}(\alpha)=\sum_i e_i$, it is nonzero by independence even when $\operatorname{Tr}(1)=n=0$ in $F$. Summing $B(e_0,d_j)$ over $j$ gives $\operatorname{Tr}(\alpha)\operatorname{Tr}(\beta)=1$. For $n=1$, every nonzero $\alpha\in F$ works and $\beta=\alpha^{-1}$.

## Checks on the hypotheses [Expository]

- An operator of order $n$ on an $n$-dimensional space can have minimal polynomial of degree below $n$. For example, $2I$ on $\mathbb F_7^3$ has order $3$ and minimal polynomial $T-2$. Lemma 1 uses the action on all field elements to rule out shorter relations.
- A full orbit alone does not give independence, as the orbit of $a$ in $\mathbb F_8$ shows. Nonzero trace alone also fails, since $1\in\mathbb F_8$ has trace $1$ and a constant orbit.
- A normal element generates the field extension, since the field it generates contains all its Frobenius conjugates and therefore their span. Its multiplicative order can be small. Over $\mathbb F_5$ take $c$ a root of $X^2+X+1$, irreducible because its discriminant $-3=2$ is a nonsquare. Then $c^3=1$ and $c\ne1$, so $\sigma(c)=c^5=c^2=-1-c$. In the power basis $(1,c)$ the orbit matrix is $\begin{pmatrix}0&-1\\1&-1\end{pmatrix}$, of determinant $1$. Hence $c$ is normal and has order $3$ in a group of order $24$. Together with $a$ in the cubic example, this distinguishes the two generator conditions in both directions.
- The two characteristic-two examples are self-dual. In the $\mathbb F_{25}$ example, $\operatorname{Tr}(c)=\operatorname{Tr}(c^2)=-1=4$ and $\operatorname{Tr}(cc^2)=\operatorname{Tr}(1)=2$. The Gram matrix of $(c,c^2)$ is $\begin{pmatrix}4&2\\2&4\end{pmatrix}$, with determinant $2$ and inverse $\begin{pmatrix}2&4\\4&2\end{pmatrix}$ over $\mathbb F_5$. Its dual generator is $2c+4c^2=1+3c$ and its second dual vector is $4c+2c^2=\sigma(1+3c)$. Invertibility gives a dual basis even when the Gram matrix differs from the identity.

## Reading the pinned proof [Lean, read]

The finite-field production body `FiniteField.minpoly_frobeniusAlgHom` uses the independent powers of the Frobenius **operator**. The root bound in `orderOf_frobeniusAlgHom` excludes smaller positive powers equal to the identity. Then `bijective_frobeniusAlgHom_pow` counts embeddings to exhaust the endomorphisms, and its injectivity lets the minimal-polynomial proof pull back the linear independence of distinct algebra homomorphisms. The linearized-polynomial proof above supplies this last independence directly in the finite-field setting.

The finite branch `exists_linearIndependent_algEquiv_apply_of_finite` applies `Module.exists_ker_toSpanSingleton_eq_annihilator` to the polynomial module with $T$ acting by Frobenius. The library lemma uses the PID decomposition and chooses the class of $1$ in each torsion summand. In the finite branch the quotient injects by its kernel computation, and the power basis of the quotient maps to the Frobenius orbit. The automorphism bijection reindexes the orbit. The general `IsGalois.normalBasis` then turns the independent family into a basis using the Galois group cardinality. The earlier Chapter 11 lattice construction reads this library basis and scales its generator to be integral. [Declaration map](../sources/SOURCES.md#ch05-finite-field-normal-basis) · [Chapter 11 lattice](11-the-window-bound-vwin.md#11439-the-herbrand-quotient-of-a-finite-local-extension)

The pinned `Module.Basis.traceDual` gives dual coordinates and the unique pairing equations for any basis over a finite separable extension. The additional Frobenius shift argument above establishes the normality of the dual. For the finite trace formula, `FiniteField.algebraMap_trace_eq_sum_pow` instead uses the automorphism bijection directly on the sum of automorphisms. Separately, `FiniteField.primitiveChar` composes the prime-field trace with the primitive character and uses trace nondegeneracy at $1$ to prove nontriviality. `Char.card_pow_card` invokes that character in its Gauss-sum argument. The archive’s residue-Frobenius trace-one calculation uses the trace nondegeneracy and the Frobenius sum directly. The host Gauss sum uses a supplied primitive root to construct the prime-field additive character. [Trace and Gauss-sum call sites](../sources/SOURCES.md#ch05-finite-field-normal-basis) · [Back to Chapter 5](05-the-square-root-barrier-core-gm.md#finite-field-normal-basis-companion)
