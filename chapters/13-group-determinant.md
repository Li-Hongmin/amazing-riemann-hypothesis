# 13.4.50 The group determinant and convolution

**[Expository]** The determinant of convolution on a finite group factors according to the irreducible representations. The exponent of each factor comes from a character average. We use the established Maschke decomposition from [§13.4.15](13-greens-theorem-and-the-literature-layer.md#13415-central-idempotent-orthogonality-zidemorthogonal_holds-and-the-representation-level-bridge-to-pmgreencuspidal) and the multiplication conventions of [§13.4.43](13-complex-group-algebra-and-matrix-fourier.md). [Sources](../sources/SOURCES.md#ch13-group-determinant-sources)

## Motivation

A function on a finite group can be used as a convolution operator. To solve for an inverse, one could start with a linear system with one unknown for each group element. On an abelian group Fourier coordinates turn the system into one scalar equation for each character. On a nonabelian group the equations come in matrix blocks. The group determinant measures their simultaneous invertibility, while the character of the regular representation tells us how many times each block appears.

## A first example

Use the same ordered list $(1,t,t^2)$ for rows and columns of $C_3=\langle t\rangle$. The column at $h$ is the coefficient vector of the product of $a[1]+b[t]+c[t^2]$ with $[h]$ on its right. The entry at row $g$ is therefore the coefficient indexed by $gh^{-1}$. Using indeterminates $a,b,c$ gives
$$
M=\begin{pmatrix}a&c&b\\ b&a&c\\ c&b&a\end{pmatrix}.
$$
The vector $(1,1,1)^{\mathsf T}$ has eigenvalue $a+b+c$. The two other eigenvectors are independent of $a,b,c$ as well. We will obtain all three factors and their product below.

## Definitions and the left regular convention

Let $G$ be finite with identity $1$ and order $N$. Write $[g]$ for the basis element of the group algebra corresponding to $g$, with $[g][h]=[gh]$. For any commutative coefficient ring the left translation $L_k$ sends $[h]$ to $[kh]$ and satisfies $L_k L_\ell=L_{k\ell}$. On coefficient functions it acts by $(L_k v)_g=v_{k^{-1}g}$. The linear extension of this action is left multiplication: for $u=\sum_k u_k[k]$,
$$
(L_u v)_g=(u*v)_g=\sum_k u_k v_{k^{-1}g}.
$$
Right multiplication by $[k]$ sends $[h]$ to $[hk]$, so right multiplication by $U$ would give entries $X_{h^{-1}g}$. The calculation here uses left multiplication throughout.

Put $R=\mathbb C[X_g\mid g\in G]$ and $U=\sum_k X_k[k]\in R[G]$. With a common order on rows and columns, the entry at $(g,h)$ of the matrix of $L_U$ is $X_{gh^{-1}}$, since $kh=g$ has the unique solution $k=gh^{-1}$. Define
$$
\Theta_G=\det M_G(X),\qquad M_G(X)=(X_{gh^{-1}})_{g,h\in G}.
$$
A simultaneous reordering replaces $M_G(X)$ by $Q^{-1}M_G(X)Q$ for a permutation matrix $Q$ and preserves its determinant. Reordering just the columns by inversion gives the alternative array $(X_{gh})_{g,h}$ and multiplies the determinant by the sign of the inversion permutation.

For a complex representation $\rho$ on $V_\rho$, write $\chi_\rho(g)=\operatorname{tr}\rho(g)$ and $d_\rho=\dim_{\mathbb C}V_\rho$. Choose an ordered basis of each $V_\rho$ and use column matrices. Its block is
$$
B_\rho(X)=\sum_{g\in G}X_g\rho(g).
$$
An isomorphism between two models conjugates their blocks by a constant matrix, so the block determinant depends only on the isomorphism class.

## The character average counts regular copies

Each irreducible complex representation $\rho$ occurs exactly $d_\rho$ times in the left regular representation. In particular there are finitely many isomorphism classes and $\sum_\rho d_\rho^2=N$.

**Proof.** Use Maschke's theorem to split $\mathbb C[G]$ into a finite direct sum of irreducible submodules. For an irreducible $V_\rho$ and any finite-dimensional representation $W$ with action $\sigma$, consider the operator on $\operatorname{Hom}_{\mathbb C}(V_\rho,W)$
$$
P(T)=\frac1N\sum_{k\in G}\sigma(k)T\rho(k^{-1}).
$$
For each $h\in G$, applying $T\mapsto\sigma(h)T\rho(h^{-1})$ to $P(T)$ changes the summation variable from $k$ to $hk$. Hence $P(T)$ is equivariant. An equivariant $T$ is fixed by each term, so $P$ is a projection onto $\operatorname{Hom}_G(V_\rho,W)$. Its trace is the dimension of its image.

In matrix coordinates, the coefficient of the elementary map with a single $1$ at $(i,j)$ in its own image under $T\mapsto ATB$ is $A_{ii}B_{jj}$. Summing over $i,j$ gives trace $\operatorname{tr}(A)\operatorname{tr}(B)$ on the Hom space. Thus
$$
\dim_{\mathbb C}\operatorname{Hom}_G(V_\rho,W)
=\frac1N\sum_{k\in G}\chi_W(k)\chi_\rho(k^{-1}).
$$
This is the normalized pairing used in the mother chapter. For the regular module, Schur's lemma computes the left side from its direct-sum decomposition. A nonzero map between irreducibles is an isomorphism, and an endomorphism of a complex irreducible is scalar by considering the kernel after subtracting an eigenvalue. Each copy of $V_\rho$ therefore contributes one dimension and each other summand contributes zero.

Now $L_k$ permutes the regular basis with no fixed element unless $k=1$. Its trace is zero for $k\ne 1$ and $N$ at $1$. The average is consequently $\chi_\rho(1)=d_\rho$. Every irreducible has positive multiplicity and must appear in the finite decomposition. Taking dimensions gives $N=\sum_\rho d_\rho d_\rho$. $\square$

## Frobenius's group determinant identity

**Theorem.** For every finite group $G$, in the polynomial ring $R$,
$$
\boxed{\displaystyle
\Theta_G=\prod_{\rho\in\operatorname{Irr}_{\mathbb C}(G)}
\det\!\left(\sum_{g\in G}X_g\rho(g)\right)^{d_\rho}.}
$$

**Proof.** In the complex regular space choose an ordered basis made by concatenating bases of its irreducible summands. On each summand isomorphic to $V_\rho$, transport the chosen basis of $V_\rho$ by an intertwining isomorphism. Let $S$ be the constant complex matrix whose columns are these new basis vectors in the original group basis. For each $k$ we have
$$
S^{-1}L_kS=\bigoplus_\rho\bigoplus_{j=1}^{d_\rho}\rho(k).
$$
Here $L_k$ on the left denotes its original matrix, and the same $S$ works for every $k$ because each summand is invariant under the entire group.

The inclusion $\mathbb C\to R$ applied to the entries preserves matrix multiplication and identities. In particular $S$ and $S^{-1}$ still multiply to the identity both ways, and the transported basis is a basis of $R[G]$. Multiplying the identities by $X_k$ and summing inside the matrix ring over $R$ gives
$$
S^{-1}M_G(X)S=\bigoplus_\rho\bigoplus_{j=1}^{d_\rho}B_\rho(X).
$$
By multiplicativity over the commutative ring $R$, $\det S^{-1}\det S=1$, so the determinant of the left side is $\Theta_G$. In the Leibniz expansion of the right side, a term can be nonzero only if its permutation preserves each block. Such a permutation is the product of its block permutations and has the product of their signs. Its contribution sums to the product of the block determinants, including all $d_\rho$ copies. This proves the identity before any specialization. Each block determinant is homogeneous of degree $d_\rho$ and has coefficient $1$ on $X_1^{d_\rho}$, as seen by setting the other variables to zero. Thus the total degree is $\sum_\rho d_\rho^2=N$. $\square$

## Dedekind's factors and convolution inverses

If $G$ is abelian, every $\rho(g)$ commutes with the entire image and hence acts by a scalar by Schur's lemma. Any line is then invariant, so every irreducible is one-dimensional. The classes are the homomorphisms $\chi:G\to\mathbb C^\times$, each of which defines an irreducible line, and
$$
\Theta_G=\prod_{\chi:G\to\mathbb C^\times}\left(\sum_g X_g\chi(g)\right).
$$
There are $N$ factors by the dimension identity. They are distinct even up to nonzero scalar because each has $X_1$ coefficient $1$, and different homomorphisms differ on at least one coefficient.

For complex coefficients $u_g$ the determinant specializes to $\det L_u$. If $u$ has a convolution inverse then $L_u$ is invertible. Conversely, if $L_u$ is invertible, choose $v=L_u^{-1}([1])$. We have $u*v=[1]$, so $L_u L_v=I$ and hence $L_v L_u=I$. Applying the last equation to $[1]$ gives $v*u=[1]$. Therefore
$$
u\in\mathbb C[G]^\times
\quad\Longleftrightarrow\quad
\det B_\rho(u)\ne 0\text{ for every }\rho.
$$
For abelian $G$ this is exactly nonvanishing of every scalar Fourier coefficient $\sum_g u_g\chi(g)$. For arbitrary $G$ the block formula of [§13.4.43](13-complex-group-algebra-and-matrix-fourier.md#the-decomposition-and-its-inverse) identifies the inverse with the tuple of inverses $B_\rho(u)^{-1}$. The scalar sum $\sum_g u_g\chi_\rho(g)$ measures the trace of a block and in higher dimension a trace does not decide invertibility.

## Hand calculation for the cyclic group of order three

Let $\omega$ be a primitive cube root of unity. For $j=0,1,2$ the character sending $t$ to $\omega^j$ has eigenvector $(1,\omega^{-j},\omega^{-2j})^{\mathsf T}$ in the group basis. Indeed, left translation by $t$ multiplies this vector by $\omega^j$. Thus the three factors are
$$
a+b+c,\qquad a+\omega b+\omega^2c,\qquad a+\omega^2 b+\omega c.
$$
The last two multiply to $a^2+b^2+c^2-ab-ac-bc$, using $\omega^3=1$ and $\omega+\omega^2=-1$. Multiplying by the first gives
$$
\Theta_{C_3}=a^3+b^3+c^3-3abc.
$$
In the displayed matrix the three even permutation terms are $a^3,b^3,c^3$, while the three odd terms are all $abc$.

## Hand calculation for the symmetric group on three letters

Use $r=(123)$, $s=(23)$ and compose from right to left. Index the coefficients by $(1,r,r^2,s,rs,r^2s)$ in that order and call them $(a,b,c,d,e,f)$. In the usual permutation space with coordinate vectors $e_1,e_2,e_3$, take the basis $(e_1-e_2,e_2-e_3)$ of the sum-zero plane. Acting on its two vectors gives the matrices
$$
R_0=\rho(r)=\begin{pmatrix}0&-1\\1&-1\end{pmatrix},
\qquad
S_0=\rho(s)=\begin{pmatrix}1&0\\1&-1\end{pmatrix}.
$$
The eigenvalues of $R_0$ are $\omega,\omega^2$. The relation $S_0 R_0 S_0=R_0^{-1}$ exchanges the two eigenlines, so neither is invariant under both generators. This gives the irreducible standard plane. Together with the trivial and sign representations its dimensions exhaust $1^2+1^2+2^2=6$.

The trivial and sign factors are $T=a+b+c+d+e+f$ and $E=a+b+c-d-e-f$. The standard block is
$$
\begin{aligned}
B&=aI+bR_0+cR_0^2+dS_0+eR_0S_0+fR_0^2S_0\\
 &=\begin{pmatrix}
 a-c+d-e & -b+c+e-f\\
 b-c+d-f & a-b-d+e
 \end{pmatrix}.
\end{aligned}
$$
Multiplying its diagonal entries and subtracting the other product gives
$$
D=a^2+b^2+c^2-ab-ac-bc-d^2-e^2-f^2+de+df+ef.
$$
Hence $\Theta_{S_3}=TE D^2$. The standard block occurs twice and contributes degree four, giving total degree $1+1+2\cdot 2=6$.

For an original-coefficient counterexample take $u=[1]+[r]+[r^2]$. Its trivial and sign values are both $3$. The nonzero element $[1]-[r]$ is killed by left convolution by $u$, since $r^3=1$. Equivalently, $I+R_0+R_0^2=0$. Even all the block traces together can agree for elements of different invertibility. Add $[s]-[rs]$ to $u$. The trivial and sign values stay $3$, and the standard trace stays zero. The new standard block is $S_0-R_0S_0=\begin{pmatrix}2&-1\\1&-2\end{pmatrix}$ with determinant $-3$, so the new element is invertible.

## Remarks

**The trivial group.** There is one basis element and one character of degree one. The matrix, block and determinant give the single factor $X_1$. The specialized inverse is $u_1^{-1}[1]$ when $u_1\ne0$.

**When the characteristic divides the order.** The left multiplication matrix and the determinant criterion for invertibility still make sense over any field. Over a field $k$ of characteristic $p$ dividing $N$, the augmentation $k[G]\to k$ cannot split as a map of $G$-modules. A section would send $1$ to a left-invariant element with augmentation $1$. Invariant coefficients are constant by transitivity, so every such element is a multiple of $\sum_g[g]$ and has augmentation zero. The regular representation is therefore not semisimple. For $C_p=\langle t\rangle$, $[t]-[1]$ is nonzero and has $p$-th power zero. The left translation matrix of $t$ satisfies $(L_t-I)^p=0$ and $L_t\ne I$, so the cyclic shift itself shows the failure of a basis of irreducible blocks. The regular-character pairing above also requires division by $N$. [Modular example and source](13-complex-group-algebra-and-matrix-fourier.md#remarks)

**Where Chapter 13 uses the average.** The [virtual-character argument of §13.4.11](13-greens-theorem-and-the-literature-layer.md#13411-why-virtual-characters-have-integral-coefficients) gives the regular character rows for the two examples. The actual archived call to the Hom pairing in `CharDec.ip_char_nat` makes the coefficients natural numbers in `char_decomp`. The [generic-constituent proof of Lemma 13.14](13-greens-theorem-and-the-literature-layer.md#1348-why-the-cuspidal-count-exhausts-greens-list) consumes the resulting list to find an irreducible constituent with nonzero Whittaker value. In [§13.4.15](13-greens-theorem-and-the-literature-layer.md#13415-central-idempotent-orthogonality-zidemorthogonal_holds-and-the-representation-level-bridge-to-pmgreencuspidal), equal characters give equal central idempotents, and their orthogonality and action force the Green label uniqueness conclusion. The determinant computation is a separate classical application of finite character theory. [Pinned sources and consumers](../sources/SOURCES.md#ch13-group-determinant-sources)

**Historical scope.** Dedekind displayed the transpose of the array used here and gave the abelian linear factors in his letter of 25 March 1896. Frobenius used the row-times-inverse-column array in his 1896 memoir and proved that each prime factor occurs to the power of its degree. The argument here gives the modern representation-indexed product directly from the regular action. [Original texts and reading record](../sources/SOURCES.md#ch13-group-determinant-sources)
