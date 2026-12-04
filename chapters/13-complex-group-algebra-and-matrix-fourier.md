# 13.4.43 The complex group algebra and matrix Fourier inversion

**[Expository]** This section proves the finite-group decomposition in the coordinates of a chosen complete list of simple complex representations. It uses the faithfulness and central projector results of [§13.4.15](13-greens-theorem-and-the-literature-layer.md#13415-central-idempotent-orthogonality-zidemorthogonal_holds-and-the-representation-level-bridge-to-pmgreencuspidal). The classical source for matrix coefficient orthogonality and inversion is Serre, §§2.2 and 6.2. [Source register](../sources/SOURCES.md#ch13-matrix-fourier-sources)

## Motivation

The central projector $p_i$ acts as the identity on the simple module $V_i$ and as zero on every other simple module. This lets us select a whole block. To describe multiplication in the group algebra, we also want to select a single entry inside a block. For example, can a linear combination of group elements carry the second basis vector of $V_i$ to the first, kill the other basis vectors, and act by zero on every other simple module? The corresponding coefficient function will involve a matrix entry of $\rho_i(g^{-1})$ where the central projector uses the trace.

## Example to keep in mind

Use Example 13.55's identification $\mathrm{GL}_2(\mathbb F_2)\cong S_3$ by permuting the three nonzero vectors. In the usual permutation model over $\mathbb C$, the standard module is the sum-zero plane. The trivial and sign representations both send the difference of the two three-cycles to zero. On the standard plane that difference is a nonzero skew-symmetric operator in a real orthonormal basis. A difference of two transpositions gives a symmetric operator. The calculation below combines these to isolate a single off-diagonal entry.

## Definitions and conventions

Let $G$ be finite, let $N=|G|$, and write $[g]$ for the basis element of $A=\mathbb C[G]$ corresponding to $g\in G$. For $a=\sum_g a_g[g]$ and $b=\sum_h b_h[h]$ we use $[g][h]=[gh]$. Consequently
$$
(ab)_x=(a*b)_x=\sum_{g\in G}a_g b_{g^{-1}x}.
$$
Take one representative $\rho_i:G\to\mathrm{GL}(V_i)$ of each isomorphism class of irreducible complex representations, and put $d_i=\dim V_i$. The list is finite by the existing Maschke result: each simple $A$-module is a quotient of the left regular module via $a\mapsto av$ for any nonzero $v$ in it. The regular module is a finite direct sum of simples. The quotient map is nonzero on at least one summand, and its restriction to that summand is an isomorphism.

Choose on each $V_i$ a positive definite Hermitian inner product, conjugate-linear in its first argument, and average it as $\langle v,w\rangle_i=N^{-1}\sum_g\langle\rho_i(g)v,\rho_i(g)w\rangle_0$. Right translation of the summation variable makes it invariant. Fix an ordered orthonormal basis $(v_{i,1},\dots,v_{i,d_i})$ for this product. Write $R_i(g)$ for the matrix of $\rho_i(g)$ acting on columns, so
$$
R_i(g)_{ab}=\langle v_{i,a},\rho_i(g)v_{i,b}\rangle_i,\qquad
R_i(g^{-1})_{ba}=\overline{R_i(g)_{ab}}.
$$
Define $\widehat a_i=\sum_g a_g\rho_i(g)$ and $\Phi(a)=(\widehat a_i)_i$. In matrix coordinates we write $\widehat a_i$ also for its matrix. Linearity, $\rho_i(1)=1$, and $\rho_i(gh)=\rho_i(g)\rho_i(h)$ show that $\Phi$ is a unital algebra map. In particular,
$$
\widehat{ab}_i=\sum_{g,h}a_gb_h\rho_i(gh)=\widehat a_i\widehat b_i
$$
in the displayed order. The forward transform uses $g$. Using $g^{-1}$ there with the same coefficient and multiplication conventions reverses the order of the factors.

## Lemma on a prescribed matrix entry

Write $E_{ab}$ for the matrix unit that sends the $b$-th basis vector to the $a$-th and kills all other basis vectors. For fixed $i,a,b$, define
$$
u_{i,ab}=\frac{d_i}{N}\sum_{g\in G} R_i(g^{-1})_{ba}[g].
$$
Then $\Phi(u_{i,ab})$ has $E_{ab}$ in block $i$ and zero in the other blocks.

**Proof.** Use the finite Schur orthogonality relation in its entry form (Serre, §2.2, Corollaries 2–3). For the indices of the two given bases it reads
$$
\frac{1}{N}\sum_g R_j(g)_{cd}R_i(g^{-1})_{ba}
=
\begin{cases}
d_i^{-1}\delta_{ca}\delta_{db}, & j=i,\\
0, & j\ne i.
\end{cases}
$$
For the index placement, use the Schur average $N^{-1}\sum_g\rho_j(g)T\rho_i(g^{-1})$ with $T$ sending $v_{i,b}$ to $v_{j,d}$ and killing the other basis vectors. The average is zero between inequivalent simples and $\operatorname{tr}(T)I/d_i$ in the same model. Its $(c,a)$ entry is the displayed sum, and $\operatorname{tr}(T)=\delta_{db}$ in block $i$. This gives the displayed deltas. Multiplying by $d_i$ proves the claim. $\square$

## The decomposition and its inverse

The algebra map $\Phi$ gives the Artin–Wedderburn isomorphism
$$
\mathbb C[G]\ \cong\ \prod_i\operatorname{End}_{\mathbb C}(V_i).
$$
Choosing bases identifies the factors with $M_{d_i}(\mathbb C)$. Its inverse $\Psi$ is given on a tuple of endomorphisms $B=(B_i)_i$ by
$$
\Psi(B)_g = \frac{1}{N}\sum_i d_i\,\operatorname{tr}\!\bigl(\rho_i(g^{-1}) B_i\bigr).
$$

**Proof.** For injectivity use Lemma 13.59 of the mother chapter. Equality on the chosen models transports to equality on any simple module by conjugating with an intertwining isomorphism. Thus $\Phi(x)=\Phi(y)$ implies $x=y$ by the established $\mathrm{eq\_of\_act}$ assertion.

In matrix coordinates, the lemma realizes every matrix unit in every block, so for any tuple $B$ put $\Psi(B)=\sum_{i,a,b}(B_i)_{ab}u_{i,ab}$. Applying $\Phi$ entry by entry gives $\Phi(\Psi(B))=B$. In the other direction, $\Phi(\Psi(\Phi(x)))=\Phi(x)$, and injectivity gives $\Psi(\Phi(x))=x$. The dimension identity follows later.

For multiplication, let $i\ne j$. The two image matrix units have disjoint blocks, so $\Phi(u_{i,ab}u_{j,cd})=0$ and hence $u_{i,ab}u_{j,cd}=0$. Within block $i$, the image product is $\delta_{bc}E_{ad}$ in that block and zero elsewhere. Injectivity gives $u_{i,ab}u_{i,cd}=\delta_{bc}u_{i,ad}$. Thus the preimages multiply as matrix units in $A$ itself.

Finally the coefficient of $[g]$ in $\Psi(B)$ is $N^{-1}\sum_i d_i\sum_{a,b}(B_i)_{ab}R_i(g^{-1})_{ba}$. This is the displayed trace, since the trace of $R_i(g^{-1})B_i$ sums its diagonal entries over $b$. Cyclicity also gives $\operatorname{tr}(B_i\rho_i(g^{-1}))$. The entry $ba$ in the coefficient of $u_{i,ab}$ is essential. Indeed, reversing it gives $u_{i,ba}$. Conjugation here applies to a representation coefficient in a unitary basis, so the inverse is complex-linear in $B$. $\square$

The trace pairs endomorphisms intrinsically. If the coordinate change in $V_i$ is $S_i$, the matrices of both $B_i$ and $\rho_i(g^{-1})$ change by $X\mapsto S_i^{-1}XS_i$, preserving the trace. Individual matrix units depend on the basis. The inverse-entry formula also works in arbitrary bases by the bilinear Schur identity, while replacement by a conjugated forward entry uses an orthonormal basis for an invariant Hermitian form.

Taking dimensions after the isomorphism gives $\sum_i d_i^2=N$. For an arbitrary function $a:G\to\mathbb C$, read its values as coefficients. The two inverse identities now state the full matrix Fourier inversion formula
$$
a_g=\frac{1}{N}\sum_i d_i\,\operatorname{tr}\!\bigl(\rho_i(g^{-1})\widehat a_i\bigr),
\qquad
\widehat{a*b}_i=\widehat a_i\,\widehat b_i.
$$
In particular every tuple of matrices occurs. A shorter list of pairwise inequivalent representations still gives a surjection onto its selected blocks by the same matrix units. Each omitted block contributes a nonzero kernel summand, so full inversion requires the complete list.

## Worked example with all three blocks of $\mathbb C[S_3]$

Compose permutations right to left, and write $r=(123)$, $s=(23)$, so that $srs=r^{-1}$. For brevity, suppress brackets around group basis elements. Take the trivial and sign characters and the standard representation on $x_1+x_2+x_3=0$ with ordered orthonormal basis
$$
v_1=\frac{(2,-1,-1)}{\sqrt6},\qquad
v_2=\frac{(0,1,-1)}{\sqrt2}.
$$
The permutation acts by sending coordinate basis vector $e_j$ to $e_{g(j)}$. Put $h=1/2$ and $k=\sqrt{3}/2$. On this plane $r$ acts by $R$ and $s$ by $S$ as given below. The eigenvalues of $R$ are the two distinct primitive cube roots, and $SRS=R^{-1}$ implies that $S$ swaps the two eigenlines. Hence the plane is irreducible. The trivial and sign characters are distinct, and $1^2+1^2+2^2=6$ accounts for the whole dimension identity already proved for a complete list.

| $g$ | Trivial | Sign | Standard matrix $M_g$ | Coefficient of $u_{12}$ |
|---|---:|---:|---|---:|
| $1$ | $1$ | $1$ | $I$ | $0$ |
| $r$ | $1$ | $1$ | $R=\begin{pmatrix}-h&-k\\k&-h\end{pmatrix}$ | $-k/3$ |
| $r^2$ | $1$ | $1$ | $R^2=\begin{pmatrix}-h&k\\-k&-h\end{pmatrix}$ | $k/3$ |
| $s$ | $1$ | $-1$ | $S=\begin{pmatrix}1&0\\0&-1\end{pmatrix}$ | $0$ |
| $rs$ | $1$ | $-1$ | $RS=\begin{pmatrix}-h&k\\k&h\end{pmatrix}$ | $k/3$ |
| $r^2s$ | $1$ | $-1$ | $R^2S=\begin{pmatrix}-h&-k\\-k&h\end{pmatrix}$ | $-k/3$ |

For $a=a_1\,1+a_r r+a_{r^2}r^2+a_s s+a_{rs}rs+a_{r^2s}r^2s$ the full image is
$$
\Phi(a)=\left(
 a_1+a_r+a_{r^2}+a_s+a_{rs}+a_{r^2s},\
 a_1+a_r+a_{r^2}-a_s-a_{rs}-a_{r^2s},\
 a_1 I+a_r R+a_{r^2}R^2+a_s S+a_{rs}RS+a_{r^2s}R^2S
 \right).
$$
The inverse on a tuple $(t,\epsilon,B)$ gives the coefficient at $g$ as
$$
\frac{t+\operatorname{sgn}(g)\epsilon}{6}+\frac{1}{3}\operatorname{tr}(M_g^{\mathsf T}B).
$$
All six matrices are real orthogonal. For $B=E_{12}$ the trace is $(M_g)_{12}$, giving the last column. To check the result by forward multiplication, the two scalar blocks vanish because the coefficients separately sum to zero on the even and odd permutations. The standard block is $\frac{k}{3}(R^2-R+RS-R^2S)$. Here
$$
R^2-R=\begin{pmatrix}0&2k\\-2k&0\end{pmatrix},\qquad
RS-R^2S=\begin{pmatrix}0&2k\\2k&0\end{pmatrix},
$$
so it equals $(4k^2/3)E_{12}=E_{12}$. This element is noncentral because $E_{12}$ fails to commute with $S$.

For a second calculation let $a=1+2r+s$ and $b=1+s$. The table gives
$$
\Phi(a)=\left(4,2,\begin{pmatrix}1&-2k\\2k&-1\end{pmatrix}\right),\qquad
\Phi(b)=\left(2,0,\begin{pmatrix}2&0\\0&0\end{pmatrix}\right).
$$
The off-diagonal entries in $\widehat a$ show that $a$ does not commute with $s$. To recover $a$ from its three blocks, the six traces $\operatorname{tr}(M_g^{\mathsf T}\widehat a)$ in table order are $0,3,-3,2,-1,-1$. Adding the scalar-block contributions gives $(1,2,0,1,0,0)$.

In the group algebra, $s^2=1$ gives $ab=2+2r+2s+2rs$. Its three blocks are
$$
\Phi(ab)=\left(8,0,\begin{pmatrix}2&0\\4k&0\end{pmatrix}\right).
$$
Indeed $2(I+R+S+RS)$ is the displayed matrix, which also comes from multiplying $\widehat a\,\widehat b$. Reversing the convolution gives $ba=2+2r+2s+2r^2s$ by $sr=r^2s$. The distinct products track the order convention in the transform.

## Remarks

**The center.** The sum $\sum_a u_{i,aa}$ is precisely the already established $p_i$. Its coefficient at $g$ is $d_i\chi_i(g^{-1})/N$. It represents the identity in one block. Examples 13.55–13.56 work out these central projectors for $\mathrm{GL}_2(\mathbb F_2)$ and $\mathrm{GL}_2(\mathbb F_3)$. The six-entry calculation above resolves one of those blocks beyond its central projector.

**Characteristic dividing the group order.** In $\mathbb F_p[C_p]$ with $C_p=\langle t\rangle$, the central element $t-1$ is nonzero and $(t-1)^p=t^p-1=0$. Its $(p-1)$-st power has leading coefficient one in the basis $1,t,\ldots,t^{p-1}$, so the nilpotence index is exactly $p$. The commutative algebra is $\mathbb F_p[X]/(X^p)$ by $X\mapsto t-1$, and every simple module kills $X$ because the kernel of the central nilpotent operator is a nonzero submodule. Thus even joint faithfulness on simples can fail. More generally, when $p$ divides $|G|$ the augmentation onto the trivial module over a field of characteristic $p$ has no module section. A section would send $1$ to a left-invariant element of augmentation one. The invariants are multiples of $\sum_g[g]$, by transitivity of left translation on the basis, and this sum has augmentation $|G|=0$ in the field. The proof over $\mathbb C$ uses both faithfulness and division by $|G|$.

**The Green consumer.** In the archive, $\mathrm{sepIrr}$ and $\mathrm{eq\_of\_act}$ give the injective comparison that supplies the central-idempotent laws. The actual call in $\mathrm{iso\_of\_label}$ uses orthogonality for hypothetically nonisomorphic simples. Equal labels give equal characters by elliptic determination, hence equal central idempotents. Orthogonality and idempotence then force their common value to be zero, contradicting its identity action. The argument only uses the injective comparison through these central laws. The matrix-unit preimages and Fourier inverse are classical textbook additions. The Green dependency and its reading level remain as recorded in §13.4.15. [Pinned declarations and consumers](../sources/SOURCES.md#ch13-matrix-fourier-sources)
