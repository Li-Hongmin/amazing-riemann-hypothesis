# Schur–Weyl duality: two commuting actions on tensor powers

**[Expository]** A classical hand proof over $\mathbb C$. The archive readings in the final section concern the declarations identified there. [Chapter 13](13-greens-theorem-and-the-literature-layer.md#schurweyl-duality) · [Declaration and source map](../sources/schur-weyl-source-map.md)

## Motivation and a first example

On a tensor power we can change coordinates in every slot at once, or rearrange the slots. Each operation respects the other. How many linear operators commute with every simultaneous change of coordinates? On $V\otimes V$ there are the identity $I$ and the flip $F$. When $\dim V=2$, the flip has a three-dimensional $+1$ eigenspace and a one-dimensional $-1$ eigenspace. If the diagonal action fills the endomorphism algebras of these two spaces independently, any operator commuting with it must act by one scalar on each. The two scalars can be prescribed using $I$ and $F$. Schur–Weyl duality proves the corresponding statement in every degree, pairing each permutation type with one irreducible change-of-coordinates type.

## Definitions and conventions

Write $n=\dim V$, $T=V^{\otimes d}$, and $S_d$ for the permutations of $\{1,\ldots,d\}$. Products of operators and of permutations apply the right factor first. The two left actions on pure tensors are
$$
 D(g)(v_1\otimes\cdots\otimes v_d)=gv_1\otimes\cdots\otimes gv_d,\qquad
 P(\sigma)(v_1\otimes\cdots\otimes v_d)=v_{\sigma^{-1}(1)}\otimes\cdots\otimes v_{\sigma^{-1}(d)}.
$$
The formulas are multilinear and so define linear maps on $T$. Applying $P(\sigma)P(\tau)$ gives the old index $\tau^{-1}\sigma^{-1}(i)=(\sigma\tau)^{-1}(i)$ in slot $i$. Applying $D(g)D(h)$ gives $ghv_i$ in slot $i$. The two operations commute on each pure tensor since either order gives $gv_{\sigma^{-1}(i)}$ in slot $i$. Pure tensors span, and inverse group elements give inverse operators.

Let $R=\mathbb C[S_d]$, with $[\sigma][\tau]=[\sigma\tau]$. Extend $P$ complex-linearly to $R$. Define the two unital image algebras
$$
 A=P(R),\qquad B=\operatorname{span}_{\mathbb C}\{D(g):g\in GL(V)\}.
$$
The span defining $B$ is already an algebra, since it contains the identity and the product of two spanning operators is another one. For an algebra $C$ acting on $T$, put $C'=\operatorname{End}_C(T)\subseteq\operatorname{End}_{\mathbb C}(T)$. Commuting with a group image is equivalent to commuting with its linear span. We use $T=\mathbb C$ in degree zero, with both actions trivial and $S_0=\{1\}$. The empty tensor has value $1$. For $n=0$ and $d>0$, $T=0$, both images and both commutants are the zero algebra in $\operatorname{End}(0)$, and the permutation algebra map has kernel $R$.

For $n>0$ and $d>0$, the kernel of the **group** action $D$ consists of $\zeta I_V$ with $\zeta^d=1$. Indeed, $(gv)^{\otimes d}=v^{\otimes d}$ for $v\ne0$ forces $gv$ to lie on the line of $v$, by applying the tensor power of a functional separating the two lines. A linear map fixing every line is scalar, as one sees on basis vectors and each sum of two distinct basis vectors. The scalar must be a $d$th root of unity, which also suffices. For $n\ge2$ and $d>0$, the permutation **group** action is faithful because a word with one marked basis letter detects where the slot of that letter is sent. For $n\le1$ the permutation group acts trivially. The kernel of the linearized permutation action is a two-sided ideal. We compute it below.

## Lemma 1. The commutants of a semisimple action

Let $R_0$ be a finite-dimensional semisimple unital complex algebra and $E$ a finite-dimensional unital left module. Let $U_i$ run over the pairwise nonisomorphic simple left modules up to isomorphism and put $M_i=\operatorname{Hom}_{R_0}(U_i,E)$. Evaluation induces an isomorphism
$$
 \bigoplus_{i:\,M_i\ne0} M_i\otimes U_i \longrightarrow E,\qquad f\otimes u\longmapsto f(u).
$$
If $A_0$ is the image of $R_0$ in $\operatorname{End}(E)$, then in these coordinates, with $i$ ranging over the occurring types,
$$
 A_0=\prod_i(I_{M_i}\otimes\operatorname{End}(U_i)),\qquad
 A_0'=\prod_i(\operatorname{End}(M_i)\otimes I_{U_i}),\qquad A_0''=A_0 .
$$

**Proof.** Semisimplicity gives a finite simple decomposition of the left regular module. Each simple module is a quotient of the regular module via $a\mapsto au$ for a nonzero $u$, so every simple occurs there. Nonzero maps between simples are isomorphisms by their kernels and images, and $\operatorname{End}_{R_0}(U_i)=\mathbb C I$ by scalar Schur. If the regular module contains $r_i$ copies of $U_i$, then $\dim\operatorname{Hom}_{R_0}(R_0,U_i)=r_i$ by taking the Hom from each summand. Evaluation at $1$ identifies that Hom with $U_i$. Hence $r_i=\dim U_i$. The natural action map $R_0\to\prod_i\operatorname{End}(U_i)$ is injective because an element acting as zero on all simples kills every summand of the regular module and in particular kills $1$. Both sides have dimension $\sum_i(\dim U_i)^2$, so the map is onto. This supplies independent matrix blocks even when the action on $E$ has a kernel.

The finite-dimensional module $E$ is a quotient of a finite sum of regular modules, by sending the copies of $1$ to a spanning set of $E$. The images of the simple summands are simple or zero. Their sum is direct after deleting redundant terms: at each addition a simple submodule either intersects the preceding sum in zero or lies inside it. With any resulting decomposition of $E$, the inclusions of the copies of $U_i$ form a basis of $M_i$ by Schur. Evaluation sends their tensors with $u$ onto the corresponding copies of $u$. This proves the isomorphism and the displayed description of $A_0$. The kernel of $R_0\to A_0$ is exactly the product of the unused matrix blocks.

An operator commuting with $A_0$ is $R_0$-linear. The maps between different simple types vanish, and within a type its entries between copies of $U_i$ are scalars. This gives $A_0'$ with every endomorphism of each $M_i$ allowed independently. To centralize $A_0'$, first commute with its projections onto each whole type, so the operator is block diagonal across types. Within $M_i\otimes U_i$, the diagonal matrix units of $\operatorname{End}(M_i)$ make its entries off the $M_i$ diagonal vanish. The off-diagonal units make all the remaining entries, which are endomorphisms of $U_i$, equal. This gives $A_0''=A_0$. For $E=0$ all displayed actions take place in the zero algebra. $\square$

In finite-group applications the regular module is semisimple by Maschke. The matrix-block description uses the same scalar Schur input as the matrix-density companion. [Finite-group background](13-complex-group-algebra-and-matrix-fourier.md#definitions-and-conventions) · [Scalar Schur and density](13-irreducibility-and-matrix-density.md#schurs-lemma-and-the-orbit-of-a-tuple)

## Lemma 2. Tensor powers span the permutation commutant

For $n,d>0$, the natural map
$$
 \operatorname{End}(V)^{\otimes d}\longrightarrow\operatorname{End}(T),\qquad
 X_1\otimes\cdots\otimes X_d\longmapsto
 \bigl(v_1\otimes\cdots\otimes v_d\mapsto X_1v_1\otimes\cdots\otimes X_dv_d\bigr)
$$
is an algebra isomorphism. Under it, conjugation by $P(\sigma)$ permutes the operator factors by the same inverse-index formula. Thus $A'$ corresponds to the subspace of slot-invariant tensors in $\operatorname{End}(V)^{\otimes d}$, and $A'=B$.

**Proof.** Choose matrix units of $\operatorname{End}(V)$ in a basis $(e_i)$. The tensor of the $d$ units $E_{a_i b_i}$ is the single matrix unit with row word $a$ and column word $b$ on $T$. These form a basis, and multiplication is slotwise by applying both sides to a pure tensor. In the conjugation formula $P(\sigma)^{-1}$ first puts $v_{\sigma(i)}$ into slot $i$, $X_i$ then acts in that slot, and $P(\sigma)$ places the result in slot $\sigma(i)$. The operator arriving in slot $j$ is $X_{\sigma^{-1}(j)}$. As all permutations are invertible, the commutant consists exactly of the fixed tensors for this action on operators.

For any complex vector space $U$ with a finite basis, the fixed tensors of $U^{\otimes d}$ under slot permutations are spanned by sums of basis words over individual orbits. The coefficients of an invariant tensor are constant on each orbit, which proves the spanning assertion. Each orbit sum is, up to a nonzero integer factor, a full symmetrization of one word $u_1\otimes\cdots\otimes u_d$. The following polarization identity includes repeated letters:
$$
 \sum_{J\subseteq\{1,\ldots,d\}}(-1)^{d-|J|}
     \Bigl(\sum_{j\in J}u_j\Bigr)^{\otimes d}
   =\sum_{\sigma\in S_d}u_{\sigma(1)}\otimes\cdots\otimes u_{\sigma(d)} .
$$
On expansion, a sequence of indices survives only if every index occurs. Indeed, the signed sum over $J$ containing its image cancels in pairs if an index is missing. A sequence of length $d$ containing all $d$ indices uses each once. For a basis word the right side is the orbit sum multiplied by the size of its stabilizer, which is invertible over $\mathbb C$. With $U=\operatorname{End}(V)$ this proves that $A'$ is spanned by $X^{\otimes d}$ for arbitrary endomorphisms $X$.

For any $X$, the polynomial $t\mapsto (X+tI_V)^{\otimes d}$ has degree at most $d$. The determinant of $X+tI_V$ is monic of degree $n$. Choose $d+1$ distinct complex numbers outside its root set. At these numbers the values of the operator polynomial belong to $B$. Lagrange interpolation evaluated at $t=0$ writes $X^{\otimes d}$ as a linear combination of those values. Thus $A'\subseteq B$, and commutation of the original actions gives the opposite inclusion. $\square$

**Theorem (Schur–Weyl duality).** The two image algebras are each other's commutant in $\operatorname{End}(T)$. In positive dimension and degree apply Lemma 1 to $R=\mathbb C[S_d]$ and $E=T$. Maschke applies since $|S_d|=d!$ is nonzero in $\mathbb C$. Lemma 2 identifies $A'$ with $B$, so $B'=A''=A$. Degree zero has $A=B=\mathbb C I_T$, and the zero space case was checked above. Both image algebras are products of full matrix algebras on the occurring types. In particular an average onto the invariant subspace of $T$ only gives the projector for the trivial permutation type. The equalities of commutants describe every endomorphism commuting with either action.

## Partitions on the same tensor power

A partition $\lambda\vdash d$ is a weakly decreasing list of positive row lengths summing to $d$. Its length $\ell(\lambda)$ is its number of rows. Fill the diagram with slot numbers from left to right, top to bottom. Let $R_\lambda$ and $C_\lambda$ be the subgroups preserving each row and each column, respectively. In $\mathbb C[S_d]$ use
$$
 a_\lambda=\frac{1}{|R_\lambda|}\sum_{r\in R_\lambda}[r],\qquad
 b_\lambda=\frac{1}{|C_\lambda|}\sum_{c\in C_\lambda}\operatorname{sgn}(c)[c],\qquad
 c_\lambda=a_\lambda b_\lambda.
$$
On tensors this convention alternates columns first and then symmetrizes rows. The row and column groups intersect only in the identity, so the identity coefficient of $c_\lambda$ is nonzero. The Specht classification and Young symmetrizer relation [Paper] say that $\mathrm{Sp}_\lambda=R c_\lambda$ is simple, these left ideals give all simple modules without repetitions, and $c_\lambda$ is a nonzero scalar multiple of an idempotent $e_\lambda$. This is the only partition-specific input. [Etingof et al., Theorem 5.12.2, p. 113 and §5.13, pp. 114–116](https://math.mit.edu/~etingof/reprbook.pdf#page=121)

Define the Schur module in this convention by $S_\lambda(V)=\operatorname{Hom}_R(\mathrm{Sp}_\lambda,T)$ with $GL(V)$ acting on the output of the Hom. It can be realized inside the same $T$ as $P(e_\lambda)T=P(c_\lambda)T$. To check this, evaluate a homomorphism $R e_\lambda\to T$ at $e_\lambda$. Its value is fixed by $e_\lambda$. Conversely $z=P(e_\lambda)z$ gives the map $r e_\lambda\mapsto P(r)z$, which is well-defined because $P(r)z=P(r e_\lambda)z$. The two constructions are inverse and commute with $GL(V)$. The operator $P(e_\lambda)$ selects one multiplicity space. The whole $\lambda$-isotypic block has a copy of that space for every basis vector of $\mathrm{Sp}_\lambda$.

**Length criterion.** If $\ell(\lambda)>n$, the first column has more than $n$ slots. On any basis word at least two letters in those slots coincide, and transposing them pairs the summands of $b_\lambda$ with opposite signs. Thus $P(c_\lambda)=0$. If $\ell(\lambda)\le n$, use the word $w$ that puts the letter $e_i$ in every slot of row $i$. In each column the letters are distinct. If $rc$ fixes $w$ for $r\in R_\lambda$ and $c\in C_\lambda$, then $c$ fixes $w$ because $r$ fixes $w$, so $c=1$ by distinctness within columns. Every $r$ contributes positively with $c=1$. Consequently the coefficient of $w$ in $P(c_\lambda)w$ is $1/|C_\lambda|$, and $S_\lambda(V)\ne0$. In degree zero set $\mathrm{Sp}_{\varnothing}=\mathbb C$ and $S_{\varnothing}(V)=\mathbb C$, with both actions trivial.

Combining this criterion with evaluation in Lemma 1 yields the $GL(V)\times S_d$ decomposition
$$
 T\ \simeq\ \bigoplus_{\substack{\lambda\vdash d\\\ell(\lambda)\le n}}
       S_\lambda(V)\otimes\mathrm{Sp}_\lambda .
$$
Each nonzero $S_\lambda(V)$ is simple for $GL(V)$: a stable subspace is stable under its span, which acts on this multiplicity space by the entire endomorphism algebra. Distinct multiplicity spaces are inequivalent as $GL(V)$ modules since a projection from $B$ acts as identity on one and zero on the other. Under the matrix-block isomorphism $R\simeq\prod_{\lambda\vdash d}\operatorname{End}(\mathrm{Sp}_\lambda)$, the kernel of $P:R\to A$ is exactly the summand supported on $\ell(\lambda)>n$. In particular the linearized permutation action is injective precisely when $n\ge d$. The one-row and one-column cases of the construction give the usual symmetric and exterior powers for $\lambda=(d)$ and $\lambda=(1^d)$ when $d>0$: the symmetrizer and antisymmetrizer identify the quotient definitions with their respective images in $T$. Indeed, the symmetric quotient imposes $P(\sigma)t=t$, and the exterior quotient imposes $P(\sigma)t=\operatorname{sgn}(\sigma)t$. The latter presentation follows from the alternating universal property over $\mathbb C$, since a tensor with equal factors in two slots becomes its own negative. Averaging with the corresponding sign kills the defining relations, and on the quotient each weighted summand equals the original class. This gives inverse maps between the quotient and the image of its symmetrizer.

## Two hand calculations in dimension two

Let $(x,y)$ be the ordered basis of $V$. Juxtaposition denotes a tensor word. All matrices act on coordinate columns.

### Degree two

The ordered basis $(xx,xy+yx,yy,xy-yx)$ consists of three symmetric vectors and one alternating vector. Swapping the slots fixes the first three and negates the fourth. Thus the complete list of permutation matrices in this basis is
$$
 P(1)=I_4,\qquad P((12))=\operatorname{diag}(1,1,1,-1).
$$
For $g x=a x+c y$ and $g y=b x+e y$ the last basis vector transforms by $ae-bc=\det g$. The two summands are $\operatorname{Sym}^2 V$ of dimension $3$ paired with the trivial module and $\bigwedge^2 V$ of dimension $1$ paired with the sign module. Both types occur, so the two permutation matrices are linearly independent. Their span has dimension $2$, and the diagonal group span has dimension $3^2+1^2=10$.

### Degree three

Let $q_i$ be the word with $y$ in slot $i$ and $x$ in the other two. Let $r_i$ be the word with $x$ in slot $i$ and $y$ in the other two. Permutations send $q_i$ to $q_{\sigma(i)}$ and $r_i$ to $r_{\sigma(i)}$. The invariant subspace has basis
$$
 xxx,\quad q_1+q_2+q_3,\quad r_1+r_2+r_3,\quad yyy.
$$
The $q$- and $r$-word spaces each split as their sum line and sum-zero plane, since $3$ is invertible. Every word has two equal letters, so its full alternation is zero. In particular the sign summand $(1,1,1)$ is absent.

Use the ordered basis above followed by $(q_1-q_3,q_2-q_3,r_1-r_3,r_2-r_3)$. For every permutation the complete $8$ by $8$ matrix is $\operatorname{diag}(I_4,J_\sigma,J_\sigma)$, where the two columns of $J_\sigma$ represent $q_{\sigma(1)}-q_{\sigma(3)}$ and $q_{\sigma(2)}-q_{\sigma(3)}$. They give all six blocks:
$$
\begin{aligned}
 J_1&=\begin{pmatrix}1&0\\0&1\end{pmatrix},
 &J_{(12)}&=\begin{pmatrix}0&1\\1&0\end{pmatrix},
 &J_{(13)}&=\begin{pmatrix}-1&-1\\0&1\end{pmatrix},\\
 J_{(23)}&=\begin{pmatrix}1&0\\-1&-1\end{pmatrix},
 &J_{(123)}&=\begin{pmatrix}-1&-1\\1&0\end{pmatrix},
 &J_{(132)}&=\begin{pmatrix}0&1\\-1&-1\end{pmatrix}.
\end{aligned}
$$
For example $(123)$ carries $q_1-q_3$ to $q_2-q_1$ and $q_2-q_3$ to $q_3-q_1$. The sum-zero plane is the standard module $\mathrm{Sp}_{(2,1)}$. Directly, an invariant line would carry a one-dimensional character of $S_3$. Transpositions are conjugate and have order two, so the character is trivial or sign. A fixed vector has all three coordinates equal and hence is zero on the plane. A vector negated by $(12)$ and $(23)$ must also be zero there, since the two $-1$ eigenspaces are the distinct lines of coordinate differences.

The multiplicity space for $(3)$ is $\operatorname{Sym}^3V$ of dimension $4$. To see the $GL(V)$ representation on the multiplicity space for $(2,1)$, let $E$ be the sum-zero plane in the permutation module with basis $\epsilon_i$, and set $\omega=x\wedge y$. Define the map $(V\otimes\bigwedge^2 V)\otimes E\to T$ on $E$'s spanning differences by
$$
 (x\otimes\omega)\otimes(\epsilon_i-\epsilon_j)\longmapsto q_i-q_j,
 \qquad
 (y\otimes\omega)\otimes(\epsilon_i-\epsilon_j)\longmapsto -(r_i-r_j).
$$
These rules are linear on the sum-zero coordinates and give an isomorphism onto the four-dimensional mixed block. They commute with $S_3$ by the index rule. For $i\ne j$, put $v$ in the remaining slot and insert $y\otimes x-x\otimes y$ in slots $(i,j)$ when $\omega=x\wedge y$. For $v=x$ this yields the first difference, and for $v=y$ it yields the negative second difference. The insertion is the alternating map on $\bigwedge^2 V$ followed by a slot arrangement, so it also commutes with $GL(V)$. Thus
$$
 V^{\otimes3}\simeq (\operatorname{Sym}^3V\otimes\mathbf 1)
      \ \oplus\ \bigl((V\otimes\det V)\otimes\mathrm{Sp}_{(2,1)}\bigr),
 \qquad 8=4\cdot1+2\cdot2,
$$
where $\det V$ denotes the line $\bigwedge^2 V$. The image algebras have dimensions $1^2+2^2=5$ on the permutation side and $4^2+2^2=20$ on the diagonal side.

The algebra kernel is the one-dimensional sign ideal
$$
 \ker(P)=\mathbb C e_-,\qquad
 e_-=\frac{1}{6}\bigl([1]-[(12)]-[(13)]-[(23)]+[(123)]+[(132)]\bigr).
$$
Here is a direct check without dimensions from the theorem. On the $q$-word space, the entry from slot label $j$ to label $i$ of an operator $\sum_\sigma a_\sigma P(\sigma)$ is the sum of the two coefficients of permutations sending $j$ to $i$. One such permutation is even and one odd. Any fixed even and odd pair agrees on one label because their quotient is a transposition. If the operator is zero, each even coefficient must therefore be the negative of each odd coefficient. Conversely, these alternating coefficients cancel on both three-word orbits and on $xxx,yyy$. Left or right multiplication by $[\sigma]$ sends $e_-$ to $\operatorname{sgn}(\sigma)e_-$, which also identifies the ideal and explains why the group action can still be faithful.

## A characteristic dividing the group order

Let $k$ have characteristic $p>0$ with $p\mid d!$ and take $V=k^d$. The word $e_1\otimes\cdots\otimes e_d$ with distinct letters has a free slot orbit. The span $W$ of its orbit is a copy of the regular module $k[S_d]$ and a direct summand of the word representation, by grouping all other words into their orbits. Put $u=\sum_{\sigma\in S_d}P(\sigma)(e_1\otimes\cdots\otimes e_d)$. It is a nonzero fixed vector. If its line had an invariant complement in $W$, projection would give an invariant functional $\ell:W\to k$ with $\ell(u)=1$. Every word of that orbit has the same value $a$ under $\ell$, so $\ell(u)=d!a=0$. Restricting a projection from the full tensor power to $W$ gives the same contradiction. This proves actual failure of semisimplicity of this slot action. The characteristic-zero decomposition uses the missing complement property as well as nonzero stabilizer sizes in the polarization step.

In the smallest example $p=d=2$, on the orbit $(xy,yx)$ the invariant vector is $xy+yx$ and $(P((12))-I)xy=xy+yx$. The fixed line and the image of the difference operator coincide on that orbit. The eigenspace splitting used in degree two over $\mathbb C$ cannot be carried over to this module.

## Notes on polynomial representations and the book's sources

In a basis of $V$, the row-$a$, column-$b$ entry of $D(g)$ is $\prod_{i=1}^d g_{a_i b_i}$, a homogeneous polynomial of degree $d$. Every degree-$d$ monomial in the entries occurs as some such coefficient by listing the index pair of each factor. A matrix block of the decomposition, in constant linear coordinates, therefore has polynomial matrix entries homogeneous of degree $d$. In fact every finite-dimensional representation $g\mapsto\rho(g)$ with all coefficients homogeneous of degree $d$ factors through $B$: if $\sum_j c_j D(g_j)=0$, then all degree-$d$ monomials sum to zero with these coefficients, so $\sum_j c_j\rho(g_j)=0$. The resulting linear map $B\to\operatorname{End}(\rho)$ respects identity and multiplication on spanning group elements and hence throughout. Each matrix-algebra factor has its standard simple module and all its modules split into copies of it, by the matrix units. Thus the $S_\lambda(V)$ describe the simple homogeneous polynomial representations in this degree. In degree zero the only type is the trivial line.

There is also a fixed-tensor interpretation. Under the map $T\otimes T^\vee\to\operatorname{End}(T)$ sending $v\otimes\phi$ to $w\mapsto\phi(w)v$, the tensor action with the dual action on $T^\vee$ becomes conjugation by $D(g)$. Its fixed tensors are the operators in $B'=A$. For covectors $\phi_i$ and vectors $v_i$, evaluating the operator $P(\sigma)$ gives the pairing $\prod_i\phi_i(v_{\sigma^{-1}(i)})$. These permutation pairings span this equal-degree fixed space, with exactly the group-algebra relations already computed.

### Two formal centralizer arguments [Lean, read]

In the Height branch of A2, `GlobalTheory.SmoothForms.permMat` sends the basis word $K$ to $K\circ\pi$. Thus its parameter $\pi$ corresponds to $P(\pi^{-1})$ in this chapter, and its image has the same span. The entry of `polar n d a b` counts the slots in which the matrix unit $E_{ab}$ can act to turn $K$ into the row word $I$. The proof of `GlobalTheory.SymmTensor.mem_adjoin_polar` forms the same simultaneous word-pair symmetrizations as Lemma 2. It generates them by multiplying by the sum of single-slot operators. In the induction, terms from already occupied slots remain in the preceding stage. Each vacant slot gives the desired symmetrized operator, counted once for each vacant slot. The proof divides by the number of vacant slots and later by $d!$. Its output is membership in the algebra generated by the single-slot sums.

The other Height proof, `GlobalTheory.SmoothForms.bicomm_permMat`, specializes an abstract finite-group calculation. It averages a linear projection onto the group span to get a projection equivariant for left multiplication, up to the factor $|G|$. Viewing a matrix as a tuple of columns, each column-to-column block of that projection commutes with the original group image. If $M$ is in the bicommutant, it commutes with each such block too. Applying the equivariance identity for left multiplication by $M$ to the identity matrix places $|G|M$ in the span. The consumer `central_of_filt` invokes both Height statements on a lifted matrix $M_0$, then sends permutation matrices through `wordMap` into the algebra of Gelfand invariants modulo shorter words.

The `PositivityTheory.KB.BlockInvariants` branch keeps a label set $W$ and uses one matrix block of size $m$ for each label. Its `perm'` first permutes the slots and then restricts the output to one prescribed label word. For singleton $W$ it reduces to $P(\sigma)$ in the convention above. The `sw2` proof extracts the simultaneous row and column orbit sums, as in Lemma 2. Its polynomial calculation selects the coefficient of the product of all the slot variables, which is exactly the coefficient isolated by the inclusion–exclusion formula on homogeneous polynomials of degree $d$. The span there starts with block unitary powers. A finite grid of roots of unity tests each Hermitian spectral diagonal, then a real grid on the Hermitian and skew-Hermitian parts extends the test to all blocks. The proof of `sw1` uses the identity, multiplication and adjoint laws of the labelled permutation span. Its projection uses the trace inner product on matrix space and the same block-of-columns argument for the bicommutant.

The local call `swt_all` passes `sw1` and `sw2` to `fft_of`. There the operator representing an invariant multilinear form already commutes with the block unitary powers. By `sw2` it commutes with every operator commuting with the labelled permutations, so `sw1` puts it in their span. The proof then evaluates that expression and takes its alternating projection. For singleton $W$, the unitary powers commute with the slot permutations, and the full diagonal $GL(V)$ powers lie in the same commutant. In that specialization the two implications give the operator-span equalities of this chapter. The chapter uses the classical Specht construction to obtain the length cutoff and the multiplicity spaces. [Exact declarations and consumers](../sources/schur-weyl-source-map.md#a2-centralizer-proofs)

### From finite characters to ClassFin

**P16 finite-group background.** The common mechanism is the decomposition by simple types and their multiplicities. In A2, `CharDec.ip_char_nat` identifies a character pairing with the dimension of an equivariant Hom, and `CharDec.char_decomp` repeats each irreducible character according to that multiplicity [Lean, read]. The finite-field Green chapter uses this character supply. Here we compute multiplicities for a slot action of $S_d$ and obtain the other action on each Hom space. On the tensor-power side, the multiplicity-space action is a polynomial representation of the complex general linear group. [Green's theorem and the literature layer](13-greens-theorem-and-the-literature-layer.md) · [Source map](../sources/schur-weyl-source-map.md)

**P18 and ClassFin.** A2's `tpow` is the word-indexed matrix just used. Its `act` multiplies **rows** on the right by that matrix. The formula $\ell D(g)=\ell$ is the fixedness of the corresponding covector under the usual left dual action when $D(g)$ is invertible. The proof of `exists_semisimple_rep_tpow` builds a diagonal tensor power by induction from the given stable-complement hypothesis and the Chevalley tensor-product supply. The next theorem transposes the matrix family for the row calculation. The fixed-row proof parts are local archive readings [Lean, read]. The proof of `RatInvTensor.good_homog` consumes the fixed-row lifting theorem, while `RatInvTensor.exists_finite_family` calls the left-translation Reynolds and Hilbert finiteness suppliers and takes a finite union of rational fixed-row families. Its rational descent uses the field-automorphism stability hypothesis on the matrix group. The later stabilizer and closed-orbit proof uses the resulting generation statement under its original hypotheses. [Homogeneous invariants as fixed tensors](09-homogeneous-invariants-as-fixed-tensors.md) · [Hilbert finiteness](13-hilbert-finiteness-of-invariants.md) · [Rational tensor and closed orbit](09-a-rational-tensor-with-a-prescribed-stabilizer.md)

**Column alternation in a separate A2 application.** `YoungTableau.alt_dup` cancels a column alternation on a repeated-letter word by a same-column swap. It is used in `YoungTableau.term`, which controls the alternations on two matched column families in `young_holds`. The latter feeds a K-type argument. The chapter uses the same repeated-letter mechanism in its length proof, together with the classical row symmetrizer and Specht classification. [Declaration map](../sources/schur-weyl-source-map.md)

**Pinned reading scope.** Mathlib provides the indexed tensor basis, empty power, factorwise maps, reindexing with the inverse-index formula, compatibility with factorwise maps, group-algebra linearization, scalar Schur and semisimplicity inputs [Lean, read]. A2's `piTensor` and `tensorReindex_piTensor` implement product-group actions and reindexings, with a direct call in the Jacquet cell argument. Two similar names have their own roles. `WeylTie_holds` supplies a Schur alternant quotient used by `pTrSch_of` in a trace calculation. `constant_clause_schur_weyl` consumes a given dimension formula and proves an integrality estimate from a metric bound. The source map gives the read line ranges. The archive links here are local source-level observations. [Open] Kernel replay and Main dependency verification for this companion. [Declaration and source map](../sources/schur-weyl-source-map.md)

**Classical attribution.** Etingof and coauthors state the double centralizer theorem, pure-power spanning, and the $GL(V)$ decomposition in §§5.18–5.19 [Paper]. Their account passes through the Lie algebra action. The coordinate proof here goes directly from the permutation commutant to the span of invertible tensor powers. For the surrounding textbook route, the existing PBW, Weyl, and compact Reynolds companions supply the enveloping-algebra, complete reducibility, and averaging background. [Classical source, pp. 122–125](https://math.mit.edu/~etingof/reprbook.pdf#page=130) · [PBW](09-ordered-monomials-and-pbw.md) · [Weyl complete reducibility](12-weyl-complete-reducibility.md) · [Compact Reynolds](13-compact-reynolds-model.md)
