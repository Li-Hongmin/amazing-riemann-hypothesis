# From additive to multiplicative Jordan–Chevalley decomposition

> **[Expository]** A Chapter 13 companion for P16/P18. The additive decomposition supplies the semisimple operator. Invertibility lets us extract a commuting unipotent factor over the same field.

## Why use a product?

On a generalized eigenspace for a nonzero eigenvalue $\lambda$, an automorphism has the form $\lambda I+N$ with $N$ nilpotent. Factoring out $\lambda$ gives $\lambda I(I+\lambda^{-1}N)$. The first factor records the eigenvalue. The second measures the departure from the eigenvalue action in units of $\lambda$. Once the factors are known to commute, powers separate as $T^j=T_s^jT_u^j$ for every integer $j$.

The eigenvalues may belong to an extension of the original field. The additive companion constructs $S$ and $N$ over the original field by using the irreducible factors of the minimal polynomial. We start from that result and ask when the same $S$ can serve as a multiplicative factor. [Additive Jordan–Chevalley decomposition](13-additive-jordan-chevalley.md)

## Two computations over the original field

### A rational Jordan block and a second eigenvalue

Work over $\mathbb Q$. Let $E_{12}$ be the matrix with entry $1$ at row $1$, column $2$ and zeros elsewhere. Take
$$
T=\begin{pmatrix}2&3&0\\0&2&0\\0&0&-1\end{pmatrix}.
$$
The first block is killed by $(X-2)^2$ and its off-diagonal entry forces exponent two. The last line forces $X+1$. Hence $m_T=(X-2)^2(X+1)$. The polynomial $e=(X-2)^2/9$ evaluates to zero on the first block and to one on the last line. Therefore $2I-3e(T)$ takes the desired eigenvalue on each primary block:
$$
S=2I-\tfrac13(T-2I)^2=\operatorname{diag}(2,2,-1),
\qquad N=T-S=3E_{12}.
$$
Here $N^2=0$ and $SN=NS=2N$. The inverse is $S^{-1}=\operatorname{diag}(\tfrac12,\tfrac12,-1)=(S-I)/2$. Thus
$$
T_s=S,\qquad T_u=I+S^{-1}N
 =\begin{pmatrix}1&3/2&0\\0&1&0\\0&0&1\end{pmatrix}.
$$
The off-diagonal entry in $T_sT_u$ is $2\cdot\tfrac32=3$. Right multiplication by $T_s$ in the reverse product also scales column $2$ by $2$. Both products recover $T$. The nonzero square-zero difference $T_u-I$ records the size-two Jordan block.

### A real primary block that splits over $\mathbb C$

Write $I_2$ for the size-two identity and let
$$
R=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\qquad
T=\begin{pmatrix}R&I_2\\0&R\end{pmatrix}
 =\begin{pmatrix}0&-1&1&0\\1&0&0&1\\0&0&0&-1\\0&0&1&0\end{pmatrix}.
$$
As $R^2=-I_2$, we get
$$
T^2+I=\begin{pmatrix}0&2R\\0&0\end{pmatrix}\ne 0,
\qquad (T^2+I)^2=0.
$$
Since $X^2+1$ is irreducible over $\mathbb R$, the minimal polynomial is $(X^2+1)^2$. This is a single primary block for that quadratic. Indeed, for the third coordinate vector $e_3$, $(T^2+I)e_3=2e_2$ and $T(T^2+I)e_3=-2e_1$. Together with $e_3$ and $Te_3=e_1+e_4$, these span the whole space, so $e_3$ is cyclic. The following additive pair has $S^2=-I$, $N^2=0$, $N\ne0$ and $SN=NS$:
$$
S=\begin{pmatrix}R&0\\0&R\end{pmatrix},
\qquad N=\begin{pmatrix}0&I_2\\0&0\end{pmatrix}.
$$
The formula $T(T^2+I)=\begin{pmatrix}0&-2I_2\\0&0\end{pmatrix}=-2N$ gives $S=(T^3+3T)/2$ directly over $\mathbb R$. Since $S^{-1}=-S$, the multiplicative pair is
$$
T_s=\begin{pmatrix}R&0\\0&R\end{pmatrix},
\qquad T_u=\begin{pmatrix}I_2&-R\\0&I_2\end{pmatrix}.
$$
The upper-right block in $T_sT_u$ is $R(-R)=I_2$. In $T_uT_s$ it is $(-R)R=I_2$. The diagonal and lower-left blocks in both products are those of $T$, and $(T_u-I)^2=0$.

Over $\mathbb C$, $v_+=(1,-i)^{\mathsf T}$ and $v_-=(1,i)^{\mathsf T}$ are eigenvectors of $R$ for $i$ and $-i$. For either $v=v_\pm$, the ordered pair $((v,0),(0,v))$ spans a two-dimensional block of $T_{\mathbb C}$. In that pair, $S_{\mathbb C}$ is $\lambda I_2$, $N_{\mathbb C}$ sends the second basis vector to the first and the first to zero, and $(T_u)_{\mathbb C}$ has upper-right entry $\lambda^{-1}$, where $\lambda=i$ or $-i$. The real operator $S$ is geometrically semisimple and has no real eigenvalues.

## Definitions and the additive input

For a finite-dimensional $k$-space $V$, write $k[T]=\{f(T):f\in k[X]\}\subseteq\operatorname{End}_k(V)$. An endomorphism $M$ is **nilpotent** if $M^r=0$ for some $r\ge 1$, and $U$ is **unipotent** if $U-I$ is nilpotent. For $M^r=0$ the finite geometric sum $\sum_{j=0}^{r-1}(-M)^j$ is a two-sided inverse to $I+M$. Thus unipotence already implies invertibility.

An operator is **geometrically semisimple** if it becomes diagonalizable over an algebraic closure, equivalently if a separable polynomial annihilates it. Diagonalizability over $k$ requires a basis over $k$, equivalently an annihilator that splits as a product of distinct linear factors over $k$. **Semisimplicity over $k$**, in the invariant-complement sense of the additive companion and Mathlib, means that every invariant subspace has an invariant complement. In finite dimension this says the minimal polynomial has no repeated irreducible factor in $k[X]$. Over a perfect field, where every irreducible polynomial is separable, this is equivalent to geometric semisimplicity. The real block above illustrates why neither requires diagonalizability over the original field.

We use the additive theorem in its original form. Over a perfect field there is a unique commuting pair $S,N$ with $T=S+N$, $S$ semisimple and $N$ nilpotent. Both are in $k[T]$. The source chapter proves that for any extension $L/k$ the extended pair is the unique such additive pair over $L$, including when semisimplicity there is defined by invariant complements and $L$ is imperfect. [Additive theorem and its scalar extension](13-additive-jordan-chevalley.md#the-decomposition)

## Two lemmas about inverses

**Lemma 1.** If $A$ is an invertible endomorphism of a nonzero finite-dimensional space, then $A^{-1}$ is a polynomial in $A$.

**Proof.** Write $m_A(X)=a_0+Xq(X)$ for the monic minimal polynomial. If $a_0=0$, multiplying $Aq(A)=0$ by $A^{-1}$ shows that the lower-degree monic polynomial $q$ annihilates $A$. Hence $a_0\ne0$, and
$$
A^{-1}=-a_0^{-1}q(A).
$$
This identity gives the inverse in any unital $k$-subalgebra of $\operatorname{End}_k(V)$ that contains $A$.

**Lemma 2.** If $T=S+N$ is invertible, $TN=NT$ and $N^r=0$, then $S$ is invertible. If also $S\in k[T]$, its inverse belongs to $k[T]$.

**Proof.** Commuting $T$ with $N$ also commutes $T^{-1}$ with $N$, by multiplying $TN=NT$ by $T^{-1}$ on both sides. Consequently $(T^{-1}N)^r=T^{-r}N^r=0$. Now
$$
S=T(I-T^{-1}N).
$$
The inverse of the right-hand factor is $\sum_{j=0}^{r-1}(T^{-1}N)^j$, by the finite geometric identity. Thus $S$ is invertible. Apply Lemma 1 to $S$ to get $S^{-1}\in k[S]\subseteq k[T]$. On the zero space the unique endomorphism is its own inverse and belongs to $k[T]$.

## The multiplicative theorem

**Theorem.** Let $k$ be perfect and $T\in\mathrm{GL}(V)$ with $\dim_k V<\infty$. There is exactly one pair of automorphisms $T_s,T_u$ satisfying
$$
T=T_sT_u=T_uT_s,\qquad T_s\ \text{semisimple},\qquad T_u\ \text{unipotent}.
$$
Both belong to $k[T]$. They commute with every endomorphism commuting with $T$, restrict to the corresponding factors on every $T$-invariant subspace, and are compatible with conjugation and arbitrary field extension.

**Existence and uniqueness.** Take the additive pair $S,N$. Lemma 2 gives the inverse of $S$ inside $k[T]$. Since $S$ commutes with $N$, so does $S^{-1}$, and
$$
T_s=S,\qquad T_u=I+S^{-1}N,\qquad (T_u-I)^r=S^{-r}N^r=0
$$
for $N^r=0$. Thus $T_u$ is an automorphism. Both factors are polynomials in $T$. Multiplying gives $ST_u=S+N=T$ and $T_uS=S+N=T$.

For uniqueness take any commuting semisimple and unipotent automorphisms $A,B$ with $T=AB$. Since $A$ commutes with $B-I$, the pair $A,M=A(B-I)$ satisfies $AM=MA$ and $M^r=A^r(B-I)^r=0$ for a suitable $r$. Also $T=A+M$. The additive uniqueness theorem gives $A=S$ and $M=N$. Then $B=I+S^{-1}N$. This comparison establishes polynomial membership for arbitrary competing factors.

**Commutation and restriction.** Any endomorphism $C$ satisfying $CT=TC$ commutes with every power of $T$ and hence with each polynomial factor. If $W\subseteq V$ is $T$-invariant, both factors carry $W$ into $W$ by the polynomial formulas. Each restriction and $T|_W$ is invertible on $W$, since it is an injective endomorphism of a finite-dimensional space. A separable annihilator of $S$ annihilates $S|_W$, and $(T_u|_W-I_W)^r=0$. Thus the restricted pair satisfies the defining properties, so uniqueness identifies it with the factors of $T|_W$.

**Conjugation.** For an isomorphism $P:V\to V'$ and a polynomial $f$, $f(PTP^{-1})=Pf(T)P^{-1}$. The conjugated pair has the same annihilating identities and product, so its factors are $PT_sP^{-1},PT_uP^{-1}$. A change of basis is this formula for the corresponding matrices.

**Scalar extension.** For any field extension $L/k$, extending scalars preserves powers, products, inverse identities and polynomial evaluation. A separable annihilator of $S$ remains separable because a Bézout identity with its derivative survives coefficient extension. Thus $(T_s)_L$ is geometrically semisimple and $(T_u)_L$ is unipotent, with commuting product $T_L$. Any competing commuting pair $A,B$ over $L$ yields the additive pair $A,A(B-I)$ by the same calculation. The inherited arbitrary-extension additive uniqueness identifies it with $S_L,N_L$, even for the invariant-complement definition of semisimplicity over an imperfect $L$. Hence the scalar-extended factors are canonical.

## Where the hypotheses enter

**Delete commutation only.** Over $\mathbb Q$ set $D=\operatorname{diag}(2,3)$ and
$$
B=\begin{pmatrix}1&1\\0&1\end{pmatrix},\qquad
A=DB^{-1}=\begin{pmatrix}2&-2\\0&3\end{pmatrix}.
$$
The factor $B$ is unipotent by $(B-I)^2=0$, while $A$ is invertible and diagonalizable over $\mathbb Q$ because its eigenvalues are $2,3$. Direct multiplication gives $AB=D$ and $BA=\begin{pmatrix}2&1\\0&3\end{pmatrix}$. The product $D$ has both the commuting factorization $(D,I)$ and the distinct ordered factorization $(A,B)$. The dropped hypothesis is commutation of the two factors. Polynomial membership is a conclusion of the theorem and fails for the second pair.

**Inseparability.** Use the additive chapter's companion $C$ of $f=X^p-t$ over $k=\mathbb F_p(t)$, with $p$ prime. Since $f(0)=-t\ne0$, $X$ is invertible modulo $f$, so $C$ is invertible. If $C=AB$ were a commuting multiplicative decomposition with $A$ geometrically semisimple, the additive pair $A,A(B-I)$ would contradict the additive chapter's descent obstruction. Over $L=k(\alpha)$ with $\alpha^p=t$, the additive scalar part is $\alpha I$ and the multiplicative unipotent part is $\alpha^{-1}C_L$, since $(\alpha^{-1}C_L-I)^p=0$. The scalar $\alpha$ cannot lie in $k$, by the $t$-adic valuation. With semisimplicity defined by invariant complements, $C$ itself is semisimple over $k$, so $(C,I)$ exists but its first factor loses semisimplicity over $L$. The companion of $f^2$ is also invertible, by $f(0)\ne0$. The additive chapter rules out even an invariant-complement semisimple part for this operator. The same conversion $A,A(B-I)$ transfers that obstruction to the multiplicative problem. More generally, separability of the irreducible factors of $m_T$ suffices by the same additive input and the two-way conversion. [The two additive controls](13-additive-jordan-chevalley.md#what-the-hypotheses-buy)

**Subgroup membership.** For the rational size-three example the abstract subgroup $\langle T\rangle$ excludes $T_u$. Every $T^m$ for $m\in\mathbb Z$ has first diagonal entry $2^m$, so it can equal $T_u$ only if $m=0$. But $T_u\ne I$. For a closed algebraic subgroup of $\mathrm{GL}(V)$ over a perfect field, the group conclusion can be invoked under the hypotheses of Milne's algebraic-group Jordan theorem, using the given faithful inclusion as a representation. This is a separate **[Paper]** input. [Milne, *Algebraic Groups*, corrected reprint, Theorem 9.18, pp. 170–171](https://www.jmilne.org/math/Books/iAG2022.pdf)

## What the archive supplies

**[Lean, read]** The pinned Mathlib file proves additive existence in the algebra generated by the operator, using a separable annihilating power and Newton lifting. Its additive uniqueness compares competing commuting pairs with the polynomial pair. In A2, `PositivityTheory.RgUd.T.Alg.Jcnil.jc` directly calls additive existence for `Matrix.toLin' x`. It transports the semisimple element back to a matrix polynomial in $x$ and transports nilpotence of the difference. `dich` uses this on two matrices in a trace fiber, where `Jcnil.trNil` compares traces of their powers with those of the semisimple representatives. The interface `JC` accepts arbitrary matrices, including singular ones. [Pinned declarations and A2 calls](../sources/SOURCES.md#ch13-multiplicative-jordan-chevalley-sources)

**[Lean, read]** The Green primary-conjugacy argument uses the prime-power PID decomposition and the dimensions of polynomial kernels. The primary branch of `cuspVal_eq_psi` uses a selected root's minimal polynomial and the dimension comparison with its eigenspace in the Möbius formula. These are the Green calls behind the chapter placement. Their inputs concern polynomial modules and kernel dimensions. [Green primary blocks](13-greens-theorem-and-the-literature-layer.md#primary-blocks-and-the-kernel-profile) · [Green polynomial-kernel descent](13-greens-theorem-and-the-literature-layer.md#13491-from-one-eigenspace-to-the-polynomial-kernel)

**[Lean, read]** A separate A2 proof builds the multiplicative factors in a complex special case. In `exists_frobenius_semisimplification`, it applies additive existence to $f=\rho(\mathrm{frob})$, proves that its semisimple part $S$ is a unit, and defines $u=S^{-1}f$ in the endomorphism unit group. It checks $Su=f$, commutation and nilpotence of $u-I$. The proof then uses further Weil-representation hypotheses to twist by $u^{-\deg(\sigma)}$. The local construction matches the factorization above. The general textbook statement is classical background, with Main reachability left unassigned here. [Frobenius calculation and scope](../sources/SOURCES.md#ch13-multiplicative-jordan-chevalley-sources)

**[Paper]** Milne gives the general linear theorem and its intertwining and restriction consequences using primary spaces and descent. The argument here obtains the factors over $k$ by converting the already established additive pair. [Milne, *Algebraic Groups*, Theorem 9.11 and Propositions 9.13–9.14, pp. 168–169](https://www.jmilne.org/math/Books/iAG2022.pdf)
