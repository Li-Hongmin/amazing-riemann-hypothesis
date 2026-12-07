# Finite-dimensional sl2 modules and the Clebsch–Gordan rule

Weyl's theorem gives a stable complement to every submodule of a finite-dimensional complex semisimple Lie module. To use that conclusion in a tensor product, we still need to know which irreducibles occur and where they sit. For $\mathfrak{sl}_2(\mathbb C)$, one vector and its successive images under a lowering operator describe an irreducible. In a tensor product we can find these starting vectors by solving a linear system in each weight. [Expository] [Weyl complete reducibility](12-weyl-complete-reducibility.md) · [Chapter 12](12-galois-representations-and-local-langlands.md#sl2-clebsch-gordan-companion)

## The standard plane and its tensor square

Take basis vectors $x,y$ in the standard column space. The diagonal matrix with entries $1,-1$ gives them weights $1,-1$. The upper off-diagonal matrix sends $y$ to $x$, and the lower one sends $x$ to $y$. Acting on both factors of the tensor square, the upper operator kills both $x\otimes x$ and $x\otimes y-y\otimes x$. Their weights are $2$ and $0$. They start the symmetric and alternating pieces computed in the diagonal tensor companion. We will find the corresponding starting vectors for arbitrary symmetric powers. [Finite spans and diagonal tensors](12-finite-spans-diagonal-tensors.md)

**Definition.** Let $\mathfrak g=\mathfrak{sl}_2(\mathbb C)$ be the traceless two-by-two matrices with commutator bracket. Use $e=E_{12}$, $f=E_{21}$ and $h=E_{11}-E_{22}$. Matrix-unit multiplication gives
$$
[h,e]=2e,\qquad [h,f]=-2f,\qquad [e,f]=h.
$$
A $\mathfrak g$-module is a complex vector space with a linear Lie action. We use the same letters for its three operators. A submodule is a subspace stable under all three. An irreducible module is nonzero and has only the zero and full submodules. A vector of weight $\lambda$ is an $h$-eigenvector of eigenvalue $\lambda$. A **highest-weight vector** is a nonzero such vector killed by $e$. The brackets show that $e$ raises a weight by $2$ and $f$ lowers it by $2$ whenever the resulting vector is nonzero.

On $M\otimes N$ the **diagonal Lie action** is
$$
X(u\otimes v)=Xu\otimes v+u\otimes Xv
\qquad (X\in\mathfrak g).
$$
Operators in distinct factors commute, so the commutator of diagonal operators is the diagonal action of the bracket. Weights add on pure tensors of weight vectors. We write $E,F,H$ for the diagonal actions of $e,f,h$.

## The highest-weight chain

**Lemma.** Every nonzero finite-dimensional complex $\mathfrak g$-module contains a highest-weight vector. For any such vector $v$ of weight $\lambda$, the first zero in its lowering chain occurs at $f^{m+1}v$, where $\lambda=m\in\mathbb Z_{\ge 0}$. The vectors $v_j=f^jv$ for $0\le j\le m$ form a basis of an irreducible submodule. In this basis,
$$
h v_j=(m-2j)v_j,\qquad f v_j=v_{j+1},\qquad
e v_j=j(m-j+1)v_{j-1}\quad (1\le j\le m),
$$
with $e v_0=0$ and $v_{m+1}=0$.

**Proof.** Over $\mathbb C$, $h$ has an eigenvector $u$. The nonzero vectors $e^k u$ have weights $\lambda_0+2k$, where $\lambda_0$ is the weight of $u$. Eigenvectors of distinct eigenvalues are independent, so finite dimension gives a last nonzero $e^k u$. It is a highest-weight vector. This uses only one eigenvector of $h$.

For any highest-weight vector $v$, put $v_j=f^jv$ for $j\ge 0$. Commuting $h$ through $f$ gives $h v_j=(\lambda-2j)v_j$ by induction. For $e$, start with $e v_1=h v_0=\lambda v_0$. The induction step is
$$
e v_{j+1}
=f e v_j+h v_j
=\big(j(\lambda-j+1)+\lambda-2j\big)v_j
=(j+1)(\lambda-j)v_j.
$$
Distinct weights again force a first zero, say $v_{m+1}=0$. At that index the formula gives $0=(m+1)(\lambda-m)v_m$. Since $v_m\ne0$, it follows that $\lambda=m$. The independent preceding vectors span a stable subspace.

If a nonzero submodule of this span contains $w=\sum_{j=0}^m a_jv_j$ and $a_i\ne0$, apply the polynomial in $h$
$$
\prod_{\substack{0\le j\le m\\ j\ne i}}
\frac{h-(m-2j)I}{(m-2i)-(m-2j)}.
$$
It puts $a_iv_i$ in the submodule. Every coefficient in raising from $v_i$ to $v_0$ is nonzero. Lowering from $v_0$ then recovers the full span. This includes $m=0$, with the empty product equal to $I$.

**Remark.** The ordered PBW basis with order $f,h,e$ also gives the cyclic spanning statement. A word $f^ah^be^c$ kills $v$ when $c>0$, and acts by $\lambda^b f^av$ when $c=0$. PBW explains why the enveloping action stays within the lowering span. The commutator calculation supplies the coefficients and the truncation. [Ordered monomials and PBW](09-ordered-monomials-and-pbw.md)

## The polynomial models and classification

For $m\ge0$ put $V_m=\operatorname{Sym}^m(\mathbb C^2)$. Realize it as homogeneous degree-$m$ polynomials in the basis symbols $x,y$ of the standard column module. Extend the action by the product rule, so $e=x\partial_y$, $f=y\partial_x$ and $h=x\partial_x-y\partial_y$. For $u_i=x^{m-i}y^i$,
$$
e u_i=i u_{i-1},\qquad f u_i=(m-i)u_{i+1},\qquad h u_i=(m-2i)u_i.
$$
Terms with coefficient zero at the ends are interpreted as zero. The commutators agree on $x,y$ with the matrix brackets and therefore agree on every polynomial. The vector $x^m$ has weight $m$, and
$$
f^j x^m=(m)_j x^{m-j}y^j,\qquad
(m)_j=m(m-1)\cdots(m-j+1),\quad (m)_0=1
$$
for $0\le j\le m$.

**Theorem.** Every finite-dimensional irreducible complex $\mathfrak g$-module is isomorphic to exactly one $V_m$.

**Proof.** The lowering chain from $x^m$ fills $V_m$, so the lemma proves irreducibility. Conversely a highest vector $v$ in an irreducible module generates the entire module by the lemma. Sending $f^j x^m$ to $f^jv$ matches the three operator formulas and gives an isomorphism. Dimension $m+1$ distinguishes the labels. The formulas also show that $\ker e$ in $V_m$ is the single line $\mathbb Cx^m$ of weight $m$.

For use in the tensor product, $\mathfrak g$ is simple. A nonzero ideal contains one of $e,h,f$ by projection onto the distinct eigenspaces of $\operatorname{ad}h$ with eigenvalues $2,0,-2$. Bracketing that element with the basis gives all three. By the published Weyl theorem, any finite-dimensional complex $\mathfrak g$-module is a direct sum of irreducibles. The dimension of the kernel of $e$ at weight $\ell$ now counts the copies of $V_\ell$, since each irreducible contributes just its highest line.

## Constructing the tensor summands

**Theorem (Clebsch–Gordan).** For $m,n\ge 0$ the diagonal action has the decomposition
$$
V_m\otimes V_n=\bigoplus_{r=0}^{\min(m,n)} W_r,\qquad
W_r\simeq V_{m+n-2r}.
$$
Each $W_r$ is generated by an explicit highest vector and occurs once.

**Proof.** Realize the tensor product as polynomials of bidegree $(m,n)$ in two pairs $(x_1,y_1),(x_2,y_2)$. Set
$$
\Delta=x_1y_2-y_1x_2,\qquad
z_r=x_1^{m-r}x_2^{n-r}\Delta^r.
$$
The operators are $E=x_1\partial_{y_1}+x_2\partial_{y_2}$ and $F=y_1\partial_{x_1}+y_2\partial_{x_2}$. Both kill $\Delta$, which has weight zero. Thus $z_r$ is nonzero, has weight $d_r=m+n-2r$, and lies in $\ker E$.

For the kernel equations write
$$
p_{ij}=x_1^{m-i}y_1^i x_2^{n-j}y_2^j.
$$
For $0\le r\le\min(m,n)$ the weight $d_r$ has basis $p_{i,r-i}$ with $0\le i\le r$. If $z=\sum_{i=0}^r c_i p_{i,r-i}$, the coefficient of $p_{i,r-1-i}$ in $Ez$ is
$$
(i+1)c_{i+1}+(r-i)c_i,\qquad 0\le i<r.
$$
These are the contributions from raising in the first and second factor respectively. The recurrence gives $c_{i+1}=-(r-i)c_i/(i+1)$, so $c_i=(-1)^i\binom ri c_0$ with $c_0$ free, also for $r=0$. Expanding the determinant gives exactly this solution with $c_0=1$.

Fix a Weyl decomposition. The kernel calculation and classification give exactly one summand of highest weight $d_r$ for each $r$ in the stated range. Only this summand contributes to $\ker E$ at weight $d_r$, so it contains $z_r$. The chain lemma identifies it with the submodule
$$
W_r=\operatorname{span}\{F^j z_r:0\le j\le d_r\}.
$$
The $W_r$ are therefore in direct sum inside the original tensor space. For $s=\min(m,n)$, their dimensions add to
$$
\sum_{r=0}^s (m+n-2r+1)=(s+1)(m+n+1-s)=(m+1)(n+1).
$$
This is the dimension of the original tensor product and exhausts all summands. The explicit isomorphism from the degree-$d_r$ polynomial model sends $x^{d_r-j}y^j$ to $F^jz_r/(d_r)_j$.

## Two complete changes of basis

Group the monomials $p_{ij}$ by $k=i+j$, so their weight is $m+n-2k$. The basis vectors of the summands are denoted $A_k,B_k,C_k$ with this same index. A general tensor decomposes by applying the inverse formula in each row and collecting the terms in each summand.

### The product of degrees two and one

In $V_2\otimes V_1$, the two highest vectors are $z_0=p_{00}$ and $z_1=p_{01}-p_{10}$ since $E p_{01}=E p_{10}=p_{00}$. Lowering uses
$$
F p_{ij}=(2-i)p_{i+1,j}+(1-j)p_{i,j+1}.
$$
For instance $F A_0=p_{01}+2p_{10}$ and $F B_1=p_{11}-p_{20}$.

| $k$ | Basis of $V_3$ inside the product | Basis of $V_1$ inside the product |
|---|---|---|
| $0$ | $A_0=p_{00}$ | |
| $1$ | $A_1=p_{01}+2p_{10}$ | $B_1=p_{01}-p_{10}$ |
| $2$ | $A_2=2p_{11}+p_{20}$ | $B_2=p_{11}-p_{20}$ |
| $3$ | $A_3=p_{21}$ | |

The successive lowering coefficients are $1,2,3$ on $A$ and $1$ on $B$, with both tails killed. Under the model isomorphisms above, the $A$ basis corresponds to $(x^3,3x^2y,3xy^2,y^3)$ and the $B$ basis to $(x,y)$. At the endpoints the two monomials already equal their $A$ vectors. At the intermediate weights, solving the two systems gives
$$
\begin{aligned}
u p_{01}+v p_{10}&=\frac{u+v}{3} A_1+\frac{2u-v}{3} B_1,\\
u p_{11}+v p_{20}&=\frac{u+v}{3} A_2+\frac{u-2v}{3} B_2.
\end{aligned}
$$
Taking $(u,v)=(1,0)$ or $(0,1)$ gives the components of each intermediate monomial.

### The product of two degree-two models

In $V_2\otimes V_2$, the highest vectors are $z_0=p_{00}$, $z_1=p_{01}-p_{10}$ and $z_2=p_{02}-2p_{11}+p_{20}$. At weight zero, $E p_{02}=2p_{01}$, $E p_{11}=p_{01}+p_{10}$, and $E p_{20}=2p_{10}$. The coefficient $-2$ cancels both output coordinates. Lowering has coefficients $2-i$ and $2-j$. In particular $F(p_{01}+p_{10})=p_{02}+4p_{11}+p_{20}$ and $F(p_{01}-p_{10})=p_{02}-p_{20}$.

| $k$ | Basis of $V_4$ inside the product | Basis of $V_2$ inside the product | Basis of $V_0$ inside the product |
|---|---|---|---|
| $0$ | $A_0=p_{00}$ | | |
| $1$ | $A_1=p_{01}+p_{10}$ | $B_1=p_{01}-p_{10}$ | |
| $2$ | $A_2=p_{02}+4p_{11}+p_{20}$ | $B_2=p_{02}-p_{20}$ | $C_2=p_{02}-2p_{11}+p_{20}$ |
| $3$ | $A_3=p_{12}+p_{21}$ | $B_3=p_{12}-p_{21}$ | |
| $4$ | $A_4=p_{22}$ | | |

The successive lowering coefficients are $2,1,6,2$ on $A$ and $1,2$ on $B$. The tails and $C_2$ are killed by $F$. The three bases correspond to $(x^4,2x^3y,6x^2y^2,2xy^3,y^4)$, $(x^2,2xy,y^2)$, and $(1)$ in the respective polynomial models. The endpoints keep their original coefficients. At the other weights the inverse is
$$
\begin{aligned}
u p_{01}+v p_{10}&=\frac{u+v}{2}A_1+\frac{u-v}{2}B_1,\\
u p_{02}+v p_{11}+w p_{20}
&=\frac{u+v+w}{6}A_2+\frac{u-w}{2}B_2+\frac{2u-v+2w}{6}C_2,\\
u p_{12}+v p_{21}&=\frac{u+v}{2}A_3+\frac{u-v}{2}B_3.
\end{aligned}
$$
For the middle row, the desired coefficients $a,b,c$ satisfy $u=a+b+c$, $v=4a-2c$ and $w=a-b+c$. Adding gives $6a=u+v+w$. Subtracting the outer equations gives $2b=u-w$. Substitution gives $c$. The interchange of factors acts by $+1$ on $A,C$ and by $-1$ on $B$, as the displayed vectors show.

## Where the assumptions enter

**Infinite dimension.** On a complex space with basis $w_0,w_1,\ldots$ set $fw_j=w_{j+1}$, $hw_j=(\lambda-2j)w_j$, $ew_0=0$ and $ew_j=j(\lambda-j+1)w_{j-1}$ for $j>0$. The weights give $[h,f]=-2f$ and $[h,e]=2e$. The coefficient of $w_j$ in $[e,f]w_j$ is $(j+1)(\lambda-j)-j(\lambda-j+1)=\lambda-2j$, including $j=0$. This is the Verma module of highest weight $\lambda$. The enveloping quotient by the left ideal generated by $e,h-\lambda$ is spanned by the cosets of $f^j$ by PBW. Acting on $w_0$ sends the cosets to distinct basis vectors, giving the isomorphism. At $\lambda=-1$ the highest weight is negative and all $f^jw_0$ survive. The finite-dimensional argument needed a first zero.

**Positive characteristic.** Over $\mathbb F_3$ the polynomial derivations act on $\operatorname{Sym}^3(\mathbb F_3^2)$. The span of $x^3,y^3$ is a trivial submodule since derivatives of cubes vanish. A stable complement would contain a lift $xy^2+a x^3+b y^3$ of the coset of $xy^2$. Its image under $f$ is the nonzero vector $y^3$ in the trivial submodule, contradicting the zero intersection. Here the coefficient $3$ that starts the complex lowering chain vanishes. The inverse formulas involving division by $3$ also fail to specialize.

## Matrix-unit highest weights and the arithmetic setting

For matrix-unit operators $E_{ab}$ satisfying the $\mathfrak{gl}_N$ commutators, a pair $a<b$ gives the rank-one relations with $e=E_{ab}$, $f=E_{ba}$ and $h=E_{aa}-E_{bb}$. For a simultaneous highest vector of diagonal weight $\mu$, the rank-one weight is $\mu_a-\mu_b$. The chain explains the inequality $\mu_a\ge\mu_b$ and the change of diagonal weight by $\epsilon_b-\epsilon_a$ at each lowering step. It explains the coefficient $j(\mu_a-\mu_b-j+1)$ when raising past powers of that lowering operator. The trace direction and compatibility with the other roots require the larger action.

**Fixed Lean bodies [Lean, read].** Mathlib's primitive-vector structure records a nonzero eigenvector killed by raising. Its lowering identities and natural-number lemma implement the coefficient and first-zero argument. A2 applies the natural-number lemma to the indicated matrix-unit triple, treating the zero diagonal difference separately. The polynomial bridge invokes dominance on a finite-dimensional stable slice. In V2repResIsGLRep, restriction to a finite-dimensional stable space transports the relations and intersects the weight spaces with the subspace, assuming the space lies in the ambient weight sum. The subsequent spanning proof takes a stable complement from the separate adm2 input. If that complement were nonzero, the maximal-height argument would produce a highest vector in it, which already belongs to the sum of the spaces generated by highest vectors. The direct polynomial weight and projection consumers pass this spanning result onward. The projection argument gets its complement input from the archive’s separate Casimir-based construction. The classification and tensor rule here are classical hand proofs [Expository]. [Pinned declarations and reading scope](../sources/SOURCES.md#ch12-sl2-clebsch-gordan-sources)

The PBW companion's real-place word interface handles the complexified action of a real Lie algebra. To apply this chapter one needs a specified $\mathfrak{sl}_2(\mathbb C)$ action and a finite-dimensional piece. A splitting for the chosen triple gives invariance for that triple. The real-place harmonic tensor model has separate group-level requirements involving its matrix spans, inverse-closed witness and positive metric. The P15 correspondence takes irreducible smooth representations of general linear groups over finite-place completions as its input and supplies Weil–Deligne data. In the P14 arithmetic spine, A2 applies the theta-lift Galois constructor to tLiftK in RowSrc.lean, and MainConclusion.lean supplies that arithmetic row to everyCharacter_of_row [Lean, read at these calls]. Kernel replay and declaration-level Main reachability for this companion's source slice are [Open]. [Diagonal tensor setting](12-finite-spans-diagonal-tensors.md) · [Arithmetic row in Chapter 12](12-galois-representations-and-local-langlands.md#1243-top-level-spine-of-galoislocalglobalstrong_recparameter-rowsrclean-integralstructuresdevelopmentlean)

The classification and tensor rule are classical. The rule bears the names of Alfred Clebsch and Paul Gordan. Pavel Etingof's MIT notes give the chain, symmetric powers and the rule. Anthony W. Knapp gives the rank-one proof, the general highest-weight comparison and the ordered spanning argument. The determinant calculation and the two forward and inverse coordinate tables are this book's exposition. [Pages, editions and credits](../sources/SOURCES.md#ch12-sl2-clebsch-gordan-sources)
