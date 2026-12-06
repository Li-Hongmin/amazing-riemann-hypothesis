# Engel's theorem for nilpotent Lie algebras

## Motivation

Suppose each operator in a Lie algebra of matrices is nilpotent. Each operator has a kernel, but why should all of those kernels meet in a nonzero vector? Engel's theorem gives such a vector over any field. Applying the same argument on successive quotients gives a single basis in which every operator is strictly upper triangular. For the adjoint action, this flag detects when iterated brackets vanish. It also completes the argument about the derived algebra left at the boundary of the companion on Lie's theorem. [Lie's theorem, Corollary B](12-lie-theorem-solvable-lie-algebras.md#corollary-b-the-derived-algebra-acts-nilpotently)

## Two worked examples

### Strictly upper triangular matrices of size three

Let $k$ be any field, let $E_{ij}$ be the matrix unit sending $e_j$ to $e_i$, and set $X=E_{12}$, $Y=E_{23}$ and $Z=E_{13}$. The product rule $E_{ij}E_{rs}=\delta_{jr}E_{is}$ gives $XY=Z$ and all other products of these three basis elements equal to zero. Thus $[X,Y]=Z$ and $Z$ is central. For every $a,b,c\in k$,
$$
A=aX+bY+cZ=
\begin{pmatrix}0&a&c\\0&0&b\\0&0&0\end{pmatrix},
\qquad A^2=abZ,\qquad A^3=0.
$$
The formula $A(u,v,w)^{\mathsf T}=(av+cw,bw,0)^{\mathsf T}$ gives the common kernel $ke_1$: varying $b$ forces $w=0$ and varying $a$ forces $v=0$. On the quotient by $ke_1$, the classes of $e_2,e_3$ are a basis and $A\bar e_3=b\bar e_2$, $A\bar e_2=0$. Lifting that zero line yields the flag
$$
0\subset ke_1\subset ke_1+ke_2\subset k^3.
$$

To see the ideal step, take $\mathfrak h=kY+kZ$ inside $\mathfrak n=kX+kY+kZ$. It is a maximal proper subalgebra by dimension. As $[Y,X]=-Z$ and $[Z,X]=0$, the class of $X$ in $\mathfrak n/\mathfrak h$ is killed by $\mathfrak h$. The common kernel of $\mathfrak h$ on $k^3$ is $ke_1+ke_2$. There $X$ sends $e_2$ to $e_1$ and kills $e_1$. The last nonzero vector in this short chain is therefore killed by the whole algebra. The lower central series of $\mathfrak n$ is $\mathfrak n, kZ, 0$.

### The adjoint representation of the Heisenberg algebra

Let $\mathfrak h_3$ have basis $p,q,z$ with $[p,q]=z$, $[q,p]=-z$, and all remaining brackets of basis elements zero. Jacobi holds since every bracket lies in the central line $kz$. For $x=ap+bq+cz$ and $y=up+vq+wz$, bilinearity gives
$$
[x,y]=(av-bu)z.
$$
In the ordered basis $(z,p,q)$ the action is
$$
\operatorname{ad}(x)=\begin{pmatrix}0&-b&a\\0&0&0\\0&0&0\end{pmatrix}.
$$
All products of two such matrices are zero. Requiring $[x,y]=0$ for all $x$ gives $u=v=0$ by taking $x=q,p$ respectively. Thus the common kernel is exactly the centre $kz$. The adjoint action on $\mathfrak h_3/kz$ is zero, so the line spanned by the class of $p$ lifts to the middle term of the flag
$$
0\subset kz\subset kz+kp\subset\mathfrak h_3.
$$
With the maximal subalgebra $kz+kp$, the class of $q$ is killed under the quotient action because $[p,q]=z$. The common kernel of this subalgebra on $\mathfrak h_3$ is $kz+kp$. On this kernel $\operatorname{ad}(q)$ sends $p$ to $-z$ and kills $z$. The lower central series is $\mathfrak h_3,kz,0$, with its nonzero second term witnessed by $[p,q]=z$. In both examples the signs and conclusions hold in characteristic two as well.

## Definitions

A representation of a Lie algebra $\mathfrak g$ on $V$ is a Lie homomorphism $\rho:\mathfrak g\to\operatorname{End}_k(V)$, where the bracket on endomorphisms is the commutator. We write $xv$ for $\rho(x)v$ and $V^{\mathfrak g}=\{v: xv=0\text{ for all }x\in\mathfrak g\}$. An endomorphism $T$ is nilpotent if $T^r=0$ for some $r\ge 1$. The hypothesis of Engel's theorem is imposed on every $\rho(x)$.

For subspaces $A,B$ in a Lie algebra write $[A,B]$ for the linear span of their brackets. The lower central series is $\gamma_1(\mathfrak g)=\mathfrak g$ and $\gamma_{i+1}(\mathfrak g)=[\mathfrak g,\gamma_i(\mathfrak g)]$. The Lie algebra is nilpotent if $\gamma_i(\mathfrak g)=0$ for some $i$. The normalizer of a subalgebra $\mathfrak b\subseteq\mathfrak g$ is
$$
N_{\mathfrak g}(\mathfrak b)=\{x\in\mathfrak g:[x,\mathfrak b]\subseteq\mathfrak b\}.
$$
It contains $\mathfrak b$ and is a subalgebra. Indeed, for $x,y$ in the normalizer and $b\in\mathfrak b$, Jacobi gives $[[x,y],b]=[x,[y,b]]-[y,[x,b]]\in\mathfrak b$. Equality $N_{\mathfrak g}(\mathfrak b)=\mathfrak g$ means exactly that $\mathfrak b$ is an ideal.

## Lemma. A nilpotent endomorphism has nilpotent commutator action

Let $A\in\operatorname{End}_k(V)$ and suppose $A^r=0$. On $\operatorname{End}_k(V)$ define $L_A(B)=AB$ and $R_A(B)=BA$. These operators commute, and $L_A^r=R_A^r=0$. The commutator action is $L_A-R_A$. In the binomial expansion of $(L_A-R_A)^{2r-1}$, every monomial has an exponent at least $r$ on one factor. Hence
$$
(\operatorname{ad} A)^{2r-1}=0.
$$
The same power vanishes on any invariant subspace and on its induced quotient wherever the quotient action is defined. The argument uses no division.

## Proof of Engel's theorem

**Common zero vector.** Let $V\ne0$ be finite-dimensional over $k$, and let $\mathfrak g\subseteq\operatorname{End}_k(V)$ be a Lie subalgebra consisting of nilpotent operators. We induct on $d=\dim\mathfrak g$, for all nonzero finite-dimensional spaces at once. For $d=0$, any nonzero vector works.

For $d>0$, choose a proper subalgebra $\mathfrak b$ of maximal dimension. The action of $\mathfrak b$ on the nonzero vector space $\mathfrak g/\mathfrak b$ is
$$
b\cdot(y+\mathfrak b)=[b,y]+\mathfrak b .
$$
Since $[\mathfrak b,\mathfrak b]\subseteq\mathfrak b$, this is well-defined even before we know that $\mathfrak b$ is an ideal. Jacobi gives the representation identity. For every $b\in\mathfrak b$, the preceding lemma makes the operator on this quotient nilpotent. The image of $\mathfrak b$ in its endomorphism algebra has dimension at most $\dim\mathfrak b<d$, so induction gives a nonzero class $x+\mathfrak b$ killed by all $b$. This says that $x$ belongs to $N_{\mathfrak g}(\mathfrak b)$ and lies outside $\mathfrak b$. In particular $\mathfrak b+kx$ is a subalgebra: its mixed brackets lie in $\mathfrak b$, and $[x,x]=0$. Maximality gives $\mathfrak g=\mathfrak b\oplus kx$ and the same mixed-bracket containment makes $\mathfrak b$ a codimension-one ideal.

Apply induction again, now to $\mathfrak b\subseteq\operatorname{End}_k(V)$, to get $W=V^{\mathfrak b}\ne0$. For $b\in\mathfrak b$ and $w\in W$,
$$
b(xw)=x(bw)+[b,x]w=0
$$
because $[b,x]\in\mathfrak b$. Thus $xW\subseteq W$. Take $w\ne0$ in $W$ and let $s\ge 1$ be least with $x^s w=0$. Then $v=x^{s-1}w$ lies in $W$, is nonzero, and is killed by $x$. The decomposition $\mathfrak g=\mathfrak b\oplus kx$ implies $v\in V^{\mathfrak g}$.

**A full flag with zero action on the quotients.** For a representation on a finite-dimensional $V$, apply the common-vector theorem to the image of $\rho$. If every $\rho(x)$ is nilpotent, there is a full flag
$$
0=V_0\subset V_1\subset\cdots\subset V_n=V,qquad
\dim V_i=i,\qquad \mathfrak g V_i\subseteq V_{i-1}\quad(1\le i\le n).
$$
For $n=0$ the flag is empty of nonzero steps. Otherwise take $V_1=kv$ for a nonzero common zero vector. Every induced operator on $V/V_1$ is nilpotent since a vanishing power on $V$ still vanishes on the quotient. Induction on $\dim V$ there and inverse images under $V\to V/V_1$ give precisely the displayed dimensions and lowering condition. Conversely, a product of $n$ action operators crosses $n$ steps of such a flag and vanishes when $n>0$. On the zero space all operators vanish as well. An adapted basis puts every action matrix in strictly upper triangular form, and any simultaneous strictly upper triangular basis gives this flag by taking initial spans.

**The adjoint criterion.** A finite-dimensional Lie algebra $\mathfrak g$ is nilpotent if and only if $\operatorname{ad}(x)$ on $\mathfrak g$ is nilpotent for every $x\in\mathfrak g$. If $\gamma_m(\mathfrak g)=0$, then $\operatorname{ad}(x)^j\mathfrak g\subseteq\gamma_{j+1}(\mathfrak g)$ by induction on $j$, so $\operatorname{ad}(x)^m=0$. Conversely, apply the flag statement to the adjoint representation and write $n=\dim\mathfrak g$. The lowering condition yields $\gamma_i(\mathfrak g)\subseteq V_{n+1-i}$ for $1\le i\le n+1$, by induction starting with $\gamma_1(\mathfrak g)=V_n$. In particular $\gamma_{n+1}(\mathfrak g)=0$.

**Returning to Lie's theorem.** Let $\mathfrak g$ be finite-dimensional and solvable over an algebraically closed field of characteristic zero. Corollary B in the Lie companion gives nilpotent $\operatorname{ad}_{\mathfrak g}(x)$ for every $x\in\mathfrak d=[\mathfrak g,\mathfrak g]$. These operators preserve $\mathfrak d$ and restrict to $\operatorname{ad}_{\mathfrak d}(x)$, still nilpotent. The adjoint criterion shows that $\mathfrak d$ is a nilpotent Lie algebra. The field hypotheses here enter through Corollary B. [Lie companion, including the trace argument and its counterexamples](12-lie-theorem-solvable-lie-algebras.md)

## Remarks

**Nilpotent generators alone.** In $\operatorname{End}_k(k^3)$ take
$$
P=\begin{pmatrix}0&1&0\\0&0&1\\0&0&0\end{pmatrix},\qquad
Q=\begin{pmatrix}0&0&0\\0&0&0\\1&0&0\end{pmatrix}.
$$
Here $P^2=E_{13}$, $P^3=0$ and $Q^2=0$. The generated Lie algebra contains $P+Q$, which cycles $e_1\mapsto e_3\mapsto e_2\mapsto e_1$. Thus $(P+Q)^3=I$ and the elementwise hypothesis fails. The kernels are $ke_1$ and $ke_2+ke_3$, with zero intersection. A vector killed by the generated algebra would belong to both. This disproves the generator-only version over every field, including characteristics two and three.

**The formal sources.** The textbook proofs and computations above are [Expository]. The pinned Mathlib already proves Engel's theorem [Lean, read]. Its production theorem uses a maximal *Engelian* subalgebra and a lower-central-series bound for adjoining one normalizing element. The finite-dimensional proof above chooses a maximal proper subalgebra and works with its common zero space. In the same pin, the existence theorem for a nonzero ordinary weight space assumes that the acting Lie algebra is already nilpotent, with linear weights and individually triangularizable operators. It first obtains a generalized weight, then uses Engel on its shifted action to produce a true common eigenvector. The weight theorem is thus a consumer of Engel through that shift. [Pinned declarations and classical source](../sources/SOURCES.md#ch12-engel-sources)
