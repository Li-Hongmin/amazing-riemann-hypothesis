# Lie's theorem for solvable Lie algebras

**Chapter 12 · P14 representation companion · [Expository]**

## Motivation

A single endomorphism of a nonzero finite-dimensional vector space over an algebraically closed field has an eigenvector. A family of pairwise commuting endomorphisms has a common eigenvector, and the book already uses this fact for the abelian normal subgroups of finite groups. [Simultaneous eigenvector for commuting families](13-greens-theorem-and-the-literature-layer.md) Lie's theorem is the next step. It replaces commutativity by solvability. A finite-dimensional solvable Lie algebra $\mathfrak g$ acting on a nonzero finite-dimensional space $V$ over an algebraically closed field of characteristic zero still has a common eigenvector, and therefore a full flag of invariant subspaces in which every element acts by an upper triangular matrix. The proof is an induction on $\dim\mathfrak g$ through an ideal of codimension one. The one new difficulty is that the weight of the ideal must be stable under the missing direction, and a trace identity on a cyclic chain forces exactly this. The characteristic zero hypothesis enters there and nowhere else. The algebraic closure enters only when the missing direction needs one eigenvector on an already invariant subspace.

The companion proves the theorem completely in classical form, computes a two-dimensional example by hand, and gives one counterexample for each dropped hypothesis with every bracket relation checked. The boundary with Engel's theorem and with the Lie–Kolchin theorem for algebraic groups is stated at the end without proof. Fixed Mathlib contains a formal proof of the same theorem, and the statement-by-statement map records what was read there. [Sources and reading boundary](../sources/SOURCES.md#ch12-lie-theorem-sources)

## Examples

**One operator.** Let $\mathfrak g=k x$ be one-dimensional. It is abelian, hence solvable. A $\mathfrak g$-module is one endomorphism $X$ of $V$. When $k$ is algebraically closed and $V\ne0$, the characteristic polynomial of $X$ has a root $c$, so $X v=cv$ for some $v\ne0$. The weight is $\lambda(tx)=tc$. Lie's theorem for $\dim\mathfrak g=1$ is this familiar fact. Over $k=\mathbb R$ the rotation $X=\begin{pmatrix}0&-1\\ 1&0\end{pmatrix}$ has characteristic polynomial $t^2+1$ and no real eigenvector. This is the counterexample without algebraic closure, and the Lie algebra is as solvable as can be.

**The two-dimensional affine algebra.** Let $\mathfrak a$ have basis $h,e$ with $[h,e]=e$. Then $[\mathfrak a,\mathfrak a]=ke$ and $[ke,ke]=0$, so $\mathfrak a$ is solvable. The matrices
$$
H=\begin{pmatrix}1&0\\ 0&0\end{pmatrix},\qquad E=\begin{pmatrix}0&1\\ 0&0\end{pmatrix}
$$
satisfy $HE=E$ and $EH=0$, so $[H,E]=E$ and $h\mapsto H$, $e\mapsto E$ is a representation on $V=k^2$. The first basis vector $e_1$ has $He_1=e_1$ and $Ee_1=0$, so it is a common eigenvector with weight $\lambda(h)=1$, $\lambda(e)=0$. The weight vanishes on $[\mathfrak a,\mathfrak a]=ke$, as the theorem predicts. The worked example below runs the proof on this module in a basis where nothing is visibly triangular.

**Commutators have weight zero.** If $v\ne0$ is a common eigenvector for $\mathfrak g$ with weight $\lambda$, then for $x,y\in\mathfrak g$,
$$
[x,y]v=x(yv)-y(xv)=\lambda(x)\lambda(y)v-\lambda(y)\lambda(x)v=0 .
$$
So $\lambda$ vanishes on $[\mathfrak g,\mathfrak g]$ and factors through the abelian quotient $\mathfrak g/[\mathfrak g,\mathfrak g]$. In the trace lemma below the same vanishing is forced before a common eigenvector is known, which is the heart of the proof.

## Definitions

Throughout, $k$ is a field, all vector spaces are finite-dimensional over $k$, and $\mathfrak{gl}(V)=\operatorname{End}_k(V)$ with bracket $[X,Y]=XY-YX$.

A **Lie algebra** $\mathfrak g$ over $k$ is a vector space with a bilinear bracket $[\cdot,\cdot]$ that is alternating, $[x,x]=0$, and satisfies the Jacobi identity $[x,[y,z]]+[y,[z,x]]+[z,[x,y]]=0$. A **$\mathfrak g$-module** is a vector space $V$ with a Lie algebra homomorphism $\rho:\mathfrak g\to\mathfrak{gl}(V)$. We write $xv$ for $\rho(x)v$. The homomorphism property is the identity $[x,y]v=x(yv)-y(xv)$. A **submodule** is a subspace $W$ with $\mathfrak gW\subseteq W$. The quotient $V/W$ is then a module. An **ideal** $\mathfrak h\subseteq\mathfrak g$ is a subspace with $[\mathfrak g,\mathfrak h]\subseteq\mathfrak h$. The **derived series** is $\mathfrak g^{(0)}=\mathfrak g$ and $\mathfrak g^{(i+1)}=[\mathfrak g^{(i)},\mathfrak g^{(i)}]$, the span of all brackets of elements of $\mathfrak g^{(i)}$. Each $\mathfrak g^{(i)}$ is an ideal, by induction using the Jacobi identity. The Lie algebra is **solvable** if $\mathfrak g^{(n)}=0$ for some $n$. Subalgebras and quotients of solvable algebras are solvable, since the derived series of a subalgebra sits inside the derived series of the algebra, and the derived series of a quotient is the image of the derived series.

For a linear form $\lambda:\mathfrak g\to k$ the **weight space** is
$$
V_\lambda=\{v\in V:\ xv=\lambda(x)v\ \text{for all }x\in\mathfrak g\}.
$$
A nonzero element of $V_\lambda$ is a **common eigenvector** with weight $\lambda$. A **full flag** of submodules is a chain $0=V_0\subset V_1\subset\cdots\subset V_m=V$ of submodules with $\dim V_i=i$. If $v_1,\ldots,v_m$ is a basis with $v_i\in V_i$ for each $i$, then every $\rho(x)$ has an upper triangular matrix in this basis, and conversely such a basis produces a full flag.

**Theorem (Lie).** Let $k$ be algebraically closed of characteristic zero, $\mathfrak g$ a finite-dimensional solvable Lie algebra over $k$ and $V\ne0$ a finite-dimensional $\mathfrak g$-module. Then there is a linear form $\lambda:\mathfrak g\to k$ and $v\ne0$ in $V$ with $xv=\lambda(x)v$ for all $x\in\mathfrak g$. Consequently $V$ has a full flag of submodules, and $V$ has a basis in which every element of $\mathfrak g$ acts by an upper triangular matrix.

## Lemma 1. A solvable algebra has an ideal of codimension one

Let $\mathfrak g\ne0$ be solvable. Then $[\mathfrak g,\mathfrak g]\ne\mathfrak g$, and every subspace $\mathfrak h$ with $[\mathfrak g,\mathfrak g]\subseteq\mathfrak h\subseteq\mathfrak g$ and $\dim\mathfrak g/\mathfrak h=1$ is a solvable ideal of $\mathfrak g$. Such an $\mathfrak h$ exists.

**Proof.** If $[\mathfrak g,\mathfrak g]=\mathfrak g$ then $\mathfrak g^{(i)}=\mathfrak g$ for every $i$ by induction, which contradicts $\mathfrak g^{(n)}=0$ with $\mathfrak g\ne0$. So $[\mathfrak g,\mathfrak g]$ is a proper subspace, and any hyperplane of $\mathfrak g$ containing it is a subspace $\mathfrak h$ of the stated kind. For $x\in\mathfrak g$ and $y\in\mathfrak h$, $[x,y]\in[\mathfrak g,\mathfrak g]\subseteq\mathfrak h$, so $\mathfrak h$ is an ideal. A subalgebra of a solvable algebra is solvable. $\square$

The lemma uses only $\mathfrak g\ne0$ and solvability. The field is arbitrary.

## Lemma 2. The cyclic chain under an ideal weight

Let $\mathfrak h$ be an ideal of $\mathfrak g$, let $V$ be a $\mathfrak g$-module, let $\lambda_0:\mathfrak h\to k$ be linear and let $v\ne0$ satisfy $yv=\lambda_0(y)v$ for all $y\in\mathfrak h$. Fix $x\in\mathfrak g$ and set
$$
U_n=\operatorname{span}\{v,\ xv,\ \ldots,\ x^{n-1}v\},\qquad U=\bigcup_{n\ge0}U_n=k[x]v .
$$
Then for every $y\in\mathfrak h$ and every $i\ge0$,
$$
y\,x^iv\equiv\lambda_0(y)\,x^iv \pmod{U_i}.
$$
Consequently $xU\subseteq U$, $\mathfrak hU\subseteq U$, and if $n=\dim U$ then $v,xv,\ldots,x^{n-1}v$ is a basis of $U$ in which every $y\in\mathfrak h$ has an upper triangular matrix with all diagonal entries equal to $\lambda_0(y)$. In particular
$$
\operatorname{tr}(y|_U)=n\,\lambda_0(y)\qquad\text{for all }y\in\mathfrak h .
$$

**Proof.** The congruence is proved by induction on $i$. For $i=0$ it is the hypothesis $yv=\lambda_0(y)v$ and $U_0=0$. For $i\ge1$ write
$$
y\,x^iv=x\,(y\,x^{i-1}v)+[y,x]\,x^{i-1}v .
$$
By induction $y\,x^{i-1}v=\lambda_0(y)x^{i-1}v+u$ with $u\in U_{i-1}$, so the first term is $\lambda_0(y)x^iv+xu$ and $xu\in U_i$ because $x$ maps $U_{i-1}$ into $U_i$. Since $\mathfrak h$ is an ideal, $[y,x]\in\mathfrak h$, and the induction hypothesis applied to $[y,x]$ gives $[y,x]x^{i-1}v\in\lambda_0([y,x])x^{i-1}v+U_{i-1}\subseteq U_i$. The congruence follows.

The inclusion $xU_n\subseteq U_{n+1}$ is immediate, so $xU\subseteq U$. The congruence shows $yU_{n}\subseteq U_{n}$ for each $n$, so $\mathfrak hU\subseteq U$. Let $n$ be the least integer with $x^nv\in U_n$. Then $v,\ldots,x^{n-1}v$ are linearly independent, $U_n=U_{n+1}=\cdots=U$ by induction, and $\dim U=n\ge1$ because $v\ne0$. In this basis the congruence says that the $j$-th column of $y|_U$ has entry $\lambda_0(y)$ on the diagonal and zeros below it. The trace is the sum of the diagonal entries. $\square$

The lemma does not use the characteristic or the algebraic closure. It uses that $\mathfrak h$ is an ideal, exactly once, to keep $[y,x]$ inside $\mathfrak h$.

## Lemma 3. The trace identity forces the weight to vanish on brackets

Keep the setting of Lemma 2 and assume $\operatorname{char}k=0$. Then $\lambda_0([x,y])=0$ for all $y\in\mathfrak h$. Since $x\in\mathfrak g$ was arbitrary, $\lambda_0$ vanishes on $[\mathfrak g,\mathfrak h]$, and the $\mathfrak h$-weight space
$$
W=\{w\in V:\ yw=\lambda_0(y)w\ \text{for all }y\in\mathfrak h\}
$$
is a $\mathfrak g$-submodule of $V$.

**Proof.** By Lemma 2 the subspace $U$ is stable under $x$ and under every element of $\mathfrak h$. For $y\in\mathfrak h$ the element $[x,y]$ lies in $\mathfrak h$, and the module identity $[x,y]u=x(yu)-y(xu)$ for $u\in U$ says that $[x,y]|_U$ is the commutator of the two endomorphisms $x|_U$ and $y|_U$ of $U$. The trace of a commutator of endomorphisms of a finite-dimensional space is zero, because $\operatorname{tr}(AB)=\operatorname{tr}(BA)$. Lemma 2 applied to the element $[x,y]\in\mathfrak h$ gives
$$
0=\operatorname{tr}([x,y]|_U)=n\,\lambda_0([x,y]),\qquad n=\dim U\ge1 .
$$
In characteristic zero the integer $n$ is invertible in $k$, so $\lambda_0([x,y])=0$.

For the submodule statement let $w\in W$ and $z\in\mathfrak g$. For $y\in\mathfrak h$,
$$
y(zw)=z(yw)+[y,z]w=\lambda_0(y)\,zw+\lambda_0([y,z])\,w=\lambda_0(y)\,zw,
$$
using $[y,z]\in\mathfrak h$, $w\in W$, and the vanishing just proved with $x=z$. Hence $zw\in W$. $\square$

The characteristic hypothesis is used only to cancel the factor $n$. Since $n\le\dim V$, the same argument works in characteristic $p$ whenever $p>\dim V$. The counterexample below has $\dim V=p$ exactly.

## Proof of the common eigenvector

We prove by induction on $d=\dim\mathfrak g$ the statement: for every solvable Lie algebra $\mathfrak g$ of dimension $d$ over $k$ and every nonzero finite-dimensional $\mathfrak g$-module $V$, there exist a linear form $\lambda$ on $\mathfrak g$ and $v\ne0$ with $xv=\lambda(x)v$ for all $x$.

**Base.** If $d=0$ then $\mathfrak g=0$, any $v\ne0$ in $V$ works and $\lambda=0$.

**Step.** Let $d\ge1$. By Lemma 1 choose a solvable ideal $\mathfrak h$ of codimension one and an element $x\in\mathfrak g\setminus\mathfrak h$, so $\mathfrak g=\mathfrak h\oplus kx$ as vector spaces. The space $V$ is a nonzero module over $\mathfrak h$ by restriction, and $\dim\mathfrak h=d-1$. By the induction hypothesis there are a linear form $\lambda_0$ on $\mathfrak h$ and a nonzero $\mathfrak h$-weight vector, so the weight space $W$ of Lemma 3 is nonzero. By Lemma 3, $W$ is stable under $\mathfrak g$, in particular under $x$. Since $k$ is algebraically closed and $0\ne W$ is finite-dimensional, the endomorphism $x|_W$ has an eigenvector: there are $c\in k$ and $w\in W$, $w\ne0$, with $xw=cw$. Define $\lambda$ on $\mathfrak g=\mathfrak h\oplus kx$ by $\lambda(y+tx)=\lambda_0(y)+tc$. This is linear, and
$$
(y+tx)w=\lambda_0(y)w+tcw=\lambda(y+tx)\,w\qquad(y\in\mathfrak h,\ t\in k).
$$
So $w$ is a common eigenvector for $\mathfrak g$ with weight $\lambda$. $\square$

**Where each hypothesis is used.** Solvability enters in Lemma 1 to produce the codimension-one ideal, and again to make the ideal solvable for the induction. Characteristic zero enters only in Lemma 3. Algebraic closure enters only in the eigenvector of $x|_W$. Finite dimension of $V$ enters in Lemma 2 for the trace and in the eigenvector step. Finite dimension of $\mathfrak g$ drives the induction. If $\mathfrak g$ is solvable but infinite-dimensional, the image $\rho(\mathfrak g)\subseteq\mathfrak{gl}(V)$ is a finite-dimensional solvable Lie algebra, a weight of the image composed with $\rho$ is a weight of $\mathfrak g$, so the theorem extends with no change in the conclusion. Fixed Mathlib takes exactly this route, see the remarks.

## Proof of the full flag and the triangular form

We prove by induction on $m=\dim V$ that every finite-dimensional module $V$ over $\mathfrak g$ as in the theorem has a full flag of submodules. For $m=0$ the flag is $0=V_0=V$. For $m\ge1$ the common eigenvector $v$ gives the one-dimensional submodule $V_1=kv$. The quotient $\bar V=V/V_1$ is a $\mathfrak g$-module of dimension $m-1$. If $\bar V=0$ we are done. Otherwise the induction hypothesis gives a full flag $0=\bar V_0\subset\bar V_1\subset\cdots\subset\bar V_{m-1}=\bar V$ of submodules of $\bar V$. Let $\pi:V\to\bar V$ be the projection and set $V_{i+1}=\pi^{-1}(\bar V_i)$ for $0\le i\le m-1$. Each $V_{i+1}$ is a submodule because $\pi$ is a module map, $V_1=\pi^{-1}(0)=kv$ agrees with the previous choice, $\dim V_{i+1}=\dim\bar V_i+1=i+1$, and $V_m=V$. This is a full flag. Choosing $v_1=v$ and lifting a basis vector of each $\bar V_i/\bar V_{i-1}$ to $v_{i+1}\in V_{i+1}$ gives a basis $v_1,\ldots,v_m$ with $xv_i\in V_i=\operatorname{span}(v_1,\ldots,v_i)$ for all $x\in\mathfrak g$, so every $\rho(x)$ is upper triangular. $\square$

**Corollary A. Irreducible modules.** A nonzero module with no submodules other than $0$ and itself has dimension one, because $kv$ is a submodule.

<a id="corollary-b-the-derived-algebra-acts-nilpotently"></a>

**Corollary B. The derived algebra acts nilpotently.** In a triangular basis every element of $[\mathfrak g,\mathfrak g]$ acts by a strictly upper triangular matrix, because the diagonal of a commutator of upper triangular matrices is zero. A strictly upper triangular $m\times m$ matrix $N$ satisfies $N^m=0$. Applied to the adjoint representation $\operatorname{ad}:\mathfrak g\to\mathfrak{gl}(\mathfrak g)$, $\operatorname{ad}(x)y=[x,y]$, this shows that every $x\in[\mathfrak g,\mathfrak g]$ has $\operatorname{ad}(x)$ nilpotent on $\mathfrak g$, hence on $[\mathfrak g,\mathfrak g]$. The conclusion that $[\mathfrak g,\mathfrak g]$ is then a nilpotent Lie algebra is Engel's theorem, which this companion does not prove, see the boundary remarks.

**Corollary C. A chain of ideals.** Applying the flag to the adjoint representation of $\mathfrak g$ gives ideals $0=\mathfrak g_0\subset\mathfrak g_1\subset\cdots\subset\mathfrak g_d=\mathfrak g$ with $\dim\mathfrak g_i=i$. A $\mathfrak g$-submodule of the adjoint module is exactly an ideal.

## Worked example. The affine algebra in a skew basis

Take $\mathfrak a=\operatorname{span}(h,e)$ with $[h,e]=e$ and the module $V=k^2$ given by
$$
H'=\begin{pmatrix}1&0\\ 1&0\end{pmatrix},\qquad E'=\begin{pmatrix}-1&1\\ -1&1\end{pmatrix}.
$$
These are the matrices $H,E$ of the examples conjugated by $P=\begin{pmatrix}1&0\\ 1&1\end{pmatrix}$, but we verify the relation directly. Multiplying,
$$
H'E'=\begin{pmatrix}-1&1\\ -1&1\end{pmatrix}=E',\qquad E'H'=\begin{pmatrix}-1+1&0\\ -1+1&0\end{pmatrix}=0,
$$
so $[H',E']=E'$ and $h\mapsto H'$, $e\mapsto E'$ is a representation. Neither matrix is triangular.

**Lemma 1.** $[\mathfrak a,\mathfrak a]=ke$ has codimension one, so $\mathfrak h=ke$ is the ideal and $x=h$ is the complementary direction.

**Induction for $\mathfrak h=ke$.** This is a one-dimensional algebra, so we need an eigenvector of $E'$. The matrix $E'$ has rank one and trace zero, so its characteristic polynomial is $t^2$ and its only eigenvalue is $0$. The kernel is $\{(a,b):-a+b=0\}=k\,(1,1)^{\mathsf T}$. So $\lambda_0(e)=0$ and the $\mathfrak h$-weight space is $W=k\,(1,1)^{\mathsf T}$.

**Lemmas 2 and 3 on this chain.** Take $v=(1,1)^{\mathsf T}$ and $x=h$. Then $H'v=(1,1)^{\mathsf T}=v$, so $U=k[x]v=kv$, $n=1$, and the trace identity reads $0=\operatorname{tr}([H',E']|_U)=1\cdot\lambda_0([h,e])=\lambda_0(e)$, which agrees with $\lambda_0(e)=0$. Lemma 3 predicts that $W$ is $H'$-stable, and indeed $H'v=v$.

**Eigenvector step.** On $W=kv$ the operator $H'$ acts by $c=1$. The weight is $\lambda(h)=1$, $\lambda(e)=0$, and $v$ is a common eigenvector: $H'v=v$, $E'v=0$.

**Flag and triangular basis.** $V_1=kv$, $V_2=V$. Choose $v_1=v=(1,1)^{\mathsf T}$ and $v_2=(0,1)^{\mathsf T}$. Then $H'v_2=(0,0)^{\mathsf T}=0$ and $E'v_2=(1,1)^{\mathsf T}=v_1$. In the basis $(v_1,v_2)$,
$$
h\mapsto\begin{pmatrix}1&0\\ 0&0\end{pmatrix},\qquad e\mapsto\begin{pmatrix}0&1\\ 0&0\end{pmatrix},
$$
which are the matrices $H,E$ from the examples. The diagonal of $e$ is zero, as Corollary B requires for an element of $[\mathfrak a,\mathfrak a]$.

**A chain of length two.** The chain in Lemma 2 has length one above because the weight space of the ideal was a line. Let $\mathfrak a$ act on $k^2$ by $e\mapsto0$ and $h\mapsto N=\begin{pmatrix}0&1\\ 0&0\end{pmatrix}$. The relation $[N,0]=0$ holds, so this is a module. The ideal $ke$ acts by zero, its weight is $\lambda_0=0$, and $W=V$. Starting from $v=e_2$, the chain is $v=e_2$, $xv=Ne_2=e_1$, $x^2v=0$, so $U=V$ and $n=2$. Every $y\in ke$ acts on $U$ by the zero matrix, whose trace is $2\lambda_0(y)=0$. The eigenvector of $N$ on $W$ is $e_1$ with $c=0$, so the weight is $\lambda=0$ and the flag is $ke_1\subset k^2$.

## Counterexamples with one hypothesis removed

**Without algebraic closure.** Over $k=\mathbb R$ take $\mathfrak g=\mathbb R x$ acting on $\mathbb R^2$ by the rotation $X=\begin{pmatrix}0&-1\\ 1&0\end{pmatrix}$. The algebra is abelian, so $[x,x]=0$ and $[X,X]=0$, and the representation is valid. The derived series is $\mathfrak g^{(1)}=0$, so $\mathfrak g$ is solvable. A common eigenvector would be a real eigenvector of $X$, but $\det(tI-X)=t^2+1$ has no real root. The proof breaks exactly at the eigenvector step: $W=V$ is $x$-stable, and $x|_W$ has no eigenvalue in $k$. Over $\mathbb C$ the same matrix has eigenvectors $(1,\mp i)^{\mathsf T}$ with eigenvalues $\pm i$.

**Without characteristic zero.** Let $k$ be algebraically closed of characteristic $p>0$. Let $V=k[t]/(t^p-1)$ with basis $v_i=t^i$ for $0\le i\le p-1$. Define $y$ as multiplication by $t$ and $x=t\,\frac{d}{dt}$. Both are well defined on the quotient: multiplication by $t$ preserves the ideal $(t^p-1)$, and $\frac{d}{dt}(t^p-1)=pt^{p-1}=0$ in characteristic $p$, so $\frac{d}{dt}$ maps the ideal into itself. On the basis,
$$
x\,v_i=i\,v_i,\qquad y\,v_i=v_{i+1}\ \ (\text{indices modulo }p),
$$
where $i$ is read in $k$. Let $\mathfrak g=\operatorname{span}(x,y)$ with $[x,y]=y$. The relation holds on $V$: for each $i$,
$$
[x,y]v_i=x\,v_{i+1}-y\,(i\,v_i)=(i+1)v_{i+1}-i\,v_{i+1}=v_{i+1}=y\,v_i,
$$
and for $i=p-1$ the scalar $(p-1)+1=p$ equals $0$ in $k$, which is the index $0$ of $v_0$, so the formula is consistent modulo $p$. The algebra is solvable: $[\mathfrak g,\mathfrak g]=ky$ and $[ky,ky]=0$. It is the same abstract algebra as the affine algebra $\mathfrak a$ above.

There is no common eigenvector. A common eigenvector $w$ is an eigenvector of $y$. Since $y^p=1$ on $V$ and $t^p-1=(t-1)^p$ in characteristic $p$, the only eigenvalue of $y$ is $1$. The matrix of $y-1$ is a cyclic permutation matrix minus the identity, which has rank $p-1$, so the eigenspace is the line spanned by $w=\sum_{i=0}^{p-1}v_i$. But $xw=\sum_i i\,v_i$ has coefficient $0$ at $v_0$ and coefficient $1$ at $v_1$, so $xw$ is not a multiple of $w$ when $p\ge2$. Hence $V$ has no one-dimensional submodule. Any proper nonzero submodule would contain an eigenvector of $y$, hence the line $kw$, hence $xw$, hence all of $V$ since $w,xw,\ldots,x^{p-1}w$ span $V$ as shown next, so the module is irreducible of dimension $p$.

The proof breaks exactly in Lemma 3. The ideal is $\mathfrak h=ky$ with weight $\lambda_0(y)=1$ and weight space $W=kw$. The chain from $w$ under $x$ is all of $V$, because $x$ is diagonal with the $p$ distinct eigenvalues $0,1,\ldots,p-1$ and $w$ has every coefficient nonzero, so the vectors $x^jw=\sum_i i^jv_i$ for $0\le j\le p-1$ are related to the basis by an invertible Vandermonde matrix. So $n=p$ and the trace identity reads $0=\operatorname{tr}(y|_V)=p\,\lambda_0(y)=p$, which is true in $k$ but says nothing. The weight $\lambda_0([x,y])=\lambda_0(y)=1$ does not vanish, and $W$ is not $x$-stable. The dimension $\dim V=p$ is the smallest for which this can happen, since Lemma 3 holds whenever $p>\dim V$.

**Without solvability.** The algebra $\mathfrak{sl}_2(\mathbb C)$ acting on $\mathbb C^2$ has no invariant line, since $\begin{pmatrix}0&1\\ 0&0\end{pmatrix}$ and $\begin{pmatrix}0&0\\ 1&0\end{pmatrix}$ have the distinct kernels $\mathbb Ce_1$ and $\mathbb Ce_2$. Here $[\mathfrak g,\mathfrak g]=\mathfrak g$ and Lemma 1 fails.

## Remarks

**Engel's theorem, boundary only.** Engel's theorem says that if $V\ne0$ is finite-dimensional over any field and $\mathfrak g\subseteq\mathfrak{gl}(V)$ is a Lie subalgebra all of whose elements are nilpotent endomorphisms, then there is $v\ne0$ with $\mathfrak gv=0$; equivalently a finite-dimensional Lie algebra is nilpotent if and only if every $\operatorname{ad}(x)$ is nilpotent. Its proof is also an induction through a codimension-one ideal, but the ideal is produced differently, by a maximal subalgebra and the nilpotency of $\operatorname{ad}$, and no trace identity, no characteristic hypothesis and no algebraic closure are needed, because a nilpotent operator has the eigenvalue $0$ over every field. Lie's theorem needs both field hypotheses and gives in exchange the eigenvalues $\lambda(x)$ for all of $\mathfrak g$. Corollary B above feeds Engel's theorem: it shows every element of $[\mathfrak g,\mathfrak g]$ is $\operatorname{ad}$-nilpotent, and Engel then says $[\mathfrak g,\mathfrak g]$ is a nilpotent Lie algebra. The companion proves Corollary B and states, without proof, that Engel's theorem completes the deduction. Fixed Mathlib has a separate weight-space existence theorem for nilpotent Lie algebras over a field of any characteristic, and the two theorems cross-reference each other, see the source map.

The proof and the application to Corollary B are in the [Engel companion](12-engel-nilpotent-lie-algebras.md).

**The Lie–Kolchin theorem, boundary only.** For a connected solvable linear algebraic group $G$ over an algebraically closed field $k$ of any characteristic, every nonzero finite-dimensional rational representation has a $G$-stable line, and so $G$ is conjugate into the upper triangular group. This is the group analogue of the theorem above, and in characteristic zero the Lie algebra of such a $G$ is solvable, so Lie's theorem gives the infinitesimal version. The companion does not prove the group statement. Two differences in the hypotheses are worth noting. Connectedness is essential for groups and has no Lie algebra analogue: the finite group $S_3$ is solvable, but its two-dimensional irreducible representation over $\mathbb C$ has no invariant line. The group theorem holds in every characteristic, and the standard route in positive characteristic is the Borel fixed point theorem rather than a trace identity. The companion makes no claim about either algebraic-group theorem.

**Weights and the quotient.** The weight $\lambda$ obtained in the proof vanishes on $[\mathfrak g,\mathfrak g]$, as in the examples, so weights of a solvable algebra are linear forms on the abelian quotient $\mathfrak g/[\mathfrak g,\mathfrak g]$. In the affine example this quotient is spanned by the class of $h$, and the weights $\lambda(h)\in k$ are the diagonal entries of $H$ in a triangular basis.

**Fixed Mathlib.** The pinned Mathlib contains a formal proof of Lie's theorem as the existence of a nontrivial weight space, for a solvable Lie algebra over a field of characteristic zero and a finite-dimensional module on which every element acts triangularizably. Algebraic closure is replaced by this triangularizability hypothesis, which it supplies as an instance over an algebraically closed field. Its trace step proves that the shifted operator is nilpotent on the cyclic chain and uses that the trace of a nilpotent endomorphism is nilpotent, which over a domain of characteristic zero forces the weight of the bracket to vanish. Its induction reduces to the image of the Lie algebra in the endomorphisms of the module, so it does not assume the Lie algebra to be finite-dimensional. The present proof is the classical one and does not rely on the formal proof. Which declarations were read, with lines and the reading boundary, is recorded in the source map. [Sources and reading boundary](../sources/SOURCES.md#ch12-lie-theorem-sources)
