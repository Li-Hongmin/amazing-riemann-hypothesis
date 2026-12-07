# Why semisimple Lie algebras have completely reducible finite-dimensional modules

**Chapter 12 · P14 representation companion · [Expository]**

## Motivation

Given a submodule $U\subset V$, a basis of $U$ extended to a basis of $V$ puts every action matrix in block upper triangular form. Can one choose the extra basis vectors so that every matrix is block diagonal? Such a choice gives a single invariant complement for the whole action. Weyl's theorem guarantees one over $\mathbb C$ when the acting Lie algebra is finite-dimensional and semisimple.

The off-diagonal block measures the failure of a linear section of $V\to V/U$ to respect the action. It satisfies a relation forced by the bracket. We will use a trace pairing to solve that relation and correct the section on the original vector spaces. The structural inputs are the matrix trace lemma from the Cartan companion and the decomposition into non-abelian simple ideals. The Lie and Engel results enter through the earlier Cartan proof. [Lie](12-lie-theorem-solvable-lie-algebras.md) · [Engel](12-engel-nilpotent-lie-algebras.md) · [Cartan](12-cartan-trace-criteria.md#the-trace-lemma) · [Simple ideals](13-orthogonal-ideals-and-semisimplicity.md#proof-of-the-structure-theorem-expository)

## Examples

### The standard module of the traceless two-by-two algebra

Let $L=\mathfrak{sl}_2(\mathbb C)$ act by matrix multiplication on $S=\mathbb C^2$ with basis $u,v$. The matrices and their brackets are
$$
e=\begin{pmatrix}0&1\\0&0\end{pmatrix},\qquad
f=\begin{pmatrix}0&0\\1&0\end{pmatrix},\qquad
h=\begin{pmatrix}1&0\\0&-1\end{pmatrix},\qquad
[h,e]=2e,\quad [h,f]=-2f,\quad [e,f]=h.
$$
The action satisfies $eu=fv=0$, $ev=u$, $fu=v$, $hu=u$, and $hv=-v$. A stable line must be an eigenspace of $h$. The line $\mathbb C u$ is moved by $f$ and $\mathbb C v$ by $e$, so $S$ is irreducible. Its only submodules are $0$ and $S$, with projections $0$ and $I_S$. Semisimplicity of $L$ follows from the Killing matrix calculation in the Cartan companion. [Killing matrix](12-cartan-trace-criteria.md#traceless-two-by-two-matrices)

### The tensor square and its projections

On $T=S\otimes S$ let $x(a\otimes b)=xa\otimes b+a\otimes xb$. Operators on different factors commute, so the commutator on $T$ is the action of the Lie bracket. Set
$$
A=u\otimes u,\qquad B=u\otimes v+v\otimes u,\qquad
D=v\otimes v,\qquad J=u\otimes v-v\otimes u .
$$

| Vector | Action of $h$ | Action of $e$ | Action of $f$ |
|---|---|---|---|
| $A$ | $2A$ | $0$ | $B$ |
| $B$ | $0$ | $2A$ | $2D$ |
| $D$ | $-2D$ | $B$ | $0$ |
| $J$ | $0$ | $0$ | $0$ |

The four vectors are a basis since $u\otimes v=(B+J)/2$ and $v\otimes u=(B-J)/2$. Thus $T=\langle A,B,D\rangle\oplus\mathbb C J$ is an invariant direct sum. In the first summand the three eigenvalues of $h$ are distinct. If a stable subspace contains a vector with nonzero component of weight $\lambda$, applying the polynomial $\prod_{\mu\ne\lambda}(h-\mu I)/(\lambda-\mu)$, over the other two weights, extracts that component. The nonzero arrows of $e$ and $f$ in the table then reach all three basis vectors. Hence the first summand is irreducible, and $\mathbb C J$ is the trivial irreducible.

The flip $\tau(a\otimes b)=b\otimes a$ commutes with the diagonal action by its two-term formula. The projections onto the displayed symmetric and alternating summands are $P_+=(I_T+\tau)/2$ and $P_-=(I_T-\tau)/2$. In the ordered tensor basis $(u\otimes u,u\otimes v,v\otimes u,v\otimes v)$ they send a vector $(a,b,c,d)$ to
$$
P_+(a,b,c,d)=\left(a,\frac{b+c}{2},\frac{b+c}{2},d\right),
\qquad
P_-(a,b,c,d)=\left(0,\frac{b-c}{2},\frac{c-b}{2},0\right).
$$
The flip satisfies $\tau^2=I_T$. Consequently both maps are idempotent, their sum is the identity, and their product is zero.

### A stable line without a stable complement

Let the abelian Lie algebra $\mathbb C x$ act on $\mathbb C a\oplus\mathbb C b$ by $xa=0$ and $xb=a$. This is a representation because the matrices for all elements are multiples of the same matrix. Every complementary line to $\mathbb C a$ has a generator $b+ta$. Its image under $x$ is $a$, which lies in $\mathbb C a$ and is nonzero. Thus the line is never stable. Both the stable line and its quotient carry the zero action, yet the original module does not split.

## Definitions

All spaces and Lie algebras in the theorem are finite-dimensional over $\mathbb C$. A representation on $M$ is a Lie homomorphism $\rho_M:\mathfrak g\to\operatorname{End}_{\mathbb C}(M)$, where the bracket on endomorphisms is the commutator. Write $xm=\rho_M(x)m$. A submodule is stable under all these operators. A nonzero module with only the zero and full submodules is **irreducible**. A **completely reducible** module is an internal direct sum of irreducible submodules, with the empty direct sum allowed. Here **semisimple Lie algebra** means that the solvable radical is zero.

For a coefficient module $M$, a **one-cocycle** is a linear map $c:\mathfrak g\to M$ satisfying $c([x,y])=x c(y)-y c(x)$. For $m\in M$ the map $x\mapsto xm$ is a **coboundary** by the representation identity. The quotient of cocycles by coboundaries is denoted $H^1(\mathfrak g,M)$.

**Weyl's theorem.** If $\mathfrak g$ is semisimple, every finite-dimensional $\mathfrak g$-module $V$ is completely reducible. In fact, each submodule $U\subset V$ admits a stable vector-space complement in $V$.

## Lemma 1. The trace pairing on the action image

For any representation on $M$, let $B_M(a,b)=\operatorname{tr}_M(ab)$ on the image $\mathfrak h=\rho_M(\mathfrak g)\subseteq\operatorname{End}(M)$. If $\mathfrak g$ is semisimple, then $B_M$ on $\mathfrak h$ is symmetric, invariant and nondegenerate.

**Proof.** The simple-ideal decomposition writes $\mathfrak g=\bigoplus_j\mathfrak g_j$. Its ideal correspondence expresses $\ker\rho_M$ as a sum of some of these factors. The sum $\mathfrak s$ of the remaining factors is an ideal that maps isomorphically onto $\mathfrak h$. Distinct factors commute since their bracket lies in their intersection. In particular $\mathfrak h$ is semisimple.

Cyclicity gives symmetry and
$$
B_M([z,a],b)=\operatorname{tr}_M(zab-azb)=-B_M(a,[z,b]).
$$
Thus $R=\{a\in\mathfrak h:B_M(a,\mathfrak h)=0\}$ is an ideal of $\mathfrak h$. On the inclusion $R\subseteq\operatorname{End}(M)$, the trace vanishes on $R\times[R,R]$ by definition of $R$. This inclusion is faithful, so the matrix trace lemma of Cartan makes $R$ solvable. The solvable radical of $\mathfrak h$ is zero, so $R=0$. Via $\mathfrak s\simeq\mathfrak h$ we can use this pairing on $\mathfrak s$, where it is $\operatorname{tr}_M(\rho_M(a)\rho_M(b))$. $\square$

## Lemma 2. The Casimir contraction on an irreducible module

If $M$ is irreducible over the semisimple $\mathfrak g$, every one-cocycle with values in $M$ is a coboundary.

**Proof.** Every non-abelian simple ideal equals its bracket span, which is a nonzero ideal within it. Summing gives $[\mathfrak g,\mathfrak g]=\mathfrak g$, including the case $\mathfrak g=0$. For a trivial action, the cocycle vanishes on all brackets, hence vanishes on $\mathfrak g$.

For a nontrivial action, take $\mathfrak s$ and the nondegenerate form $B=B_M$ on it from Lemma 1. Let $a_i$ and $b_i$ be dual bases of $\mathfrak s$ with $B(a_i,b_j)=\delta_{ij}$. For $x\in\mathfrak g$, the invariance identity holds on $\mathfrak s$ also when $x$ belongs to the kernel of the action, since that ideal commutes with $\mathfrak s$. The tensor $\Omega=\sum_i a_i\otimes b_i$ corresponds to the identity under $a\otimes b\mapsto (w\mapsto a B(b,w))$. Under this identification the action of $x$ on the two slots corresponds to the commutator with $\operatorname{ad}(x)|_{\mathfrak s}$, by invariance of $B$. Thus
$$
\sum_i \bigl([x,a_i]\otimes b_i+a_i\otimes[x,b_i]\bigr)=0 .
$$
The Casimir operator on $M$ is $C=\sum_i\rho_M(a_i)\rho_M(b_i)$. Applying the product of the action operators to the tensor identity gives $[\rho_M(x),C]=0$. An eigenvalue $\lambda$ exists over $\mathbb C$. Its nonzero eigenspace is a submodule, hence equals $M$ by irreducibility. The trace fixes this scalar:
$$
\lambda\dim M=\operatorname{tr}_M(C)=\sum_i B(a_i,b_i)=\dim\mathfrak s>0 .
$$

For a cocycle $c$, put $m=\sum_i a_i c(b_i)$. The cocycle identity gives $x c(b_i)=c([x,b_i])+b_i c(x)$. Then
$$
xm=\sum_i [x,a_i]c(b_i)+\sum_i a_i c([x,b_i])+\sum_i a_i b_i c(x)=C c(x).
$$
The first two sums cancel by applying the linear map $a\otimes b\mapsto a c(b)$ to the tensor identity. Consequently $c(x)=x(m/\lambda)$ for every $x$. $\square$

## Lemma 3. Passage to arbitrary coefficient modules

For any finite-dimensional module $M$ over semisimple $\mathfrak g$, $H^1(\mathfrak g,M)=0$.

**Proof.** Induct on $\dim M$. The zero module and irreducibles are settled. Otherwise choose a nonzero proper submodule $N$ and let $q:M\to M/N$ be the quotient map. The composite $qc$ is a cocycle by equivariance of $q$. Induction gives $qc(x)=x\bar m$ for some $\bar m\in M/N$. Choose a vector $m\in M$ lifting $\bar m$. The map $r(x)=c(x)-xm$ is a cocycle and has image in $N$. As the action on $N$ is the restricted action, induction gives $r(x)=xn$ for some $n\in N$. Hence $c(x)=x(m+n)$. The only lift in this induction is a vector in a quotient. This is the first Whitehead lemma in the required setting. $\square$

## Proof of Weyl's theorem

Let $i:U\to V$ be the inclusion and $q:V\to W=V/U$ the quotient map. For $M=\operatorname{Hom}_{\mathbb C}(W,U)$ define
$$
(x\cdot A)(w)=\rho_U(x)A(w)-A(\rho_W(x)w).
$$
In the commutator of the two actions on $M$, left and right compositions commute with each other. The left compositions give $\rho_U([x,y])A$, and the right compositions give $-A\rho_W([x,y])$. Thus this defines a finite-dimensional coefficient module.

Take any linear section $s:W\to V$ of $q$. Since $q$ is equivariant and $qs=I_W$, the map
$$
i\,c(x)=\rho_V(x)s-s\rho_W(x)
$$
lands in $\ker q=i(U)$ and defines $c(x)\in M$. In the linear coordinates $(u,w)\mapsto i(u)+s(w)$ the action of $x$ has diagonal blocks $\rho_U(x)$ and $\rho_W(x)$ and upper-right block $c(x)$. The upper-right block of the commutator of the actions of $x,y$ is
$$
\rho_U(x)c(y)+c(x)\rho_W(y)-\rho_U(y)c(x)-c(y)\rho_W(x)
=x\cdot c(y)-y\cdot c(x).
$$
This equals $c([x,y])$, so $c$ is a cocycle. Any other linear section has the form $s+iA$ for $A\in M$ and changes $c$ by $x\mapsto x\cdot A$. Thus the class of $c$ is independent of the chosen section and vanishes exactly when a module section exists.

By Lemma 3 choose $A\in M$ such that $c(x)=x\cdot A$ for all $x$. The map $s'=s-iA$ still satisfies $qs'=I_W$, and
$$
\rho_V(x)s'-s'\rho_W(x)=i\bigl(c(x)-x\cdot A\bigr)=0 .
$$
This is a section of the original short exact sequence. Its image is stable. For each $v\in V$, the vector $v-s'qv$ is in $i(U)$, and $q$ is injective on $s'(W)$. Hence $V=i(U)\oplus s'(W)$, with the projection onto $i(U)$ given by $I_V-s'q$.

If $V\ne0$, choose a nonzero submodule of least positive dimension. It is irreducible and the construction supplies its stable complement. Repeat on the complement, whose dimension is smaller. This proves the finite direct sum assertion. $\square$

## Remarks

**Why the trace depends on the module.** An irreducible coefficient module may kill whole simple factors. Restricting to the acting ideal gives a nondegenerate trace pairing whose Casimir has trace $\dim\mathfrak s$. Its scalar follows from this normalization and the dimension of $M$. In the standard $\mathfrak{sl}_2$ example, the basis $(e,f,h)$ has dual $(f,e,h/2)$ under the standard-module trace form. Its Casimir is $C_S=ef+fe+h^2/2=(3/2)I_S$. Using the same trace form and the diagonal action on the tensor square gives $C_T=4I$ on $\langle A,B,D\rangle$ and zero on $\mathbb C J$, by the action table. Thus $P_+=C_T/4$ and $P_-=I_T-C_T/4$ also recover the two projections. The adjoint representation and its Killing form enter through the inherited structure results.

**The operator-set interface.** For a finite-dimensional Lie module $M$, put $\mathcal S=\{I_M+\rho_M(x):x\in\mathfrak g\}$. Stability for $\mathcal S$ is equivalent to Lie stability, and its common fixed space is $M^{\mathfrak g}=\{m:xm=0\ \text{for all }x\}$. Weyl’s theorem supplies the stable-complement hypothesis of the operator-set projection in A2 for this choice. The shift by the identity matters because its interface tests $s m=m$. The difference span in that interface becomes the span of all $xm$. [Projection from stable complements](09-reynolds-from-complements.md)

**From Lie actions to matrix groups and their polynomial rings.** For a connected complex matrix Lie group with semisimple Lie algebra and an existing holomorphic finite-dimensional representation, a stable subspace for the differential stays stable under the exponentials and hence under the group they generate. Conversely group stability implies stability under differentiation. This gives the complement property for such a representation and, in particular, the classical input to $\mathrm{SS}$ on the defining columns if the matrix group has those hypotheses. A disconnected action requires control of the extra components, and deriving $\mathrm{SS}$ this way leaves A2's separate $\mathrm{IsPre}$ conditions to verify. [Connected matrix group argument](12-lie-flag-to-triangular-matrix-groups.md) · [Etingof, Corollary 11.2, p. 62](https://ocw.mit.edu/courses/18-745-lie-groups-and-lie-algebras-i-fall-2020/mit18_745_f20_lec11.pdf#page=1)

Left translation of matrix polynomials preserves homogeneous degree. For a connected complex matrix Lie group as above, the inverse-translation action on each homogeneous degree is a holomorphic finite-dimensional representation. The whole polynomial module is the algebraic direct sum of these degrees. To supply the operator-set hypothesis on the whole ring one must use this spanning property as well as the result on each degree. In a module that is a sum of simple submodules, start with any stable $U$ and take, by Zorn's lemma, a maximal direct sum $D$ of a subfamily of the simple submodules satisfying $U\cap D=0$. Chain unions satisfy both conditions because every relation involves finitely many summands. If $U+D$ is proper, a simple summand in the spanning family lies outside $U+D$. Its intersection with $U+D$ is zero by simplicity, so it can be added to $D$, a contradiction. Therefore $U\oplus D$ is the whole module, even when $U$ mixes degrees. A2's own polynomial proof [Lean, read] starts from $\mathrm{IsPre}$ and $\mathrm{SS}$, builds semisimple dual tensor powers, and uses equivariant images spanning the homogeneous components to obtain the full complement input for its Reynolds operator. [A2 declarations and hypotheses](../sources/SOURCES.md#ch12-weyl-reducibility-sources)

**Source scope.** The pinned Mathlib bodies supply Lie and Hom actions, the invariant trace identity, a cochain differential, and adjoint structural results [Lean, read]. The source search did not locate a general Weyl splitting or first Whitehead vanishing proof for arbitrary finite-dimensional Lie modules at this pin. The Cartan and simple-ideal companions provide the inherited mathematical inputs. Independent review of this lesson is [Open]. [Source register](../sources/SOURCES.md#ch12-weyl-reducibility-sources) · [Etingof, Lecture 18, pp. 96–100](https://ocw.mit.edu/courses/18-745-lie-groups-and-lie-algebras-i-fall-2020/mit18_745_f20_lec18.pdf)
