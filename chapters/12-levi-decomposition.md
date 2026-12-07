# Levi decomposition: splitting a solvable radical

**Chapter 12 companion · P14 representation theory · [Expository]**

## Motivation

A Lie algebra $\mathfrak g$ can contain a large solvable ideal and still have a semisimple quotient. Passing to the quotient tells us what the semisimple part looks like abstractly. Levi's theorem puts a copy of that quotient inside the original algebra. The distinction matters for representations. In any $\mathfrak g$-module the copy acts by restriction, and its action must be compatible with the action of the radical through the mixed brackets.

A linear section of the quotient comes from lifting a basis. To make it a Lie section we must solve bracket equations. The second Whitehead lemma solves exactly such equations when the kernel is abelian. The main step of this chapter is to find an abelian-kernel extension **inside** the original algebra and use its splitting to complement the whole solvable radical.

## An example to keep in mind

In the complex block upper triangular algebra of sizes $(2,1)$, let
$$
X=\begin{pmatrix} A&v\\0&b\end{pmatrix}.
$$
The quotient map $X\mapsto A-\frac{\operatorname{tr}(A)}2 I_2$ lands in $\mathfrak{sl}_2(\mathbb C)$. It preserves brackets because the upper-left block of a commutator is $[A,A']$, and scalar matrices commute with every matrix. The map has a Lie section $A_0\mapsto\operatorname{diag}(A_0,0)$. Its kernel consists of matrices with $A=aI_2$. The commutator of two such matrices has only an upper-right block, $(a-b)v'-(a'-b')v$. Matrices supported on that block commute with each other. The kernel is therefore solvable and is nonabelian, as the pair with $a=1$, $b=0$, $v=0$ and a nonzero $v'$ shows. Since $\mathfrak{sl}_2(\mathbb C)$ is simple, this kernel is exactly the solvable radical by Lemma 1 below.

## Definitions and classical inputs

Throughout the existence proof and the complex examples, the ground field is $\mathbb C$ and every Lie algebra and module is finite-dimensional. The final characteristic-three example has its own field $\mathbb F_3$. For subspaces $U,V$, write $[U,V]$ for the linear span of their brackets. The derived series of a Lie algebra $L$ is $D^0L=L$ and $D^{j+1}L=[D^jL,D^jL]$. If some $D^jL=0$, we call $L$ solvable. Its solvable radical, written $\operatorname{rad} L$, is its largest solvable ideal. Here semisimple means $\operatorname{rad} L=0$, so the zero algebra is semisimple. We will prove that the largest ideal exists.

A **Levi subalgebra** of $\mathfrak g$ is a Lie subalgebra $\mathfrak s$ complementary as a vector space to $\mathfrak r=\operatorname{rad}\mathfrak g$. Its restriction to the quotient is then a Lie isomorphism $\mathfrak s\to\mathfrak g/\mathfrak r$. Once we know the quotient is semisimple, so is every such complement.

The direct input to the splitting proof is Whitehead II, including the preceding companion's lemma on abelian-kernel extensions. In its finite-dimensional complex form, $H^2(L,V)=0$ for a semisimple $L$ and any $L$-module $V$. We use the left-action differential
$$
(dt)(x,y)=x\cdot t(y)-y\cdot t(x)-t([x,y]).
$$
The Cartan criteria and the decomposition into simple ideals apply over $\mathbb C$. The Engel theorem applies there as well. These are background for the existing structure and vanishing chapters. The complex Weyl theorem and Whitehead I are inputs to the existing proof of Whitehead II. The induction below uses the degree-two statement directly. All quotients, kernels and sections in the induction are complex, so no scalar extension or descent is needed. [Cartan criteria](12-cartan-trace-criteria.md) · [Engel's theorem](12-engel-nilpotent-lie-algebras.md) · [Simple ideals](13-orthogonal-ideals-and-semisimplicity.md) · [Weyl and Whitehead I](12-weyl-complete-reducibility.md) · [Whitehead II](12-second-whitehead-lemma.md#the-second-whitehead-lemma)

<a id="levi-radical-lemmas"></a>

## Lemma 1. The radical and its quotient

**Lemma.** The largest solvable ideal $\mathfrak r$ exists and $\mathfrak g/\mathfrak r$ is semisimple. If $\mathfrak a\subseteq\mathfrak r$ is an ideal of $\mathfrak g$, then
$$
\operatorname{rad}(\mathfrak g/\mathfrak a)=\mathfrak r/\mathfrak a.
$$

**Proof.** A surjective Lie map $f:L\to M$ sends $D^jL$ onto $D^jM$. This holds for $j=0$ and passes to the next term because each bracket in $D^jM$ can be lifted with both entries in $D^jL$. In particular a quotient of a solvable algebra is solvable. Also, if $I$ is an ideal and $L/I$ and $I$ are solvable, there are $a,b$ with $D^aL\subseteq I$ and $D^bI=0$. Inductively $D^{a+j}L\subseteq D^jI$, giving $D^{a+b}L=0$.

If $I,J$ are solvable ideals of $\mathfrak g$, then $(I+J)/I$ is the image of $J$ and is solvable. Hence $I+J$ is solvable. Choose a solvable ideal of largest dimension, which is possible because the zero ideal is solvable and the dimensions are bounded. Adding any solvable ideal cannot increase its dimension. Thus the chosen ideal contains every solvable ideal and is the unique largest one.

For an ideal $\mathfrak a\subseteq\mathfrak r$, the image $\mathfrak r/\mathfrak a$ is a solvable ideal of $\mathfrak g/\mathfrak a$. If $J$ is any solvable ideal of that quotient, its inverse image is an ideal of $\mathfrak g$ and is solvable by the extension argument, with kernel $\mathfrak a$ and quotient $J$. The inverse image is therefore contained in $\mathfrak r$. It follows that $J\subseteq\mathfrak r/\mathfrak a$. Taking $\mathfrak a=\mathfrak r$ gives the semisimple quotient. The same extension argument shows that a solvable kernel of a surjection onto a semisimple algebra is the full radical, since the image of the radical is a solvable ideal of the target. $\square$

## Lemma 2. A minimal ideal in the radical is abelian

**Lemma.** If $\mathfrak r\ne0$, it contains a nonzero ideal $\mathfrak a$ of $\mathfrak g$ that is minimal among the nonzero ideals of $\mathfrak g$. Every such $\mathfrak a$ is abelian.

**Proof.** Choose an ideal in $\mathfrak r$ of smallest positive dimension. It is solvable since its derived terms are contained in those of $\mathfrak r$. By Jacobi, $[\mathfrak a,\mathfrak a]$ is an ideal of $\mathfrak g$. In fact for $x\in\mathfrak g$ and $a,b\in\mathfrak a$,
$$
[x,[a,b]]=[[x,a],b]+[a,[x,b]]\in[\mathfrak a,\mathfrak a].
$$
If $[\mathfrak a,\mathfrak a]=\mathfrak a$, the derived series of $\mathfrak a$ would be constantly $\mathfrak a$. Thus its first derived ideal is proper. Minimality gives $[\mathfrak a,\mathfrak a]=0$. $\square$

<a id="levi-splitting-theorem"></a>

## Theorem. Levi splitting

**Theorem.** For a finite-dimensional complex Lie algebra $\mathfrak g$ with solvable radical $\mathfrak r$, the original projection $\pi:\mathfrak g\to\mathfrak g/\mathfrak r$ has a Lie algebra right inverse. Its image $\mathfrak s$ is semisimple, and $\mathfrak g\simeq\mathfrak r\rtimes\mathfrak s$ for the adjoint action on $\mathfrak r$.

**Proof.** Induct on $\dim\mathfrak g$. If $\mathfrak r=0$, use the inverse to the quotient by zero. This includes $\mathfrak g=0$. Otherwise choose $\mathfrak a$ by Lemma 2 and let $q:\mathfrak g\to\bar{\mathfrak g}=\mathfrak g/\mathfrak a$. By Lemma 1, the radical of $\bar{\mathfrak g}$ is $\bar{\mathfrak r}=\mathfrak r/\mathfrak a$. The induction hypothesis gives a semisimple Lie subalgebra $\bar{\mathfrak s}\subseteq\bar{\mathfrak g}$ with
$$
\bar{\mathfrak g}=\bar{\mathfrak r}\oplus\bar{\mathfrak s}
\qquad\text{as vector spaces}.
$$
Set $\mathfrak h=q^{-1}(\bar{\mathfrak s})$. It is a Lie subalgebra since $q$ preserves brackets, and the restriction $p=q|_{\mathfrak h}$ gives the exact sequence
$$
0\longrightarrow\mathfrak a\xrightarrow{i}\mathfrak h
 \xrightarrow{p}\bar{\mathfrak s}\longrightarrow 0.
$$
Here $i$ is the inclusion, $\ker p=\mathfrak a$, and $p$ is surjective because any lift of an element of $\bar{\mathfrak s}$ belongs to $\mathfrak h$. This argument also covers the solvable case, where $\bar{\mathfrak s}=0$.

Choose a linear section $\sigma$ of $p$. The abelian kernel is a $\bar{\mathfrak s}$-module with $x\cdot a=[\sigma(x),a]$. Changing the lift of $x$ brackets $a$ with an element of the same abelian ideal, so the action is independent of the lift. By the inherited extension lemma the alternating map
$$
i(c_\sigma(x,y))=[\sigma(x),\sigma(y)]-\sigma([x,y])
$$
is a two-cocycle for this action and determines the class of this very exact sequence. By Whitehead II applied to the semisimple $\bar{\mathfrak s}$ and the finite-dimensional complex module $\mathfrak a$, there is a linear $t:\bar{\mathfrak s}\to\mathfrak a$ with $c_\sigma=dt$. Put $\sigma_0=\sigma-i t$. Then $p\sigma_0=\mathrm{id}$ since $pi=0$. The cross terms in its defect contribute $-x\cdot t(y)+y\cdot t(x)$, the kernel-kernel bracket is zero, and subtracting $\sigma_0([x,y])$ adds $t([x,y])$ in the kernel coordinate. Thus $c_{\sigma_0}=c_\sigma-dt=0$. In particular $\sigma_0$ preserves brackets in $\mathfrak h$ itself. [Inherited extension lemma and sign convention](12-second-whitehead-lemma.md#lemma-1-a-linear-section-gives-a-two-cocycle)

Let $\mathfrak s=\sigma_0(\bar{\mathfrak s})$ inside $\mathfrak g$. The map $q$ restricts to an isomorphism from $\mathfrak s$ to $\bar{\mathfrak s}$. If $x\in\mathfrak r\cap\mathfrak s$, then $q(x)\in\bar{\mathfrak r}\cap\bar{\mathfrak s}=0$ and injectivity gives $x=0$. For $z\in\mathfrak g$, write $q(z)=\bar a+\bar x$ with $\bar a\in\bar{\mathfrak r}$ and $\bar x\in\bar{\mathfrak s}$. Then $q(z-\sigma_0(\bar x))=\bar a$. Since $q^{-1}(\bar{\mathfrak r})=\mathfrak r$, we have $z-\sigma_0(\bar x)\in\mathfrak r$. This proves $\mathfrak g=\mathfrak r\oplus\mathfrak s$ as vector spaces. Equivalently, writing $\tau:\bar{\mathfrak g}\to\mathfrak g/\mathfrak r$ for the map induced by $\pi$, a right inverse to the actual $\pi$ is $\sigma_0(\tau|_{\bar{\mathfrak s}})^{-1}$ followed by inclusion into $\mathfrak g$.

For $x\in\mathfrak s$, define $\rho(x)a=[x,a]$ on $\mathfrak r$. By Jacobi $\rho(x)$ is a derivation and $\rho([x,y])=[\rho(x),\rho(y)]$. The bijection $(a,x)\mapsto a+x$ from $\mathfrak r\oplus\mathfrak s$ to $\mathfrak g$ preserves brackets with the rule
$$
[(a,x),(b,y)]=([a,b]+\rho(x)b-\rho(y)a,\ [x,y]).
$$
Indeed the four terms of $[a+x,b+y]$ give the displayed coordinates. This is the semidirect product $\mathfrak r\rtimes\mathfrak s$. The term $[a,b]$ retains the bracket of the whole radical. $\square$

<a id="levi-symmetric-square"></a>

## Worked example 1. The symmetric square semidirect product

Use $H=\operatorname{diag}(1,-1)$, $E=e_{12}$ and $F=e_{21}$ in $\mathfrak l=\mathfrak{sl}_2(\mathbb C)$. Matrix multiplication gives $[H,E]=2E$, $[H,F]=-2F$, and $[E,F]=H$. The same table proves simplicity over both $\mathbb C$ and $\mathbb F_3$. The operator $\operatorname{ad} H$ has distinct eigenvalues $0,2,-2$ on $H,E,F$ in either field. An ideal containing a nonzero vector contains at least one of its nonzero eigencomponents, by applying polynomials in $\operatorname{ad}H$ that project onto the three eigenspaces. Bracketing any one basis vector with the other basis vectors then puts all three in the ideal, since $2$ is invertible. Also $[\mathfrak l,\mathfrak l]=\mathfrak l$.

Let $u,v$ be the standard basis of $\mathbb C^2$, with $Eu=0$, $Ev=u$, $Fu=v$, $Fv=0$, $Hu=u$, $Hv=-v$. The product rule on the symmetric square gives the following table in the ordered basis $v_0=u^2,\ v_1=uv,\ v_2=v^2$.

| Operator | $v_0$ | $v_1$ | $v_2$ |
|---|---|---|---|
| $H$ | $2v_0$ | $0$ | $-2v_2$ |
| $E$ | $0$ | $v_0$ | $2v_1$ |
| $F$ | $2v_1$ | $v_2$ | $0$ |

For instance $E(v^2)=(Ev)v+v(Ev)=2uv$. The operators $E$ and $F$ raise and lower the $H$-weight by $2$, respectively, giving the first two commutator relations on the square. The columns of $EF$ are $(2v_0,2v_1,0)$ and those of $FE$ are $(0,2v_1,2v_2)$, so $EF-FE$ is exactly $H$. Thus the three operators give the representation $\rho$ on $V=\operatorname{Sym}^2(\mathbb C^2)$. The distinct $H$-weights and the nonzero arrows in the table also show that $V$ is irreducible, by the same eigenprojection argument.

In $V\rtimes\mathfrak l$, set $[V,V]=0$, take the three original brackets of $\mathfrak l$, and put $[X,v_i]=\rho(X)v_i$ as in the table. This describes all brackets by bilinearity and alternation. Jacobi on two elements of $\mathfrak l$ and one of $V$ is the representation identity, Jacobi on three from $\mathfrak l$ is its own Jacobi identity, and terms with at least two from $V$ vanish. The radical is exactly $V$ by Lemma 1 since the quotient is simple and the kernel abelian. The embedded $\mathfrak l$ is a Levi subalgebra. Its bracket $[E,v_2]=2v_1$ is nonzero, so the action in this decomposition is nontrivial and the complement is not an ideal. In fact the whole semidirect sum is perfect because the $\mathfrak l$ brackets span $\mathfrak l$ and the mixed brackets span $V$. The Lie algebra direct product of its radical and $\mathfrak l$ would have derived dimension three.

One can also see the induction operate above a nonabelian radical. Adjoin a vector $T$ acting by $[T,v_i]=v_i$ and $[T,X]=0$ for $X\in\mathfrak l$. This action on $V\rtimes\mathfrak l$ is a derivation because mixed brackets remain in $V$ and $[V,V]=0$. Now the radical is $V\oplus\mathbb C T$ by Lemma 1, with first derived ideal $V$ and second derived ideal zero. The table shows that $V$ is a minimal nonzero ambient ideal. Modulo $V$ the quotient is $\mathfrak l\oplus\mathbb C T$. The inverse image of its Levi subalgebra $\mathfrak l$ is the six-dimensional $V\rtimes\mathfrak l$ just computed.

<a id="levi-section-coordinates"></a>

## Worked example 2. Repairing a skew section

Keep the same six-dimensional extension from Example 1, with projection onto the $\mathfrak l$ coordinate. Use a linear section $\sigma$ with images
$$
H'=H+v_1,\qquad E'=E+v_2,\qquad F'=F+v_0.
$$
The mixed bracket table gives
$$
[H',E']=2E'-4v_2-v_0,\qquad
[H',F']=-2F'+4v_0-v_2,\qquad [E',F']=H'-v_1.
$$
For instance the first bracket is $2E+Hv_2-Ev_1=2E-2v_2-v_0$. In the second bracket the mixed terms are $Hv_0-Fv_1=2v_0-v_2$. In the third they are $Ev_0-Fv_2=0$. The three defects on $(H,E),(H,F),(E,F)$ are respectively $-4v_2-v_0,\ 4v_0-v_2,\ -v_1$. Set $t(H)=v_1$, $t(E)=v_2$, $t(F)=v_0$. Evaluating the differential on these ordered pairs gives
$$
\begin{aligned}
(dt)(H,E)&=Hv_2-Ev_1-2v_2=-4v_2-v_0,\\
(dt)(H,F)&=Hv_0-Fv_1+2v_0=4v_0-v_2,\\
(dt)(E,F)&=Ev_0-Fv_2-v_1=-v_1.
\end{aligned}
$$
Both alternating bilinear maps are determined by these three pairs, so $c_\sigma=dt$. Subtracting $t$ gives the lifts $H,E,F$ inside the same algebra, with brackets $2E,-2F,H$ and the same images under the original projection. In particular the span of the three primed lifts is a vector-space complement whose brackets leave that span. Its correction is a Lie complement.

<a id="levi-characteristic-three"></a>

## What fails in characteristic three

Work now over $\mathbb F_3$. Let $L=\mathfrak{sl}_2(\mathbb F_3)$ with the same matrix generators and let $W$ be the standard two-dimensional module with basis $u,v$ and action as above. The eigenprojection proof in Example 1 shows $\operatorname{rad} L=0$. Define an alternating $c$ by
$$
c(H,E)=v,\qquad c(H,F)=c(E,F)=0.
$$
The only basis triple to check for $dc$ is $(H,E,F)$. In
$$
(dc)(H,E,F)=Hc(E,F)-Ec(H,F)+Fc(H,E)
 -c([H,E],F)+c([H,F],E)-c([E,F],H)
$$
the first two terms vanish by definition and the third is $Fv=0$. The next two are multiples of $c(E,F)=0$, and the last is $-c(H,H)=0$. Thus $dc=0$. For every linear $t:L\to W$,
$$
(dt)(H,E)=(H-2)t(E)-Et(H).
$$
The coefficient of $v$ on the right is zero, since $H-2$ acts on $v$ by $-3=0$ and $E$ has image $\mathbb F_3 u$. The coefficient of $v$ in $c(H,E)$ is one. This proves $[c]\ne0$ in $H^2(L,W)$ and pinpoints the failure of the vanishing used in the induction.

There is also a nonsplit algebra over this field. Use the bracket
$$
[(w,x),(w',y)]_c=(x\cdot w'-y\cdot w+c(x,y),[x,y])
$$
on $W\oplus L$. The cocycle identity gives Jacobi on three quotient vectors. On two quotient vectors and one from $W$ it is the module identity, and on the remaining triples it follows from the abelian kernel. The projection has radical $W$ by the characteristic-independent argument of Lemma 1. Its section $x\mapsto(0,x)$ has defect $c$. Every linear section differs by a map $t$ into $W$, and its defect is $c+dt$ by expansion of the same bracket. The coefficient obstruction therefore rules out a Lie complement. This is the five-dimensional nonsplit algebra in Strade’s classification. The displayed presentation agrees with his under $2=-1$ in the ground field. [Strade, Theorem 4.3(3), p. 20](https://arxiv.org/pdf/math/0601413#page=20)

## Notes on conjugacy, parabolics and the archive

**Malcev's conjugacy theorem [Paper].** For two Levi complements $\mathfrak s,\mathfrak s'$ in a finite-dimensional complex Lie algebra there exists $z\in[\mathfrak g,\mathfrak r]$ with $\exp(\operatorname{ad}z)(\mathfrak s')=\mathfrak s$. The exponential is a finite polynomial because $\operatorname{ad}z$ is nilpotent on $\mathfrak g$. This is the conjugacy part of the classical Levi–Malcev theorem. The proof above establishes the existence part. [Neeb, Corollary 4.16 and Theorem D.4](https://www.math.fau.de/wp-content/uploads/2024/01/liealg.pdf#page=136)

**Parabolic Levi factors [Expository].** For the standard block parabolic of $\mathrm{GL}$, the group projection to the tuple of diagonal blocks has a multiplicative section given by block diagonal embedding. Its kernel is the upper block unipotent subgroup. The formula follows from block matrix multiplication and invertibility, and the archive constructs it over a commutative ring. Over $\mathbb C$ the differential of this projection has the strictly upper block ideal as kernel and the block diagonal algebra as its image. In the $(2,1)$ example the latter is $\mathfrak{gl}_2\oplus\mathfrak{gl}_1$. Its scalar diagonal directions are solvable and belong to the full Lie radical of the parabolic. The Lie-algebra Levi complement is the traceless block, whereas the group Levi factor is $\mathrm{GL}_2\times\mathrm{GL}_1$. Both factorizations split a quotient. Their kernels, quotient hypotheses and section constructions differ. [Parabolic induction and Jacquet modules](07-normalized-jacquet-frobenius-adjunction.md#the-two-normalized-representations)

**Pinned source comparison [Lean, read].** Mathlib defines the solvable radical as the supremum of solvable ideals and proves its solvability in the Noetherian setting. Its predicate `LieAlgebra.HasTrivialRadical` expresses our definition of semisimplicity. The class `LieAlgebra.IsSemisimple` packages independent nonabelian atoms spanning the algebra, the classical simple-ideal description in this setting. The pinned cochain and extension bodies implement the section defect and its change under a new section. The pinned semidirect sum takes a derivation action as input and supplies a canonical Lie section for the resulting product. The proof here constructs the section before using a semidirect product. The source register gives the declaration-level read boundary for general vanishing and general Levi existence. [Declaration register](../sources/SOURCES.md#ch12-levi-splitting-sources)

**P14 in the book [Lean, read].** The local archive spine supplies `Row0b` through `galoisLocalGlobalStrong_recParameter` and passes that row into the literature and threshold arguments in `everyCharacter_of_row`. A separate parabolic producer `exists_levi_mul_unip` uses the block projection and is called by `ParabLevi.exists_mul` in conjugated coordinates. The chapter is classical representation background. The source register identifies these immediate calls and the scope of the search for a Lie-algebra splitting consumer. [Chapter 12, §12.4.3](12-galois-representations-and-local-langlands.md#1243-top-level-spine-of-galoislocalglobalstrong_recparameter-rowsrclean-integralstructuresdevelopmentlean) · [Declaration register](../sources/SOURCES.md#ch12-levi-splitting-sources)

**Classical references [Paper].** Etingof gives the cohomological induction in §48.2, Theorem 48.9. Chevalley and Eilenberg give the extension class, change of lifts and semisimple abelian-extension splitting in §26. The source register records the exact pages and links to the original texts. [Etingof, p. 264](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec22.pdf#page=5) · [Chevalley–Eilenberg, pp. 120–122](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/chev-eilen.pdf#page=36) · [Source register](../sources/SOURCES.md#ch12-levi-splitting-sources)
