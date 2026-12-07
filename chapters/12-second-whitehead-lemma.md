# Second Whitehead lemma: splitting abelian Lie algebra extensions

**Chapter 12 · P14 representation companion · [Expository]**

## Motivation

A linear lift of a Lie algebra through a surjection preserves addition and scalar multiplication. It can still fail to preserve brackets. When the kernel is abelian, this failure is a bilinear function with values in the kernel. Jacobi constrains that function, and changing the lift changes it by a controlled amount. The second Whitehead lemma says that over a finite-dimensional complex semisimple quotient one can always choose a lift that preserves brackets.

In the [Weyl companion](12-weyl-complete-reducibility.md), a module section has a defect indexed by one Lie algebra element. Here a section of Lie algebras has a defect indexed by a pair. We will derive its correction equation and solve it using the first Whitehead lemma and complete reducibility from the earlier chapter.

## Examples to keep in mind

Write $e,f,h$ for the standard basis of $\mathfrak{sl}_2(\mathbb C)$ with
$$
[h,e]=2e,\qquad [h,f]=-2f,\qquad [e,f]=h.
$$
Suppose a one-dimensional central extension has lifts $E,F,H$ and central kernel $\mathbb C z$. If $[E,F]=H+z$ and the other two brackets already have their displayed values, replacing $H$ by $H+z$ repairs the bracket table. The other brackets are unaffected because $z$ is central. For a standard two-dimensional kernel module, changing a lift can change several brackets at once. We compute such a correction below.

For comparison, take the Heisenberg algebra with basis $X,Y,Z$ and bracket $[X,Y]=Z$, where $Z$ is central. Its quotient by $\mathbb C Z$ is the abelian plane. All lifts of the two quotient basis vectors are $X+aZ$ and $Y+bZ$. Their bracket is always $Z$, so the quotient map has no Lie algebra section. We will recover this obstruction as a nonzero cohomology class.

## Definitions and signs

Let $\mathfrak g$ be a finite-dimensional complex Lie algebra and $V$ a finite-dimensional module. Write $xv$ for its action, so $x(yv)-y(xv)=[x,y]v$. In degrees $j=1,2,3$, the cochains $C^j=C^j(\mathfrak g,V)$ are alternating $j$-linear maps $\mathfrak g^j\to V$. Thus $C^1$ is the space of linear maps. For $t\in C^1$ and $c\in C^2$ set
$$
\begin{aligned}
(dt)(x,y)&=xt(y)-yt(x)-t([x,y]),\\
(dc)(x,y,z)&=xc(y,z)-yc(x,z)+zc(x,y)\\
&\quad-c([x,y],z)+c([x,z],y)-c([y,z],x).
\end{aligned}
$$
The second formula is alternating, as is also seen by expressing it as the cyclic sum of $xc(y,z)-c([x,y],z)$. Expanding $d(dt)$ and collecting gives
$$
\begin{aligned}
(d(dt))(x,y,z)={}&(xy-yx-[x,y])t(z)
 +(yz-zy-[y,z])t(x)\\
&+(zx-xz-[z,x])t(y)\\
&+t([[x,y],z]+[[y,z],x]+[[z,x],y]).
\end{aligned}
$$
Here $xy$ denotes composition of the action operators. The single actions on $t$ of a bracket cancel in pairs before this grouping. The remaining terms vanish by the representation identity and Jacobi. Define the **two-cocycles** $Z^2=\ker(d:C^2\to C^3)$, the **two-coboundaries** $B^2=d(C^1)$, and $H^2(\mathfrak g,V)=Z^2/B^2$. The first Whitehead lemma concerns linear maps $t$ with $dt=0$. For semisimple $\mathfrak g$ it gives $t(x)=xv$ for some $v\in V$. The second lemma asks for a primitive under $d$ of an alternating bilinear map. [First Whitehead lemma, Lemma 3](12-weyl-complete-reducibility.md#lemma-3-passage-to-arbitrary-coefficient-modules)

An **abelian-kernel extension** is a short exact sequence of Lie algebras
$$
0\longrightarrow V\xrightarrow{i}\mathfrak e\xrightarrow{p}\mathfrak g
\longrightarrow 0
$$
with zero bracket on $V$. It **splits** when there is a Lie homomorphism $s_0:\mathfrak g\to\mathfrak e$ with $ps_0=\mathrm{id}$. The extension itself gives a module structure on $V$.

## Lemma 1. A linear section gives a two-cocycle

Choose a linear section $s$ of $p$ by lifting a basis. Define $xv$ by $i(xv)=[s(x),i(v)]$. The bracket lands in $\ker p$ because $p(i(v))=0$. Two lifts of $x$ differ by an element of the abelian kernel, so the action is independent of the lift. It is bilinear. To see the representation identity, compute
$$
\begin{aligned}
i(x(yv)-y(xv))
 &= [s(x),[s(y),i(v)]]-[s(y),[s(x),i(v)]]\\
 &= [[s(x),s(y)],i(v)] = [s([x,y]),i(v)] .
\end{aligned}
$$
The second equality is Jacobi, and the third holds because $[s(x),s(y)]-s([x,y])$ is in the kernel. With this action fixed, define the **defect** by
$$
i(c_s(x,y))=[s(x),s(y)]-s([x,y]).
$$
The projection kills the right side, and bilinearity and alternation follow from the bracket and linearity of $s$. In the cyclic Jacobi sum on $s(x),s(y),s(z)$ each term expands as
$$
[s(x),[s(y),s(z)]]
=s([x,[y,z]])+i\bigl(c_s(x,[y,z])+xc_s(y,z)\bigr).
$$
The three terms in the image of $s$ sum to zero by Jacobi in $\mathfrak g$. In the remaining terms, alternation turns $\sum_{\mathrm{cyc}}c_s(x,[y,z])$ into $-\sum_{\mathrm{cyc}}c_s([x,y],z)$. Injectivity of $i$ now gives $dc_s=0$.

Every other linear section has the form $s'=s+it$ for a unique $t\in C^1$. Its defect changes by
$$
\begin{aligned}
i(c_{s'}(x,y)-c_s(x,y))
 &= [s(x),i(t(y))]+[i(t(x)),s(y)]\\
 &\quad+[i(t(x)),i(t(y))]-i(t([x,y]))\\
 &= i\bigl(xt(y)-yt(x)-t([x,y])\bigr).
\end{aligned}
$$
Thus $c_{s'}=c_s+dt$. The class $[c_s]$ depends only on the extension with its kernel and quotient identifications. An equivalence respecting both identifications transports a section and its defect. If $c_s=dt$, the correction is $s_0=s-it$. It is still a right inverse to $p$ and has zero defect, so it is a Lie homomorphism. Conversely a Lie section has zero defect. $\square$

## Lemma 2. A cocycle reconstructs the extension

Given $c\in Z^2$, put on $\mathfrak g\oplus V$ the bracket
$$
[(x,v),(y,w)]_c=([x,y],xw-yv+c(x,y)).
$$
This is alternating and bilinear. For triples from $\mathfrak g\oplus 0$ the two components of cyclic Jacobi are the Jacobi sum in $\mathfrak g$ and $dc$. For two elements $x,y$ from $\mathfrak g\oplus 0$ and one element $v$ from $0\oplus V$, the kernel component is $x(yv)-y(xv)-[x,y]v$. The cocycle term in the bracket of the first two elements contributes zero when bracketed with $v$. Triples with at least two elements from $0\oplus V$ contribute zero, since that subspace is an abelian ideal. Trilinearity then proves Jacobi on the whole space.

The projection is $(x,v)\mapsto x$, the inclusion is $v\mapsto(0,v)$, and $x\mapsto(x,0)$ has defect $c$. For any original extension the map $(x,v)\mapsto s(x)+i(v)$ is a linear bijection: its inverse takes $a\in\mathfrak e$ to $x=p(a)$ and $v=i^{-1}(a-s(x))$. Expanding the four brackets of the two sums gives exactly the bracket for $c=c_s$. If $c'=c+dt$, the coordinate change from the model with $c$ to the model with $c'$ is $(x,v)\mapsto(x,v-t(x))$. Applying it to the bracket subtracts $t([x,y])$. In the target bracket the terms $-xt(y)+yt(x)$ cancel the action terms of $dt$, giving the same result. The inverse is $(x,v)\mapsto(x,v+t(x))$, and the change fixes the kernel and quotient. Together with Lemma 1 this proves classification by $H^2$ for the fixed module action. $\square$

## The second Whitehead lemma

**Theorem.** If $\mathfrak g$ is finite-dimensional complex semisimple and $V$ is a finite-dimensional $\mathfrak g$-module, then $H^2(\mathfrak g,V)=0$. Every abelian-kernel extension with such a quotient and finite-dimensional kernel splits.

### Trivial irreducible coefficients

A nonzero irreducible module with trivial action is one-dimensional. Identify it with $\mathbb C$. Let $c\in Z^2(\mathfrak g,\mathbb C)$. The Killing form $K$ is symmetric, invariant and nondegenerate by the semisimplicity results already established. Consequently for each $x$ there is a unique $Dx\in\mathfrak g$ such that $K(Dx,y)=c(x,y)$ for all $y$, and $D$ is linear. [Orthogonal ideals and semisimplicity](13-orthogonal-ideals-and-semisimplicity.md#proof-of-the-structure-theorem-expository)

The zero action removes all three action terms from $dc=0$. Using alternation, the resulting identity gives
$$
\begin{aligned}
K(D[x,y],z)
 &=c(x,[y,z])-c(y,[x,z])\\
 &=K([Dx,y],z)+K([x,Dy],z).
\end{aligned}
$$
In the last line, invariance gives the first bracket term directly, and $K([x,Dy],z)=-K(Dy,[x,z])$ gives the second. Nondegeneracy shows $D[x,y]=[Dx,y]+[x,Dy]$. In the adjoint module this means $D[x,y]=xD(y)-yD(x)$, so the first Whitehead lemma, applied to $D$, gives $Dx=[x,m]$ for some $m\in\mathfrak g$. Invariance now yields
$$
c(x,y)=K([x,m],y)=-K(m,[x,y])=(dt)(x,y),
\qquad t(z)=K(m,z).
$$
This step converts an inner adjoint derivation back into a scalar coboundary. The argument includes $\mathfrak g=0$, when there are no nonzero positive-degree cochains.

### Nontrivial irreducible coefficients

Write $\rho:\mathfrak g\to\operatorname{End}(V)$ for the representation. By the simple-ideal decomposition the kernel of $\rho$ is a sum of simple ideals. Let $\mathfrak s$ be the sum of the remaining ideals. Its action is faithful, and the kernel commutes with it. Use the nondegenerate pairing $B(a,b)=\operatorname{tr}_V(\rho(a)\rho(b))$ on $\mathfrak s$ from Lemma 1 of the Weyl companion. Choose dual bases $a_i,b_i$ with $B(a_i,b_j)=\delta_{ij}$. Invariance of $B$ on $\mathfrak s$ and commutation with the kernel give, for every $x\in\mathfrak g$,
$$
\sum_i\bigl([x,a_i]\otimes b_i+a_i\otimes[x,b_i]\bigr)=0 .
$$
Indeed the inverse tensor of $B$ corresponds to the identity under $a\otimes b\mapsto (w\mapsto aB(b,w))$. The action on its two slots transports to commutator with $\operatorname{ad}(x)$ restricted to $\mathfrak s$. Applying $a\otimes b\mapsto \rho(a)\rho(b)$ to the identity gives that $C=\sum_i\rho(a_i)\rho(b_i)$ commutes with the action. An eigenspace of $C$ is a nonzero submodule over $\mathbb C$, so $C=\lambda I_V$, where
$$
\lambda=\frac{\operatorname{tr}_V(C)}{\dim V}
       =\frac{\sum_i B(a_i,b_i)}{\dim V}
       =\frac{\dim\mathfrak s}{\dim V}\ne 0.
$$
Nontriviality ensures $\mathfrak s\ne 0$. The normalization is by the trace on the actual acting ideal. [Weyl companion, Lemmas 1 and 2](12-weyl-complete-reducibility.md#lemma-1-the-trace-pairing-on-the-action-image)

For a two-cocycle $c$, put $T(x)=\sum_i a_i c(b_i,x)$. In $dc(b_i,x,y)=0$ move the $x$ and $y$ actions to the left and use alternation on the term with $[x,y]$. This gives
$$
xc(b_i,y)-yc(b_i,x)-c(b_i,[x,y])
=b_i c(x,y)+c([x,b_i],y)-c([y,b_i],x).
$$
Now expand $dT$ and commute $x$ and $y$ past $a_i$ using the representation identity. Substituting the last equation gives
$$
\begin{aligned}
(dT)(x,y)={}&C c(x,y)\\
 &+\sum_i\bigl([x,a_i]c(b_i,y)+a_i c([x,b_i],y)\bigr)\\
 &-\sum_i\bigl([y,a_i]c(b_i,x)+a_i c([y,b_i],x)\bigr).
\end{aligned}
$$
Each sum is zero by the inverse-tensor identity, applied to $a\otimes b\mapsto a c(b,y)$ or $a\otimes b\mapsto a c(b,x)$, respectively. Hence $t=T/\lambda$ satisfies $dt=c$. Both $x$ and $y$ range over all of $\mathfrak g$, even if the action has a kernel.

### Arbitrary coefficients and the original extension

By Weyl's theorem, $V$ is a finite direct sum of irreducible submodules. Projection to each summand is equivariant, so the displayed differentials commute with these projections. Each component of $c$ is a coboundary by one of the two arguments. Adding the primitives in the original $V$ gives $dt=c$, with the empty sum handling $V=0$.

Apply this result to the module induced by the original extension and to $c_s$. Lemma 1 produces a section $s-it$ of the original $p$. In the coordinates of Lemma 2 the corrected bracket is the semidirect product bracket $([x,y],xw-yv)$. For a central kernel the action is zero, so the splitting is then a direct product of Lie algebras. $\square$

## Worked examples

### All central defects on the traceless two-by-two algebra

Use $\mathfrak g=\mathfrak{sl}_2(\mathbb C)$ and trivial coefficients $\mathbb C z$. Write $c(h,e)=A z$, $c(h,f)=B z$, and $c(e,f)=D z$. Since an alternating trilinear map is determined by its value at $(h,e,f)$, the only cocycle test is
$$
(dc)(h,e,f)=-2c(e,f)-2c(f,e)-c(h,h)=0 .
$$
Thus $Z^2=C^2\cong\mathbb C^3$. For a cochain $t$ the three coboundary values are $-2t(e)$, $2t(f)$ and $-t(h)$, respectively. Hence $B^2=C^2$ as well, and the unique primitive of this $c$ has
$$
t(e)=-\frac A2 z,\qquad t(f)=\frac B2 z,\qquad t(h)=-Dz.
$$
For lifts $E=s(e),F=s(f),H=s(h)$, the corrected lifts are $E+\frac A2i(z)$, $F-\frac B2i(z)$ and $H+Di(z)$. Centrality leaves the original left-hand brackets unchanged. Their right-hand sides become twice the corrected $E$, minus twice the corrected $F$, and the corrected $H$, in the order $(h,e),(h,f),(e,f)$. This repairs the whole bracket table, including the example in the opening.

### A noncentral defect with a standard-module kernel

Let $V=\mathbb C u\oplus\mathbb C v$ be the standard module, with $eu=fv=0$, $ev=u$, $fu=v$, $hu=u$, $hv=-v$. Give the coordinate section $x\mapsto(x,0)$ in the model of Lemma 2 the defect
$$
c(h,e)=u,\qquad c(h,f)=v,\qquad c(e,f)=u+v .
$$
At $(h,e,f)$ the bracket terms in $dc$ cancel as in the central case. The action terms are $h(u+v)-ev+fu=(u-v)-u+v=0$, so this does define an extension.

For the trace pairing on the standard module, $(e,f,h)$ has dual $(f,e,h/2)$. The contraction here is
$$
T(x)=e c(f,x)+f c(e,x)+\tfrac12 h c(h,x),\qquad
C=ef+fe+\tfrac12 h^2=\tfrac32 I_V .
$$
In particular $T(e)=-u/2$, $T(f)=v/2$, and $T(h)=-u-v$. The resulting primitive has $t(e)=-u/3$, $t(f)=v/3$, $t(h)=-2(u+v)/3$. Direct substitution checks all three values:
$$
\begin{aligned}
(dt)(h,e)&=\tfrac13(-1+2+2)u=u,\\
(dt)(h,f)&=\tfrac13(-1+2+2)v=v,\\
(dt)(e,f)&=\tfrac13 u+\tfrac13 v+\tfrac23(u+v)=u+v .
\end{aligned}
$$
Thus in the same model the Lie section sends $e$ to $(e,u/3)$, $f$ to $(f,-v/3)$, and $h$ to $(h,2(u+v)/3)$. The kernel is abelian and noncentral since $[(h,0),(0,u)]_c=(0,u)$.

### The Heisenberg obstruction

In the opening Heisenberg extension the quotient $\mathfrak a=\mathbb C\bar X+\mathbb C\bar Y$ is abelian, hence solvable, and acts trivially on the central kernel. The two displayed differential formulas therefore give $B^2=0$ and $Z^2=C^2\cong\mathbb C$. With the lifts $X,Y$, the cocycle takes $(\bar X,\bar Y)$ to $Z$. Its class is nonzero for every choice of section, in agreement with the direct bracket test.

## Notes on sources and the representation-theory boundary

**Classical antecedents [Paper].** Chevalley and Eilenberg attribute degree-two vanishing to Whitehead on printed p. 86. Theorem 21.1 treats scalar coefficients on p. 113 by invariant cochains. Theorem 24.1 uses the trace pairing and contraction for nontrivial irreducibles on pp. 117–119. Section 26 derives the extension class and splitting test on pp. 120–121. In §26 their coefficient action uses the right bracket $[v,s(x)]$, and they omit the degree normalization of §23. Here the action uses $[s(x),v]$ and the differentials use the formulas above. [Original journal scan](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/chev-eilen.pdf) · [Source register](../sources/SOURCES.md#ch12-second-whitehead-sources)

**Fixed Mathlib [Lean, read].** The displayed differential agrees pointwise with `LieModule.Cohomology.d₁₂` and `d₂₃`. The latter lands in all trilinear maps, which gives the same kernel. `d₂₃_comp_d₁₂` proves the composition vanishes. `LieAlgebra.Extension.twoCocycleOf` and `d₁₂_oneCochainOfTwoSplitting` supply the local extension formulas. The twisted product body uses the cocycle test to prove Jacobi, and `twoCocycleOfBilinear` uses it for loop algebras. The fixed-source search located no general degree-two Whitehead vanishing producer. [Declaration and consumer map](../sources/SOURCES.md#ch12-second-whitehead-sources)

**P14 [Lean, read].** The identifiable arithmetic interface is `Row0b recT`. `RowSrc.lean:6` obtains it from the theta-lift producer, and `CharacterBoxes/MainConclusion.lean:7–11` passes it into the construction of `EveryCharacter`. The explicit Lie-cochain name and import search in A2 found no corresponding call. The theorem above is classical background alongside the module splitting in the Weyl companion. Its proof here is a hand proof, and the formal evidence is a reading of the listed local bodies. Kernel replay and transitive reachability of the Lie nodes from `Main` are [Open] in this companion. [Fixed P14 source locations](../sources/SOURCES.md#ch12-second-whitehead-sources)
