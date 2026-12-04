# 13.4.52 The group algebra of a finite $p$-group in characteristic $p$

## Motivation

In the complex Green argument, the averaging operator divides by the group order. For a nontrivial finite $p$-group over a field of characteristic $p$, that order is zero in the field. The published cyclic example $k[C_p]\cong k[X]/(X^p)$ already exhibits the obstruction to semisimplicity. Our question is how much of an arbitrary finite $p$-group algebra survives in its simple modules and how many products of augmentation-zero elements suffice to give zero. [The complex Green argument](13-greens-theorem-and-the-literature-layer.md#13415-central-idempotent-orthogonality-zidemorthogonal_holds-and-the-representation-level-bridge-to-pmgreencuspidal) · [The cyclic example and Maschke obstruction](13-complex-group-algebra-and-matrix-fourier.md#remarks)

## An example to keep in mind

Over $\mathbb F_2$, take two commuting involutions $a,b$ generating $C_2\times C_2$. Both $a-1$ and $b-1$ square to zero, yet $(a-1)(b-1)=ab+a+b+1$ is nonzero in the group basis. The augmentation ideal therefore has a nonzero square. In a noncommutative example the corresponding products may even depend on their order. The induction will use a central element so that the only factors moved past other factors are known to commute.

## Definitions

Let $k$ be a field of characteristic $p$, let $P$ be a finite group of order a power of $p$, and write $A=k[P]$. We identify $g\in P$ with its basis element in $A$, so multiplication of basis elements is the original group multiplication. The **augmentation** is the map
$$
\varepsilon:A\longrightarrow k,\qquad \sum_{g\in P} a_g g\longmapsto \sum_{g\in P} a_g.
$$
It takes every group element to $1$. For two group-basis sums the total coefficient of their product is the sum of $a_g b_h$ over ordered pairs $(g,h)$, which equals the product of their total coefficients. Thus $\varepsilon$ is a unital algebra homomorphism, surjective by the scalar inclusion. Its kernel $I$ is a two-sided ideal. It is spanned over $k$ by $g-1$ for $g\ne 1$, since an element of augmentation zero equals $\sum_g a_g(g-1)$ and the coefficients of the nonidentity basis elements give independence.

For two-sided ideals $J,K$ of a ring, $JK$ consists of finite sums of products $xy$ with $x\in J$ and $y\in K$, in that order. Associativity and distributivity make $(JK)L=J(KL)$ because both consist of finite sums of $xyz$ in that order. We write $I^0=A$ and $I^n$ for repeated products. Write $\operatorname{Jac}(A)$ for the intersection of the maximal left ideals of $A$. We use *local ring* in the sense of a unital ring with a unique maximal left ideal. Here that ideal will also be the unique maximal right ideal, and its complement will be the group of units. The trivial left $A$-module $k$ has action $a\cdot t=\varepsilon(a)t$.

## A central quotient

**Lemma [Expository].** If $P\ne 1$, there is an element $z$ of order $p$ in the center of $P$. For such $z$, let $Q=P/\langle z\rangle$, let $\pi:k[P]\to k[Q]$ be induced by the quotient, and put $w=z-1$. Then
$$
\ker\pi=wA,\qquad w^p=0,\qquad (wA)^m=w^m A\quad(m\ge 1).
$$
If $\bar I$ is the augmentation ideal of $k[Q]$, then $\pi(I)=\bar I$.

*Proof.* In the conjugation action of $P$ on itself the non-singleton orbits have sizes divisible by $p$ by orbit–stabilizer. The singleton orbits are precisely the central elements, so $|Z(P)|\equiv |P|\equiv0\pmod p$. Since the center contains $1$, it has a nonidentity element $c$. Its order is $p^d$ for some $d\ge1$ by Lagrange's theorem, and $z=c^{p^{d-1}}$ has order $p$ and is still central.

Choose a representative $t$ for every coset of $\langle z\rangle$. Each element of $A$ has a unique expression $\sum_t\sum_{j=0}^{p-1}a_{t,j}z^jt$. The homomorphism $\pi$ sends this sum to $\sum_t(\sum_j a_{t,j})\bar t$ and is onto because each $\bar t$ has a lift. For an element of its kernel all the inner sums vanish. The component over $t$ can therefore be written as
$$
\sum_{j=0}^{p-1}a_{t,j}(z^j-1)t
   = (z-1)\sum_{j=1}^{p-1}a_{t,j}(1+z+\cdots+z^{j-1})t.
$$
This gives containment in $wA$, and $\pi(w)=0$ gives the reverse. The equality $\varepsilon=\bar\varepsilon\circ\pi$ gives $\pi(I)\subseteq\bar I$. It also puts every lift of an element of $\bar I$ in $I$, proving equality.

Since $z$ is central, $w$ commutes with every element of $A$. The binomial formula for the commuting terms $z$ and $-1$ gives $w^p=z^p-1=0$ in characteristic $p$. A product $(wa_1)\cdots(wa_m)$ equals $w^m(a_1\cdots a_m)$ by moving only $w$ past the $a_i$. This gives $(wA)^m\subseteq w^mA$. The reverse follows by writing $w^ma$ as the product of $m-1$ copies of $w$ and the element $wa$. In particular $(\ker\pi)^p=0$. $\square$

## Structure theorem

**Theorem [Expository].** For $A=k[P]$ and its augmentation ideal $I$ as above,
$$
I^{|P|}=0,\qquad \operatorname{Jac}(A)=I,\qquad A/I\simeq k.
$$
The ring $A$ is local, and up to isomorphism its only simple left module is the one-dimensional trivial module $k$.

*Proof.* For $P=1$ we have $A=k$, $\varepsilon=\operatorname{id}_k$ and $I=0$, so $I^{|P|}=I=0$. The field has the unique maximal left ideal $0$, and a simple vector space over it is one-dimensional. Its group action is trivial.

For $P\ne1$, induct on $|P|$ using the lemma. Put $N=|P|$ and $n=|Q|=N/p$. By induction $\bar I^{\,n}=0$. The image of a finite sum of ordered $n$-fold products is a sum of products of their images, so $\pi(I^n)=\bar I^{\,n}$. The reverse inclusion in this equality uses the lift in $I$ of each factor from $\bar I$. Thus $I^n\subseteq wA$. Grouping consecutive factors into $p$ blocks of length $n$ gives
$$
I^N=(I^n)^p\subseteq (wA)^p=w^p A=0.
$$
The blocks keep the original order. Their factors need no commutativity.

Let $a\in A$ and put $c=\varepsilon(a)$. If $a$ has an inverse, multiplicativity gives $c\,\varepsilon(a^{-1})=1$, so $c\ne0$. Conversely for $c\ne0$ put $x=1-c^{-1}a\in I$. Then $x^N=0$, and the finite geometric identity gives
$$
(1-x)\sum_{j=0}^{N-1} x^j
 = \left(\sum_{j=0}^{N-1}x^j\right)(1-x)=1-x^N=1.
$$
Each product telescopes in the powers of the same element. Since $a=c(1-x)$ and scalars are central, its inverse is $c^{-1}\sum_{j=0}^{N-1}x^j$. The nonunits are exactly $I$.

A proper left ideal contains no unit, since multiplying a unit on the left by its inverse would put $1$ in the ideal. Thus every proper left ideal lies in $I$. As $\varepsilon(1)=1$, $I$ is itself proper and is the unique maximal left ideal. The same argument with right multiplication applies to right ideals. This proves locality and the radical identity. The quotient is $k$ by augmentation.

Let $S$ be a simple left module and choose $0\ne s\in S$. The map $A\to S$ sending $a$ to $as$ is a surjective module map because its image contains $s$. Its kernel is a maximal left ideal since the quotient is simple. The kernel must therefore be $I$, and $S\simeq A/I$ with every $g$ acting as $1$. Conversely that one-dimensional module is simple. $\square$

## Worked examples

**The Klein four group.** Let $A=\mathbb F_2[C_2\times C_2]$ and put $u=a-1$, $v=b-1$ for the generators above. The homomorphism
$$
\mathbb F_2[U,V]/(U^2,V^2)\longrightarrow A,\qquad U\longmapsto u,\quad V\longmapsto v
$$
is well-defined since $u$ and $v$ commute and square to zero. It is surjective since its image contains $a=1+u$ and $b=1+v$, hence the group basis $1,a,b,ab$. The domain has basis $1,U,V,UV$: the defining ideal is spanned by monomials divisible by $U^2$ or $V^2$. Both spaces have dimension four, so the map is an isomorphism. In these coordinates augmentation takes the constant term, and
$$
I=\langle u,v,uv\rangle_{\mathbb F_2},\qquad I^2=\mathbb F_2 uv,\qquad I^3=0.
$$
Indeed $uv\ne0$ and products containing $uv$ and a further factor from $I$ vanish since $u^2=v^2=0$. The classes $u+I^2,v+I^2$ form a basis of $I/I^2$. The least positive exponent with zero ideal power is three in this example. The general bound gives exponent four.

**The dihedral group of order eight.** Let $D_8=\langle r,s\mid r^4=s^2=1, srs=r^{-1}\rangle$ and $A=\mathbb F_2[D_8]$. Then $z=r^2$ is central of order two because $sr^2s=r^{-2}=r^2$. The quotient has basis cosets represented by $1,r,s,rs$. The images of $r,s$ are commuting involutions and generate all four cosets, so the quotient group is $C_2\times C_2$. On coefficients, $\pi$ adds the two coordinates for $t$ and $zt$ for each representative $t$. Consequently its kernel has basis
$$
w,\quad wr,\quad ws,\quad wrs,\qquad w=r^2+1.
$$
The four pairs of group-basis elements are disjoint and $w^2=0$. For $u=r-1$ and $v=s-1$ the ordered products satisfy
$$
uv-vu=rs-sr=rs+r^{-1}s=wrs\ne0.
$$
Their images commute in the quotient. The general induction here gives $I^4\subseteq wA$ and $I^8=0$.

The even-support element $r+s$ has augmentation zero and is a nonunit. The element $1+r+s$ has augmentation one. To find its inverse put $x=r+s$. Then
$$
x^2=r^2+1+rs+sr=w(1+rs),\qquad x^4=0
$$
by centrality and $w^2=0$. Here $(rs)x=s+r=x$, so $x^3=w(1+rs)x=0$ as well. Thus the inverse is $1+x+x^2=r+s+r^2+rs+r^{-1}s$, by multiplication on either side. Over $\mathbb F_2$ the same unit test for every element of $A$ is the parity of the size of its support.

For a nonsplit extension use the two-dimensional space with basis $e_1,e_2$. Let $r=1+T$ where $Te_2=e_1$ and $Te_1=0$, and let $s$ act as the identity. Since $T^2=0$ and the field is $\mathbb F_2$, $1+T$ squares to the identity and equals its inverse. This verifies all the displayed group relations and gives an action through $D_8/\langle r^2\rangle$ that sends the image of $r$ to an involution and the image of $s$ to the identity. The inclusion of $k e_1$ and projection to the class of $e_2$ give
$$
0\longrightarrow k\longrightarrow k e_1\oplus k e_2
\longrightarrow k\longrightarrow0
$$
as left $A$-modules, with trivial end terms. The middle space here is written as a direct sum of vector spaces. Every lift of the quotient basis is $e_2+\lambda e_1$, and $r$ changes it by $e_1$. An equivariant section would give a fixed lift, so the extension is nonsplit.

## Consequences and scope

A representation of $P$ over $k$ is a left $A$-module by linear extension of the group action. For a nonzero finite-dimensional module $M$, let $d$ be the largest index with $I^dM\ne0$. This exists since $I^0M=M$ and $I^NM=0$. The nonzero space $I^dM$ is killed by $I$, so each $g-1$ acts by zero there and $M$ has a nonzero fixed vector. Every simple factor of every composition series is trivial by the theorem. Such a series exists by finite dimension, and its length is $\dim_k M$ because each factor has dimension one. The dihedral extension shows why the actions on the successive quotients can all be trivial while the action on the whole space is nontrivial and the module fails to be semisimple.

The degree-zero comparison is the coinvariant quotient $M_P=M/IM$, since $IM$ is the span of the differences $gm-m$. We use the nonzero coinvariant and freeness detection results as previously established in [Chapter 11, §11.4.3.15](11-the-window-bound-vwin.md#114315-detecting-cohomological-triviality-on-subgroups). The present bound concerns the algebra itself. It applies over every field of characteristic $p$ for finite $p$-groups and includes the identity group. The exact nilpotence-index problem for general $P$ belongs to Jennings theory and lies outside this section.

In P16, Green's ordinary characters of the finite general linear group are values of complex representations, even when the defining finite field has characteristic $p$. Over $\mathbb C$, the nonzero group order is invertible, and the split scalar setting supplies the usual Schur and central-idempotent formulas. Over $k$ of characteristic $p$, a nontrivial $p$-group has zero group order in $k$. Its only simple action kills the whole augmentation ideal, which explains the failure of detection by simple actions in the published cyclic example. The source record identifies the actual ordinary-character and characteristic-$p$ call sites and the scope of the pinned formal proofs. [Chapter 13 and P16](13-greens-theorem-and-the-literature-layer.md) · [Statement-by-statement source map](../sources/SOURCES.md#ch13-p-group-algebra-sources)
