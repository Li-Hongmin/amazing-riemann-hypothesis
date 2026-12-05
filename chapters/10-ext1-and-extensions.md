# Short exact sequences, Ext¹ and the Baer sum

[Chapter 10](10-congruence-modules-to-sha.md) · [Sources and reading boundary](../sources/SOURCES.md#ch10-ext1-sources)

## Motivation

Suppose a module $E$ comes with a specified submodule $N$ and a specified quotient $M$. Even with both ends fixed, there can be many ways to assemble $E$. Lift the generators of $M$ to $E$. A relation among the generators can then evaluate to a nonzero element of $N$. Changing the lifts changes those values by the restriction of a map out of the free module on the generators. The quotient of relation maps measures the ambiguity exactly.

This companion gives classical proofs [Expository]. Throughout, $R$ is an associative ring with identity, all modules are unital left $R$-modules, and all Hom groups are abelian groups under addition.

## Worked examples

The three examples compute the relation-map quotient and realize its elements by actual short exact sequences. The classification theorem below proves that these sequences exhaust the classes.

### Example 1. An infinite cyclic kernel

Take $n\ge1$, $M=\mathbb Z/n$, and $N=\mathbb Z$. Use the presentation $\mathbb Z\xrightarrow{n}\mathbb Z\to M$ with both free generators equal to $1$. The Hom restriction is multiplication by $n$, so
$$
\operatorname{Ext}^1_{\mathbb Z}(\mathbb Z/n,\mathbb Z)\cong\mathbb Z/n.
$$
For an integer $a$, let $E_a$ have generators $y,e$ with $ne=ay$. Inject $z$ as $zy$ and project $e$ to $1$, $y$ to $0$. A multiple of the relation vector $(-a,n)$ with second coordinate zero must be zero, so the injection is injective. An element over zero has its $e$-coefficient divisible by $n$ and can therefore be written as a multiple of $y$. The lift $e$ records $a$, and replacing $e$ by $e+by$ records $a+nb$.

For $a=0$ the middle group is $\mathbb Z\oplus\mathbb Z/n$. For $a=1$ it is $\mathbb Z e$, with injection multiplication by $n$. More generally, put $d=\gcd(n,a)>0$. The vector $(-a/d,n/d)$ is primitive, and Bézout supplies a second vector forming a lattice basis with it. Quotienting by $d$ times the first basis vector gives $E_a\cong\mathbb Z\oplus\mathbb Z/d$. For $n>2$ the classes $1$ and $-1$ are distinct even though both middle groups are infinite cyclic. The endpoint maps matter.

### Example 2. A finite cyclic kernel

For $m,n\ge1$, take $M=\mathbb Z/n$, $N=\mathbb Z/m$. The same presentation gives multiplication by $n$ on $\mathbb Z/m$. By Bézout its cokernel is $\mathbb Z/(m\mathbb Z+n\mathbb Z)$, so
$$
\operatorname{Ext}^1_{\mathbb Z}(\mathbb Z/n,\mathbb Z/m)\cong\mathbb Z/\gcd(m,n).
$$
For each $a$ modulo $\gcd(m,n)$, use
$$
E_a=\langle y,e\mid my=0,\ ne=ay\rangle.
$$
As before, inject by $y$ and project $e$ to $1$. In the generator lattice, a combination of $(m,0)$ and $(-a,n)$ with second coordinate zero is a multiple of $(m,0)$, so $y$ has order exactly $m$. An element over zero reduces to a multiple of $y$ by the second relation. The lift $e$ gives the residue of $a$. A section exists exactly when some lift $e+by$ is annihilated by $n$, which asks for $a+nb=0$ modulo $m$. This is possible exactly when $\gcd(m,n)$ divides $a$.

For $m=6$, $n=4$, the split middle group is $\mathbb Z/6\oplus\mathbb Z/4$. For $a=1$, eliminate $y=4e$ to obtain $\mathbb Z/24$. The Baer sum of two copies of this cyclic extension has relation $4e=2y$. Replacing $e$ by $e+y$ gives $4(e+y)=6y=0$, so the sum splits.

### Example 3. The dual numbers

Let $k$ be a field, $R=k[\varepsilon]/(\varepsilon^2)$ and $M=N=k=R/(\varepsilon)$. Use $P=R$ and $K=(\varepsilon)\cong k$, with generator $\varepsilon$. Every map $R\to k$ kills $\varepsilon$, so the restriction map is zero. Evaluation on $\varepsilon$ gives $\operatorname{Ext}^1_R(k,k)\cong(k,+)$.

For $a\in k$, take the two-dimensional space on $y,e$ with $\varepsilon y=0$ and $\varepsilon e=ay$. This square-zero operator defines an $R$-module $E_a$. Inject $1$ as $y$ and project $e$ to $1$, $y$ to $0$. The sequence is exact and its relation map takes $\varepsilon$ to $a$. The class $0$ has middle module $k\oplus k$. For $a\ne0$ the map $R\to E_a$ sending $1$ to $e$ takes the basis $1,\varepsilon$ to $e,ay$, so it is an isomorphism of $R$-modules. In particular $a=1$ gives
$$
0\longrightarrow k\xrightarrow{1\mapsto\varepsilon}R\longrightarrow k\longrightarrow0.
$$
For $a\ne0$ every lift $e+by$ of $1$ satisfies $\varepsilon(e+by)=ay\ne0$, so there is no $R$-linear section. The underlying vector-space sequence has a $k$-linear section.

## Definitions and basic constructions

An **extension of $M$ by $N$** is a short exact sequence
$$
\xi\colon 0\longrightarrow N\xrightarrow{j}E\xrightarrow{q}M\longrightarrow0.
$$
Here $j$ is injective, $q$ is surjective and $\operatorname{im}j=\ker q$. Equivalence means an isomorphism of middle modules commuting with the maps and inducing the identity on both ends. Any diagram map with those identities is automatically an isomorphism. An element in its kernel first projects to zero in $M$, and then injectivity of the target copy of $N$ forces it to be zero. To lift a target element, first lift its projection in $M$ and correct the difference by an element of $N$. Write $\mathcal E_R(M,N)$ for the extension classes. The classification realizes them by a set.

Fix a **projective presentation**
$$
\mathcal P\colon 0\longrightarrow K\xrightarrow{i}P\xrightarrow{p}M\longrightarrow0.
$$
Projectivity of $P$ means maps out of $P$ lift through surjections. A free module on any generating set works by lifting basis vectors independently. The kernel $K$ may be arbitrary. Define
$$
C_{\mathcal P}(N)=\operatorname{coker}\bigl(\operatorname{Hom}_R(P,N)
\xrightarrow{h\mapsto hi}\operatorname{Hom}_R(K,N)\bigr).
$$

### Lemma 1. Pushout and pullback

For $b:N\to N'$ the pushout $b_*\xi$ has middle module
$$
(N'\oplus E)/\{(b(n),-j(n)):n\in N\}.
$$
The maps are $n'\mapsto[n',0]$ and $[n',e]\mapsto q(e)$. The relations form a submodule and the projection kills it. Injectivity follows from injectivity of $j$, and surjectivity follows from that of $q$. If $q(e)=0$, write $e=j(n)$ to obtain $[n',e]=[n'+b(n),0]$. Compatible maps out of $N'$ and $E$ sum to a map on the direct sum that kills the relations, so descend uniquely. This proves the pushout property.

For $a:M'\to M$ the pullback $a^*\xi$ has middle module
$$
\{(e,m')\in E\oplus M':q(e)=a(m')\}.
$$
The maps are $n\mapsto(j(n),0)$ and $(e,m')\mapsto m'$. The first is injective, the second is onto by lifting $a(m')$, and its kernel is exactly the image of the first. Compatible maps into $E$ and $M'$ pair uniquely into the displayed submodule. Both constructions respect equivalence by applying a middle-module isomorphism and its inverse to these formulas.

## Classification and naturality

### Theorem 2. Classification by relation maps

There is a bijection $\theta_{\mathcal P}:\mathcal E_R(M,N)\to C_{\mathcal P}(N)$. Lift $p$ to $s:P\to E$ using projectivity. Since $qsi=pi=0$, there is a unique $R$-linear $f:K\to N$ with $si=jf$. Assign $[\xi]\mapsto[f]$. If $s'$ is another lift, $s'-s=jh$ for a unique $h:P\to N$, so $f'=f+hi$. Equivalence transports the lift and preserves $f$.

Conversely, push out the presentation along $f$. Lemma 1 gives an extension with middle module
$$
E_f=(N\oplus P)/\{(f(k),-i(k)):k\in K\},
$$
injection $n\mapsto[n,0]$ and projection $[n,x]\mapsto p(x)$. For $f'=f+hi$, the map $[n,x]\mapsto[n-h(x),x]$ takes $E_f$ to $E_{f'}$ because $(f(k),-i(k))$ is sent to $(f'(k),-i(k))$. Its inverse adds $h(x)$ and the endpoint maps commute.

The lift $x\mapsto[0,x]$ satisfies $[0,i(k)]=[f(k),0]$, so the first assignment recovers $[f]$. In the other direction, $[n,x]\mapsto j(n)+s(x)$ descends because $si=jf$. It induces the identity on both ends and hence is an equivalence of extensions.

### Proposition 3. The naturality squares and change of presentation

For $a:M'\to M$, use a projective presentation $\mathcal P'$ with maps $i',p'$ for $M'$. Lift $ap'$ to $u:P'\to P$ and define $v:K'\to K$ by $iv=ui'$. With $b:N\to N'$, the two squares are
$$
\begin{array}{ccc}
\mathcal E_R(M,N)&\xrightarrow{\theta_{\mathcal P}}&C_{\mathcal P}(N)\\
{\scriptstyle b_*}\downarrow && \downarrow{\scriptstyle [f]\mapsto[bf]}\\
\mathcal E_R(M,N')&\xrightarrow{\theta_{\mathcal P}}&C_{\mathcal P}(N')
\end{array}
$$
and
$$
\begin{array}{ccc}
\mathcal E_R(M,N)&\xrightarrow{\theta_{\mathcal P}}&C_{\mathcal P}(N)\\
{\scriptstyle a^*}\downarrow && \downarrow{\scriptstyle [f]\mapsto[fv]}\\
\mathcal E_R(M',N)&\xrightarrow{\theta_{\mathcal P'}}&C_{\mathcal P'}(N).
\end{array}
$$

For the first square the new lift is $x\mapsto[0,s(x)]$, with relation values $[0,jf(k)]=[bf(k),0]$. Postcomposition respects the quotient since $b(hi)=(bh)i$. For the second square the lift $x'\mapsto(su(x'),p'(x'))$ has relation values $(jfv(k'),0)$. Changing $f$ by $hi$ changes $fv$ by $(hu)i'$. A different lift $u_1$ differs from $u$ by $iw$ for some $w:P'\to K$. Then the kernel map differs by $wi'$ and the result by $(fw)i'$.

The identity lifts to the identity on a fixed presentation. Composing lifts gives a lift of the composite with the composite kernel map. Hence the quotient maps respect identities and composition, and the actions in the two variables commute by associativity of composition. Via the squares these facts hold for pullback and pushout on classes as well. Taking $a=1_M$ between two presentations gives canonical inverse maps because the composites lift $1_M$. For three presentations the composition law gives transitivity. These comparisons identify the classes assigned to the same extension and are compatible with maps in both variables.

### Proposition 4. Baer addition and the split class

Take the direct sum of two extensions, pull it back along the diagonal $M\to M\oplus M$, and push it out along addition $N\oplus N\to N$. The resulting class is the **Baer sum**. If the two lifts are $s_1,s_2$ with relation maps $f_1,f_2$, the pullback lift is $x\mapsto((s_1(x),s_2(x)),p(x))$. Its relation map is $(f_1,f_2)$. The pushout sends this to $f_1+f_2$ by the first square. Therefore the bijection transports the cokernel's abelian group law to Baer addition, and both naturality squares are squares of abelian groups.

The split extension $N\oplus M$ has lift $x\mapsto(0,p(x))$ and class zero. Conversely, if $[f]=0$ then $f=hi$. The lift $s-jh$ kills $i(K)$, so descends to a section $t:M\to E$. The map $(n,m)\mapsto j(n)+t(m)$ is an equivalence from the split extension. Thus the zero class is exactly the split class.

For a useful lifting test, fix an extension $\xi$ and a map $a:X\to M$. A section of $a^*\xi$ is exactly a map $x\mapsto(t(x),x)$ with $qt=a$. By the split-class criterion, $a$ lifts to $E$ exactly when $[a^*\xi]=0$. At a fixed presentation the corresponding exact row is
$$
0\longrightarrow\operatorname{Hom}_R(M,N)
\longrightarrow\operatorname{Hom}_R(P,N)
\longrightarrow\operatorname{Hom}_R(K,N)
\longrightarrow\mathcal E_R(M,N)\longrightarrow0 .
$$
The first arrow is injective by surjectivity of $p$. Its image consists of the maps vanishing on $i(K)$, which descend uniquely through $p$. The last map sends $f$ to the pushout along $f$ and has kernel $\{hi:h:P\to N\}$ by Theorem 2.

### Proposition 5. Identification with degree-one Ext

Extend $P$ on the left to a projective resolution, first with a free surjection $r:P_1\to K$, then with a free surjection onto $\ker r$, and continue. The first differential is $ir$ and the image of the second is $\ker r$. After applying $\operatorname{Hom}_R(-,N)$, degree-one cocycles kill $\ker r$, so are precisely the maps $fr$ for unique $f:K\to N$. Coboundaries are $(hi)r$. This computes the usual first cohomology $\operatorname{Ext}^1_R(M,N)$ as $C_{\mathcal P}(N)$. The same computation applies to every projective resolution.

Coefficient maps act by postcomposition. For $a$, the lift $u$ of Proposition 3 extends to a chain map. In degree one, lift $vr':P'_1\to K$ through $r$ using projectivity. In each higher degree, the prescribed map to the preceding term lands in its differential's kernel by the chain identity. Exactness and projectivity yield the next lift. Precomposing a degree-one cocycle $fr$ along the chain map gives $(fv)r'$. Thus the cohomology comparison is the map already proved independent of lifts and compatible with changes of presentation. The two naturality squares and the Baer law identify $\mathcal E_R(M,N)$ with $\operatorname{Ext}^1_R(M,N)$ as a bifunctor to abelian groups.

## The Yoneda lemma and universal elements

### Proposition 6. Evaluation at the identity

For a locally small category $\mathcal C$, an object $H$ and a functor $F:\mathcal C\to\mathbf{Set}$, evaluation gives a bijection
$$
\operatorname{Nat}(\operatorname{Hom}_{\mathcal C}(H,-),F)
\longrightarrow F(H),\qquad \eta\longmapsto\eta_H(1_H).
$$
Given $x\in F(H)$, define $\eta_X(h)=F(h)(x)$ for $h:H\to X$. For $g:X\to Y$, the equality $F(g)F(h)(x)=F(gh)(x)$ proves naturality. Evaluation at $1_H$ returns $x$. Conversely, applying naturality of $\eta$ along $h$ to $1_H$ gives $\eta_X(h)=F(h)\eta_H(1_H)$, proving the other inverse identity. Postcomposition with a transformation $F\to G$ sends $x$ to its image in $G(H)$. For $d:H\to H'$, precomposition by $\operatorname{Hom}(H',-)\to\operatorname{Hom}(H,-)$ sends $x$ to $F(d)(x)$. This proves naturality of the bijection. Applying the same argument to the opposite category gives the presheaf form.

A **universal element** is a pair $(H,x)$ for which each map $h\mapsto F(h)(x)$ is bijective. A natural transformation out of a represented functor is therefore determined by its value on the universal element. To prove representability one must find such a pair and prove these bijections.

## Notes on the Selmer presentation

At finite coefficient levels, the [Selmer construction](10-congruence-modules-to-sha.md#10412-a-square-presentation-of-the-global-selmer-functor) obtains a representing object and universal class by choosing a maximal minimal support. Compatibility and completeness assemble the finite levels. The Hom functor of the resulting finitely presented module takes a coefficient module to solutions of the row equations. The finite-level universal elements give the evaluations on torsion coefficients even when the assembled presenting module lies outside the torsion category. In the receiving algebra used in Step all coefficient modules are torsion, so the specialized row cokernel itself supplies the universal solution.

The square presentation requires a complete Noetherian local coefficient ring with finite residue field. The functor must be additive and linear, be left exact, and have finite coefficient support and a bound on obstructions across extensions with simple kernel. The bound controls the number of relations relative to the number of generators, so zero rows can be added to make the presentation square. Both existence of the representation and the relation bound require the arguments in the mother chapter. The [injective target](10-congruence-modules-to-sha.md#injective-target-for-selmer-relations), [Fitting ideal identities](10-fitting-ideals.md#square-relation-matrices-in-chapter-10), and [Smith reduction](10-smith-normal-form.md) enter the existing argument at their respective stages.
