# 13.4.46 Normal abelian Hall subgroups and their complements

**[Expository]** This section proves the abelian-kernel case of the classical Schur–Zassenhaus theorem, including conjugacy by elements of the kernel. In [Proposition 13.11](13-greens-theorem-and-the-literature-layer.md#prop-13-11), a complement to a normal Sylow subgroup gives a quotient model of order prime to the characteristic. This lets the Brauer argument compute on the complement and pull back along a homomorphism. To see what goes into obtaining such a model, start with a choice of one element per coset. Its products may fail to agree with the quotient multiplication. When the kernel is abelian and its order is coprime to the index, we can average that failure and correct every representative at once.

**First example.** In $S_3$, the two parity classes form the quotient by $\langle(123)\rangle$. Choosing $(12)$ to represent the odd class gives a section that respects multiplication, since $(12)^2=1$. Choosing $(13)$ gives another section, and conjugation by $(123)$ sends $(13)$ to $(12)$. There are two questions in general. Can we turn arbitrary coset representatives into a homomorphic section, and how do two homomorphic sections differ?

## Complements, quotient action and factor sets

**Definitions.** Let $G$ be finite, $N\trianglelefteq G$ abelian, $Q=G/N$, and $q:G\to Q$ the quotient homomorphism. Put $m=|Q|=[G:N]$. The subgroup $N$ is a *Hall subgroup* when $\gcd(|N|,m)=1$. A complement is a subgroup $H\le G$ with $NH=G$ and $N\cap H=\{1\}$. These two conditions make $q|_H:H\to Q$ surjective and injective, respectively. Conversely, if $q|_H$ is bijective, its kernel gives the intersection condition, and for each $g\in G$ the unique $h\in H$ over $q(g)$ gives $g=(gh^{-1})h$ with $gh^{-1}\in N$. Thus complements correspond to homomorphic sections of $q$ by taking the image in one direction and the inverse of $q|_H$, followed by inclusion, in the other.

Use additive notation in $N$ and write $\iota:N\to G$ for its inclusion. For $x\in Q$, choose any lift $g$ and define $x\cdot n$ by $\iota(x\cdot n)=g\iota(n)g^{-1}$. Normality makes this an automorphism of $N$. Another lift has the form $\iota(a)g$ with $a\in N$. The additional conjugation by $\iota(a)$ is trivial on $N$ by commutativity. Lifts of $x$ and $y$ multiply to a lift of $xy$, so $(xy)\cdot n=x\cdot(y\cdot n)$, and $1$ acts as the identity. This quotient action already exists before we choose a complement.

Choose a set-theoretic section $s:Q\to G$ with $s(1)=1$. The *factor set* $f:Q\times Q\to N$ records the defect in its multiplication.
$$
 s(x)s(y)=\iota(f(x,y))s(xy),\qquad
 \iota(f(x,y))=s(x)s(y)s(xy)^{-1}.
$$
The last product lies in $N$ because its image in $Q$ is $xy(xy)^{-1}$. Also $f(1,y)=f(x,1)=0$. Multiplying $s(x),s(y),s(z)$ with the two parenthesizations gives, after cancelling $s(xyz)$,
$$
 f(x,y)+f(xy,z)=x\cdot f(y,z)+f(x,yz).
$$
The action appears when moving $\iota(f(y,z))$ past $s(x)$ on the second parenthesization. This is the normalized $2$-cocycle identity. For any function $a:Q\to N$ with $a(1)=0$, write $s_a(x)=\iota(a(x))s(x)$. Multiplying these representatives and using the same conjugation rule gives
$$
 f_a(x,y)=f(x,y)+a(x)+x\cdot a(y)-a(xy).
$$
The last three terms are the coboundary $\delta a(x,y)$ of the $1$-cochain $a$.

## Averaging a factor set and a difference of sections

**Lemma (division by the index).** Suppose $\gcd(|N|,m)=1$. Multiplication by $m$ is an automorphism of the additive group $N$, and its inverse commutes with the $Q$-action.

*Proof.* Set $r=|N|$. By Lagrange, the order of every $n\in N$ divides $r$, so $rn=0$. Choose integers $u,v$ with $um+vr=1$. Scalar multiplication by $u$ is an additive endomorphism, including for negative $u$ by taking inverses. For every $n$,
$$
 u(mn)=m(un)=(1-vr)n=n.
$$
Thus $n\mapsto un$ is the inverse of multiplication by $m$. Each $x$ acts additively, so $x\cdot(un)=u(x\cdot n)$. Below $m^{-1}n$ means this inverse applied to $n$. $\square$

**Theorem (Schur–Zassenhaus for an abelian normal Hall subgroup).** For finite $G$ and abelian $N\trianglelefteq G$ with $\gcd(|N|,[G:N])=1$, there is a complement $H$ with $G=N\rtimes H$. Given any two complements $H_1,H_2$, there is an $n\in N$ with $H_2=\iota(n)H_1\iota(n)^{-1}$.

*Proof of splitting.* For the normalized factor set above let $F(x)=\sum_{z\in Q} f(x,z)$. Sum the $2$-cocycle identity over $z$. The term $f(x,y)$ contributes $mf(x,y)$, and $z\mapsto yz$ permutes $Q$, so $\sum_z f(x,yz)=F(x)$. Additivity of the action gives $\sum_z x\cdot f(y,z)=x\cdot F(y)$. Hence
$$
 mf(x,y)+F(xy)=x\cdot F(y)+F(x).
$$
Define $b(x)=m^{-1}F(x)$. Then $b(1)=0$ and
$$
 f(x,y)=b(x)+x\cdot b(y)-b(xy).
$$
The actual homomorphic section is
$$
 \sigma(x)=\iota(-b(x))s(x).
$$
It still satisfies $q(\sigma(x))=x$, and the change-of-section formula gives $f_{-b}=f-\delta b=0$, so $\sigma(x)\sigma(y)=\sigma(xy)$.

Set $H=\sigma(Q)$. If $\sigma(x)\in N$, applying $q$ gives $x=1$ and $\sigma(x)=1$. For any $g\in G$, its factor in $H$ must be $\sigma(q(g))$, and the factor in $N$ must be $g\sigma(q(g))^{-1}$, which does lie in $N$. This proves unique decomposition. The bijection $(n,x)\mapsto\iota(n)\sigma(x)$ respects multiplication for the law
$$
 (n,x)(n',y)=(n+x\cdot n',xy)
$$
by moving $\iota(n')$ past $\sigma(x)$ and then multiplying the two section values. This is the semidirect product law for $N\rtimes Q$, giving the internal semidirect product with $H$ via $q|_H$.

*Proof of conjugacy.* Let $\sigma_1,\sigma_2$ be the sections of $H_1,H_2$ and define $d:Q\to N$ by $\sigma_2(x)=\iota(d(x))\sigma_1(x)$. Since both sections multiply, their factor sets vanish. The change-of-section formula gives the $1$-cocycle identity
$$
 d(xy)=d(x)+x\cdot d(y).
$$
Put $D=\sum_{y\in Q}d(y)$. The sum of the left side over $y$ equals $D$, since multiplication by $x$ permutes $Q$. The right side sums to $md(x)+x\cdot D$. For $n=m^{-1}D$ this yields
$$
 d(x)=n-x\cdot n.
$$
Indeed, in $G$ one has
$$
 \iota(n)\sigma_1(x)\iota(n)^{-1}
 =\iota(n-x\cdot n)\sigma_1(x)
 =\sigma_2(x).
$$
Taking images gives the required conjugacy. The formula uses left conjugation by $\iota(n)$. With the convention $\delta n(x)=x\cdot n-n$, the difference $d$ equals $-\delta n$. $\square$

## Calculations with original group elements

Compose permutations right to left. We write the identity as $e$ in the permutation lists. In the additive calculations, a letter naming a permutation in the kernel also denotes its additive coordinate under $\iota$.

### The normal $C_3$ in $S_3$

Let $r=(123)$, $t=(12)$ and $N=\langle r\rangle$. Identify $N$ with $\mathbb Z/3\mathbb Z$ by $i\mapsto r^i$. The sign map gives $Q=\{1,x\}$, with $x=q(t)$. The equality $trt^{-1}=(213)=r^{-1}$ gives $x\cdot i=-i$. For each $i$ the section $s_i(1)=e,\ s_i(x)=r^it$ has zero factor set. The only entry outside the identity row and column is $f_i(x,x)$, which is zero since $(r^it)^2=r^ir^{-i}=e$. Thus the section correction is zero for each $s_i$.

The entire odd coset is $t=(12),\ rt=(13),\ r^2t=(23)$. A complement projects bijectively to $Q$, so these give exactly $H_i=\{e,r^it\}$ for $i=0,1,2$. Directly,
$$
 r^j(r^it)r^{-j}=r^{\,i+2j}t.
$$
For $H_i,H_{i'}$ the difference of sections is $d(1)=0$ and $d(x)=i'-i$. The average in $\mathbb Z/3\mathbb Z$ gives $j=2(i'-i)$ since $2^{-1}=2$, and $i+2j=i'$ modulo $3$. Every element has unique form $r^it^\epsilon$ for $0\le i<3$ and $0\le\epsilon<2$.

### The normal $V_4$ in $A_4$

Put $a=(12)(34)$, $b=(14)(23)$, $c=(13)(24)$ and $t=(123)$. The set $N=\{e,a,b,c\}$ is a subgroup since $a,b$ are commuting involutions with $ab=c$. It is normal because conjugation permutes the double transpositions. The quotient has order $3$ and is generated by $x=q(t)$. Conjugating by $t$ sends $a$ to $b$, $b$ to $c$ and $c$ to $a$ by relabeling the symbols. Write $T$ for this action. In additive notation $a+b=c$, $a+a=b+b=c+c=0$, and $y+Ty+T^2y=0$ for every $y\in N$.

Choose $s(1)=e$, $s(x)=at$, $s(x^2)=t^2$. In coordinates $yt^i$ multiplication is $(yt^i)(zt^j)=(y+T^iz)t^{i+j}$ with exponents modulo $3$. Thus $s(x)s(x)=ct^2$, $s(x)s(x^2)=a$, $s(x^2)s(x)=c$, and $s(x^2)s(x^2)=t=a(at)$. Dividing each product on the right by the representative of its quotient class gives the table in $N$.

| $f$ | $1$ | $x$ | $x^2$ |
| --- | --- | --- | --- |
| $1$ | $0$ | $0$ | $0$ |
| $x$ | $0$ | $c$ | $a$ |
| $x^2$ | $0$ | $c$ | $a$ |

The row sums are $0,b,b$. Multiplication by $3$ on $V_4$ is the identity, so the averaged cochain has values $0,b,b$. Its negative is itself, and the corrected section has values $e,ct,bt^2$. One can also check directly that $(ct)^2=(c+Tc)t^2=bt^2$ and $(ct)^3=e$.

The ordinary section $x^i\mapsto t^i$ has zero factor set. Every complement contains exactly one lift of $x$, of the form $yt$. Every such lift has order $3$ since $(yt)^3=\iota(y+Ty+T^2y)=e$ and $q(yt)=x$. The full list of complements, including their second lift, is as follows. The conjugator column gives the element sending $\langle t\rangle$ to the indicated complement.

| $y$ in $N$ | $yt$ | $(yt)^2=(y+Ty)t^2$ | Conjugator from $\langle t\rangle$ |
| --- | --- | --- | --- |
| $0$ | $(123)$ | $(132)$ | $e$ |
| $a$ | $(243)$ | $(234)$ | $b$ |
| $b$ | $(134)$ | $(143)$ | $c$ |
| $c$ | $(142)$ | $(124)$ | $a$ |

Each subgroup consists of $e$ and the two displayed cycles. Equivalently, the four subgroups are the stabilizers of $4,1,2,3$, in table order. To verify the conjugator column, the difference from $x^i\mapsto t^i$ is $d(1)=0$, $d(x)=y$, $d(x^2)=y+Ty$. The average is $Ty$. Left conjugating $t$ by $\iota(Ty)$ changes its kernel coordinate by $Ty-T^2y=Ty+T^2y=y$. From the complement for $y$ to the one for $z$, the average and conjugator have coordinate $T(z-y)$.

### Dropping coprimality in $C_4$

Write $G=\mathbb Z/4\mathbb Z$ and $N=\{0,2\}$. Here $Q=\{1,x\}\cong C_2$ acts trivially. Choose $s(1)=0,\ s(x)=1$ in additive notation for $G$. The normalized factor set has $f(x,x)=1+1-0=2$. Changing the odd lift by $a(x)\in\{0,2\}$ changes this entry by $2a(x)=0$. Both odd lifts, $1$ and $3$, double to $2$, so neither can be the image of the order-two generator under a homomorphic section. The only order-two subgroup is $N$. Thus this extension has no complement, and multiplication by $m=2$ on $N$ is the zero map.

## Classical precedent and the Brauer call

The two finite sums above are the explicit degree-two and degree-one averages for the abelian case of Schur–Zassenhaus. Kiyoshi Igusa's notes give these same low-degree averages in Theorems 13.1 and 13.4 and relate complements and sections in Lemma 13.6. [Igusa, §13, pp. 1–3](https://people.brandeis.edu/~igusa/Math131b/SZL.pdf) Two misprints on p. 2 of these notes, a sign in the proof of Theorem 13.4 and “complementary to Q” for “complementary to K” in Lemma 13.6, are recorded in the [source register](../sources/SOURCES.md#ch13-abelian-hall-sources).

Thomas Browning's pinned Mathlib file constructs a complement in the abelian case as the stabilizer of a class of left transversals. The comparison of transversals uses a product over cosets and the inverse of the index-power bijection. The exported existence theorem uses that abelian auxiliary after an induction on group order. In the archive, the direct call in Proposition 13.11 is to this general existence theorem. At the next step the complement identifies with the quotient via `IsComplement'.QuotientMulEquiv`, which composed with the quotient map gives the projection onto the complement. [Pinned Mathlib and archive call sites](../sources/SOURCES.md#ch13-abelian-hall-sources)

In the Brauer argument, the kernel of that quotient is a normal Sylow $p$-subgroup. For example, an admissible group can be a nonabelian $p$-group, with the Sylow kernel equal to the whole group. The general existence citation [Lean] in Proposition 13.11 therefore supplies the stated step. The conjugacy calculation above has a related formal precedent in the archive's private `lu_conj` for two lifts with the same image under a homomorphism. Its consumer is a separate local lifting argument. [Proposition 13.11](13-greens-theorem-and-the-literature-layer.md#prop-13-11) · [Declaration-level sources](../sources/SOURCES.md#ch13-abelian-hall-sources)
