# 13.4.45 Goursat’s lemma for subgroups of a finite direct product

> **Reading status.** The full bijection, its finite consequences and the hand calculations below are classical **[Expository]** material. The source notes identify the **[Lean, read]** forward construction and recovery in pinned Mathlib.

## Motivation

In the [base-level trace calculation](13-greens-theorem-and-the-literature-layer.md#13496-from-whittaker-dimension-to-the-twisted-base-level-sum), the trace of an external tensor product factors because the action of $(a,b)$ is $\rho_1(a)\otimes\rho_2(b)$. Over $\mathbb C$, the irreducible representations of the whole finite direct product are precisely the external tensors of irreducibles of the factors. On the diagonal of $G\times G$, both operators have the same group argument, giving the ordinary tensor product action of $G$. To understand which pairs occur when we restrict a representation, we need a description of the subgroup itself. [Serre, §3.2, Theorem 10, pp. 27–28](https://math.mcgill.ca/darmon/courses/23-24/algebra4/Serre.pdf)

## First examples

Compose permutations from right to left. The diagonal $D=\{(x,x):x\in S_3\}$ has six elements and both projections are onto. Each first coordinate has exactly one partner. A second subgroup is
$$
E=\{(x,y)\in S_3\times S_3:\operatorname{sgn}(x)=\operatorname{sgn}(y)\}.
$$
Each first coordinate has three partners. Parity is multiplicative, so products and inverses preserve the matching. For example,
$$
((12),(23))\,((23),(12))=((123),(132))\in E.
$$
Both subgroups have the same projections as the full product, which has $36$ elements. In $D$ the elements themselves match. In $E$ their classes modulo the even permutations match.

## Definitions

Let $G_1,G_2$ be finite groups with identities $1_1,1_2$. In their direct product, $(a,b)(a',b')=(aa',bb')$ and $(a,b)^{-1}=(a^{-1},b^{-1})$. The coordinate projections $\pi_1,\pi_2$ are homomorphisms. For $H\le G_1\times G_2$, set
$$
\begin{aligned}
 A&=\pi_1(H), & B&=\pi_2(H),\\
 N_1&=\{a\in A:(a,1_2)\in H\}, &
 N_2&=\{b\in B:(1_1,b)\in H\}.
\end{aligned}
$$
The images $A,B$ are subgroups. The two sets of coordinates identify the kernel of $\pi_2|_H$ with $N_1$ and the kernel of $\pi_1|_H$ with $N_2$. For $N\trianglelefteq A$, the quotient homomorphism sends $a$ to $aN$. It is surjective, its kernel is $N$, and $aN=a'N$ exactly when $a^{-1}a'\in N$. Call $H$ **subdirect** if $A=G_1$ and $B=G_2$.

## Goursat’s lemma

**Theorem (two finite groups).** [Expository] The subgroups $H\le G_1\times G_2$ are in bijection with the data
$$
 (A,B,N_1,N_2,\phi),\qquad
 A\le G_1,\quad B\le G_2,\quad
 N_1\trianglelefteq A,\quad N_2\trianglelefteq B,\quad
 \phi:A/N_1\xrightarrow{\sim} B/N_2 .
$$
The subgroup belonging to these data is
$$
 H_\phi=\{(a,b)\in A\times B:\phi(aN_1)=bN_2\}.
$$
The subgroup determines all five entries relative to the given factors. [Bauer–Sen–Zvengrowski, Theorem 2.1](https://arxiv.org/abs/1109.0024v3)

**Proof.** Start with $H$. The two coordinate kernels $N_1,N_2$ are subgroups by closure under multiplication and inversion on the two axes. For $a\in A$, choose $b$ with $(a,b)\in H$. For $n\in N_1$, conjugating in $H$ gives
$$
 (a,b)(n,1_2)(a,b)^{-1}=(ana^{-1},1_2)\in H.
$$
Thus $N_1\trianglelefteq A$. For $b\in B$, choose $a$ with $(a,b)\in H$. For $m\in N_2$, the conjugate $(a,b)(1_1,m)(a,b)^{-1}=(1_1,bmb^{-1})$ belongs to $H$, giving $N_2\trianglelefteq B$. Each conjugation uses an element of the corresponding projection. For example, if $H=\langle(12)\rangle\times\{1_2\}\le S_3\times G_2$, then $N_1=A=\langle(12)\rangle$, and conjugation by $(123)\in S_3$ sends $(12)$ to $(23)$ outside $N_1$.

For $(a,b),(a',b')\in H$, put $u=a^{-1}a'$ and $v=b^{-1}b'$. Then $(u,v)\in H$. If $u\in N_1$, multiply on the left by $(u^{-1},1_2)\in H$ to obtain $(1_1,v)\in H$. If $v\in N_2$, multiply on the right by $(1_1,v^{-1})\in H$ to obtain $(u,1_2)\in H$. Therefore
$$
 aN_1=a'N_1 \quad\Longleftrightarrow\quad bN_2=b'N_2 .
$$
For each $aN_1$, choose a representative $a$ and a pair $(a,b)\in H$, and set $\phi(aN_1)=bN_2$. The forward implication proves independence of both choices. The reverse implication proves injectivity. Every $b\in B$ occurs in some pair, so the map is surjective. Since $(aa',bb')\in H$ for any two pairs in $H$,
$$
 \phi\big((aN_1)(a'N_1)\big)=bb'N_2=(bN_2)(b'N_2).
$$
This proves that $\phi$ is a group isomorphism.

Every original pair lies in $H_\phi$. Conversely, if $(a,b)\in H_\phi$, take $(a,b_0)\in H$. Then $b_0N_2=bN_2$, so $b_0^{-1}b\in N_2$. Multiplying $(a,b_0)$ by $(1_1,b_0^{-1}b)\in H$ gives $(a,b)\in H$. Thus $H_\phi=H$.

Now start with a quintuple. The matching condition holds at $(1_1,1_2)$ and is preserved by coordinatewise multiplication and inversion, because the quotient projections and $\phi$ are homomorphisms. Hence $H_\phi$ is a subgroup. Equivalently, it is the preimage in $A\times B$ of the graph $\{(x,\phi(x)):x\in A/N_1\}$ under the product of the quotient projections. For each $a\in A$ some $b\in B$ represents $\phi(aN_1)$. For each $b\in B$ some $a\in A$ represents $\phi^{-1}(bN_2)$. The projections therefore recover $A,B$. The condition for $(a,1_2)$ is $\phi(aN_1)=N_2$, equivalent to $a\in N_1$ by injectivity. The condition for $(1_1,b)$ is $bN_2=N_2$, equivalent to $b\in N_2$. Finally each $aN_1$ has a pair $(a,b)$, and that pair forces the recovered map to take the value $bN_2=\phi(aN_1)$. The constructions are inverse, proving uniqueness as well as existence. $\square$

**Quotient and order checks.** [Expository] The homomorphism $H\to A/N_1$ sending $(a,b)$ to $aN_1$ is onto. Its kernel is $N_1\times N_2$ by the matching rule, so the first isomorphism theorem identifies $H/(N_1\times N_2)$ with either coordinate quotient. For fixed $a$, all partners form one coset of $N_2$ in $B$. Consequently,
$$
 |H|=|A|\,|N_2|=|B|\,|N_1|=|A/N_1|\,|N_1|\,|N_2|.
$$

## From subgroups to data and back by hand

**The diagonal in $S_3\times S_3$.** Write $e$ for the identity. Its pairs are $(x,x)$ for $x=e,(123),(132),(12),(13),(23)$. Each projection on $D$ is an isomorphism with trivial kernel. The two axes give $N_1=N_2=\{e\}$, and $\phi$ is the identity under $S_3/\{e\}\cong S_3$. Conversely, the equation on cosets for this quintuple is $a=b$, recovering all six pairs. The product $(x,x)(y,y)=(xy,xy)$ shows the group law directly. Conjugation by $(12)$ gives a different isomorphism with the same four subgroup entries, yielding pairs $(x,(12)x(12))$ such as $((123),(132))$.

**The equal-sign subgroup.** Put $r=(123)$ and $s=(12)$. Then $r^3=s^2=e$ and $srs=r^{-1}$ by conjugating the cycle. The six elements are $r^i s^\epsilon$ with $0\le i<3$ and $0\le\epsilon<2$. Their multiplication is
$$
 (r^is^\epsilon)(r^js^\eta)=r^{\,i+(-1)^\epsilon j}s^{\,\epsilon+\eta}
$$
with exponents reduced modulo $3$ and $2$, respectively. Thus the equal-sign pairs, exactly $(r^is^\epsilon,r^js^\epsilon)$ for $0\le i,j<3$ and $0\le\epsilon<2$, are closed under multiplication. Inversion keeps the same $\epsilon$ in each coordinate and replaces an exponent $i$ by $-(-1)^\epsilon i$. The $3\cdot3\cdot2=18$ elements project onto both copies because $(x,x)$ is always present. The kernel of the first projection consists of $(e,r^j)$ and the kernel of the second of $(r^i,e)$. Therefore $N_1=N_2=A_3=\{e,r,r^2\}$. Each quotient $S_3/A_3$ has cosets $A_3$ and $sA_3$. The latter squares to $A_3$, identifying the quotient with $C_2$. The induced isomorphism sends even to even and odd to odd. Conversely, the identity on these two parity classes gives nine even-even and nine odd-odd pairs. These two blocks are the two cosets of $A_3\times A_3$ in $E$, so $E/(A_3\times A_3)\cong C_2$.

**A subgroup of $C_4\times C_2$.** Use addition modulo $4$ and $2$. Start with $A=C_4$, $B=C_2$, $N_1=\{0,2\}$ and $N_2=\{0\}$. The isomorphism $C_4/N_1\to C_2/N_2$ sends the even coset to $0+N_2$ and the odd coset to $1+N_2$. The complete element list is
$$
 h_0=(0,0),\qquad h_1=(1,1),\qquad h_2=(2,0),\qquad h_3=(3,1).
$$
Coordinatewise addition gives the entire table.

| $+$ | $h_0$ | $h_1$ | $h_2$ | $h_3$ |
| --- | --- | --- | --- | --- |
| $h_0$ | $h_0$ | $h_1$ | $h_2$ | $h_3$ |
| $h_1$ | $h_1$ | $h_2$ | $h_3$ | $h_0$ |
| $h_2$ | $h_2$ | $h_3$ | $h_0$ | $h_1$ |
| $h_3$ | $h_3$ | $h_0$ | $h_1$ | $h_2$ |

Reading back, the first coordinates exhaust $C_4$ and the second exhaust $C_2$. Zero in the second coordinate leaves $0,2$ in the first, and zero in the first leaves only $0$ in the second. The table identifies the subgroup with $C_4$ via $h_1$ and gives the order-two quotient by $\{h_0,h_2\}$. Its odd class corresponds to $1$ in $C_2$. A product of coordinate subgroups with these projections would have eight elements. This subgroup has four and omits $(1,0)$.

## When full projections force the full product

**Corollary.** [Expository] If $G_1,G_2$ have no common nontrivial quotient, every subdirect subgroup of $G_1\times G_2$ is the full product. Indeed, a subdirect subgroup has common quotient $G_1/N_1\cong G_2/N_2$. Triviality forces $N_1=G_1$ and $N_2=G_2$, so the matching condition holds for every pair. Conversely, a common nontrivial quotient $Q$ with surjections $q_i:G_i\to Q$ gives a proper subdirect subgroup by $q_1(a)=q_2(b)$. Each projection is onto by surjectivity of the other map. A pair with $q_1(a)\ne 1$ and $b=1_2$ is excluded.

For nonisomorphic finite simple groups the only common quotient is trivial, since a nontrivial quotient of a simple group is isomorphic to the group itself. For isomorphic finite simple groups, besides the whole product there are exactly the graphs of isomorphisms $G_1\to G_2$. A nontrivial common quotient forces both kernels to be trivial. Each graph projects bijectively, has order $|G_1|$, and is proper because the factors are nontrivial. Distinct isomorphisms give distinct graphs, since the partner of every first coordinate is its image.

## Notes on the formal sources

In Mathlib’s `Subgroup.goursat`, the coordinate maps first land in their images, so the two normality assertions have precisely the ambient groups $A$ and $B$. `Subgroup.goursat_surjective` compares equality in the two quotients and turns the common image into the graph of a multiplicative equivalence. The general theorem then takes the preimage of that graph. Its `comap_map_eq_self` step uses the inclusion of the product of the two coordinate kernels in the original subgroup. Our coset correction above is the elementwise form of that step. [Pinned general theorem](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/GroupTheory/Goursat.lean#L128-L174)

The Lean declaration is existential, with an explicit recovery equality. The proof here also checks the reverse passage for arbitrary input data and proves uniqueness of all entries. Chapter 13’s external tensor background uses the product of traces, a product subgroup and a finite sum over its coordinates. The actual formal calculation supplies the base-level weighted trace identity. The subgroup classification supplies background for restrictions in two finite factors. [Declaration-level sources and calls](../sources/SOURCES.md#ch13-goursat-sources)
