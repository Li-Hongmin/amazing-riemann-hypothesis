# 13.4.49 Burnside’s orbit count and Pólya’s color inventories

**Status.** The finite orbit count has a complete pinned Mathlib proof [Lean, read]. The coloring and inventory theorems below have complete classical proofs [Expository]. The permutation-character calculation specializes the same averaging theorem used in Chapter 13’s finite-character pairing. [Chapter 13](13-greens-theorem-and-the-literature-layer.md#1347-parabolic-induction-and-the-virtual-character-subtraction) · [Source map](../sources/SOURCES.md#ch13-polya-sources)

## Motivation

A finite group can act on a set with orbits of many sizes, yet the average number of points fixed by a group element is always an integer. For a permutation representation this average is the pairing with the trivial character. We first count it by assigning the same number of fixed pairs to each orbit. We then use the cycles of each position permutation to compute that average for colorings, including how often each color occurs.

## Example. Two red vertices on a square

Choose two of the four vertices of a square to be red and color the others blue. The six choices fall into two orbits under square symmetries. Four choices put red at adjacent vertices, and two put red at opposite vertices. The orbit sizes are already different within this one inventory. A rotation or reflection can fix a coloring even while moving its red vertices. For instance, a half turn exchanges the two red vertices in an opposite pair and exchanges the two blue vertices.

## Definitions

Let a finite group $G$ act on a finite set $X$ on the left, so $1x=x$ and $(gh)x=g(hx)$. The orbit of $x$ is $Gx=\{gx:g\in G\}$, its stabilizer is $G_x=\{g:gx=x\}$, and the set fixed by one element $g$ is $\operatorname{Fix}_X(g)=\{x:gx=x\}$. Write $X/G$ for the set of orbits. The fixed set of the whole group is $\bigcap_{g\in G}\operatorname{Fix}_X(g)$.

## Lemma. Orbit–stabilizer

For each $x\in X$, $|Gx|\,|G_x|=|G|$.

**Proof.** The action laws make $G_x$ a subgroup. The map $g\mapsto gx$ is onto $Gx$, and $gx=hx$ holds exactly when $h^{-1}g\in G_x$. Its fibers are the left cosets $hG_x$. Multiplication by $h$ is a bijection from $G_x$ to $hG_x$. Counting the fibers gives the product formula.

## Theorem. Burnside’s orbit count

$$
|X/G|=\frac{1}{|G|}\sum_{g\in G}|\operatorname{Fix}_X(g)|.
$$

**Proof.** Let $S=\{(g,x)\in G\times X:gx=x\}$. The fiber of $S$ over $g$ has size $|\operatorname{Fix}_X(g)|$. The fiber over $x$ has size $|G_x|$. Group the latter fibers by orbit. For every $x$ in an orbit $O$, the lemma gives $|G_x|=|G|/|O|$. Consequently
$$
\sum_{g\in G}|\operatorname{Fix}_X(g)|
=|S|=\sum_{O\in X/G}\sum_{x\in O}|G_x|
=\sum_{O\in X/G}|G|=|G|\,|X/G|.
$$
Each orbit contributes one full group order regardless of its size. The identity of $G$ ensures $|G|>0$, so division is valid and gives a nonnegative integer. For $X=\varnothing$ both counts are zero.

## Lemma. Fixed colorings and disjoint cycles

Let $G$ now act on a finite set of positions $\Omega$, with $n=|\Omega|$. Let $C=\{1,\ldots,q\}$ be the set of named colors, and write $X=C^\Omega$ for all functions $f:\Omega\to C$. The group acts only on positions. With
$$
(gf)(u)=f(g^{-1}u),
$$
we have $(g(hf))(u)=f(h^{-1}g^{-1}u)=((gh)f)(u)$ and $1f=f$. Let $c_j(g)$ be the number of $j$-cycles of the induced permutation on $\Omega$, including its singleton cycles, and put $c(g)=\sum_{j=1}^n c_j(g)$. Then
$$
|\operatorname{Fix}_{C^\Omega}(g)|=q^{c(g)}.
$$

**Proof.** Being fixed means $f(g^{-1}u)=f(u)$ for every $u$, equivalently $f(gu)=f(u)$ for every $u$. Iterating shows that $f$ is constant on each orbit of the powers of $g$ on $\Omega$. These orbits partition $\Omega$. On each orbit, the powers list the positions in order until the first return, making the orbit one cycle. Conversely, a function constant on these cycles satisfies $gf=f$. Assigning a color to each cycle and extending across its positions are inverse maps between functions on the cycle set and fixed colorings. The count is therefore a product of $c(g)$ factors of $q$. The construction permits every tuple of cycle colors.

## Theorem. Pólya’s color inventory

For this action on $\Omega$, its **cycle index** is the rational polynomial
$$
Z_G(z_1,\ldots,z_n)
=\frac{1}{|G|}\sum_{g\in G}\prod_{j=1}^n z_j^{c_j(g)}.
$$
The action on positions is understood in the notation $Z_G$. For $f\in C^\Omega$ set $m_i(f)=|f^{-1}(i)|$ and let $w(f)=\prod_{i=1}^q x_i^{m_i(f)}$. The inventory polynomial and the total count are
$$
\begin{aligned}
F_{G,C}(x_1,\ldots,x_q)
&=\sum_{[f]\in C^\Omega/G}w(f)
= Z_G(p_1,\ldots,p_n),\qquad p_j=\sum_{i=1}^q x_i^j,\\
|C^\Omega/G|
&=Z_G(q,\ldots,q)=\frac{1}{|G|}\sum_{g\in G}q^{c(g)}.
\end{aligned}
$$
For nonnegative integers $a_i$, the coefficient of $\prod_{i=1}^q x_i^{a_i}$ counts orbits using color $i$ exactly $a_i$ times. In particular, the substituted polynomial has nonnegative integer coefficients.

**Proof.** For each $g$, $(gf)^{-1}(i)=g(f^{-1}(i))$, so the multiplicities are constant on each orbit. This proves that $w(f)$ in the orbit sum is well defined. For any tuple $a=(a_1,\ldots,a_q)$, the set $X_a$ of colorings with these multiplicities is $G$-stable. Apply the orbit count to $X_a$, multiply by $\prod_i x_i^{a_i}$, and sum over its possible inventories. Since the sets $X_a$ partition $C^\Omega$, this gives
$$
\sum_{[f]\in C^\Omega/G}w(f)
=\frac{1}{|G|}\sum_{g\in G}\sum_{f\in\operatorname{Fix}_{C^\Omega}(g)}w(f).
$$
On a cycle of length $j$, choosing color $i$ contributes $x_i^j$ because it colors $j$ positions at once. Different cycles are disjoint, and the fixed-coloring bijection gives every choice of colors over the cycle set exactly once. Distributing the product of the cycle sums gives the inner sum as $\prod_{j=1}^n p_j^{c_j(g)}$. Substitution gives the first identity. Its coefficient interpretation comes from the orbit sum. Putting every $x_i=1$ gives the second identity, which also follows by substituting the fixed-coloring lemma into the orbit count.

## Worked example. Square bracelets and rotation-only necklaces

Label the vertices $0,1,2,3$ in cyclic order. Take $r(i)=i+1$ and $s(i)=-i$ modulo $4$. The eight square symmetries are $r^k$ and $r^ks$ for $0\le k<4$, with $r^ks(i)=k-i$. The equation for a fixed vertex of a reflection is $2i=k$ modulo $4$. Even $k$ fixes two opposite vertices and exchanges the other two. Odd $k$ fixes no vertices and exchanges two pairs.

| Symmetries | Permutations, with singleton cycles | Multiplicity | Cycle monomial per element | Fixed $q$-colorings per element | Fixed two-red two-blue colorings per element |
| --- | --- | ---: | --- | ---: | ---: |
| Identity | $(0)(1)(2)(3)$ | 1 | $z_1^4$ | $q^4$ | 6 |
| Quarter turns $r,r^3$ | $(0123)$, $(0321)$ | 2 | $z_4$ | $q$ | 0 |
| Half turn $r^2$ | $(02)(13)$ | 1 | $z_2^2$ | $q^2$ | 2 |
| Reflections $s,r^2s$ through vertices | $(0)(2)(13)$, $(1)(3)(02)$ | 2 | $z_1^2z_2$ | $q^3$ | 2 |
| Reflections $rs,r^3s$ through edges | $(01)(23)$, $(03)(12)$ | 2 | $z_2^2$ | $q^2$ | 2 |

The identity admits $\binom{4}{2}=6$ choices of red positions. A four-cycle can use only one color. With two two-cycles, choose the red cycle in two ways. With one two-cycle and two singleton cycles, the two-cycle is all red or all blue, and the two singletons must both have the other color.

For the dihedral group of order eight, denoted $D_4$, the table gives
$$
Z_{D_4}=\frac{z_1^4+2z_4+3z_2^2+2z_1^2z_2}{8}.
$$
Thus the two-color total is $(16+4+12+16)/8=6$, and the three-color total is $(81+6+27+54)/8=21$. For red and blue variables $R,B$, put $p_j=R^j+B^j$. The coefficient of $R^2B^2$ in $Z_{D_4}(p_1,p_2,p_3,p_4)$ is
$$
\frac{6+2\cdot 0+3\cdot 2+2\cdot 2}{8}=2,
$$
using the coefficients in $(R+B)^4$, $R^4+B^4$, $(R^2+B^2)^2$ and $(R+B)^2(R^2+B^2)$, respectively.

For rotations alone, only the first three rows occur. They give
$$
Z_{C_4}=\frac{z_1^4+2z_4+z_2^2}{4},
\qquad
Z_{D_4}=\frac{1}{2}Z_{C_4}+\frac{z_1^2z_2+z_2^2}{4}.
$$
The totals are $(16+4+4)/4=6$ and $(81+6+9)/4=24$, respectively. The same inventory coefficient is $(6+2\cdot0+2)/4=2$. Adjacent and opposite red pairs are already the two classes under rotations.

For three colors, the three losses under reflection can also be seen directly. Every binary word of length four is rotation-equivalent to its reversal. A color of smaller multiplicity occurs zero, one or two times, and in the last case adjacency or opposition determines the rotation class. A word using all three colors has one repeated color $A$. When its copies of $A$ are opposite, the word $ABAC$ is rotation-equivalent to its reversal. When they are adjacent, the cyclic words $AABC$ and $AACB$ give distinct rotation classes. In each class there is exactly one cyclic reading that starts with the ordered adjacent pair $AA$. Reflection exchanges the classes, and there are three choices of the repeated color. This gives the difference $24-21=3$.

## Why the character average is the same integer

For a finite $G$-set $X$, let $V=\mathbb C[X]$ have basis $e_x$ for $x\in X$ and action $\rho(g)e_x=e_{gx}$. The diagonal entry at $x$ is $1$ when $gx=x$ and $0$ otherwise. The permutation character is therefore $\chi_X(g)=\operatorname{tr}\rho(g)=|\operatorname{Fix}_X(g)|$.

Use the normalized averaging operator $P=|G|^{-1}\sum_g\rho(g)$. Left multiplication permutes the summation index, so $\rho(h)P=P$ for every $h$. This puts its image in $V^G$, and $P$ acts as the identity on $V^G$. Hence $P$ projects onto $V^G$. The decomposition $V=\operatorname{im}P\oplus\ker P$ follows by writing $v=Pv+(v-Pv)$, and its identity and zero blocks give $\operatorname{tr}P=\dim V^G$. The coefficient of $e_x$ in a fixed vector is constant along $Gx$. Conversely, an assignment of one coefficient to each orbit gives a fixed vector. The orbit sums $\sum_{x\in O}e_x$ thus form a basis of $V^G$.

With the inner product linear in the first variable,
$$
\langle \alpha,\beta\rangle_G
=\frac1{|G|}\sum_{g\in G}\alpha(g)\overline{\beta(g)},\qquad
\langle\chi_X,\mathbf 1\rangle_G
=\operatorname{tr}P=\dim V^G=|X/G|.
$$
This is the multiplicity of the trivial representation. In Chapter 13’s general pairing, for genuine complex characters $\chi_U,\chi_W$, the factor $\overline{\chi_U(g)}$ can be written $\chi_U(g^{-1})$: the eigenvalues of the finite-order operator on $U$ are roots of unity, so taking inverses conjugates them. The operators have eigenbases because each is annihilated by a polynomial $t^m-1$ with distinct complex roots. On $\operatorname{Hom}_{\mathbb C}(U,W)$ the action is $T\mapsto \rho_W(g)T\rho_U(g^{-1})$. In matrix-unit bases coming from eigenbases of the two operators at $g$, its eigenvalues are the products of those on $W$ and the reciprocals of those on $U$. Its trace is $\chi_W(g)\chi_U(g^{-1})$. Its invariant subspace consists of the equivariant maps, so the same averaging argument gives $\langle\chi_W,\chi_U\rangle_G=\dim\operatorname{Hom}_G(U,W)$, with the arguments in that order. Taking $U$ trivial recovers the permutation calculation.

The P16 call at `CharacterDecompositionAndClassFunctionExpansion.lean:60` passes the two representations to the pinned Hom pairing. The resulting `ip_char_nat` is used at line 206 to make the coefficients in `char_decomp` actual multiplicities. This is the chapter’s use of the character average. [Chapter 13 pairing convention](13-greens-theorem-and-the-literature-layer.md#1347-parabolic-induction-and-the-virtual-character-subtraction) · [Pinned calls](../sources/SOURCES.md#ch13-polya-sources)

## Notes

- **Empty positions and empty palettes.** For $\Omega=\varnothing$ there is a unique coloring for every palette, including the empty one. Every group element has zero cycles, $Z_G=1$, the inventory polynomial is $1$, and the count uses $q^0=1$ even at $q=0$. If $q=0$ and $n>0$, there are no colorings. Each permutation has at least one nonempty cycle, so the fixed-coloring count is zero and the cycle product contains a zero color sum.
- **Trivial action.** For $n>0$, every position is a singleton cycle, so $Z_G=z_1^n$ and the inventory polynomial is $(x_1+\cdots+x_q)^n$. Each coloring forms its own orbit, and the total is $q^n$.
- **Nonfaithful action.** Let $K=\ker(G\to\operatorname{Sym}(\Omega))$. The action on colorings, their orbits, and their inventories factor through $G/K$. Each image permutation occurs $|K|$ times in the average, and $|G|=|K|\,|G/K|$. The cycle index and both coloring formulas are consequently the same whether calculated over $G$ or its image. This argument uses the kernel on positions, even when the coloring action has a larger kernel.
- **Finite-character companions.** Molien uses the same projection on graded polynomial pieces. The Frobenius–Schur indicator uses a flip on invariant tensors. The two-prime solvability theorem concerns the order of the group itself. The Frattini companion uses the congruence between the size of a finite $p$-group set and the number fixed by the whole group, since only singleton orbits contribute modulo $p$. [Molien](13-molien-invariants.md) · [Frobenius–Schur](13-frobenius-schur-indicator.md) · [Burnside solvability](13-burnside-solvability.md) · [Frattini](13-frattini-burnside-basis.md)
- **Sources.** The orbit count is also called the Cauchy–Frobenius lemma. Stanley’s historical notes trace the transitive case to Cauchy and the general formula to Frobenius, and credit Redfield’s earlier group reduction function and Pólya’s independent cycle index and enumeration theorem. The pinned library’s cycle type records nontrivial cycle lengths. In this chapter each fixed position also gives a length-one cycle. [Historical references and declaration map](../sources/SOURCES.md#ch13-polya-sources)
