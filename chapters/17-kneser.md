# Chapter 17 companion. Kneser’s addition theorem

**[Expository]** The finite abelian sumset theorem below is due to Martin Kneser. We give the complete intersection–union proof in the style of Matt DeVos. The pinned Lean sources supply several of its ingredients. The theorem proved here belongs to the classical background for P13. [Classical sources and declaration map](../sources/SOURCES.md#ch17-kneser-sources)

## Motivation

The Cauchy–Davenport companion proves that nonempty sets in a prime cyclic group give at least one new guaranteed sum for each additional input element, up to saturation. Its example of even residues modulo $8$ shows how a subgroup can suppress this growth. Kneser’s theorem measures growth in the quotient by the translations preserving the sumset. Each occupied quotient class then contributes a full coset upstairs. [Cauchy–Davenport companion](17-cauchy-davenport.md#remarks)

## Three examples

We add residues modulo the stated modulus and keep each distinct outcome once. In each example put $S=A+B$ and let $H$ be the set of shifts preserving $S$. The **expansions** $A+H$ and $B+H$ fill out the occupied cosets, and $q$ sends an element to its coset.

**Modulo 8, periodic equality.** Take $A=B=\{0,2,4,6\}$. Every row of the sum table is a cyclic shift of $(0,2,4,6)$, so
$$
S=H=A+H=B+H=\{0,2,4,6\}.
$$
Each even shift preserves this set, and every odd shift sends it to the odd residues. Here $q$ is reduction modulo $2$, and $q(A)=q(B)=q(S)=\{0\}$. The only occupied coset is $0+H$ and the bound is $4=4+4-4$.

**Modulo 12, partially occupied input cosets.** Take $A=B=\{0,1,4,5\}$. The four rows of sums, with columns and rows in the order $0,1,4,5$, are
$$
(0,1,4,5),\quad (1,2,5,6),\quad (4,5,8,9),\quad (5,6,9,10).
$$
Thus $S=\{0,1,2,4,5,6,8,9,10\}$. Set $H=\{0,4,8\}$. The sumset consists of $H$, $1+H=\{1,5,9\}$ and $2+H=\{2,6,10\}$. Its complement is the single coset $3+H=\{3,7,11\}$, so a shift preserves $S$ exactly when it preserves this coset, that is, when the shift belongs to $H$. The expansions are
$$
A+H=B+H=\{0,1,4,5,8,9\}=H\cup(1+H).
$$
Each input misses one element in each of its two occupied cosets. Under $q$ given by reduction modulo $4$, $q(A)=q(B)=\{0,1\}$ and $q(S)=\{0,1,2\}$. The bound is $9=6+6-3$.

**Modulo 12, strict inequality without a period.** Take $A=\{0,1\}$ and $B=\{0,3\}$. The two rows are $(0,3)$ and $(1,4)$, giving $S=\{0,1,3,4\}$. As $0\in S$, any shift preserving $S$ belongs to $S$. The shift $1$ sends $1$ to $2$, the shift $3$ sends $3$ to $6$, and the shift $4$ sends $1$ to $5$. Thus $H=\{0\}$. The expansion $A+H=\{0,1\}$ consists of the two singleton cosets at $0,1$, and $B+H=\{0,3\}$ consists of those at $0,3$. Under the identification $G/H=G$, the quotient images are $q(A)=\{0,1\}$, $q(B)=\{0,3\}$ and $q(S)=\{0,1,3,4\}$. Here $4>2+2-1$.

## Definitions

In an abelian group written additively, write $X+Y=\{x+y:x\in X,\ y\in Y\}$ and $X+g=g+X=\{x+g:x\in X\}$. Translation by $g$ has inverse translation by $-g$ and preserves cardinality. A sumset has the same convention as a Lean `Finset`. If several pairs give the same sum, it is counted once. A multiset of pair sums instead retains each occurrence and has total size $|X||Y|$ for two finite sets. In the preceding strict example, taking $A=B=\{0,1\}$ instead gives the multiset of outcomes $0,1,1,2$ and the set of outcomes $\{0,1,2\}$.

The **stabilizer** of $X$ is $\operatorname{Stab}(X)=\{g:X+g=X\}$. A set is **aperiodic** if its stabilizer is $\{0\}$. For a subgroup $K$, write $q_K:G\to G/K$ for the quotient homomorphism and $X+K$ for the union of the $K$-cosets that meet $X$.

## Lemma. Stabilizers and passage to a quotient

Let $X$ be a subset of a finite abelian group $G$, and put $H=\operatorname{Stab}(X)$. Then $H$ is a subgroup, $X=X+H$, and the stabilizer of $q_H(X)$ in $G/H$ is trivial. For any subgroup $K$ and subset $Y$,
$$
q_K^{-1}(q_K(Y))=Y+K,\qquad |Y+K|=|K|\,|q_K(Y)|.
$$

**Proof.** The zero translation fixes $X$. If $g,h$ fix $X$, then $X+(g+h)=(X+g)+h=X$. Translating $X+g=X$ by $-g$ shows that $-g$ fixes $X$. Hence $H$ is a subgroup. Each $x\in X$ satisfies $x+H\subseteq X$, and $0\in H$ gives the reverse inclusion $X\subseteq X+H$.

Two elements have the same image under $q_K$ exactly when their difference belongs to $K$. Thus the preimage of an occupied class is an entire coset, and each such coset has $|K|$ elements by translation. The disjoint fibers give the displayed formula.

If $q_H(g)$ preserves $q_H(X)$, then $q_H(X+g)=q_H(X)+q_H(g)=q_H(X)$ by the homomorphism property. Taking preimages gives $(X+g)+H=X+H$, hence $X+g=X$. Therefore $g\in H$ and $q_H(g)=0$. The zero class always preserves the image. $\square$

We also use two elementary facts about periods. Translating a set leaves its stabilizer unchanged, since $(X+t)+g=X+t$ is equivalent to $X+g=X$. And every period of $Y$ is a period of $X+Y$, since $(X+Y)+g=X+(Y+g)$.

## Lemma. The intersection–union transform

For $I=X\cap Y$ and $U=X\cup Y$ we have
$$
I+U\subseteq X+Y,\qquad |I|+|U|=|X|+|Y|.
$$
For the containment, if $z\in I$ and $w\in U$, either $w\in Y$ and $z\in X$, or $w\in X$ and $z\in Y$. Commutativity puts both sums in $X+Y$. For the cardinality identity, the two differences $X\setminus Y$ and $Y\setminus X$ each contribute once on either side, while the intersection contributes twice. Taking $X=A$ and $Y=B+e$, the transformed pair $(U,I-e)$ is the Dyson $e$-transform. Its sumset lies in $A+B$ by translating the containment by $-e$. Its combined input size is conserved by the identity. $\square$

## Theorem. Kneser’s addition theorem

Let $G$ be a finite abelian group and let $A,B\subseteq G$ be nonempty. All displayed cardinality differences are differences of integers. For $S=A+B$ and $H=\operatorname{Stab}(S)$,
$$
|S|\ge |A+H|+|B+H|-|H|.
$$

**Proof.** Use strong induction on $|A+B|+|A|$, simultaneously over all finite abelian groups and all nonempty pairs. This is a positive integer and every recursive call below strictly decreases it.

**Saturation and singletons.** If $S=G$, then $H=G$ and both expansions are $G$, giving equality. This includes the trivial group. Conversely, if $H=G$, any $s\in S$ gives $s+G\subseteq S$, so $S=G$. In particular $|A|+|B|>|G|$ forces saturation. For any $t\in G$, the sets $A$ and $t-B$ then have combined size greater than $|G|$, so they intersect and $t$ is a sum. If $A=\{a\}$, then $S=a+B$ and $H=\operatorname{Stab}(B)$. Thus $B+H=B$, $|A+H|=|H|$, and equality follows. If $B$ is a singleton the same argument with the inputs exchanged applies.

**Nontrivial periods.** If $H\ne\{0\}$, pass to $q_H(A),q_H(B)$ in $G/H$. The quotient sum is $q_H(S)$ because $q_H$ is additive. Its size is $|S|/|H|<|S|$, while $|q_H(A)|\le |A|$. Both quotient inputs are nonempty. The induction hypothesis applies with trivial stabilizer by the quotient lemma. Multiplying by $|H|$ gives
$$
|S|=|H|\,|q_H(S)|
\ge |H|\bigl(|q_H(A)|+|q_H(B)|-1\bigr)
= |A+H|+|B+H|-|H|.
$$

**Arranging a proper intersection.** We are left with an aperiodic $S$ and two inputs of size at least two. Choose distinct $a_0,a_1\in A$ and put $d=a_1-a_0$. Since every period of $B$ is a period of $S$, the nonzero shift $d$ fails to preserve $B$. Equal cardinalities of $B$ and $B+d$ imply that some $b_0\in B$ has $b_0+d\notin B$. Replace $B$ by $B+(a_0-b_0)$. This shifts $S$ without changing its size or stabilizer, and gives $a_0\in A\cap B$ and $a_1\notin B$ for the translated input. Use $I=A\cap B$ and $U=A\cup B$ for these new inputs. Then $0<|I|<|A|$.

**An intermediate set.** For a nonempty $C\subseteq S$, write $K=\operatorname{Stab}(C)$ and consider the condition
$$
|C|+|K|\ge |I|+|U+K|.\tag{1}
$$
There is such a $C$. Take $C_0=I+U\subseteq S$. Its transform pair has induction parameter $|I+U|+|I|<|S|+|A|$. The induction hypothesis gives $|C_0|+|K_0|\ge |I+K_0|+|U+K_0|$ for $K_0=\operatorname{Stab}(C_0)$, and $I\subseteq I+K_0$ gives (1).

Choose a $C$ satisfying (1) with $|K|$ smallest. If $K=\{0\}$, then (1) gives $|S|\ge |C|\ge |I|+|U|-1=|A|+|B|-1$. Suppose instead that $|K|>1$. The aperiodic set $S$ cannot satisfy (1) with its own stabilizer $\{0\}$, by the minimality of $|K|$. Consequently
$$
|S|+1<|I|+|U|.\tag{2}
$$
Also $S$ cannot be a union of $K$-cosets, as every member of $K$ would then be a period of $S$. Choose $a\in A$ and $b\in B$ so that the coset $L=a+b+K$ through $a+b\in S$ meets the complement of $S$. Since $C$ is a union of $K$-cosets contained in $S$, we have $C\cap L=\varnothing$.

**Two ways to use the same output coset.** Let $P=a+K$ and $Q=b+K$, and take the slices
$$
A_1=A\cap P,\quad B_1=B\cap Q,\qquad
A_2=A\cap Q,\quad B_2=B\cap P .
$$
For each $i\in\{1,2\}$ with both slices nonempty set $D_i=A_i+B_i$ and $J_i=\operatorname{Stab}(D_i)$. Both cross sums are in $S\cap L$, since $P+Q=L$. In particular $D_i$ is a proper nonempty subset of $L$. Every period of $D_i$ lies in $K$ because it shifts a chosen point of $D_i$ to another point of $L$. Moreover $J_i$ is a proper subgroup of $K$, since a nonempty $K$-invariant subset of $L$ would be all of $L$.

The stabilizer of $C_i=C\cup D_i$ is exactly $J_i$. Every element of $J_i$ fixes $D_i$ and fixes $C$ because $J_i\subseteq K$. Conversely, $C_i$ occupies the coset $L$ partially, and every other $K$-coset either fully or not at all. Any translation preserving $C_i$ permutes the $K$-cosets and must send its unique partially occupied coset $L$ to itself. It therefore belongs to $K$, and on $L$ it must preserve $D_i$.

The strict decrease for the pair $(A_i,B_i)$ comes from $D_i\subsetneq S$. Indeed, $C$ is nonempty and disjoint from $D_i$, while $|A_i|\le |A|$. Induction gives
$$
|D_i|+|J_i|\ge |A_i+J_i|+|B_i+J_i|.
$$
Minimality of $|K|$ says that $C_i$ fails (1). Thus
$|U+J_i|>|C_i|+|J_i|-|I|$, whereas (1) gives $|U+K|\le |C|+|K|-|I|$. Taking the difference and using $|C_i|=|C|+|D_i|$ gives
$$
\begin{aligned}
|U+K|-|U+J_i|
&< |K|-|D_i|-|J_i|\\
&\le |K|-|A_i+J_i|-|B_i+J_i|.
\end{aligned}\tag{3}
$$

**Empty slices and coincident cosets.** The first pair is nonempty by the choices of $a,b$. If $B_2$ is empty, $P$ is contained in $U+K$, whereas $(U+J_1)\cap P=A_1+J_1$, since $J_1\subseteq K$. The left side of (3) for $i=1$ is at least $|K|-|A_1+J_1|$, contrary to (3). If $A_2$ is empty, use $Q$ where $(U+J_1)\cap Q=B_1+J_1$. This gives the lower bound $|K|-|B_1+J_1|$ and again contradicts (3). Thus both pairs are nonempty and (3) holds for each.

If $P=Q$, the part of $U+J_1$ in this coset is $(A_1+J_1)\cup(B_1+J_1)$ and has at most $|A_1+J_1|+|B_1+J_1|$ elements. The left side of (3) is then at least its last right-hand side. This contradiction shows $P\ne Q$.

**The last two counts.** First, $U+J_i\subseteq U+K$, so (3) implies $|K|-|A_i+J_i|-|B_i+J_i|>0$. All three terms are multiples of $|J_i|$, since the corresponding sets are unions of $J_i$-cosets. The positive difference is at least $|J_i|$. Since each expansion contains its input slice, this gives
$$
|K|\ge |A_i|+|B_i|+|J_i|.\tag{4}
$$
Second, let $M=P\setminus(A_1\cup B_2)$ and $N=Q\setminus(A_2\cup B_1)$. These are disjoint subsets of $(U+K)\setminus U$, since the two cosets are distinct and each meets $U$. Also $|C|+|D_i|\le |S|$. Using (1), these two counts, and then (2), we obtain
$$
\begin{aligned}
|K|
&\ge |I|+|U+K|-|C|\\
&\ge |M|+|N|+|I|+|U|-|S|+|D_i|\\
&> |M|+|N|+|D_i|\\
&\ge |M|+|N|+|A_i|+|B_i|-|J_i|.
\end{aligned}\tag{5}
$$
The final line again uses induction on the slice pair, with $|A_i+J_i|\ge |A_i|$ and $|B_i+J_i|\ge |B_i|$.

Add (4) and (5) for each $i$ to cancel $|J_i|$, then add the two results and divide by two. This yields
$$
2|K|>|M|+|N|+|A_1|+|B_1|+|A_2|+|B_2|.
$$
But $P=M\cup A_1\cup B_2$ and $Q=N\cup A_2\cup B_1$. Each coset has size $|K|$, so the sum on the right is at least $2|K|$, even if the slices within a coset overlap. This contradiction rules out $|K|>1$ for the chosen $C$, and the trivial-stabilizer case of (1) completes the induction. $\square$

## Remarks

**Prime cyclic order.** In $\mathbb Z/p\mathbb Z$, every nonzero residue generates the additive group, since its representative is coprime to $p$. A nonempty $S$ either equals the whole group, when $|S|=p$, or has trivial stabilizer, when Kneser gives $|S|\ge |A|+|B|-1$. In either case $|S|\ge\min(p,|A|+|B|-1)$. This recovers the same bound as the earlier interpolation proof, whose finite-family iteration can now be read with either two-set proof. [Prime cyclic proof and iteration](17-cauchy-davenport.md#theorem-cauchydavenport)

**The nonempty hypothesis.** An empty input gives an empty sumset, whose stabilizer is all of $G$. If just one input is empty, the displayed bound would reduce to $0\ge 0$. If both are empty, it would give $0\ge -|G|$. The proof uses nonempty inputs to choose representatives, to obtain the strict induction decrease in the quotient, and to identify saturation from full stabilizer.

**P13 and the scope of the proof.** The host construction uses the size and bounded-ratio relation condition of its set of representatives $T$. Its frame-window argument takes the range and relation fields of the host and bounds the number of hits of a single orbit. Kneser describes the growth of two sumsets and gives classical context for the role of periodicity in finite groups. The actual host calls are traced in the source map. [Chapter 17 host construction](17-behrends-sphere-lemma-and-host-geometry.md#171-motivation) · [Source map](../sources/SOURCES.md#ch17-kneser-sources)
