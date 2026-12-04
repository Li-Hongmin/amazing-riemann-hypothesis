# Small tripling and approximate subgroups

## Motivation

A subgroup is closed under addition. For a symmetric set whose triple sumset is small, we can ask for a weaker form of closure. Can every sum of two elements of $2A$ be moved back into $2A$ using one of a bounded number of shifts? Ruzsa's covering lemma answers this question once we have bounded $|5A|$. The triangle inequality from the preceding companion supplies that bound. [Plünnecke–Ruzsa via Petridis](17-plunnecke-ruzsa.md)

## Three examples

Write $rA$ for the sums of exactly $r$ elements of $A$, with repetition allowed, and write $B=2A$. All residue sets in these examples are taken in the indicated cyclic group.

**A nontrivial subgroup in $\mathbb Z/12\mathbb Z$.** Take $A=\{0,4,8\}$. Sums of two multiples of $4$ remain multiples of $4$ modulo $12$, and adding $0$ gives the reverse inclusion. Thus $rA=A$ for $r=1,2,3,4,5$. Here $|A|=|3A|=3$, so take $K=1$. For $F=\{0\}$, the only translate is $0+B=\{0,4,8\}=B+B$. In particular $F\subseteq4A$ and $|F|=K^3=1$.

**A short interval in $\mathbb Z/13\mathbb Z$.** Take $A=\{-1,0,1\}$. Each integer sum of $r$ terms lies in $[-r,r]$. Every integer $t$ in that interval is the sum of $|t|$ terms of the appropriate sign and $r-|t|$ zeros. Reduction modulo $13$ is injective on $[-5,5]$, so $|A|,|2A|,|3A|,|4A|,|5A|$ are $3,5,7,9,11$. Take $K=7/3$ and $F=\{-2,2\}\subseteq[-4,4]=4A$. The translates of $B=[-2,2]$ are
$$
-2+B=\{-4,-3,-2,-1,0\},\qquad 2+B=\{0,1,2,3,4\}.
$$
Their union is $[-4,4]=B+B$. The size bound is $2\le (7/3)^3=343/27$. The underlying translates of $A$ are $[-3,-1]$ and $[1,3]$, which are disjoint, although the displayed translates of $B$ intersect.

**A periodic union in $\mathbb Z/12\mathbb Z$.** Let $H=\{0,6\}$ and take $A=(H-1)\cup H\cup(H+1)=\{0,1,5,6,7,11\}$. Under reduction modulo $6$, $rA$ is the full inverse image of $r\{-1,0,1\}$ for every $r\ge1$. Indeed, a sum of cosets of $H$ is the full coset of the sum, since $rH=H$. The quotient intervals $[-2,2]$ and $[-3,3]$ give five and six distinct classes respectively. Thus
$$
B=\{0,1,2,4,5,6,7,8,10,11\},\qquad 3A=4A=5A=\mathbb Z/12\mathbb Z.
$$
Take $K=12/6=2$ and $F=\{0,3\}\subseteq4A$. The translate $0+B$ misses only $3,9$, and $3+B=\{1,2,3,4,5,7,8,9,10,11\}$ contains both. Hence their union equals $B+B$, with $|F|=2\le8$. The translates of $A$ used here are $A$ and $3+A=\{2,3,4,8,9,10\}$, which are disjoint.

## Definition

Let $G$ be a finite abelian group written additively. Set $X+Y=\{x+y:x\in X,\ y\in Y\}$ and $X-Y=X+(-Y)$, where $-Y=\{-y:y\in Y\}$. Use $0A=\{0\}$. A finite set $B\subseteq G$ is an **$L$-approximate subgroup** in the covering sense used here if $0\in B$, $-B=B$, and some finite $F\subseteq G$ satisfies
$$
|F|\le L,\qquad B+B\subseteq F+B=\bigcup_{f\in F}(f+B).
$$
The cardinality bound compares an integer with a real number and is equivalent to $|F|\le\lfloor L\rfloor$. The covering set may be arbitrary. The witness below also satisfies $F\subseteq B+B$. [Definition and pinned declarations](../sources/SOURCES.md#ch17-small-tripling-sources)

## Two inputs from Ruzsa

**Triangle inequality.** For finite $U,V,W\subseteq G$, the sumset form is
$$
|V-W|\,|U|\le |U+V|\,|U+W|.
$$
[Proof in the preceding companion](17-plunnecke-ruzsa.md#ruzsas-triangle-inequality-and-the-difference-bound)

**Covering lemma.** Given finite $C,D\subseteq G$ with $D\ne\varnothing$ and $|C+D|\le L|D|$, there exists $F\subseteq C$ with $|F|\le L$ and $C\subseteq F+(D-D)$. The preceding companion calls the same inputs $B=C$ and $A=D$. The translates used for packing are $f+D$ with $f\in C$. [Covering lemma in the preceding companion](17-plunnecke-ruzsa.md#remarks)

## From the third sumset to the cover

**Theorem.** Let $A$ be a nonempty finite subset of a finite abelian group, with $0\in A$ and $-A=A$. Let $K\ge1$ be real and suppose $|3A|\le K|A|$. Then
$$
|4A|\le K^2|A|,\qquad |5A|\le K^3|A|.
$$
Moreover, $B=2A$ contains $0$, is symmetric, and admits $F\subseteq4A$ with $|F|\le K^3$ and $B+B\subseteq F+B$. Thus $B$ is a $K^3$-approximate subgroup.

**Proof.** Put $a=|A|>0$. For every positive integer $r$, negating an $r$-term sum gives another $r$-term sum in $A$, and negation is an involution, so $-(rA)=rA$. Consequently $pA-qA=(p+q)A$ for positive $p,q$. Also $A\subseteq2A\subseteq3A$ by padding sums with $0$. This gives $K\ge1$ even if it is omitted as a separate hypothesis.

First use the triangle inequality with $U=A$ and $V=W=2A$. Both factors on the right are $|3A|$ and $2A-2A=4A$, giving
$$
|4A|\,a\le |3A|^2\le (Ka)^2.
$$
Dividing by $a$ gives $|4A|\le K^2a$. Next take $U=A$, $V=2A$ and $W=3A$. Their difference is $5A$, so the same inequality and the previous estimate give
$$
|5A|\,a\le |3A|\,|4A|\le (Ka)(K^2a)=K^3a^2.
$$
Division by the same positive $a$ gives $|5A|\le K^3a$. Each multiplication of upper bounds uses nonnegative factors. Both estimates use the original $A$ and the same real $K$.

Now apply covering with $C=4A$, $D=A$ and $L=K^3$. The premise is $|(4A)+A|=|5A|\le K^3|A|$, and $D$ is nonempty. We obtain
$$
F\subseteq4A,\qquad |F|\le K^3,\qquad 4A\subseteq F+(A-A).
$$
Here $A-A=2A=B$ and $4A=B+B$. Also $0=0+0\in B$ and $-B=B$. These are the three parts of the covering definition. $\square$

## Remarks

**Empty sets and the real bound.** For $A=\varnothing$, the inequalities for positive sumsets reduce to $0\le0$. The triangle argument cannot cancel $|A|$ there, the covering application requires a nonempty $D$, and $2A$ would lack $0$. In the theorem, $0\in B+B$ forces $F$ to be nonempty. The bound is exactly $1\le|F|\le\lfloor K^3\rfloor$, including when $K^3$ is an integer. If $1\le K^3<2$, the witness consists of one translate.

**The case $K=1$.** We have $A\subseteq2A\subseteq3A$ and $|3A|\le|A|$. Finiteness forces equality of all three sets. Thus $A+A=A$, and $0\in A$ and $-A=A$ give the other subgroup axioms. Then $B=A$ and $F=\{0\}$ realizes the cover.

**The role of symmetry.** In $\mathbb Z/11\mathbb Z$ take $A=\{0,1\}$ and $K=2$. Then $3A=\{0,1,2,3\}$ has size $4=K|A|$. But $B=\{0,1,2\}$ has $-B=\{0,9,10\}$, so it fails the symmetry axiom. The first triangle call controls $2A-2A=\{9,10,0,1,2\}$, whereas $4A=\{0,1,2,3,4\}$. The covering lemma still gives a cover by translates of $A-A=\{10,0,1\}$, whereas $2A=\{0,1,2\}$. This example exhibits failure of the conclusion and of the two set substitutions used in the proof. In fact $F=\{1,3\}$ gives $4A\subseteq F+(A-A)=\{0,1,2,3,4\}$, but $F+B=\{1,2,3,4,5\}$ misses $0$.

**Reading the fixed source.** Mathlib's `IsApproximateSubgroup.of_small_tripling` works in an arbitrary multiplicative group. Its `@[to_additive]` generates `IsApproximateAddSubgroup.of_small_tripling` for additive groups, the source correspondence for this finite abelian presentation [Lean, read]. The source proves a general signed-product induction and specializes it to symmetric sets before applying covering. The two triangle calls above are the symmetric abelian instances at lengths four and five. The covering producer yields the containment $F\subseteq4A$ before the structure constructor forgets that field. The explicit case $K=1$ above starts from the tripling condition on $A$. [Declaration map](../sources/SOURCES.md#ch17-small-tripling-sources)

**Return to Behrend and P13.** Small tripling places an upper bound on a cardinality. Behrend's construction controls which triples occur, and the host needs integer representatives with both a range bound and the bounded-ratio exclusion `NoRel`. Even the interval example has the progression $-1,0,1$ in the group. More directly, the nonnegative representatives $T=\{0,4,8\}$ in the subgroup example violate `NoRel` at $L=2$, with $i=1,j=2$ and $2(4-0)=8-0$. Their tripling ratio is one. The tripling bound alone cannot supply the relation field of the host witness. In P13 the sphere choice and its encoding supply the actual relation and size witness. The frame and host carry the range and relation fields to the orbit-window bound. [Host geometry](17-behrends-sphere-lemma-and-host-geometry.md) · [Pinned call sites](../sources/SOURCES.md#ch17-small-tripling-sources)
